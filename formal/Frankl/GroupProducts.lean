module

public import Frankl.TestLists

/-!
# Lists of product tests on disjoint groups
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights StopEvents Classes SingleFace Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {β ι : Type*} {I : Finset ι} {v : ι → Finset α}
  {b : ι → CubeFamily α} {h : ι → β → CubeFamily α} {R : β → CubeFamily α}

structure Products (I : Finset ι) (v : ι → Finset α)
    (b : ι → CubeFamily α) (h : ι → β → CubeFamily α)
    (B : CubeFamily α) (R : β → CubeFamily α) : Prop where
  listed : ListOn (I.biUnion v) B R
  includes : ∀ i ∈ I, b i ⊆ B
  size : #B = ∏ i ∈ I, #(b i)
  sizes : ∀ u, #(R u) = ∏ i ∈ I, #(h i u)
  baseMark : ∀ i ∈ I, ∀ j ∈ v i, mark j B * #(b i) = #B * mark j (b i)
  testMark : ∀ u, ∀ i ∈ I, ∀ j ∈ v i, mark j (R u) * #(h i u) = #(R u) * mark j (h i u)

lemma unit_list (β : Type*) :
    ListOn (∅ : Finset α) {∅} (fun _ : β => {∅}) := by
  have r : Joined ({∅} : CubeFamily α) := by simp [LocalWeights.Joined]
  exact ⟨by simp,r,mem_singleton_self _,fun _ => by simp,fun _ => r,fun _ => Subset.rfl⟩

lemma parallel (k : ListOn U B R) {D : β → CubeFamily α}
    (l : ListOn W C D) :
    ListOn (U ∪ W) (box B C) (fun u => box (R u) (D u)) := by
  refine ⟨box_fit k.fit l.fit,box_closed k.closed l.closed,by simpa using box_intro k.empty l.empty,
    fun u => box_fit (k.fits u) (l.fits u),fun _ => box_closed (k.joins _) (l.joins _),?_⟩
  intro u Z z
  obtain ⟨X,x,Y,y,rfl⟩ := box_elim z
  exact box_intro (k.sub u x) (l.sub u y)

lemma scaled {x y : ℝ} {a b c : ℕ} (h : x*a=b*y) : (c:ℝ)*x*a=(↑(c*b):ℝ)*y := by
  rw [mul_assoc,h,Nat.cast_mul,mul_assoc]


theorem product_lists (d : (I : Set ι).PairwiseDisjoint v)
    (p : ∀ i ∈ I, ListOn (v i) (b i) (h i)) :
    ∃ B R, Products I v b h B R := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨{∅},fun _ => {∅},?_,?_,?_,?_,?_,?_⟩
    · simpa using (unit_list (α:=α) β)
    all_goals simp
  | @insert i I u ih =>
    have f := p i (mem_insert_self ..)
    have q : ∀ j ∈ I, ListOn (v j) (b j) (h j) := fun j hj => p _ (mem_insert_of_mem hj)
    have r : (I : Set ι).PairwiseDisjoint v := by
      intro j hj k hk
      exact d (mem_insert_of_mem hj) (mem_insert_of_mem hk)
    obtain ⟨C,D,l⟩ := ih r q
    have t : Disjoint (v i) (I.biUnion v) :=
      (disjoint_biUnion_right ..).mpr fun j hj => d (mem_insert_self ..)
        (mem_insert_of_mem hj) (fun a => u (a.symm ▸ hj))
    have e := l.listed
    refine ⟨box (b i) C,fun w => box (h i w) (D w),?_,?_,?_,?_,?_,?_⟩
    · rw [biUnion_insert]
      exact parallel f e
    · intro k hk X x
      rcases mem_insert.mp hk with a|a
      · subst k
        simpa using box_intro x e.empty
      simpa using box_intro f.empty (l.includes k a x)
    · rw [box_card t f.fit e.fit,prod_insert u,l.size]
    · intro w
      rw [box_card t (f.fits w) (e.fits w),prod_insert u,l.sizes]
    · intro k hk j hj
      rw [box_card t f.fit e.fit]
      rcases mem_insert.mp hk with a|a
      · subst k
        rw [box_mark t f.fit e.fit hj,Nat.cast_mul]
        ring
      rw [box_mark_right t f.fit e.fit (mem_biUnion.mpr ⟨k,a,hj⟩)]
      exact scaled (l.baseMark k a j hj)
    intro w k hk j hj
    rw [box_card t (f.fits w) (e.fits w)]
    rcases mem_insert.mp hk with a|a
    · subst k
      rw [box_mark t (f.fits w) (e.fits w) hj,Nat.cast_mul]
      ring
    rw [box_mark_right t (f.fits w) (e.fits w) (mem_biUnion.mpr ⟨k,a,hj⟩)]
    exact scaled (l.testMark w k a j hj)

end Frankl.RepeatedBlocks
