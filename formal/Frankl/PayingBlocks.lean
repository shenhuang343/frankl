module

public import Frankl.PairPatterns

/-!
# Adding a prescribed amount on a single block
-/

@[expose] public section
namespace Frankl.UniversalFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {l k : α} {r x : ℕ} {q : ℤ}

structure Pays (P : CubeFamily α) (U : Finset α) (A : CubeFamily α)
    (i : α) (q : ℤ) : Prop extends BlockTest P U A where
  paired : Paired P U
  at_i : i ∈ U
  sum : ∀ l ∈ U, ∀ k, Mate P l k →
    bias A l + bias A k = q * (unitAt i l + unitAt i k)

lemma Pays.product (a : Pays P U A i q) (b : Balanced P W B) (d : Disjoint U W) :
    Pays P (U ∪ W) (box A B) i (q*(#B:ℤ)) := by
  refine ⟨a.toBlockTest.product b.toBlockTest,a.paired.combine b.paired,
    mem_union_left _ a.at_i,?_⟩
  intro l hl k m
  rcases mem_union.mp hl with u|v
  · rw [box_bias d a.fit b.fit u,box_bias d a.fit b.fit (a.paired _ u _ m),
      ← mul_add,a.sum l u k m]
    ring
  have t := b.paired _ v _ m
  have n : l ≠ i := fun e => disjoint_left.mp d a.at_i (e ▸ v)
  have y : k ≠ i := fun e => disjoint_left.mp d a.at_i (e ▸ t)
  rw [box_bias_right d a.fit b.fit v,box_bias_right d a.fit b.fit t,
    ← mul_add,b.match_sum l v k m]
  simp [unitAt,n,y]

lemma Pays.cast (a : Pays P U A i q) {t : ℤ} (u : q = t) : Pays P U A i t := u ▸ a

lemma mandatory (P : CubeFamily α) (U : Finset α) : BlockTest P U {U} := by
  refine ⟨by simp,?_,?_⟩
  · intro X x Y y
    simp [mem_singleton.mp x,mem_singleton.mp y]
  intro X x Y _ _
  rw [mem_singleton.mp x,union_eq_left.mpr inter_subset_right]
  exact mem_singleton_self _

lemma mandatory_bias (v : l ∈ U) : bias {U} l = 1 := by
  rw [bias,filter_singleton,ite_eq_left v]
  norm_num

lemma mandatory_single (d : Deletable P) (m : Mate P i i) :
    Pays P {i} {{i}} i 1 := by
  have g : Paired P {i} := by simpa using pair_paired d m
  refine ⟨mandatory ..,g,mem_singleton_self _,?_⟩
  intro l u k t
  have v := g l u k t
  rw [mandatory_bias u,mandatory_bias v]
  simp [unitAt,mem_singleton.mp u,mem_singleton.mp v]

lemma endpoints (d : Deletable P) (m : Mate P i j) (e : i ≠ j)
    (u : l ∈ ({i,j} : Finset α)) (t : Mate P l k) :
    unitAt i l + unitAt i k = 1 := by
  rcases mem_insert.mp u with h|h
  · subst l
    rw [t.unique d m]
    simp [unitAt,e.symm]
  obtain rfl := mem_singleton.mp h
  rw [t.unique d m.symm]
  simp [unitAt,e.symm]

lemma mandatory_pair (d : Deletable P) (m : Mate P i j) (e : i ≠ j) :
    Pays P {i,j} {{i,j}} i 2 := by
  refine ⟨mandatory ..,pair_paired d m,mem_insert_self ..,fun l u k t => ?_⟩
  rw [mandatory_bias u,mandatory_bias (pair_paired d m l u k t),endpoints d m e u t]
  norm_num



lemma augment (a : Balanced P U A) (b : ∅ ∈ A) (n : Z ∉ A) (s : Z ⊆ U)
    (c : ∀ X ∈ A, Z ∪ X ∈ insert Z A) (u : i ∈ U)
    (g : ∀ l ∈ U, ∀ k, Mate P l k →
      bias {Z} l + bias {Z} k = q * (unitAt i l + unitAt i k)) :
    Pays P U (insert Z A) i q := by
  have j : Joined (insert Z A) := by
    intro X x Y y
    rcases mem_insert.mp x with t|t <;> rcases mem_insert.mp y with v|v
    · simp [t,v]
    · exact t.symm ▸ c _ v
    · rw [v,union_comm]
      exact c _ t
    exact mem_insert_of_mem (a.closed _ t _ v)
  refine ⟨⟨insert_subset_iff.mpr ⟨mem_powerset.mpr s,a.fit⟩,j,?_⟩,a.paired,u,?_⟩
  · intro X x Y y z
    have e := a.add ∅ b Y y z
    rw [empty_union] at e
    exact j _ x _ (mem_insert_of_mem e)
  intro l hl k m
  have d := disjoint_singleton_left.mpr n
  rw [← singleton_union,bias_union d,bias_union d,← g l hl k m]
  have := a.match_sum l hl k m
  omega


end Frankl.UniversalFC
