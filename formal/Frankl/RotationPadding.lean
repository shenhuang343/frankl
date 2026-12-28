module

public import Frankl.CyclicGrid

/-!
# Extending a rotation with complete cubes
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights StopEvents Classes SingleFace Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {ι : Type*} {I S' : Finset ι} {v : ι → Finset α} {b : ι → CubeFamily α}
  {n m k : ℕ}

def Rotation (I : Finset ι) (v : ι → Finset α) (b : ι → CubeFamily α) (m : ℕ) :=
  ∃ (t : ι → Fin m → CubeFamily α) (s : Fin m → ℕ) (a D : ℕ),
    (∀ i ∈ I, ListOn (v i) (b i) (t i)) ∧
    (∀ i ∈ I, #(b i) = a) ∧ (∀ i ∈ I, ∀ u, #(t i u) = s u) ∧
    0 < D ∧ D*a^m ≤ ∏ j, s j ∧
    ∀ i ∈ I, ∀ j ∈ v i, (D:ℝ)*(∑ w, relative j (t i w)) ≤ -1

def appendCube (k : ℕ) (V : Finset α) (t : Fin m → CubeFamily α) :
    Fin (m+k) → CubeFamily α :=
  Fin.addCases (motive:=fun _ => CubeFamily α) t (fun _ => V.powerset)

lemma append_list {t : Fin m → CubeFamily α} (l : ListOn V B t) (k : ℕ) :
    ListOn V B (appendCube k V t) := by
  have z : Joined V.powerset := fun _ x _ y =>
    mem_powerset.mpr (union_subset (mem_powerset.mp x) (mem_powerset.mp y))
  refine ⟨l.fit,l.closed,l.empty,?_,?_,?_⟩
  · intro u
    cases u using Fin.addCases <;> simp only [appendCube,Fin.addCases_left,Fin.addCases_right]
    · exact l.fits _
    exact Subset.rfl
  · intro u
    cases u using Fin.addCases <;> simp only [appendCube,Fin.addCases_left,Fin.addCases_right]
    · exact l.joins _
    exact z
  intro u
  cases u using Fin.addCases <;> simp only [appendCube,Fin.addCases_left,Fin.addCases_right]
  · exact l.sub _
  exact l.fit

lemma append_total (k : ℕ) (e : j ∈ V) (t : Fin m → CubeFamily α) :
    (∑ w, relative j (appendCube k V t w)) = ∑ w, relative j (t w) := by
  rw [Fin.sum_univ_add]
  simp only [appendCube,Fin.addCases_left,Fin.addCases_right,relative,cube_mark e,
    zero_div,sum_const_zero,add_zero]

lemma Rotation.apply (d : (I : Set ι).PairwiseDisjoint v) (z : Rotation I v b m)
    (h : 0 < m) (q : ℕ) : Cover I v b (q*m) m := by
  classical
  let _ : NeZero m := ⟨h.ne'⟩
  obtain ⟨t,s,a,D,p,g,y,u,l,r⟩ := z
  intro S x w
  have h0 : (S : Set ι).PairwiseDisjoint v :=
    fun _ i _ j => d (x i) (x j)
  have f := use_grid (β:=Fin m) (γ:=Fin q) (s:=s)
    (by simpa using w : #S = Fintype.card (Fin q)*Fintype.card (Fin m)) h0
    (fun i hi => p i (x hi)) (fun i hi => g i (x hi)) (fun i hi => y i (x hi))
    u (by simpa using l) (fun i hi => r i (x hi))
  simpa using f


lemma Rotation.padded (z : Rotation I v b m) (f : ∀ i ∈ I, #(v i) = n) (k : ℕ)
    (y : I.Nonempty) : Rotation I v b (m+k) := by
  obtain ⟨t,s,a,D,p,g,h,u,l,r⟩ := z
  let S : Fin (m+k) → ℕ := Fin.addCases (motive:=fun _ => ℕ) s (fun _ => 2^n)
  refine ⟨fun i => appendCube k (v i) (t i),S,a,D,
    fun i hi => append_list (p i hi) k,g,?_,u,?_,?_⟩
  · intro i hi w
    cases w using Fin.addCases <;> simp only [appendCube,S,Fin.addCases_left,Fin.addCases_right]
    · exact h _ hi _
    rw [card_powerset,f i hi]
  · obtain ⟨i,hi⟩ := y
    have e : a ≤ 2^n := by
      rw [← g i hi,← f i hi,← card_powerset]
      exact card_le_card (p i hi).fit
    rw [Fin.prod_univ_add,pow_add,← mul_assoc]
    simp only [S,Fin.addCases_left,Fin.addCases_right,prod_const,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul l (Nat.pow_le_pow_left e k)
  intro i hi j hj
  rw [append_total k hj]
  exact r i hi j hj

theorem Rotation.periodic (z : Rotation I v b m) (d : (I : Set ι).PairwiseDisjoint v)
    (f : ∀ i ∈ I, #(v i) = n) (h : 0 < m) (y : I.Nonempty) :
    Periodic I v b m := by
  intro g u q
  have l := z.padded f (g-m) y
  rw [Nat.add_sub_of_le u] at l
  exact l.apply d (h.trans_le u) q

end Frankl.RepeatedBlocks
