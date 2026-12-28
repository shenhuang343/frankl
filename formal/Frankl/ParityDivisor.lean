module

public import Frankl.FaceMatrix

/-!
# A common divisor of the determinants of balance vectors
-/

@[expose] public section
namespace Frankl.SmallExtension
open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
  {S T : Finset ι} {i j : ι}


lemma det_integer (a : ∀ i j, ∃ t : ℤ, M i j = t) :
    ∃ n : ℕ, |M.det| = (n:ℝ) := by
  choose w p using a
  let W : Matrix ι ι ℤ := Matrix.of w
  let f := Int.castRingHom ℝ
  have e : M = f.mapMatrix W := by
    ext i j
    exact p i j
  refine ⟨W.det.natAbs,?_⟩
  rw [e,← f.map_det]
  simp [f]

def ParityRow (x : ι → ℝ) := ∃ t : ℤ, ∀ i, ∃ m : ℤ, x i = t + 2*(m:ℝ)

lemma reduce_columns {k : ι} (u : k ∉ S) (a : ∀ i j, ∃ t : ℤ, M i j = t)
    (b : ∀ i, ∀ j ∈ S, ∃ m : ℤ, M i j - M i k = 2*(m:ℝ)) :
    ∃ n : ℕ, |M.det| = (2:ℝ)^#S * n := by
  induction S using Finset.induction_on generalizing M with
  | empty => simpa using det_integer a
  | @insert j S v ih =>
    have d : j ≠ k := fun e => u (e ▸ mem_insert_self ..)
    choose w f using fun i => b i j (mem_insert_self ..)
    let A := M.updateCol j (fun i => (w i:ℝ))
    have e : M.det = 2*A.det := by
      have h := det_updateCol_add_smul_self M d (-1)
      have z : (fun i => M i j + (-1:ℝ) • M i k) = (2:ℝ) • (fun i => (w i:ℝ)) := by
        ext i
        simp only [Pi.smul_apply,smul_eq_mul]
        linarith only [f i]
      rw [z,det_updateCol_smul] at h
      exact h.symm
    have l (i p : ι) : ∃ m : ℤ, A i p = m := by
      unfold A
      by_cases s : p = j
      · subst p
        exact ⟨_,by rw [updateCol_self]⟩
      rw [updateCol_ne s]
      exact a _ _
    have r (i : ι) (p) (hp : p ∈ S) : ∃ m : ℤ, A i p - A i k = 2*(m:ℝ) := by
      have s : p ≠ j := fun z => v (z ▸ hp)
      unfold A
      rw [updateCol_ne s,updateCol_ne d.symm]
      exact b i p (mem_insert_of_mem hp)
    obtain ⟨n,t⟩ := ih (fun g => u (mem_insert_of_mem g)) l r
    exact ⟨n,by rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),t,
      card_insert_of_notMem v,pow_succ];ring⟩

lemma det_multiple (k : ι) (p : ∀ i, ParityRow (M i)) :
    ∃ n : ℕ, |M.det| = (2:ℝ)^(Fintype.card ι - 1) * n := by
  have e : Fintype.card ι - 1 = #(univ.erase k) := by
    rw [card_erase_of_mem (mem_univ _),card_univ]
  rw [e]
  refine reduce_columns (M:=M) (notMem_erase k _) (fun i j => ?_) (fun i j _ => ?_)
  · obtain ⟨t,a⟩ := p i
    obtain ⟨m,r⟩ := a j
    exact ⟨t+2*m,by push_cast;exact r⟩
  obtain ⟨t,a⟩ := p i
  obtain ⟨m,r⟩ := a j
  obtain ⟨l,s⟩ := a k
  exact ⟨m-l,by push_cast;linarith only [r,s]⟩

end Frankl.SmallExtension
