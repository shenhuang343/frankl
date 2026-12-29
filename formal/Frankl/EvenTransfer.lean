module

public import Frankl.ExchangeStep

/-!
# Reaching every even vector on the remaining columns
-/

@[expose] public section
namespace Frankl.NeutralFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {z y : α → ℤ}

theorem even_transfer [Infinite α] (h : Eligible V P) (a : Neutral P z) :
    BothWays V P (fun l => (2*factor V P)*z l) := by
  obtain ⟨g,m⟩ := h.criterion.1.matching
  let t := 2*factor V P
  let f := fun i l => ((-z i).toNat:ℤ)*(t*switch i (g i) l)
  let w := fun i l => z i*(t*unitAt i l)
  have b := BothWays.sum (covered P) (w:=f) (fun i hi =>
    (exchange_step h (m i hi)).mul (-z i).toNat)
  have c := BothWays.sum (leftOver V P) (w:=w) (fun i hi =>
    (outside_step h hi).mul (z i))
  refine (b.add c).congr (fun l hl => ?_)
  change ∑ i ∈ covered P, f i l + ∑ i ∈ leftOver V P, w i l = t*z l
  by_cases u : l ∈ covered P
  · have e : ∑ i ∈ leftOver V P, w i l = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have n : l ≠ i := fun v => (mem_sdiff.mp hi).2 (v ▸ u)
      simp [w,unitAt,n]
    rw [e,add_zero,← switch_sum h.criterion.1 m (fun i hi => a _ _ (m i hi)) u,mul_sum]
    exact sum_congr rfl fun _ _ => by unfold f;ring
  have e : ∑ i ∈ covered P, f i l = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have k : l ≠ i := fun v => u (v.symm ▸ hi)
    have n : l ≠ g i := fun v => u (v.symm ▸ (m i hi).symm.first)
    simp [f,switch,n,k]
  rw [e,zero_add,sum_eq_single_of_mem l (show l ∈ leftOver V P from mem_sdiff.mpr ⟨hl,u⟩)]
  · simp [w,unitAt,mul_comm]
  exact fun i _ v => by simp [w,unitAt,Ne.symm v]

lemma Neutral.vanish (a : Neutral P z) (u : i ∈ free V P) : z i = 0 := by
  have := a i i (in_free u)
  omega

lemma factor_pos (V : Finset α) (P : CubeFamily α) : 0 < factor V P := by
  unfold factor
  positivity

lemma Neutral.cancel (h : Eligible V P) (a : Neutral P z)
    {k : ℤ} (t : k ≠ 0) (e : ∀ i ∈ V, z i = k*y i) : Neutral P y := by
  intro i j m
  apply mul_left_cancel₀ t
  rw [mul_add,← e i (h.core.1 m.first),← e j (h.core.1 m.symm.first),a _ _ m,mul_zero]

lemma divisible_transfer [Infinite α] (h : Eligible V P) (a : Neutral P z)
    (b : ∀ i ∈ rest V P, ∃ r : ℤ, z i = (2*factor V P)*r) :
    BothWays V P z := by
  have g (i) : ∃ r : ℤ, i ∈ V → z i = (2*factor V P)*r := by
    by_cases u : i ∈ V
    · by_cases v : i ∈ free V P
      · exact ⟨0,fun _ => by rw [a.vanish v,mul_zero]⟩
      obtain ⟨r,e⟩ := b i (mem_sdiff.mpr ⟨u,v⟩)
      exact ⟨r,fun _ => e⟩
    exact ⟨0,fun t => (u t).elim⟩
  choose y e using g
  have t : 2*factor V P ≠ 0 := (mul_pos (by norm_num) (factor_pos V P)).ne'
  exact (even_transfer h (a.cancel h t e)).congr fun i hi => (e i hi).symm


end Frankl.NeutralFC
