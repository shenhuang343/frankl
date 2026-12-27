module

public import Frankl.Shortfall
public import Frankl.Transfer

/-!
# Charging exits separately from the transfers

A finite set of levels suffices: group the final constant tail at
its total weight. Different levels can use different exit thresholds.
-/

@[expose] public section
noncomputable section
namespace Frankl

open Finset
variable {α : Type*} [DecidableEq α] {s : Finset α} {H K : CubeFamily α}

def insideDrop (s : Finset α) (H : CubeFamily α) (u : Finset α → ℝ) :=
  ∑ x ∈ H, ∑ i ∈ s with insert i x ∈ H, (u x - u (insert i x))

def totalDrop (s : Finset α) (u : Finset α → ℝ) :=
  ∑ x ∈ s.powerset, ∑ i ∈ s, (u x - u (insert i x))

/-- The first term retains exactly those edges whose destination lies in H.
Terms with i ∈ x vanish. No edge of the second term occurs in the first. -/
theorem IsIdeal.disjoint_drop (h : IsIdeal s H) {u : Finset α → ℝ}
    (out : ∀ y ∉ H, u y = 0) :
    totalDrop s u =
      insideDrop s H u + ∑ x ∈ H, u x * (exits s H x : ℝ) := by
  unfold totalDrop insideDrop
  have sub : H ⊆ s.powerset := fun _ hx => mem_powerset.mpr (h _ hx).1
  rw [← sum_subset sub (f := fun x => ∑ i ∈ s, (u x - u (insert i x))) ?_,
      ← sum_add_distrib]
  · refine sum_congr rfl ?_
    intro x _
    rw [← sum_filter_add_sum_filter_not s (fun i => insert i x ∈ H)]
    congr 1
    rw [mul_comm]
    unfold exits
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro i hi
    rw [out _ (mem_filter.mp hi).2, sub_zero]
  · intro x _ hx
    apply sum_eq_zero
    intro i _
    have ho : insert i x ∉ H := fun h' => hx ((h _ h').2 x (subset_insert _ _))
    rw [out _ hx, out _ ho, sub_zero]

theorem exits_anti (s : Finset α) (sub : H ⊆ K) (x : Finset α) :
    exits s K x ≤ exits s H x := by
  apply card_le_card
  intro i hi
  obtain ⟨mem, out⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem,fun hb => out (sub hb)⟩

private theorem pay_one (s : Finset α) (H K : CubeFamily α) (m : ℕ)
    (p : ℝ) (a : Finset α → ℝ) (hp : 0 ≤ p)
    (budget : ∀ x ∈ H, 0 ≤ a x ∧ a x ≤ p)
    (sub : H ⊆ K ∨ ∀ x ∈ H, a x = 0) :
    ∑ x ∈ H, a x * m ≤
      (∑ x ∈ H, a x * (exits s H x : ℝ)) + p * (shortfall m s K : ℝ) := by
  rcases sub with h|h
  · have small : ∑ x ∈ H, (m - exits s K x) ≤ shortfall m s K :=
      sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)
    apply le_trans _ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr small) hp))
    rw [Nat.cast_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    obtain ⟨ax,bx⟩ := budget x hx
    have comp := exits_anti s h x
    have cert : m ≤ exits s H x + (m - exits s K x) := by omega
    have res : (m:ℝ) ≤ (exits s H x : ℝ) + ↑(m - exits s K x) := by
      exact_mod_cast cert
    apply le_trans (mul_le_mul_of_nonneg_left res ax)
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right bx (by positivity))
  · have z : ∀ g : Finset α → ℝ, ∑ x ∈ H, a x * g x = 0 :=
      fun g => sum_eq_zero fun x hx => by rw [h _ hx,zero_mul]
    rw [z (fun _ => m), z (fun x => exits s H x), zero_add]
    positivity


/-- The integer formulation of the adjusted profile, extended at orders
above the dimension by at most #K per further level. -/
def adjusted (s : Finset α) (K : CubeFamily α) (m : ℕ) : ℝ :=
  (#s : ℝ)*#K - 2*F #K - exitLoss (min m #s) (2^(#s+1-min m #s)) #K -
    ↑(m-#s)*#K

theorem IsIdeal.adjusted_bound (h : IsIdeal s K) (m : ℕ) :
    adjusted s K m + (shortfall m s K : ℝ) ≤ boundary s K := by
  have eq := h.exit_profile_all m
  have high : (#s : ℝ) * #K + shortfall m s K ≤
      (boundary s K : ℝ) + 2*F #K +
      exitLoss (min m #s) (2^(#s+1-min m #s)) #K + ↑(m-#s)*#K := by
    exact_mod_cast eq
  unfold adjusted
  linarith

/-- For each layer r, assign a portion a(r,x) of the variation at x.
It is bounded by that layer's weight and can be positive only on layers
containing H. Each lower endpoint has at most u(x) in all.
The conclusion leaves the entire inside drop for the transfer. -/
theorem IsIdeal.reserve (h : IsIdeal s H)
    {u : Finset α → ℝ} (out : ∀ x ∉ H, u x = 0)
    {ι : Type*} (T : Finset ι) (L : ι → CubeFamily α) (p : ι → ℝ)
    (m : ι → ℕ) (a : ι → Finset α → ℝ)
    (down : ∀ r ∈ T, IsIdeal s (L r)) (pos : ∀ r ∈ T, 0 ≤ p r)
    (one : ∀ r ∈ T, ∀ x ∈ H, 0 ≤ a r x ∧ a r x ≤ p r)
    (sub : ∀ r ∈ T, H ⊆ L r ∨ ∀ x ∈ H, a r x = 0)
    (budget : ∀ x ∈ H, ∑ r ∈ T, a r x ≤ u x) :
    insideDrop s H u + (∑ x ∈ H, ∑ r ∈ T, a r x * m r) +
      (∑ r ∈ T, p r * adjusted s (L r) (m r)) ≤
    totalDrop s u + ∑ r ∈ T, p r * (boundary s (L r) : ℝ) := by
  have per : ∀ r ∈ T,
      (∑ x ∈ H, a r x * m r) + p r * adjusted s (L r) (m r) ≤
        (∑ x ∈ H, a r x * (exits s H x : ℝ)) + p r * (boundary s (L r) : ℝ) := by
    intro r hr
    have x := pay_one s H (L r) (m r) (p r) (a r) (pos r hr) (one r hr) (sub r hr)
    have y := mul_le_mul_of_nonneg_left ((down r hr).adjusted_bound (m r)) (pos r hr)
    rw [mul_add] at y
    linarith
  have tot := sum_le_sum per
  rw [sum_add_distrib, sum_add_distrib, sum_comm (s := T) (t := H),
    sum_comm (s := T) (t := H)] at tot
  have lim : (∑ x ∈ H, ∑ r ∈ T, a r x * (exits s H x : ℝ)) ≤
               ∑ x ∈ H, u x * (exits s H x : ℝ) := by
    apply sum_le_sum
    intro x hx
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (budget x hx) (by positivity)
  rw [h.disjoint_drop out]
  linarith

end Frankl
