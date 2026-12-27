module

public import Frankl.Information
public import Mathlib.Tactic.NormNum

/-!
# Reduction steps in the finite-size argument

The two bounds on the total entropy score, and the certificate on the
greedily selected masks, enter as hypotheses in the final scalar step.
-/

@[expose] public section
noncomputable section
namespace Frankl.Finite
open Finset

variable {α : Type*} [Lattice α] {g : α → ℝ}

def submodular (g : α → ℝ) : Prop :=
  ∀ x y, g (x ⊔ y) + g (x ⊓ y) ≤ g x + g y

lemma one_arm (mono : Monotone g) (sub : submodular g)
    {x r s : α} (hx : x ≤ r ⊔ s) :
    g (r ⊔ s) + g x ≤ g (x ⊔ r) + g (x ⊔ s) := by
  have a : r ⊔ s ≤ (x ⊔ r) ⊔ (x ⊔ s) :=
    sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right)
  have b : x ≤ (x ⊔ r) ⊓ (x ⊔ s) := le_inf le_sup_left le_sup_left
  have c : (x ⊔ r) ⊔ (x ⊔ s) ≤ r ⊔ s :=
    sup_le (sup_le hx le_sup_left) (sup_le hx le_sup_right)
  have h := sub (x ⊔ r) (x ⊔ s)
  rw [le_antisymm c a] at h
  exact (add_le_add le_rfl (mono b)).trans h

def score (g : α → ℝ) (x y r s : α) : ℝ :=
  (g (x ⊔ r) + g (x ⊔ s) + g (y ⊔ r) + g (y ⊔ s))/4

/-- A pointwise comparison, valid for every pair of decompositions. -/
theorem four_unions (mono : Monotone g) (sub : submodular g)
    {x y r s : α} (h : x ⊔ y = r ⊔ s) :
    g (x ⊔ y)/2 + (g x + g y)/4 ≤ score g x y r s := by
  have a := one_arm mono sub (show x ≤ r ⊔ s by rw [← h]; exact le_sup_left)
  have b := one_arm mono sub (show y ≤ r ⊔ s by rw [← h]; exact le_sup_right)
  rw [← h] at a b
  unfold score
  linarith

/-- Weighted version. Dependence between returns is unrestricted. -/
theorem four_unions_weighted {I : Type*} [Fintype I] (mask : I → α)
    (mono : Monotone g) (sub : submodular g)
    (mass : I → ℝ) (weights : I → I → I × I → ℝ)
    (hw : ∀ x y u, 0 ≤ weights x y u)
    (first : ∀ x y, ∑ u, weights x y u = mass x * mass y)
    (common : ∀ x y u, 0 < weights x y u →
      mask x ⊔ mask y = mask u.1 ⊔ mask u.2) :
    (∑ x, ∑ y, mass x * mass y *
       (g (mask x ⊔ mask y)/2 + (g (mask x)+g (mask y))/4)) ≤
    ∑ x, ∑ y, ∑ u, weights x y u * score g (mask x) (mask y) (mask u.1) (mask u.2) := by
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  rw [← first x y, sum_mul]
  apply sum_le_sum
  intro u _
  rcases (hw x y u).eq_or_lt with h|h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (four_unions mono sub (common x y u h)) h.le

/-- Last numerical deduction in the support-size count, with the degrees
and cardinalities embedded in ℝ. -/
theorem count_step {n d q : ℝ} (hn : 0 < n)
    (avoid : d/n * (n-d) ≤ d-q+1) : q ≤ 1+d^2/n := by
  have h := (div_le_iff₀ hn).mp (show d*(n-d)/n ≤ d-q+1 by
    rwa [div_mul_eq_mul_div] at avoid)
  apply le_add_of_sub_left_le
  apply (le_div_iff₀ hn).mpr
  linarith

def base : ℝ := 4042/10000
def rho : ℝ := 344/1000000
def b : ℝ := 765/1000 + 123628/1000000
def K : ℝ := b + 1/2

/-- Combining the lower score and the exact both-active entropy losses. -/
theorem thinning {L t D E Z C V : ℝ}
    (lower : rho*(t*L) - 123628/1000000 * (Z-t*L) ≤ V)
    (upper : V ≤ C - t*L + 765/1000 * (Z-t*L))
    (ordinary : Z = (2-t)*(t*L)-t^2*D)
    (cross : C = (1+(1-t)/2)*(t*L)-t^2*E) :
    rho*(t*L) ≤ K*(1-t)*(t*L)-t^2*(b*D+E) := by
  unfold K b
  rw [ordinary] at lower
  rw [ordinary, cross] at upper
  linarith only [lower, upper]

theorem exclude_base {L D E : ℝ} (hL : 0 < L) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (at_one : rho*(1*L) ≤ K*(1-1)*(1*L)-1^2*(b*D+E)) : False := by
  unfold rho K b at at_one
  linarith

/-- If the score inequalities hold at t=base/p and the five-mask lower
bound succeeds, these are the exact two constants in the paper. -/
theorem conclusion {L t D E p : ℝ} (hL : 0 < L) (ht : 0 < t)
    (choice : t*p = base)
    (entropy : rho*(t*L) ≤ K*(1-t)*(t*L)-t^2*(b*D+E))
    (certificate : 2/5 ≤ b*D+E) :
    701604297/1735355000 + 40420/(347071*L) ≤ p := by
  have step : rho*L ≤ K*(1-t)*L-t*(b*D+E) := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [entropy]
  have hp : 0 < p := by
    have u : 0 < t*p := choice.symm ▸ (show 0 < base by unfold base; norm_num)
    exact pos_of_mul_pos_right u ht.le
  have h := mul_le_mul_of_nonneg_left step hp.le
  have h₁ := congrArg (fun v => v*L) choice
  have h₂ := congrArg (fun v => v*(b*D+E)) choice
  have h₃ := mul_le_mul_of_nonneg_left certificate (show (0:ℝ) ≤ base by unfold base; norm_num)
  simp only [rho, K, b, base] at h h₁ h₂ h₃
  rw [← div_div]
  suffices hh : 40420/347071/L ≤ p-701604297/1735355000 by linarith
  apply (div_le_iff₀ hL).mpr
  linarith only [h,h₁,h₂,h₃]

end Frankl.Finite
