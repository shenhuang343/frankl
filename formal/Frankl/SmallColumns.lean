module
public import Frankl.RowPower

/-!
# Reductions in small dimensions

Only the numerical implications are stated here. The bounds on the
sections and the family-size estimates are hypotheses.
-/
@[expose] public section
namespace Frankl.SmallColumns
open Finset

def front (n : ℕ) :=
  335 * 2^(n-1) + 100 * 2^(n-2) + 237 * 2^(n-3) + 890 * 2^(n-4)

def tail (n : ℕ) := ∑ s ∈ range (n-1), (s-4) * (2^(n-s)/3)

def cap (n : ℕ) := 70000 + 6 * front n + 60000 * tail n

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
lemma small_caps : ∀ n : Fin 14,
    (n.val < 7 → 2^n.val ≤ 1+12*n.val) ∧
    (7 ≤ n.val → cap n.val ≤ 70000*(1+12*n.val) ∨
      (12 ≤ n.val ∧ cap n.val < 70000*467)) := by
  decide +kernel

theorem four_tables {m n : ℕ} (hg : n ≤ 13) (ho : m % 2 = 1)
    (hc : m ≤ 2^n) (hd : 7 ≤ n → 70000*m ≤ cap n)
    (hl : m ≤ 4096 → 1+12*n < m) :
    12 ≤ n ∧ 147 ≤ m ∧ m ≤ 465 := by
  obtain ⟨h₁,h₂⟩ := small_caps ⟨n,by omega⟩
  change (n < 7 → 2^n ≤ 1+12*n) at h₁
  change (7 ≤ n → cap n ≤ 70000*(1+12*n) ∨
      (12 ≤ n ∧ cap n < 70000*467)) at h₂
  by_cases h : n < 7
  · have := h₁ h; omega
  have hh := hd (by omega)
  rcases h₂ (by omega) with a|a <;> omega

lemma dyadic_caps : ∀ n : Fin 14,
    127947 * 2^n.val ≤ 3200000*(1+12*n.val) ∨
    (12 ≤ n.val ∧ 127947 * 2^n.val ≤ 3200000*328) := by
  decide +kernel

theorem two_downsets {m n : ℕ} (hg : n ≤ 13) (ho : m % 2 = 1)
    (hd : 3200000*m < 127947*2^n) (hl : m ≤ 4096 → 1+12*n < m) :
    12 ≤ n ∧ 147 ≤ m ∧ m ≤ 327 := by
  have h : 127947*2^n ≤ 3200000*(1+12*n) ∨
      (12 ≤ n ∧ 127947*2^n ≤ 3200000*328) :=
    dyadic_caps ⟨n,by omega⟩
  omega

end Frankl.SmallColumns
