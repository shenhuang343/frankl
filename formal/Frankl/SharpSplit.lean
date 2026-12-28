module

public import Frankl.LimitRates

/-!
# An attaining convex bound in the recurrence relaxation
-/

@[expose] public section
namespace Frankl.SplitLimit
open Finset LocalWeights AverageGap Real CommonBinary ConeGap BinaryGap

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def envelope (m : ℕ) : ℝ := sInf {w : ℝ | Lines m w}

lemma minimal {m : ℕ} {w : ℝ} (h : Lines m w) : envelope m ≤ w := by
  refine csInf_le ?_ h
  exact ⟨left 0 m + 5/4,fun _ g => (g 0).1⟩

theorem feasible {m : ℕ} (p : 0 < m) : Lines m (envelope m) := by
  have ne : {w : ℝ | Lines m w}.Nonempty :=
    ⟨_,below_lines (by exact_mod_cast p) le_rfl⟩
  intro t
  exact ⟨le_csInf ne fun _ g => (g t).1,le_csInf ne fun _ g => (g t).2⟩

lemma lower : Lower envelope (53/48) 0 := by
  intro m p
  have g : 0 < m := by omega
  linarith only [(feasible g).lower g]

theorem convex : Midpoints envelope := by
  intro a b p
  rw [mul_comm 2,← le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply minimal
  intro t
  obtain ⟨l₁,r₁⟩ := feasible (m:=a) (by omega) t
  obtain ⟨l₂,r₂⟩ := feasible (m:=a+2*b) (by omega) t
  unfold left right at *
  push_cast at *
  constructor
  · linarith only [l₁,l₂]
  linarith only [r₁,r₂]

lemma best_budget {a b r : ℕ} (bp : 0 < b) (lo : max a (3*b) ≤ 2^r)
    (hi : 2^r ≤ 2*max a (3*b)) :
    Budget b (max a (3*b)) (cost a b r) := by
  let q := max a (3*b)
  have s : 3*b ≤ q := le_max_right ..
  have u (k : ℕ) : (k+2:ℝ)*b ≤ cost a b r + 2^k*b/q + Frankl.F b := by
    have v := best_rank bp lo hi k
    unfold cost at v ⊢
    unfold q
    linarith only [v]
  refine ⟨bp,s,?_,u⟩
  let k := Nat.log 2 b
  have l := Nat.pow_log_le_self 2 bp.ne'
  have g : b ≤ 2*2^k := by
    have h : b < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ] at h
    omega
  obtain ⟨i,d⟩ := pair_of_lines bp l g
  have y : 0 < (b:ℝ) := by exact_mod_cast bp
  have z : 3*(b:ℝ) ≤ q := by exact_mod_cast s
  have v : 2^i*(b:ℝ)/q ≤ 2^i*b/(3*b) := by
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) z
  rw [line,mul_sub,mul_div_assoc',mul_comm (b:ℝ) (2^i)] at d
  linarith only [u i,d,v]



theorem unrounded {a b : ℕ} (p : 0 < a) (g : 0 < b) :
    ∃ r, envelope (a+b) ≤ envelope a + cost a b r := by
  let q := max a (3*b)
  let r := Nat.log 2 q + 1
  have e : 0 < q := p.trans_le (le_max_left ..)
  have l : q ≤ 2^r := (Nat.lt_pow_succ_log_self (by decide) q).le
  have h : 2^r ≤ 2*q := by
    have u := Nat.pow_log_le_self 2 e.ne'
    rw [show r = Nat.log 2 q + 1 from rfl,pow_succ]
    omega
  have v := (best_budget g l h).split (feasible p) (by exact_mod_cast le_max_left a (3*b))
  refine ⟨r,minimal ?_⟩
  rwa [Nat.cast_add]

lemma lifted : Test envelope := by
  intro a b p g
  obtain ⟨r,t⟩ := unrounded (show 0 < a by omega) g
  exact ⟨r,by linarith only [t]⟩

def possible : Set ℝ :=
  {c | ∃ D z, Test D ∧ Midpoints D ∧ Lower D c z}

/-- The relaxed integer recurrence has this exact greatest convex rate. -/
theorem optimal : IsGreatest possible (53/48) := by
  refine ⟨⟨envelope,0,lifted,convex,lower⟩,?_⟩
  rintro c ⟨D,z,p,s,l⟩
  exact convex_cap p s l


end Frankl.SplitLimit
