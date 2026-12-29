module

public import Frankl.TracePotential

/-!
# Keeping all admissible weighted rates along a common deletion order
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r L t : ℝ} {k : ℕ}

/-- No choice of weight, reference columns or local rates is needed to select the path. -/
def Carries (P H : CubeFamily α) (k : ℕ) :=
  ∀ {A : CubeFamily α} {V : Finset α}, A ⊆ H → A ⊆ V.powerset →
  ∀ {L r t : ℝ}, (0 < t → A.Nonempty) → 0 ≤ L → L*#P ≤ 2^(k+1) → 0 ≤ t → Boost α L r t →
    potential t A V H + r*((#P:ℝ)-#H) ≤ potential t A V P

lemma weighted_step (cl : Joined P) (red : Reduces P) (p : P ⊆ W.powerset) (w : 0 < #W) :
    ∃ i ∈ W, Carries P (P ∩ (W.erase i).powerset) #(W.erase i) := by
  obtain ⟨i,h,b,d⟩ := minimum red (card_pos.mp w)
  refine ⟨i,h,?_⟩
  intro A V a v L r t e _ s n u
  let H := P ∩ (W.erase i).powerset
  let B := face₁ i (W.erase i) P
  have f : H ⊆ (W.erase i).powerset := inter_subset_right
  have g : B ⊆ (W.erase i).powerset := filter_subset ..
  have j := stable_face cl i (W.erase i)
  have q := notMem_erase i W
  have eq : P = stack i H B := by
    have z := stack_identity P q
    rwa [insert_erase h,inter_eq_left.mpr p] at z
  have y : (#P:ℝ)=#H+(#B:ℝ) := by rw [eq,stack_size q f g,Nat.cast_add]
  have z : AverageGap.mass P = AverageGap.mass H+AverageGap.mass B+#B := by
    rw [eq,mass_stack q f g]
  rw [y,pow_succ'] at s
  have step := u f g j b.le d s
  have tr : t*(account A V H + J (#H+#B) - J #H - J #B) ≤ t*account A V P := by
    rcases n.eq_or_lt with r|r
    · simp only [← r,zero_mul,le_refl]
    have g := gain (H:=H) (W:=W.erase i) cl (a.trans inter_subset_left) v rfl (e r)
    rw [y,add_sub_cancel_left] at g
    exact mul_le_mul_of_nonneg_left g n
  unfold potential SignedGap.gap
  rw [y,z]
  change 2*AverageGap.mass H-J #H+t*account A V H+r*((#H:ℝ)+#B-#H) ≤
    2*(AverageGap.mass H+AverageGap.mass B+#B)-J (#H+#B)+t*account A V P
  linarith only [step,tr]

lemma Carries.compose (h : Carries P H k) {l : ℕ} (j : Carries H B l)
    (b : B ⊆ H) (p : H ⊆ P) (s : l ≤ k) : Carries P B l := by
  intro A V a v L r t e q f n u
  have m : (#H:ℝ) ≤ #P := by exact_mod_cast card_le_card p
  have x := j a v e q ((mul_le_mul_of_nonneg_left m q).trans f) n u
  have y := h (a.trans b) v e q (f.trans (pow_le_pow_right₀ (by norm_num) (by omega))) n u
  linarith only [x,y]

theorem descend {P : CubeFamily α} (cl : Joined P) (red : Reduces P) {W : Finset α}
    (p : P ⊆ W.powerset) (w : k ≤ #W) :
    ∃ U ⊆ W, #U=k ∧ Carries P (P ∩ U.powerset) k := by
  rcases w.eq_or_lt with h|h
  · refine ⟨W,Subset.rfl,h.symm,?_⟩
    rw [inter_eq_left.mpr p]
    intro A V a v L r t e q f n u
    simp
  obtain ⟨i,d,j⟩ := weighted_step cl red p (by omega)
  have z := card_erase_add_one d
  have s : k ≤ #(W.erase i) := by omega
  obtain ⟨U,b,l,c⟩ := descend (P:=P ∩ (W.erase i).powerset) (closed_part cl _)
    (downward red inter_subset_left) inter_subset_right s
  have a : Carries P (P ∩ (W.erase i).powerset ∩ U.powerset) k :=
    j.compose c inter_subset_left inter_subset_left s
  rw [restrict_twice P b] at a
  exact ⟨U,b.trans (erase_subset ..),l,a⟩
termination_by #W
decreasing_by exact card_erase_lt_of_mem d


end Frankl.WeightedGap
