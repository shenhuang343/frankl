module

public import Frankl.PairSupportCounts

/-!
# A price inequality on the original or the restricted cube
-/

@[expose] public section
namespace Frankl.PairOpt
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}

noncomputable def intercept (a u : ℝ) := 25-a*(159/512-u)

structure Deficit (x s a b z : ℝ) : Prop where
  pos : 0 ≤ s
  small : s ≤ 1
  fails : a*s+b*moment x s < z

lemma Deficit.below (r : Deficit x s a b z) (g : 0 ≤ b) (e : b/2 ≤ a)
    (h : z ≤ a*t+b*moment x t) : s < t := by
  by_contra! y
  exact r.fails.not_ge (h.trans (replace_line y r.small le_rfl g e le_rfl))

lemma Deficit.of_cut (d : Cut V D) (k : rim V D ≤ 1) (l : 0 ≤ b)
    (p : ∀ i ∈ V, a+b*imbalance V D i ≤ f i) (z₀ : cash V D f < z) :
    Deficit (lack V D) (rim V D) a b z := by
  have g := lower_line_sum d p
  exact ⟨total_pos d,k,lt_of_le_of_lt (add_le_add_right
    (mul_le_mul_of_nonneg_left (moment_bound d) l) _) (lt_of_le_of_lt g z₀)⟩

lemma Witness.line (w : Witness V A f D) (bound : FloorBound b L) (price : LineBound b L a)
    (l : 0 ≤ a) (k : Capped V A b) (i) (hi : i ∈ V) :
    intercept a (lack V D) + a*imbalance V D i ≤ f i := by
  unfold intercept
  linarith only [w.weights.line (w.weights.floor k bound) price l k i hi,
    mul_le_mul_of_nonneg_left (w.le_cap hi) l]

theorem Witness.deficit (w : Witness V A f D) (bound : FloorBound b L)
    (price : LineBound b L a) (l : 0 ≤ a) (k : 159/512-lack V D ≤ b) :
    Deficit (lack V D) (rim V D) (intercept a (lack V D)) a (75*lack V D) :=
  Deficit.of_cut w.cut (by linarith only [w.cost,w.upper]) l
    (w.line bound price l (w.capped k)) w.fails

lemma Witness.residual_bound (w : Witness V A f D) (p : Support V D U)
    (l : ∀ i ∈ V \ U, t ≤ f i) :
    cash U (face₀ U D) f < (75-#(V \ U)*t)*lack U (face₀ U D) := by
  have g : (#(V \ U):ℝ)*t ≤ ∑ i ∈ V \ U, f i := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum l
  exact lt_of_lt_of_le (w.residual p) (mul_le_mul_of_nonneg_right
    (sub_le_sub_left g _) (lack_bounds (p.cut w.cut).fit).1)

lemma Witness.residual_line (w : Witness V A f D) (p : Support V D U)
    (bound : FloorBound b L) (price : LineBound b L a)
    (l : 0 ≤ a) (k : Capped V A b) (i) (hi : i ∈ U) :
    intercept a (lack V D) + a/2^#(V \ U)*imbalance U (face₀ U D) i ≤ f i := by
  rw [p.direction w.cut hi,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact w.line bound price l k i (p.sub hi)


end Frankl.PairOpt
