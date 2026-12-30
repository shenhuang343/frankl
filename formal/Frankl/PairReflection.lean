module

public import Frankl.PairDensity

/-!
# A sharp quadratic lower bound for the moment of order two
-/

@[expose] public section
namespace Frankl.PairClosure
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

noncomputable def moment (u s : ℝ) : ℝ :=
  3/2*u*(1-u)-3/10*s-s^2/30

lemma moment_le (l : 5*u*(1-u)+d^2 ≤ s+4*T) (m : T ≤ d*s) :
    moment u s ≤ T := by
  unfold moment
  linarith only [l,m,sq_nonneg (d-s/3)]

lemma moment_mono (h : 0 ≤ s) (e : s ≤ t) : moment u t ≤ moment u s := by
  unfold moment
  linarith only [e,mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ t+s by linarith only [h,e])]

lemma total_pos (d : Cut V D) : 0 ≤ rim V D := by
  rw [← entries]
  exact sum_nonneg fun _ hi => positive d.fit d.rises hi

lemma reflected (d : Cut V D) (hi : i ∈ V) :
    let u := 1-QuarterFC.level V D
    5*u*(1-u)+(QuarterFC.direction V D i)^2 ≤ rim V D + 4*square V D := by
  dsimp only
  rw [sub_sub_cancel]
  unfold QuarterFC.level QuarterFC.direction rim square
  field_simp
  linarith only [reflected_bound d.fit d.rises hi]

lemma largest (d : Cut V D) (n : V.Nonempty) :
    ∃ i ∈ V, square V D ≤ QuarterFC.direction V D i * rim V D := by
  obtain ⟨i,hi,z⟩ := exists_max_image V (QuarterFC.direction V D) n
  refine ⟨i,hi,?_⟩
  rw [← entries_sq,← entries,mul_sum]
  exact sum_le_sum fun j hj => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (z j hj) (positive d.fit d.rises hj)

theorem moment_bound (d : Cut V D) :
    moment (1-QuarterFC.level V D) (rim V D) ≤ square V D := by
  rcases V.eq_empty_or_nonempty with e|n
  · subst V
    rcases EdgeStability.tiny d.fit with rfl|rfl <;>
      norm_num [moment,QuarterFC.level,rim,square,FinerFC.total,second]
  obtain ⟨i,hi,z⟩ := largest d n
  exact moment_le (reflected d hi) z

end Frankl.PairClosure
