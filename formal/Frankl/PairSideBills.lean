module

public import Frankl.PairTopBills

/-!
# The other two ranges of conditional omissions
-/

@[expose] public section
namespace Frankl.PairLimit
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

theorem medium_success (q : Quote V A f medium (1080/7) (2/9))
    (v : ¬ Capped V A (93/512)) : Recipe V A f := by
  apply q.sufficient
  intro D a d
  have h : 1-QuarterFC.level V D ≤ 63/512 := by linarith only [q.not_capped a d v]
  apply middle_bill (sub_nonneg.mpr (level_between d.fit).2) h (cover_energy d)
    (lower_sum d q.min_price)
  refine lower_line_sum d fun i hi => ?_
  rw [q.prices i hi]
  refine le_trans (le_min ?_ ?_) (medium_lower _)
  · linarith only [space_max d i hi,h]
  linarith only [q.room a d hi]

theorem low_success (q : Quote V A f (fun _ => 135) 135 (39/128))
    (v : ¬ Capped V A (2/9)) : Recipe V A f := by
  apply q.sufficient
  intro D a d
  have h : 1-QuarterFC.level V D ≤ 1/12 := by linarith only [q.not_capped a d v]
  linarith only [d.profile.before h,lower_sum d q.min_price]

noncomputable def choose (p q : α) (V : Finset α) (A : CubeFamily α) (g : ℝ → ℝ) (i : α) :=
  if i=p ∨ i=q then (270:ℝ) else g (missed V A i)

lemma choose_eq (op : p ∉ V) (oq : q ∉ V) (hi : i ∈ V) :
    choose p q V A g i = g (missed V A i) :=
  ite_eq_right fun h => h.elim (fun t => op (t ▸ hi)) (fun t => oq (t ▸ hi))

theorem assign (op : p ∉ V) (oq : q ∉ V) (a : A ⊆ V.powerset)
    (n : 217*2^#V ≤ 256*#A) :
    ∃ f, Recipe V A f ∧ f p = 270 ∧ f q = 270 := by
  have e : Plenty V A := by
    refine ⟨a,?_⟩
    rw [QuarterFC.level,le_div_iff₀ (by positivity)]
    have v : 217*(2:ℝ)^#V ≤ 256*#A := by exact_mod_cast n
    linarith only [v]
  by_cases h : Capped V A (93/512)
  · refine ⟨choose p q V A high,high_success ?_,by simp [choose],by simp [choose]⟩
    exact ⟨e,h,by norm_num,by norm_num,high_min,fun _ => high_max,
      high_mono,fun d l u => high_ok d l u,fun _ => choose_eq op oq⟩
  by_cases m : Capped V A (2/9)
  · refine ⟨choose p q V A medium,medium_success ?_ h,by simp [choose],by simp [choose]⟩
    exact ⟨e,m,by norm_num,by norm_num,medium_min,fun x _ => medium_max x,
      medium_mono,fun d l u => medium_ok d l u,fun _ => choose_eq op oq⟩
  refine ⟨choose p q V A (fun _ => 135),low_success ?_ m,by simp [choose],by simp [choose]⟩
  exact ⟨e,e.capacity,by norm_num,by norm_num,fun _ => le_rfl,fun _ _ => by norm_num,
    fun _ => le_rfl,fun d _ u => low_basic d u,fun _ => choose_eq op oq⟩

end Frankl.PairLimit
