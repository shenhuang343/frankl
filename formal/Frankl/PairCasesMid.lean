module

public import Frankl.PairCasesLow

/-!
# Medium and wide ranges for the conditional omissions
-/

@[expose] public section
namespace Frankl.PairClosure
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

lemma moderate_case (w : Many V A) (op : p ∉ V) (oq : q ∉ V)
    (b : Capped V A (2/9)) (k : ¬ Capped V A (95/512)) : Produced V A p q := by
  let f := PairLimit.choose p q V A medium
  have e (i) (hi : i ∈ V) : f i = medium (missed V A i) := choose_eq op oq hi
  have r (i) (hi : i ∈ V) : 1080/7 ≤ f i := (medium_min _).trans_eq (e i hi).symm
  have g (i) (hi : i ∈ V) : 135 ≤ f i := le_trans (by norm_num) (r i hi)
  have y (i) (hi : i ∈ V) : f i ≤ 180 := (e i hi).le.trans (medium_max _)
  refine ⟨f,⟨w.fit,g,y,?_,?_⟩,by simp [f,PairLimit.choose],by simp [f,PairLimit.choose]⟩
  · intro D a d
    have z : 1-QuarterFC.level V D ≤ 63/512 := by linarith only [w.not_capped a d k]
    apply moderate_bill d.profile z (moment_bound d) (lower_sum d g)
    refine lower_line_sum d fun i hi => ?_
    rw [e i hi]
    refine le_trans (le_min ?_ ?_) (medium_lower _)
    · linarith only [space_max d i hi,z]
    linarith only [w.room a d hi]
  intro i hi D a d
  let t := 1-QuarterFC.level (V.erase i) D
  have l : 0 ≤ t := sub_nonneg.mpr (level_between d.fit).2
  have h : t ≤ missed V A i := sub_le_sub_left (level_mono _ a) _
  have c := h.trans (b i hi)
  have z := lower_sum d (L:=1080/7) (f:=f) (fun j hj => r j (mem_of_mem_erase hj))
  have j := mul_le_mul_of_nonneg_left (medium_mono h) (show 0 ≤ 3+t by linarith only [l])
  rw [e i hi]
  exact ⟨by linarith only [c],j.trans ((medium_ok d.profile l c).trans (add_le_add_right z _))⟩

noncomputable def assignWith (p q : α) (V : Finset α) (A : CubeFamily α)
    (g : ℝ → ℝ → ℝ) (i : α) :=
  if i=p ∨ i=q then (270:ℝ) else g (missed V A i) (missingLow V A i)

lemma value (op : p ∉ V) (oq : q ∉ V) (hi : i ∈ V) (g : ℝ → ℝ → ℝ) :
    assignWith p q V A g i = g (missed V A i) (missingLow V A i) :=
  ite_eq_right fun h => h.elim (fun t => op (t ▸ hi)) (fun t => oq (t ▸ hi))

lemma wide_case (w : Many V A) (op : p ∉ V) (oq : q ∉ V)
    (b : Capped V A (95/512)) (k : ¬ Capped V A (41/256)) : Produced V A p q := by
  let f := assignWith p q V A normal
  have e (i) (hi : i ∈ V) : f i = normal (missed V A i) (missingLow V A i) :=
    value op oq hi _
  have r : Large V A f := ⟨w,b,fun i hi => (e i hi).ge⟩
  refine ⟨f,⟨w.fit,r.min,?_,?_,?_⟩,by simp [f,assignWith],by simp [f,assignWith]⟩
  · intro i hi
    rw [e i hi]
    exact normal_max (missed_pos ..)
  · intro D a d
    exact r.principal a d (by linarith only [w.not_capped a d k])
  intro i hi D a d
  rw [e i hi]
  exact r.accept hi a d

end Frankl.PairClosure
