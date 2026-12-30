module

public import Frankl.PairPrincipalTests

/-!
# The three cases with a large conditional omission
-/

@[expose] public section
namespace Frankl.PairClosure
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

def Produced (V : Finset α) (A : CubeFamily α) (p q : α) :=
  ∃ f, Recipe V A f ∧ f p = 270 ∧ f q = 270

lemma raw_case (w : Many V A) (op : p ∉ V) (oq : q ∉ V)
    (k : ¬ Capped V A (23/100)) : Produced V A p q := by
  let f := PairLimit.choose p q V A (fun _ => 135)
  have e (i) (hi : i ∈ V) : f i = 135 := choose_eq op oq hi
  have r (i) (hi : i ∈ V) : 135 ≤ f i := (e i hi).ge
  refine ⟨f,⟨w.fit,r,fun i hi => (e i hi).le.trans (by norm_num),?_,?_⟩,
    by simp [f,PairLimit.choose],by simp [f,PairLimit.choose]⟩
  · intro D a d
    have z : 1-QuarterFC.level V D ≤ 1/12 := by linarith only [w.not_capped a d k]
    linarith only [d.profile.before z,lower_sum d r]
  intro i hi D a d
  let t := 1-QuarterFC.level (V.erase i) D
  have h : t ≤ missed V A i := sub_le_sub_left (level_mono _ a) _
  have c := h.trans (w.all i hi)
  have g := lower_sum d (L:=135) (f:=f) (fun j hj => r j (mem_of_mem_erase hj))
  rw [e i hi]
  exact ⟨by linarith only [c],(floor_raw d.profile c).trans (add_le_add_right g _)⟩

lemma flat_case (w : Many V A) (op : p ∉ V) (oq : q ∉ V)
    (b : Capped V A (23/100)) (k : ¬ Capped V A (2/9)) : Produced V A p q := by
  let f := PairLimit.choose p q V A (fun _ => 150)
  have e (i) (hi : i ∈ V) : f i = 150 := choose_eq op oq hi
  have r (i) (hi : i ∈ V) : 150 ≤ f i := (e i hi).ge
  refine ⟨f,⟨w.fit,fun i hi => le_trans (by norm_num) (r i hi),
    fun i hi => (e i hi).le.trans (by norm_num),?_,?_⟩,
    by simp [f,PairLimit.choose],by simp [f,PairLimit.choose]⟩
  · intro D a d
    have z : 1-QuarterFC.level V D ≤ 3/32 := by linarith only [w.not_capped a d k]
    rcases le_total (1-QuarterFC.level V D) (1/12) with t|t
    · linarith only [d.profile.before t,lower_sum d r,(level_between d.fit).2]
    linarith only [extra_quarter d.profile t (by linarith only [z]),z,lower_sum d r]
  intro i hi D a d
  let t := 1-QuarterFC.level (V.erase i) D
  have h : t ≤ missed V A i := sub_le_sub_left (level_mono _ a) _
  have c := h.trans (b i hi)
  have g := lower_sum d (L:=150) (f:=f) (fun j hj => r j (mem_of_mem_erase hj))
  rw [e i hi]
  exact ⟨by linarith only [c],(floor_mid d.profile c).trans (add_le_add_right g _)⟩

end Frankl.PairClosure
