module

public import Frankl.PairCrossCount
public import Frankl.PairPrincipalEnd

/-!
# Price choices for small conditional omissions
-/

@[expose] public section
namespace Frankl.PairClosure
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

noncomputable def base (v : ℝ) :=
  max 164 (max (if v ≤ 39/250 then 675/4 else 0)
    (if v ≤ 45/256 then 180-81*v else 0))

noncomputable def normal (v x : ℝ) := max (base v) (clip x)

noncomputable def close (v x : ℝ) := max (normal v x) (max 169 (180-69*v))

lemma base_min (v : ℝ) : 164 ≤ base v := le_max_left ..

lemma base_more (e : v ≤ 39/250) : 675/4 ≤ base v := by
  rw [base,ite_eq_left e]
  exact le_max_of_le_right (le_max_left ..)

lemma base_line (e : v ≤ 45/256) : 180-81*v ≤ base v := by
  rw [base,ite_eq_left e]
  exact le_max_of_le_right (le_max_right ..)

lemma base_max (l : 0 ≤ v) : base v ≤ 180 := by
  unfold base
  apply max_le (by norm_num)
  apply max_le <;> split <;> linarith only [l]

lemma normal_max (l : 0 ≤ v) : normal v x ≤ 180 :=
  max_le (base_max l) (clip_low x)

lemma close_max (l : 0 ≤ v) : close v x ≤ 180 :=
  max_le (normal_max l) (max_le (by norm_num) (by linarith only [l]))

lemma base_ok (p : Admissible t s) (l : 0 ≤ t) (z : t ≤ v) (h : v ≤ 95/512) :
    (3+t)*base v ≤ 540*(1-t)+164*s := by
  have r : 0 ≤ 3+t := by linarith only [l]
  have d := floor_wide p (z.trans h)
  rw [base,mul_max_of_nonneg _ _ r,mul_max_of_nonneg _ _ r,max_le_iff,max_le_iff]
  refine ⟨d,?_,?_⟩
  · split
    next a => exact threshold p (z.trans a)
    next => linarith only [d,r]
  split
  next a =>
    apply le_trans _ (affine_wide p l (z.trans a))
    exact mul_le_mul_of_nonneg_left (by linarith only [z]) r
  next => linarith only [d,r]

lemma missed_pos (V : Finset α) (A : CubeFamily α) (i : α) : 0 ≤ missed V A i :=
  sub_nonneg.mpr (level_between (P:=face₁ i (V.erase i) A) (V:=V.erase i)
    (filter_subset ..)).2

structure Large (V : Finset α) (A : CubeFamily α) (f : α → ℝ) : Prop extends Many V A where
  limit : Capped V A (95/512)
  prices : ∀ i ∈ V, normal (missed V A i) (missingLow V A i) ≤ f i

lemma Large.ordinary (q : Large V A f) (i) (hi : i ∈ V) : 164 ≤ f i :=
  (base_min _).trans ((le_max_left ..).trans (q.prices i hi))

lemma Large.better (q : Large V A f) (i) (hi : i ∈ V)
    (v : missed V A i ≤ 39/250) : 675/4 ≤ f i :=
  (base_more v).trans ((le_max_left ..).trans (q.prices i hi))

lemma Large.linear (q : Large V A f) (i) (hi : i ∈ V)
    (v : missed V A i ≤ 45/256) : 180-81*missed V A i ≤ f i :=
  (base_line v).trans ((le_max_left ..).trans (q.prices i hi))

lemma Large.clips (q : Large V A f) (i) (hi : i ∈ V) :
    clip (missingLow V A i) ≤ f i :=
  (le_max_right ..).trans (q.prices i hi)

end Frankl.PairClosure
