module

public import Frankl.PairAdvance

/-!
# Paying for every increasing cover of the prescribed top section
-/

@[expose] public section
namespace Frankl.PairGrid
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}

noncomputable def missed (V : Finset α) (A : CubeFamily α) (i : α) : ℝ :=
  1-QuarterFC.level (V.erase i) (face₁ i (V.erase i) A)

structure Filled (V : Finset α) (A : CubeFamily α) (f : α → ℝ) : Prop where
  fit : A ⊆ V.powerset
  weight : 55/64 ≤ QuarterFC.level V A
  own : ∀ i ∈ V, f i = ticket (missed V A i)

lemma Filled.minimum (w : Filled V A f) (i) (hi : i ∈ V) : 144 ≤ f i := by
  rw [w.own i hi]
  exact (limits _).1

lemma Filled.cover (w : Filled V A f) (hi : i ∈ V) :
    missed V A i ≤ 9/32 := by
  obtain ⟨l,b⟩ := own_level w.fit hi
  have u := (level_between (P:=face₀ (V.erase i) A) (V:=V.erase i) (filter_subset ..)).2
  unfold missed
  linarith only [l,b,w.weight,u]

lemma Filled.signal (w : Filled V A f) (a : A ⊆ D) (d : D ⊆ V.powerset)
    (hi : i ∈ V) :
    missed V A i ≤ 9/32-(1-QuarterFC.level V D)-QuarterFC.direction V D i := by
  have m := level_mono (V.erase i) (low_face_mono (V.erase i) a)
  obtain ⟨l,u⟩ := own_level w.fit hi
  have v := (own_level d hi).1
  unfold missed
  linarith only [w.weight,l,u,v,m]

lemma Filled.member (w : Filled V A f) (hi : i ∈ V) (l : face₁ i (V.erase i) A ⊆ D) :
    1-QuarterFC.level (V.erase i) D ≤ 9/32 ∧
    f i ≤ ticket (1-QuarterFC.level (V.erase i) D) := by
  have e : 1-QuarterFC.level (V.erase i) D ≤ missed V A i :=
    sub_le_sub_left (level_mono (V.erase i) l) _
  rw [w.own i hi]
  exact ⟨e.trans (w.cover hi),descending e⟩

lemma payment_floor (a : A ⊆ V.powerset) (r : Rising V A)
    (l : ∀ i ∈ V, 144 ≤ f i) : 144*rim V A ≤ cash V A f := by
  rw [← entries,mul_sum]
  exact sum_le_sum fun i hi => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (l i hi) (positive a r hi)

lemma payment_pos (a : A ⊆ V.powerset) (r : Rising V A)
    (l : ∀ i ∈ V, 144 ≤ f i) : 0 ≤ cash V A f :=
  cash_nonneg a r (fun i hi => by linarith only [l i hi])

lemma payment_total (a : A ⊆ V.powerset) (r : Rising V A)
    (l : ∀ i ∈ V, x+t*QuarterFC.direction V A i ≤ y*f i) :
    x*rim V A + t*square V A ≤ y*cash V A f := by
  rw [← entries,← entries_sq,mul_sum,mul_sum,← sum_add_distrib,cash,dot,mul_sum]
  refine sum_le_sum fun i hi => ?_
  linarith only [mul_le_mul_of_nonneg_left (l i hi) (positive a r hi)]

theorem Filled.payment (w : Filled V A f) (a : A ⊆ D) (d : D ⊆ V.powerset) (r : Rising V D) :
    540*(1-QuarterFC.level V D) ≤ cash V D f := by
  have g := grid_estimate d r
  obtain ⟨p,q⟩ := level_between d
  rw [← symmetric p q] at g
  have h : 1-QuarterFC.level V D ≤ 9/64 := by linarith only [w.weight,level_mono V a]
  have b (i) (hi : i ∈ V) : QuarterFC.direction V D i ≤ 1-QuarterFC.level V D := by
    have u := (level_between (P:=face₁ i (V.erase i) D) (V:=V.erase i) (filter_subset ..)).2
    linarith only [(own_level d hi).2,u]
  rcases le_total (1-QuarterFC.level V D) (1/8) with c|c
  · apply early_bill (sub_nonneg.mpr q) c g (payment_floor d r w.minimum)
    rw [← one_mul (cash V D f)]
    refine payment_total d r (fun i hi => ?_)
    rw [one_mul,w.own i hi]
    exact early_weight c (b i hi) (w.signal a d hi)
  apply late_bill c h g (rim_profile d r)
  refine payment_total d r (fun i hi => ?_)
  rw [w.own i hi]
  exact late_weight c h (b i hi) (positive d r hi) (w.signal a d hi)

end Frankl.PairGrid
