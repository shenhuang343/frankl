module

public import Frankl.PairAuxLines

/-!
# An inclusion-minimal set of missing rows violating the principal inequality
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

structure Violation (V : Finset α) (A : CubeFamily α) (f : α → ℝ) (D : CubeFamily α) : Prop where
  safe : Capped V A (1/3)
  weights : Greatest V A f
  above : A ⊆ D
  cut : Cut V D
  fails : cash V D f < 75*lack V D
  minimal : ∀ E, D ⊆ E → Cut V E → cash V E f < 75*lack V E → D = E

lemma violation_exists (c : Capped V A (1/3)) (w : Greatest V A f)
    (a : A ⊆ D) (d : Cut V D) (b : cash V D f < 75*lack V D) : ∃ E, Violation V A f E := by
  classical
  let P := (V.powerset.powerset).filter fun E =>
    A ⊆ E ∧ Cut V E ∧ cash V E f < 75*lack V E
  have n : P.Nonempty := ⟨D,mem_filter.mpr ⟨mem_powerset.mpr d.fit,a,d,b⟩⟩
  obtain ⟨E,e,k⟩ := exists_max_image P card n
  obtain ⟨l,t,z⟩ := (mem_filter.mp e).2
  refine ⟨E,c,w,l,t,z,?_⟩
  intro G g h r
  exact eq_of_subset_of_card_le g (k G (mem_filter.mpr
    ⟨mem_powerset.mpr h.fit,l.trans g,h,r⟩))

lemma Violation.floor (w : Violation V A f D) : ∀ i ∈ V, 75/4 ≤ f i :=
  w.weights.floor w.safe start_floor

lemma Violation.nonzero (w : Violation V A f D) : 0 < lack V D := by
  linarith only [w.fails,lower_sum w.cut w.floor,total_pos w.cut]

lemma Violation.low (w : Violation V A f D) : 1/12 < lack V D := by
  by_contra! h
  linarith only [w.fails,lower_sum w.cut w.floor,w.cut.profile.before h]

lemma Violation.cost (w : Violation V A f D) : rim V D < 4*lack V D := by
  linarith only [w.fails,lower_sum w.cut w.floor]

structure Witness (V : Finset α) (A : CubeFamily α) (f : α → ℝ) (D : CubeFamily α) :
    Prop extends Violation V A f D where
  enough : Enough V A

lemma witness_exists (c : Enough V A) (w : Greatest V A f)
    (a : A ⊆ D) (d : Cut V D) (b : cash V D f < 75*lack V D) : ∃ E, Witness V A f E := by
  obtain ⟨E,v⟩ := violation_exists c.third w a d b
  exact ⟨E,v,c⟩

lemma Witness.upper (w : Witness V A f D) : lack V D ≤ 159/1024 :=
  (lack_mono V w.above).trans w.enough.small

lemma Witness.le_cap (w : Witness V A f D) (hi : i ∈ V) :
    missed V A i ≤ 159/512-lack V D-imbalance V D i :=
  w.enough.le_cap w.above w.cut hi

lemma Witness.capped (w : Witness V A f D) (h : 159/512-lack V D ≤ b) : Capped V A b :=
  w.enough.cuts w.above w.cut h


end Frankl.PairOpt
