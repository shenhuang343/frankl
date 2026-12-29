module

public import Frankl.FourthMargins

/-!
# Reflected products and a refinement of the two-level inequality
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable (f g : Finset α → ℝ)

lemma opposite_low (o : i ∉ V) (x : X ⊆ V) :
    insert i V \ X = insert i (V \ X) := by
  ext j
  by_cases t : j = i
  · subst j
    simp [show i ∉ X from fun z => o (x z)]
  simp [t]

lemma opposite_high (o : i ∉ V) (X : Finset α) :
    insert i V \ insert i X = V \ X := by
  ext j
  by_cases t : j = i
  · subst j
    simp [o]
  simp [t]

noncomputable def opposing (V : Finset α) :=
  ∑ X ∈ V.powerset, f X * g (V \ X)

lemma opposing_split (o : i ∉ V) :
    opposing f g (insert i V) =
    opposing f (fun X => g (insert i X)) V + opposing (fun X => f (insert i X)) g V := by
  rw [opposing,sum_powerset_insert o,opposing,opposing]
  congr 1
  · exact sum_congr rfl fun X x => by rw [opposite_low o (mem_powerset.mp x)]
  exact sum_congr rfl fun X _ => by rw [opposite_high o X]

lemma mirror_split (o : i ∉ V) :
    2 * opposing f f (insert i V) =
    opposing (plusPart f i) (plusPart f i) V -
      opposing (diffPart f i) (diffPart f i) V := by
  rw [opposing_split f f o]
  unfold opposing
  rw [← sum_add_distrib,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun X _ => by unfold plusPart diffPart; ring

noncomputable def oddPart (V : Finset α) :=
  (2:ℝ)^#V * (squares f V - opposing f f V)

lemma odd_split (o : i ∉ V) :
    oddPart f (insert i V) =
    oddPart (plusPart f i) V - oddPart (diffPart f i) V +
      2 * 2^#V * squares (diffPart f i) V := by
  rw [oddPart,card_insert_of_notMem o,pow_succ,mul_assoc,mul_sub,square_split f o,
    mirror_split f o,oddPart,oddPart]
  ring

theorem odd_range (V : Finset α) (f : Finset α → ℝ) :
    0 ≤ oddPart f V ∧ oddPart f V ≤ 2 * scatter f V := by
  induction V using Finset.induction_on generalizing f with
  | empty => simp [oddPart,opposing,squares,scatter,DenseFC.mass,sq]
  | @insert i V o ih =>
    obtain ⟨a,b⟩ := ih (plusPart f i)
    obtain ⟨c,d⟩ := ih (diffPart f i)
    rw [scatter] at d
    rw [odd_split f o,scatter_split f o]
    constructor
    · linarith only [a,d,sq_nonneg (mass (diffPart f i) V)]
    linarith only [c,b]

theorem odd_energy (V : Finset α) (f : Finset α → ℝ) :
    4 * scatter f V ≤ strain f V + oddPart f V ∧
    4 * scatter f V + oddPart f V ≤ strain f V + 4 * linear f V := by
  induction V using Finset.induction_on generalizing f with
  | empty => simp [oddPart,opposing,squares,scatter,DenseFC.mass,strain,linear,sq]
  | @insert i V o ih =>
    obtain ⟨a,b⟩ := ih (plusPart f i)
    have c := (ih (diffPart f i)).1
    rw [scatter] at c
    have d := (odd_range V (diffPart f i)).2.trans (two_levels V _).1
    rw [odd_split f o,scatter_split f o,strain_split f o,linear_split f o]
    constructor
    · linarith only [a,d]
    linarith only [b,c]


end Frankl.QuarterFC
