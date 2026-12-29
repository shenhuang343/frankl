module

public import Frankl.FourthReflection

/-!
# The reflected product on opposite sections of an increasing family
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {f g : Finset α → ℝ}

def increases (V : Finset α) (f : Finset α → ℝ) :=
  ∀ X ⊆ V, ∀ i ∈ V, f X ≤ f (insert i X)

lemma cut_increases (r : Rising V P) : increases V (flag P) := by
  intro X _ i hi
  by_cases e : X ∈ P
  · simp [flag,e,r X e i hi]
  simp [flag,e]
  split <;> norm_num

lemma rising_both (p : increases (insert i V) f) :
    increases V f ∧ increases V (fun X => f (insert i X)) ∧
    mass f V ≤ mass (fun X => f (insert i X)) V := by
  refine ⟨fun X x j y => p X (x.trans (subset_insert ..)) j (mem_insert_of_mem y),?_,?_⟩
  · intro X x j y
    have t := p (insert i X) (insert_subset_insert i x) j (mem_insert_of_mem y)
    rwa [insert_comm] at t
  exact sum_le_sum fun X x => p X ((mem_powerset.mp x).trans (subset_insert ..)) i
    (mem_insert_self ..)

lemma mass_halves (o : i ∉ V) (f : Finset α → ℝ) :
    mass f (insert i V) = mass f V + mass (fun X => f (insert i X)) V :=
  sum_powerset_insert o _

theorem reversed_correlation (p : increases V f) (q : increases V g) :
    (2:ℝ)^#V * opposing f g V ≤ mass f V * mass g V := by
  induction V using Finset.induction_on generalizing f g with
  | empty => simp [opposing,DenseFC.mass]
  | @insert i V o ih =>
    obtain ⟨fp,ft,fm⟩ := rising_both p
    obtain ⟨gp,gt,gm⟩ := rising_both q
    rw [opposing_split _ _ o,card_insert_of_notMem o,pow_succ,mass_halves o,mass_halves o]
    linarith only [ih fp gt,ih ft gp,mul_nonneg (sub_nonneg.mpr fm) (sub_nonneg.mpr gm)]

theorem opposing_gap (o : i ∉ V) (p : increases (insert i V) f) :
    (2:ℝ)^#(insert i V) * opposing f f (insert i V) +
      mass (diffPart f i) (insert i V)^2 ≤ mass f (insert i V)^2 := by
  obtain ⟨a,b,_⟩ := rising_both p
  rw [opposing_split _ _ o,card_insert_of_notMem o,pow_succ,diff_mass _ o,mass_halves o f]
  have q : mass (diffPart f i) V =
      mass (fun X => f (insert i X)) V - mass f V := by
    simp only [DenseFC.mass,diffPart,sum_sub_distrib]
  rw [q]
  linarith only [reversed_correlation a b,reversed_correlation b a]

theorem stronger_energy (p : increases V f) (hi : i ∈ V) :
    5 * scatter f V + mass (diffPart f i) V ^ 2 ≤ strain f V + 4 * linear f V := by
  have o := notMem_erase i V
  have r := opposing_gap o (f:=f) (by rwa [insert_erase hi])
  rw [insert_erase hi] at r
  have b := (odd_energy V f).2
  unfold oddPart scatter at b
  unfold scatter
  linarith only [r,b]

theorem reflected_bound (p : P ⊆ V.powerset) (r : Rising V P) (hi : i ∈ V) :
    5 * ((2:ℝ)^#V - #P) * #P + mark i P ^ 2 ≤
      (2:ℝ)^#V * total V P + 4 * second V P := by
  have a := stronger_energy (cut_increases r) hi
  obtain ⟨m,y⟩ := moments p
  rw [scatter,m,y,strain,linear,(edge_moments p r hi).1,
    sum_congr rfl (fun i x => (edge_moments p r x).2),
    sum_congr rfl (fun i x => congrArg (· ^ 2) (edge_moments p r x).1)] at a
  unfold FinerFC.total second
  linarith only [a]


end Frankl.QuarterFC
