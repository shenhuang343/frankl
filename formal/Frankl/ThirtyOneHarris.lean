module

public import Frankl.ThirtyOneData

/-!
# Reflected products with two coordinates exposed
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m l t u v w x y z s T r N : ℝ} {D R : CubeFamily α}
variable {f g : α → ℝ} {k n : ℕ}

variable {F G : Finset α → ℝ}

lemma gap_cross (p : increases V F) (q : increases V G) (hi : i ∈ V) :
    (2:ℝ)^#V * opposing F G V +
    mass (diffPart F i) V * mass (diffPart G i) V ≤ mass F V * mass G V := by
  let U := V.erase i
  have o : i ∉ U := notMem_erase i V
  have eq : V = insert i U := (insert_erase hi).symm
  rw [eq] at p q ⊢
  obtain ⟨a,b,_⟩ := rising_both p
  obtain ⟨c,d,_⟩ := rising_both q
  rw [opposing_split F G o,card_insert_of_notMem o,pow_succ,diff_mass _ o,diff_mass _ o,
    mass_halves o F,mass_halves o G]
  have half (f : Finset α → ℝ) : mass (diffPart f i) U =
      mass (fun X => f (insert i X)) U - mass f U := by
    simp only [DenseFC.mass,diffPart,sum_sub_distrib]
  rw [half,half]
  linarith only [reversed_correlation a d,reversed_correlation b c]

lemma edge_limits (hi : i ∈ V) (p : ∀ X, 0 ≤ F X) (q : ∀ X, F X ≤ 1) :
    mass (diffPart F i) V ≤ mass F V ∧
      mass (diffPart F i) V ≤ (2:ℝ)^#V-mass F V := by
  let U := V.erase i
  have o : i ∉ U := notMem_erase i V
  have a : 0 ≤ mass F U := sum_nonneg (fun X _ => p X)
  have b : mass (fun X => F (insert i X)) U ≤ (2:ℝ)^#U := by
    calc
      _ ≤ ∑ _X ∈ U.powerset, (1:ℝ) := sum_le_sum (fun X _ => q _)
      _ = _ := by simp
  have c : mass (diffPart F i) U =
      mass (fun X => F (insert i X)) U - mass F U := by
    simp only [DenseFC.mass,diffPart,sum_sub_distrib]
  rw [show V = insert i U from (insert_erase hi).symm,diff_mass _ o,mass_halves o F,
    card_insert_of_notMem o,pow_succ,c]
  constructor <;> linarith only [a,b]

lemma other_mass (o : i ∉ V) (F : Finset α → ℝ) (j : α) :
    mass (diffPart F j) (insert i V) =
      mass (diffPart F j) V + mass (diffPart (fun X => F (insert i X)) j) V := by
  rw [mass_halves o]
  refine congrArg (_ + ·) (sum_congr rfl fun X _ => ?_)
  change F (insert j (insert i X))-F (insert i X) = F (insert i (insert j X))-F (insert i X)
  rw [insert_comm i j]


theorem two_gap (p : increases V F) (hi : i ∈ V) (hj : j ∈ V.erase i)
    (f₀ : ∀ X, 0 ≤ F X) (f₁ : ∀ X, F X ≤ 1) :
    let A := mass F V
    let M := (2:ℝ)^#V
    let D := mass (diffPart F i) V
    let E := mass (diffPart F j) V
    M * opposing F F V + D^2 + E^2 - (max A (M-A)-D-E)^2 ≤ A^2 := by
  dsimp only
  let U := V.erase i
  have o : i ∉ U := notMem_erase i V
  have eq : V = insert i U := (insert_erase hi).symm
  rw [eq] at p ⊢
  obtain ⟨a,b,_⟩ := rising_both p
  let G := fun X => F (insert i X)
  have c := gap_cross a b hj
  have d := gap_cross b a hj
  have l := (edge_limits hj f₀ f₁).1
  have r := (edge_limits (F:=G) hj (fun _ => f₀ _) (fun _ => f₁ _)).2
  let x := mass (diffPart F j) U
  let y := mass (diffPart G j) U
  let z := max (mass F U+mass G U) ((2:ℝ)^#U*2-(mass F U+mass G U))
  let R := z-(mass G U-mass F U)-(x+y)
  have bl : 0 ≤ R-(x-y) := by
    unfold R z x y
    linarith only [l,le_max_left (mass F U+mass G U) ((2:ℝ)^#U*2-(mass F U+mass G U))]
  have br : 0 ≤ R+(x-y) := by
    unfold R z x y
    linarith only [r,le_max_right (mass F U+mass G U) ((2:ℝ)^#U*2-(mass F U+mass G U))]
  have w := mul_nonneg bl br
  unfold R z x y G at w
  have half : mass (diffPart F i) U =
      mass (fun X => F (insert i X)) U - mass F U := by
    simp only [DenseFC.mass,diffPart,sum_sub_distrib]
  rw [opposing_split _ _ o,other_mass o F j,diff_mass _ o,mass_halves o F,
    card_insert_of_notMem o,pow_succ,half]
  linarith only [c,d,w]


lemma strengthened (p : increases V F) (hi : i ∈ V) (hj : j ∈ V.erase i)
    (f₀ : ∀ X, 0 ≤ F X) (f₁ : ∀ X, F X ≤ 1) :
    5*scatter F V + mass (diffPart F i) V ^ 2 + mass (diffPart F j) V ^ 2 -
    (max (mass F V) (2^#V - mass F V) - mass (diffPart F i) V -
      mass (diffPart F j) V) ^ 2 ≤ strain F V + 4*linear F V := by
  have h := two_gap p hi hj f₀ f₁
  dsimp only at h
  have b := (odd_energy V F).2
  unfold oddPart scatter at b
  unfold scatter
  linarith only [h,b]

theorem two_reflected (p : P ⊆ V.powerset) (r : Rising V P) (hi : i ∈ V)
    (hj : j ∈ V.erase i) :
    5 * ((2:ℝ)^#V - #P) * #P + mark i P ^ 2 + mark j P ^ 2 -
      (max (#P:ℝ) (2^#V - #P) - mark i P - mark j P)^2 ≤
      (2:ℝ)^#V * total V P + 4 * second V P := by
  have a := strengthened (cut_increases r) hi hj
    (by intro X; unfold flag; split <;> norm_num)
    (by intro X; unfold flag; split <;> norm_num)
  obtain ⟨m,y⟩ := moments p
  rw [scatter,m,y,strain,linear,(edge_moments p r hi).1,(edge_moments p r (mem_of_mem_erase hj)).1,
    sum_congr rfl (fun i x => (edge_moments p r x).2),
    sum_congr rfl (fun i x => congrArg (· ^ 2) (edge_moments p r x).1)] at a
  unfold FinerFC.total second
  linarith only [a]

end Frankl.NearQuarter
