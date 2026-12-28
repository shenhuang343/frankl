module

public import Frankl.LayerTwo
public import Frankl.LayerOne
public import Frankl.LayerZero
public import Frankl.SmallLevel

/-!
# The thirteen cases for three upper-face scores
-/

@[expose] public section
namespace Frankl.LevelGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {z γ T : ℝ}

def Cases (V : Finset α) (C : CubeFamily α) (T z γ : ℝ) :=
  ∀ {u v}, Narrow V C u → Wide V C v → Charges C T z γ 2 u v

lemma compare_two (f : Cases V C T z γ) (r : Rates z γ) :
    2*#C-T ≤ 14/125*z*#(domain C) := by
  have x := next_height V C (n:=1) (by decide)
  have y := next_height V C (n:=2) (by decide)
  norm_num at x y
  rcases x with g|g
  · exact (twoA_sound (f (all_narrow ..) g) r).bound (twoA_pass r)
  rcases y with t|t
  · exact (twoB_sound (f g t) r).bound (twoB_pass r)
  rcases alternate V C (1/4) with q|q
  · exact (twoC_sound (f t q) r).bound (twoC_pass r)
  exact (twoD_sound (f q (all_wide ..)) r).bound (twoD_pass r)

lemma compare_one (f : Cases V C T z γ) (r : Rates z γ) :
    #C-T ≤ 37/1000*z*#(domain C) := by
  rw [← one_mul (#C:ℝ)]
  rcases alternate V C (1/4) with g|g
  · exact (oneA_sound (f (all_narrow ..) g) r).bound (oneA_pass r)
  rcases alternate V C (1/8) with t|t
  · exact (oneB_sound (f g t) r).bound (oneB_pass r)
  rcases alternate V C (1/16) with q|q
  · exact (oneC_sound (f t q) r).bound (oneC_pass r)
  exact (oneD_sound (f q (all_wide ..)) r).bound (oneD_pass r)

lemma compare_zero (f : Cases V C T z γ) (r : Rates z γ) (s : z ≤ 5) :
    -T ≤ 1/100*z*#(domain C) := by
  rw [← zero_sub T,← zero_mul (#C:ℝ)]
  rcases alternate V C (1/32) with g|g
  · exact (levelA_sound (f (all_narrow ..) g) r).bound (levelA_pass r s)
  rcases alternate V C (1/64) with t|t
  · exact (levelB_sound (f g t) r).bound (levelB_pass r s)
  exact (levelC_sound (f t (all_wide ..)) r).bound (levelC_pass r s)

theorem costs (p : B ⊆ V.powerset) (h : Stable A B) (d : Controls V A B)
    (l : 2^#V ≤ 6*#(cone V B)) (s : 3*#(cone V B) ≤ 2^#V) :
    ∃ γ, Rates ((2:ℝ)^#V/#(cone V B)) γ ∧
      Cases V (dual V B) (surplus V B) ((2:ℝ)^#V/#(cone V B)) γ := by
  obtain ⟨a,b⟩ := MinimumShadow.rates d l s
  have n : 0 < 2^#V := by positivity
  have r := payment_dual p h a (by omega) (by omega)
  have g := payment_dual p h b (by omega) (by omega)
  push_cast [Nat.cast_sub (show #(cone V B) ≤ 2^#V by omega)] at r g
  refine ⟨_,supporting (by positivity : 0 < (2:ℝ)^#V)
    (h:=#(cone V B)) (by exact_mod_cast l) (by exact_mod_cast s),?_⟩
  intro u v x y
  refine price (dual_closed V h.1) (dual_cube V B) ?_ ?_ ?_ x y
  · rwa [ClassAverage.opposite p h.1]
  · exact (max_choice ..).elim (fun e => by rw [e];exact r) (fun e => by rw [e];exact g)
  rw [ClassAverage.opposite p h.1,div_mul_cancel₀ _ (by exact_mod_cast
    (show #(cone V B) ≠ 0 by omega))]


end Frankl.LevelGap
