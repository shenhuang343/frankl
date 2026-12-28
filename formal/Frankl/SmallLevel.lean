module

public import Frankl.LayerExtra

/-!
# Shadows between one seventh and one fifth
-/

@[expose] public section
namespace Frankl.LevelGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation StopProfile

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {k r : ℕ}

lemma half_price (h : 7*k ≤ 6*2^r) :
    k + 2*(2*Frankl.F (2^r-k)) ≤ 2*(r*(2^r-k)) := by
  by_cases q : 3*k ≤ 2*2^r
  · have u := test r k q
    omega
  rcases le_total (6*(2^r-k)) (2^r) with a|a
  · have u := sixth a
    unfold phi at u
    omega
  have u := plateau a (by omega)
  unfold phi at u
  rw [show (2:ℤ)^r = ↑(2^r:ℕ) by norm_cast] at u
  omega

lemma sixty_price (h : 6*k ≤ 5*2^r) :
    3*k + 5*(2*Frankl.F (2^r-k)) ≤ 5*(r*(2^r-k)) := by
  by_cases q : 3*k ≤ 2*2^r
  · have u := test r k q
    omega
  have u := plateau (r:=r) (k:=2^r-k) (by omega) (by omega)
  unfold phi at u
  rw [show (2:ℤ)^r = ↑(2^r:ℕ) by norm_cast] at u
  omega

lemma rate_half (d : Controls V A B) (l : 2^#V ≤ 7*#(cone V B)) :
    Admits V (avoid V A B) 1 2 := by
  intro j hj
  refine ⟨filter_subset ..,rising V A B j,fun k s => ?_⟩
  have eq : 2^#V = 2*2^#(V.erase j) := by rw [← pow_succ',card_erase_add_one hj]
  have := d j hj
  rw [one_mul]
  exact half_price (by omega)

lemma rate_sixty (d : Controls V A B) (l : 2^#V ≤ 6*#(cone V B)) :
    Admits V (avoid V A B) 3 5 := by
  intro j hj
  refine ⟨filter_subset ..,rising V A B j,fun k s => ?_⟩
  have eq : 2^#V = 2*2^#(V.erase j) := by rw [← pow_succ',card_erase_add_one hj]
  have := d j hj
  exact sixty_price (by omega)

theorem middle_shadow (p : B ⊆ V.powerset) (h : Stable A B) (d : Controls V A B)
    (l : 2^#V ≤ 6*#(cone V B)) (s : 5*#(cone V B) ≤ 2^#V) :
    -surplus V B ≤ 1/125*2^#V := by
  have e : Expands #V #(domain (dual V B)) (5/2) := by
    rw [ClassAverage.opposite p h.1]
    intro j x
    have u : 5*(j:ℝ)+4*Frankl.F j ≤ 2*(#V*(j:ℝ)) := by
      exact_mod_cast fifth #V j (by omega)
    linarith only [u]
  have g := payment_dual p h (rate_sixty d l) (by decide) (by decide)
  push_cast at g
  have y := (levelD_sound (extra (dual_closed V h.1) (dual_cube V B) e g 5
    (by norm_num))).bound levelD_pass
  rw [ClassAverage.opposite p h.1] at y
  have z : 5*(#(cone V B):ℝ) ≤ 2^#V := by exact_mod_cast s
  linarith only [z,y]

theorem smaller_shadow (p : B ⊆ V.powerset) (h : Stable A B) (d : Controls V A B)
    (l : 2^#V ≤ 7*#(cone V B)) (s : 6*#(cone V B) ≤ 2^#V) :
    -surplus V B ≤ 1/125*2^#V := by
  have e : Expands #V #(domain (dual V B)) 3 := by
    rw [ClassAverage.opposite p h.1]
    intro j x
    have u := sixth (r:=#V) (k:=j) (by omega)
    unfold phi at u
    exact_mod_cast (show 3*j+2*Frankl.F j ≤ #V*j by omega)
  have g := payment_dual p h (rate_half d l) (by decide) (by decide)
  push_cast at g
  have y := (levelE_sound (extra (dual_closed V h.1) (dual_cube V B) e g 6
    (by norm_num))).bound levelE_pass
  rw [ClassAverage.opposite p h.1] at y
  have z : 6*(#(cone V B):ℝ) ≤ 2^#V := by exact_mod_cast s
  linarith only [z,y]


end Frankl.LevelGap
