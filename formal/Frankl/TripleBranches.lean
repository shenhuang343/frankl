module

public import Frankl.TripleRates

/-!
# Three possible losses for an arbitrary finite list of columns
-/

@[expose] public section
namespace Frankl.TripleFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {h s t d q y z a b : ℝ} {g f : α → ℝ}

omit [DecidableEq α] in
lemma cap_branch (p : Prices V g f h q) (pos : ∀ j ∈ V, 0 ≤ g j)
    (v : ∀ j ∈ V, g j ≤ h) (u : h ≤ 1)
    (z : bill V g f < (offset+q)*(1-h)) (s₀ : (∑ j ∈ V, g j) = s)
    (no : ¬∃ i ∈ V, CapLoss h s (g i) (min h cap)) (iV : i ∈ V) :
    0 ≤ extra h (g i) (min cap (f i)) ∧
    (f i ≤ cap ∨ gap h q ≤ extra h (g i) (min cap (f i))) := by
  rcases le_total (f i) cap with m|m
  · rw [min_eq_right m]
    exact ⟨p.charge _ iV,Or.inl m⟩
  have e := bill_top p pos iV (le_min le_rfl m)
  rw [s₀] at e
  have r : baseline h s (min h cap)+(cap-limit)*g i < 0 := by
    unfold baseline
    linarith only [z,e,mul_le_mul_of_nonneg_right p.self (sub_nonneg.mpr u)]
  have w : g i < 2*(cap-min h cap)+5*(h-limit)/3 :=
    lt_of_not_ge fun b => no ⟨_,iV,r,b⟩
  rw [min_eq_left m]
  constructor
  · unfold extra cap limit
    linarith only [v i iV]
  right
  unfold gap extra
  linarith only [w,p.self]

omit [DecidableEq α] in
lemma passed_pair (p : Prices V g f h q) (iV : i ∈ V) (jV : j ∈ V) (d : i ≠ j)
    (a : 0 ≤ extra h (g i) (min cap (f i)) ∧
      (f i ≤ cap ∨ gap h q ≤ extra h (g i) (min cap (f i))))
    (b : 0 ≤ extra h (g j) (min cap (f j)) ∧
      (f j ≤ cap ∨ gap h q ≤ extra h (g j) (min cap (f j)))) :
    gap h q ≤ extra h (g i) (min cap (f i))+extra h (g j) (min cap (f j)) := by
  rcases a.2 with x|x
  · rcases b.2 with y|y
    · rw [min_eq_right x,min_eq_right y]
      exact p.pair _ iV _ jV d
    exact y.trans (le_add_of_nonneg_left a.1)
  exact x.trans (le_add_of_nonneg_right b.1)

lemma three_losses (p : Prices V g f h q) (pos : ∀ j ∈ V, 0 ≤ g j)
    (v : ∀ j ∈ V, g j ≤ h) (u : h ≤ 1) (w : ∀ j ∈ V, g j ≤ 1-h)
    (z : bill V g f < (offset+q)*(1-h)) (s₀ : (∑ j ∈ V, g j) = s)
    (t₀ : (∑ j ∈ V, (g j)^2) = t) :
    (∀ i ∈ V, EvenLoss h s t (g i) (min h cap)) ∨
    (∃ i ∈ V, s < 2*g i ∧ SingleLoss h s t (g i) (min h cap)) ∨
    (∃ i ∈ V, CapLoss h s (g i) (min h cap)) := by
  by_cases h₀ : ∃ i ∈ V, CapLoss h s (g i) (min h cap)
  · exact Or.inr (Or.inr h₀)
  have a (i) (x : i ∈ V) := cap_branch p pos v u z s₀ h₀ x
  have b := distribute (r:=fun i => extra h (g i) (min cap (f i))) (a:=gap h q) pos
    (fun i x j y d => passed_pair p x y d (a i x) (a j y))
  have l := collect V h g (fun i => min cap (f i))
  rw [s₀,t₀] at l
  rw [s₀] at b
  obtain ⟨v₀,v₁⟩ := bill_fail p pos u z s₀
  unfold bill at z
  rcases b with e|⟨i,x,m,e⟩
  · left
    intro i x
    refine ⟨v₀,top_fail p pos z x (w i x) s₀,?_⟩
    unfold gap at e
    unfold margin gap
    linarith only [e,z,l,mul_nonneg (sub_nonneg.mpr p.self) (sub_nonneg.mpr v₁)]
  right
  left
  have y := w i x
  have n := mul_nonneg (a i x).1 (sub_nonneg.mpr m.le)
  have f₀ : tilt h (g i) q ≤ extra h (g i) (min cap (f i)) := by
    unfold tilt extra
    linarith only [p.rate i x]
  refine ⟨i,x,m,v₀,top_fail p pos z x y s₀,?_,?_⟩
  · unfold gap at e
    unfold margin gap
    have g₀ : 0 ≤ 1-h-(s-g i) := by linarith only [m,y]
    linarith only [e,z,l,n,mul_nonneg (sub_nonneg.mpr p.self) g₀]
  unfold gap at e
  unfold tilt at f₀
  unfold margin gap tilt
  linarith only [e,z,l,mul_le_mul_of_nonneg_right f₀ (sub_nonneg.mpr m.le),
    mul_nonneg (sub_nonneg.mpr p.self) (sub_nonneg.mpr y)]


end Frankl.TripleFC
