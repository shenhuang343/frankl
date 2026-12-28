module

public import Frankl.CutEntry

/-!
# Class costs from arbitrary truncations and untruncated low levels
-/

@[expose] public section
namespace Frankl.Truncation
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {E : α → CubeFamily α} {u v : ℕ} {t γ : ℝ}

theorem cap_levels (c : Closed A) (p : Expansion #V #(domain A) 2) (ht : 0 ≤ t) :
    ∑ Y ∈ V.powerset, capped A t Y * (2 + 2*(#Y:ℝ) - #V) ≤ 0 := by
  have z := integrate_levels V.powerset (capped A t) (fun Y => 2 + 2*(#Y:ℝ) - #V)
    (fun Y _ => le_min (Classes.nonneg A Y) ht)
    (fun Y _ => (min_le_left _ _).trans (bounded A Y))
    (by norm_num) (by norm_num : (0:ℝ) ≤ 0)
  rw [mul_zero] at z
  apply z
  intro r s _
  rcases le_or_gt r t with h|h
  · have eq : (V.powerset.filter fun Y => r ≤ capped A t Y) =
        V.powerset.filter fun Y => r ≤ w A Y := by ext; simp [capped,le_min_iff,h]
    rw [eq]
    obtain ⟨m,a⟩ := upper_level (V:=V) c s
    have d := p _ (card_le_card a)
    have e := Nat.add_le_add_left (Nat.mul_le_mul_left 2 m.total_size)
      (2 * #(V.powerset.filter fun Y => r ≤ w A Y))
    have g := e.trans d
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,sub_nonpos,mul_comm _ (2:ℝ),mul_comm _ (#V:ℝ)]
    exact_mod_cast g
  have eq : (V.powerset.filter fun Y => r ≤ capped A t Y) = ∅ := by
    ext; simp [capped,le_min_iff,h.not_ge]
  rw [eq,sum_empty]

lemma cap_variation (c : Closed A) (a : A ⊆ V.powerset)
    (p : Expansion #V #(domain A) 2) (ht : 0 ≤ t) :
    2*(∑ X ∈ A, min 1 (t*#(gens A X))) ≤ varSum V (capped A t) := by
  have eq : ∑ Y ∈ V.powerset, capped A t Y =
      ∑ X ∈ A, min 1 (t*#(gens A X)) := by
    rw [by_class a _ fun _ z => by simp [capped,absent z,min_eq_left ht]]
    exact sum_congr rfl fun _ x => cap_mass x t
  rw [← eq,varSum,variation,mul_sum,← sub_nonpos,← sum_sub_distrib]
  apply le_trans _ (cap_levels c p ht)
  exact le_of_eq (sum_congr rfl fun _ _ => by ring)

noncomputable def unitCost (t γ : ℝ) (j : ℕ) :=
  2*min 1 (t*j)-unpaid t γ j

theorem class_bound (c : Closed A) (m : Matches V A E) (a : A ⊆ V.powerset)
    (p : Expansion #V #(domain A) 2) (s : Admits V E u v)
    (uv : u ≤ v) (vp : 0 < v) (ht : 0 ≤ t) :
    ∑ X ∈ A, unitCost t ((u:ℝ)/v) #(gens A X) ≤ ∑ X ∈ A, ((#V:ℝ)-2*#X) := by
  have f := cap_variation c a p ht
  have y := payment c m a s vp ht
  have g := remaining m a t (γ:=(u:ℝ)/v) (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by rw [one_mul];exact_mod_cast uv))
  have e : varSum V (cut A t) + varSum V (capped A t) = varSum V (w A) := by
    unfold varSum
    rw [variation,variation,variation,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by rw [← mul_add,combine]
  rw [← Classes.bias m a]
  unfold unitCost
  rw [sum_sub_distrib,← mul_sum]
  unfold varSum at *
  linarith only [e,g,y,f]

def Priced (C : CubeFamily α) (T γ : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∑ X ∈ C, unitCost t γ #(gens C X) ≤ T

theorem priced (p : B ⊆ V.powerset) (h : Stable A B)
    (small : 3*#(cone V B) ≤ 2^#V) (s : Admits V (avoid V A B) u v) (uv : u ≤ v)
    (vp : 0 < v) :
    Priced (dual V B) (surplus V B) ((u:ℝ)/v) := by
  have f : Expansion #V #(domain (dual V B)) 2 := by
    rw [ClassAverage.opposite p h.1]
    exact small_levels small
  have e : ∑ X ∈ dual V B, ((#V:ℝ)-2*#X) = surplus V B := by
    rw [dual,sum_image (dual_inj p)]
    unfold surplus AverageGap.mass
    rw [mul_sum,mul_comm (#V:ℝ),← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    refine sum_congr rfl fun X x => ?_
    have y : (#(V \ X):ℝ) + #X = #V := by
      exact_mod_cast card_sdiff_add_card_eq_card (mem_powerset.mp (p x))
    linarith only [y]
  intro t ht
  exact (class_bound (dual_closed V h.1) (records p h) (dual_cube V B) f s uv vp ht).trans_eq e

structure Rates (z γ : ℝ) : Prop where
  lo : 3 ≤ z
  hi : z ≤ 6
  pos : 0 ≤ γ
  le : γ ≤ 1
  first : 16-z ≤ 18*γ
  second : 14-2*z ≤ 9*γ
  third : 5-z ≤ 2*γ

lemma supporting {N h : ℝ} (n : 0 < N) (l : N ≤ 6*h) (s : 3*h ≤ N) :
    Rates (N/h) (max (N/(2*(N-h))) (2*h/(N-h))) := by
  have p : 0 < h := by linarith
  have v : 0 < N-h := by linarith
  constructor
  · exact (le_div_iff₀ p).mpr s
  · exact (div_le_iff₀ p).mpr l
  · positivity
  · apply max_le
    · exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact (div_le_iff₀ v).mpr (by linarith)
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num))
    field_simp
    linarith only [sq_nonneg (N-4*h)]
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num))
    field_simp
    linarith only [sq_nonneg (N-4*h)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num))
  field_simp
  linarith only [sq_nonneg (N-3*h)]

theorem parameters (p : B ⊆ V.powerset) (h : Stable A B) (d : Controls V A B)
    (l : 2^#V ≤ 6*#(cone V B)) (s : 3*#(cone V B) ≤ 2^#V) :
    ∃ z γ : ℝ, Rates z γ ∧ z * #(domain (dual V B)) = 2^#V ∧
      Priced (dual V B) (surplus V B) γ := by
  obtain ⟨a,b⟩ := MinimumShadow.rates d l s
  have n : 0 < 2^#V := by positivity
  have r := priced p h s a (by omega) (by omega)
  have g := priced p h s b (by omega) (by omega)
  push_cast [Nat.cast_sub (show #(cone V B) ≤ 2^#V by omega)] at r g
  refine ⟨_,_,supporting (by positivity : 0 < (2:ℝ)^#V)
    (h:=#(cone V B)) (by exact_mod_cast l) (by exact_mod_cast s),?_,?_⟩
  · rw [ClassAverage.opposite p h.1,div_mul_cancel₀ _ (by exact_mod_cast
      (show #(cone V B) ≠ 0 by omega))]
  exact (max_choice ..).elim (fun e => by rw [e];exact r) (fun e => by rw [e];exact g)

end Frankl.Truncation
