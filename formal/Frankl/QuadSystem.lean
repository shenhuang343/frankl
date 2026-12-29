module

public import Frankl.ShortDemand

/-!
# Summing the selected subsets with their original potential costs
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma budget (Q : CubeFamily α) (s : Q ⊆ V.powerset) (v : quad.Valid) :
    den 3 * squares (score quad Q 2 1) V - #V*quad.bill ≤
    ∑ Y ∈ Q, ((∑ i ∈ Y, due quad Q 2 1 Y i)-#Y*quad.unitPay) := by
  have b := sum_le_sum (s:=V) fun i _ => point_total (a:=2) v (by norm_num [quad]) Q i 1
  have e := incidence s (fun _ _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at e
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,e,sum_const,nsmul_eq_mul,
    incidence s (due quad Q 2 1),show quad.D=den 3 by norm_num [quad,den]] at b
  rw [sum_sub_distrib,← sum_mul,squares]
  linarith only [b]

lemma quad_compare {y : α → ℝ} (p : P ⊆ V.powerset) (l : SimpleLinks V P)
    (v : quad.Valid) {f : Finset α → Finset α} (h : ∀ X ∈ P, Selected y X (f X)) :
    let c := score quad (P.image f) 2 1
    den 3 * squares c V + #P*quad.rate ≤
      #V*quad.bill + ∑ X ∈ P, ∑ i ∈ X, costAt 3 y c X i := by
  let Q := P.image f
  have s : Q ⊆ V.powerset := by
    intro X hx
    obtain ⟨Y,g,rfl⟩ := mem_image.mp hx
    exact mem_powerset.mpr ((h Y g).1.trans (mem_powerset.mp (p g)))
  have b := budget Q s v
  have j := distinct_selections p l h
  unfold Q at b
  rw [sum_image j] at b
  have t := sum_le_sum (s:=P) fun X x => (h X x).account v (P.image f)
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at t
  rw [sum_sub_distrib] at b
  dsimp only
  linarith only [b,t]



lemma quad_test (n : V.Nonempty) (p : P ⊆ V.powerset) (l : SimpleLinks V P)
    (u : Uniform P 3) (v : quad.Valid)
    (m : #V*quad.bill ≤ #P*quad.rate) : FC V P := by
  by_contra z
  obtain ⟨y,w,b,g⟩ := simultaneous p n l z
  have s : ∀ X ∈ P, ∃ R, Selected y X R := by
    intro X x
    apply select_core (u _ x) w (fun i h => b i (mem_powerset.mp (p x) h))
    intro i h
    exact lt_of_le_of_lt (single_le_sum (f:=fun X => rate y (X.erase i))
      (fun _ _ => price_nonneg w _) (mem_filter.mpr ⟨x,h⟩)) (g i (mem_powerset.mp (p x) h))
  choose! f h using s
  let c := score quad (P.image f) 2 1
  obtain ⟨i,hi⟩ := n
  have a : 0 < c i := v.pos.trans_le
    (v.range (bit_cases (P.image f) 2 i) (DegreeBound.star _ 2 1 i)).1
  have t := strict_total (c:=c) ⟨i,hi,a.ne'⟩ b g
  rw [incidence p (fun X j => rate y (X.erase j)*(c j^2/y j))] at t
  have e := mul_lt_mul_of_pos_left t (den_pos (by decide : 0 < 3))
  simp only [mul_sum,← mul_assoc] at e
  have j := quad_compare p l v h
  dsimp only [costAt] at j
  unfold c at e
  linarith only [j,m,e]


end Frankl.FourLevels
