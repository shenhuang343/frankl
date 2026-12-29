module

public import Frankl.QuadArithmetic

/-!
# Point and edge accounts on the selected family
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {p : Plan}

lemma need_three (P : CubeFamily α) (h : #X=3) :
    (∑ i ∈ X, due quad P 2 1 X i)+quad.rate-#X*quad.unitPay +
      squares (score quad P 2 1) X =
    quad.need (∑ i ∈ X, bit P 2 i) (∑ i ∈ X, flag quad P 2 1 i) := by
  simp only [due,squares,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,
    affine P 2 X quad.U,Plan.need,h,Nat.cast_ofNat,above,Nat.cast_one]
  ring

lemma need_limit (P : CubeFamily α) (a b j : α) (e : a ≠ b) (m : j ∉ ({a,b} : Finset α)) :
    let s := score quad P 2 1
    let T := insert j ({a,b} : Finset α)
    (∑ i ∈ T, due quad P 2 1 T i)+quad.rate-#T*quad.unitPay + squares s T ≤
      shortLimit quad.x (s a) (s b) (s j) := by
  let T := insert j ({a,b} : Finset α)
  have h : #T = 3 := by rw [show T=insert j {a,b} from rfl,card_insert_of_notMem m,
    card_pair e]
  have t (f : α → ℝ) : (∑ i ∈ T, f i) = f a+f b+f j := by
    dsimp only [T]
    rw [sum_insert m,sum_pair e,add_comm]
  dsimp only
  rw [need_three P h,t,t]
  exact quad_short (bit_cases P 2 a) (bit_cases P 2 b) (bit_cases P 2 j)
    (quad.flag_cases ..) (quad.flag_cases ..) (quad.flag_cases ..)

lemma Selected.account {y : α → ℝ} (h : Selected y X Y) (v : quad.Valid)
    (P : CubeFamily α) :
    (∑ i ∈ Y, due quad P 2 1 Y i)+quad.rate-#Y*quad.unitPay ≤
      ∑ i ∈ X, costAt 3 y (score quad P 2 1) X i := by
  have w := h.2.2 quad.x (score quad P 2 1) v.pos.le (fun i _ =>
    (v.range (bit_cases P 2 i) _).1)
  rcases w with ⟨e,u⟩|⟨a,b,j,r,t,rfl,k⟩
  · have g := edge_total (r:=3) (h:=1) v (by norm_num [quad]) (by norm_num [quad]) P 2 e
    rw [Plan.rate,e,show quad.k=4 from rfl,show quad.h=1 from rfl]
    rw [show quad.h=1 from rfl] at g
    push_cast
    linarith only [g,u]
  have g := need_limit P a b j r t
  dsimp only at g
  have u := le_trans g k
  rw [squares,sum_insert (f:=fun i => (score quad P 2 1 i)^2) t,sum_pair r] at u
  linarith only [u]


end Frankl.FourLevels
