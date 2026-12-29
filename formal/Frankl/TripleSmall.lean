module

public import Frankl.TripleMargins

/-!
# The maximum direction up to one tenth
-/

@[expose] public section
namespace Frankl.TripleFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {h s t d y q : ℝ}

lemma bounds_of_shape (k : Shape h s t d) : d ≤ h ∧ h+d ≤ 1 := by
  obtain ⟨_,_,_,a,_⟩ := k.sides
  exact ⟨k.upper,(between a).2⟩

lemma short_direction (l : limit ≤ h) (u : h ≤ 2/3) (k : Shape h s t d)
    (e : d ≤ 1/10) : 10/3*h*(1-h) ≤ s ∧ 2*d < s := by
  have w := k.profile.unit u
  unfold limit at l
  have a : 0 ≤ s := by linarith only [w,l]
  have b : 10/3*h*(1-h) ≤ s := by
    linarith only [k.moment,k.max_bound,mul_le_mul_of_nonneg_right e a]
  exact ⟨b,by linarith only [w,l,e]⟩

lemma small_polynomial (l : limit ≤ h) (u : h ≤ 1/2) :
    let q := min h cap
    let m := offset+3*limit/2-h/2+gap h q/2-1/4
    0 ≤ m ∧ q+offset-h ≤ 10/3*h*m := by
  dsimp only [gap,offset,cap,limit] at *
  rcases le_total h (67/148) with v|v
  · rw [min_eq_left v]
    constructor
    · linarith only [v]
    linarith only [l,v,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr v)]
  rw [min_eq_right v]
  constructor
  · linarith only [u]
  linarith only [v,u,mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr u)]

lemma small_even (l : limit ≤ h) (u : h ≤ 2/3) (k : Shape h s t d)
    (e : d ≤ 1/10) : ¬ EvenLoss h s t d (min h cap) := by
  intro n
  have g := (short_direction l u k e).1
  have v : 0 ≤ 1-h := by linarith only [u]
  rcases le_total h (1/2) with b|b
  · obtain ⟨w,x⟩ := small_polynomial l b
    have a := n.even
    unfold margin at a
    linarith only [a,k.moment,mul_le_mul_of_nonneg_left g w,mul_le_mul_of_nonneg_right x v]
  have y := n.floor
  rw [min_eq_right (show cap ≤ h by unfold cap;linarith only [b])] at y
  unfold baseline limit offset cap at y
  linarith only [y,g,mul_le_mul_of_nonneg_right b v,v]


end Frankl.TripleFC
