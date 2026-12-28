module

public import Frankl.ShiftCapacity

/-!
# The remaining interval between the construction and the sufficient average
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r a h z : ℕ} {u v : ℝ}

lemma room_anti (q : 0 < h) (w : 0 ≤ u) (l : u < v) :
    room r a h v < room r a h u := by
  have e : 0 < (r*a+h:ℝ) := by exact_mod_cast (show 0 < r*a+h by omega)
  have s : u^2 ≤ v^2 := pow_le_pow_left₀ w l.le 2
  unfold room
  linarith only [mul_lt_mul_of_pos_left l e,
    mul_le_mul_of_nonneg_left s (show 0 ≤ (r+1:ℝ) by positivity)]

lemma cutoffs (e : 0 < a) (s : h < r) :
    (a:ℝ) < (r+1:ℝ)*root r a h ∧ (r+1:ℝ)*root r a h < a+1 := by
  obtain ⟨p,q⟩ := root_spec r a h
  have d : (0:ℝ) < a := by exact_mod_cast e
  have b : (h:ℝ) < r := by exact_mod_cast s
  unfold room at q
  have g := congrArg (fun x => (r+1:ℝ)*x) q
  let w := (r+1:ℝ)*root r a h
  have c : (0:ℝ) ≤ w := mul_nonneg (by positivity) p
  have m : (0:ℝ) < w+a+(r*a+h:ℝ) := by positivity
  constructor
  · by_contra! l
    have t := mul_nonneg (sub_nonneg.mpr (show w ≤ (a:ℝ) from l)) m.le
    unfold w at t
    linarith only [g,t,mul_pos d (show 0 < r+1-(h:ℝ) by linarith only [b])]
  by_contra! l
  have t := mul_nonneg (sub_nonneg.mpr (show (a:ℝ)+1 ≤ w from l))
    (show 0 ≤ w+(a+1)+(r*a+h:ℝ) by positivity)
  unfold w at t
  linarith only [g,t,show (0:ℝ) < (a+1:ℝ)*(h+1:ℝ) by positivity]

theorem integer_choice (e : 0 < a) (s : h < r) (q : 0 < h) :
    let z := a/(r+1)
    (z:ℝ) < root r a h ∧ root r a h < (z:ℝ)+1 ∧ 0 < room r a h z := by
  obtain ⟨p,m⟩ := cutoffs e s
  let z := a/(r+1)
  have u : (r+1:ℝ)*z ≤ a := by exact_mod_cast Nat.mul_div_le a (r+1)
  have v : a+1 ≤ (r+1:ℝ)*(z+1:ℝ) := by
    have y : a < (r+1)*(z+1) := by
      rw [Nat.mul_add,Nat.mul_one]
      have l := Nat.div_add_mod a (r+1)
      have b := Nat.mod_lt a (show 0 < r+1 by omega)
      unfold z
      omega
    exact_mod_cast (show a+1 ≤ (r+1)*(z+1) from y)
  have c := lt_of_mul_lt_mul_left (u.trans_lt p) (by positivity : 0 ≤ (r+1:ℝ))
  have g := lt_of_mul_lt_mul_left (m.trans_le v) (by positivity : 0 ≤ (r+1:ℝ))
  exact ⟨c,g,(root_spec r a h).2.symm.trans_lt (room_anti q (Nat.cast_nonneg _) c)⟩



lemma change_mean (s : h < r) (a : ℕ) (x : 0 ≤ u) (y : 0 ≤ v) :
    (meanBound r a h v - meanBound r a h u)*(mass r a h v*mass r a h u) =
      (h:ℝ)*(r-h:ℝ)*(v-u) := by
  have p := mass_pos (a:=a) s x
  have q := mass_pos (a:=a) s y
  unfold meanBound
  field_simp
  unfold mass
  ring

lemma from_old (s : h < r) (e : 2^r-1 = r*a+h) (v : 0 ≤ u) :
    (den r/r - meanBound r a h u)*(r*mass r a h u) = (h:ℝ)*(r-h:ℝ) := by
  have p := mass_pos (a:=a) s v
  have q : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rw [den_formula e,meanBound]
  field_simp
  unfold mass
  ring

theorem narrow (s : h < r) (e : 2^r-1 = r*a+h) (q : 0 < h)
    (x : 0 ≤ u) (y : u < v) (g : v < u+1) :
    let d := meanBound r a h v - meanBound r a h u
    0 < d ∧ d < (h:ℝ)*(r-h:ℝ)/(mass r a h u)^2 ∧
      a*d < den r/r - meanBound r a h v := by
  let D := meanBound r a h v - meanBound r a h u
  have A := mass_pos (a:=a) s x
  have B := mass_pos (a:=a) s (x.trans y.le)
  have w : (h:ℝ) < r := by exact_mod_cast s
  have Q : (0:ℝ) < h := by exact_mod_cast q
  have R := Q.trans w
  have F := mul_pos Q (sub_pos.mpr w)
  have Z := change_mean s a x (x.trans y.le)
  have d : 0 < D := pos_of_mul_pos_left
    ((mul_pos F (sub_pos.mpr y)).trans_eq Z.symm) (mul_pos B A).le
  have f := mul_lt_mul_of_pos_left (show v-u < 1 by linarith only [g]) F
  rw [← Z,mul_one] at f
  change D*(mass r a h v*mass r a h u) < _ at f
  refine ⟨d,?_,?_⟩
  · rw [lt_div_iff₀ (sq_pos_of_pos A),sq]
    have n : mass r a h u ≤ mass r a h v := by
      unfold mass
      linarith only [mul_lt_mul_of_pos_left y R]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right n A.le) d.le) f
  apply lt_of_mul_lt_mul_right _ (mul_pos R B).le
  rw [from_old s e (x.trans y.le)]
  have m : r*(a:ℝ) ≤ mass r a h u := by
    unfold mass
    linarith only [mul_nonneg R.le x,w]
  have l := mul_le_mul_of_nonneg_left m (mul_pos d B).le
  change a*D*_ < _
  linarith only [l,f]


end Frankl.DegreeBound
