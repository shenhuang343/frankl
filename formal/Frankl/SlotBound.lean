module

public import Frankl.TwoDegrees

/-!
# Feasible rational averages for prescribed incidences at every uniformity
-/

@[expose] public section
namespace Frankl.Critical
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r a h t : ℕ}

lemma quadratic_growth (m : 7 ≤ r) : 2*r*r+1 ≤ 2^r := by
  induction r,m using Nat.le_induction with
  | base => decide
  | succ r s ih =>
    rw [pow_succ]
    nlinarith only [ih, s, Nat.mul_le_mul_left r s]

lemma large_quotient (m : 7 ≤ r) (e : 2^r-1 = r*a+h) (s : h < r) : 2*r ≤ a := by
  have g := quadratic_growth m
  by_contra! o
  nlinarith only [g,o,e,s,Nat.mul_le_mul_left r (show a+1 ≤ 2*r by omega),
    show 2^r-1+1 = 2^r by omega]

lemma rounded_down (n d : ℕ) (g : 0 < d) (s : d ≤ n) :
    n ≤ 2*(d*(n/d)) := by
  have e := Nat.div_add_mod n d
  have h := Nat.mod_lt n g
  have a : 1 ≤ n/d := (Nat.le_div_iff_mul_le g).mpr (by simpa using s)
  have x := Nat.mul_le_mul_left d a
  omega

def SlotOK (r a h t : ℕ) : Prop :=
  let d := a+1
  let c := (a+t)/(h+1)
  let x := a*h-t
  let b := r-h
  t ≤ c ∧ t ≤ h*c ∧ (h+1)*c ≤ a+t ∧ 0 < x ∧
    ((a+t)%(h+1))*d*h ≤ ((b+1)*x)*(d/(b+1))

lemma large_slots (m : 7 ≤ r) (e : 2^r-1 = r*a+h) (s : h < r)
    (l : 0 < h) (j : t ≤ 1) : SlotOK r a h t := by
  have g := large_quotient m e s
  have p : 1 ≤ (a+t)/(h+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have q : 2*h*h + 1 ≤ a*h :=
    by nlinarith only [l,Nat.mul_le_mul_right h (show 2*h+2 ≤ a by omega)]
  have y : 2*h*h ≤ a*h-t := by omega
  refine ⟨j.trans p,j.trans (Nat.mul_pos l p),Nat.mul_div_le _ _,
    by nlinarith only [l,y],?_⟩
  have w := rounded_down (a+1) (r-h+1) (by omega) (by omega)
  have k : (a+t)%(h+1) ≤ h := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  calc
    _ ≤ h*(a+1)*h := Nat.mul_le_mul_right h (Nat.mul_le_mul_right _ k)
    _ ≤ h*(2*((r-h+1)*((a+1)/(r-h+1))))*h :=
      Nat.mul_le_mul_right h (Nat.mul_le_mul_left h w)
    _ = ((r-h+1)*(2*h*h))*((a+1)/(r-h+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ y)


theorem slots (z : 3 ≤ r) (e : 2^r-1 = r*a+h) (s : h < r) (j : t ≤ 1) :
    SlotOK r a h t := by
  by_cases m : 7 ≤ r
  · exact large_slots m e s (optimal_degree z e s).1 j
  obtain rfl|rfl|rfl|rfl : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  · obtain ⟨rfl,rfl⟩ : a = 2 ∧ h = 1 := by norm_num at e;omega
    obtain rfl|rfl : t = 0 ∨ t = 1 := by omega
    all_goals unfold SlotOK;decide
  · obtain ⟨rfl,rfl⟩ : a = 3 ∧ h = 3 := by norm_num at e;omega
    obtain rfl|rfl : t = 0 ∨ t = 1 := by omega
    all_goals unfold SlotOK;decide
  · obtain ⟨rfl,rfl⟩ : a = 6 ∧ h = 1 := by norm_num at e;omega
    obtain rfl|rfl : t = 0 ∨ t = 1 := by omega
    all_goals unfold SlotOK;decide
  · obtain ⟨rfl,rfl⟩ : a = 10 ∧ h = 3 := by norm_num at e;omega
    obtain rfl|rfl : t = 0 ∨ t = 1 := by omega
    all_goals unfold SlotOK;decide

end Frankl.Critical
