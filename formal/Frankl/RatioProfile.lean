module

public import Frankl.DensityCore

/-!
# Rescaling the binary edge profile
-/

@[expose] public section
namespace Frankl.FinerFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- A size and a lower-bound certificate for its boundary, both per cube point. -/
def Admissible (h s : ℝ) : Prop :=
  ∃ m k : ℕ, k ≤ 2^m ∧ h * 2^m = k ∧ (phi m k : ℝ) ≤ s * 2^m

variable {h s : ℝ}

lemma Admissible.reflect (e : Admissible h s) : Admissible (1-h) s := by
  obtain ⟨m,k,z,p,b⟩ := e
  refine ⟨m,2^m-k,by omega,?_,by rwa [reflection z]⟩
  rw [Nat.cast_sub z,sub_mul,p]
  push_cast
  ring

lemma Admissible.double (e : Admissible h s) (l : 0 < h) (u : h ≤ 1/2) :
    Admissible (2*h) (2*(s-h)) := by
  obtain ⟨m,k,z,p,b⟩ := e
  cases m with
  | zero =>
    norm_num at z p
    have kl : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith only [l,p])
    have k' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith only [u,k',p]
  | succ m =>
    rw [pow_succ] at p
    rw [climb,Int.cast_add,Int.cast_natCast,pow_succ] at b
    have t : 2*h * 2^m = (k:ℝ) := by linarith only [p]
    have pp : (0:ℝ) < 2^m := by positivity
    have a : (k:ℝ) ≤ 2^m := by linarith only [t,mul_le_mul_of_nonneg_right u pp.le]
    exact ⟨m,k,by exact_mod_cast a,t,by linarith only [p,b]⟩

lemma Admissible.quarter (e : Admissible h s) (l : 1/4 ≤ h) (u : h < 1/2) :
    Admissible (4*h-1) (4*s-2) := by
  have d := (e.double (by linarith only [l]) u.le).reflect
  have a := (d.double (by linarith only [u]) (by linarith only [l])).reflect
  convert a using 1 <;> ring

lemma from_mark (p : P ⊆ V.powerset) (r : Rising V P)
    (x : h * (2:ℝ)^#V = (2:ℝ)^#V - #P) (y : s * (2:ℝ)^#V = ∑ i ∈ V, mark i P) :
    Admissible h s := by
  have b := card_le_card (sdiff_subset (s:=V.powerset) (t:=P))
  rw [card_powerset] at b
  exact ⟨#V,#(V.powerset \ P),b,x.trans (counts p).symm,(profile_mark p r).trans_eq y.symm⟩


lemma Admissible.small (e : Admissible h s) (u : h ≤ 1/3) :
    2*h ≤ s := by
  obtain ⟨m,k,_,p,b⟩ := e
  have v : (0:ℝ) < 2^m := by positivity
  have nu : 3*k ≤ 2^m := by
    exact_mod_cast (show 3*k ≤ (2:ℝ)^m by
      linarith only [mul_le_mul_of_nonneg_right u v.le,p])
  have t : 2*k ≤ (phi m k:ℝ) := by exact_mod_cast third nu
  apply le_of_mul_le_mul_right _ v
  linarith only [p,b,t]

lemma Admissible.tiny (e : Admissible h s) (u : h ≤ 1/6) :
    3*h ≤ s := by
  obtain ⟨m,k,_,p,b⟩ := e
  have v : (0:ℝ) < 2^m := by positivity
  have nu : 6*k ≤ 2^m := by
    exact_mod_cast (show 6*k ≤ (2:ℝ)^m by
      linarith only [mul_le_mul_of_nonneg_right u v.le,p])
  have t : 3*k ≤ (phi m k:ℝ) := by exact_mod_cast sixth nu
  apply le_of_mul_le_mul_right _ v
  linarith only [p,b,t]

lemma Admissible.unit (e : Admissible h s) (u : h ≤ 2/3) :
    h ≤ s := by
  obtain ⟨m,k,_,p,b⟩ := e
  have v : (0:ℝ) < 2^m := by positivity
  have nu : 3*k ≤ 2*2^m := by
    exact_mod_cast (show 3*k ≤ 2*(2:ℝ)^m by
      linarith only [mul_le_mul_of_nonneg_right u v.le,p])
  have t : k ≤ (phi m k:ℝ) := by exact_mod_cast minimum nu
  apply le_of_mul_le_mul_right _ v
  linarith only [p,b,t]

lemma Admissible.plate (e : Admissible h s) (l : 1/6 ≤ h) (u : h ≤ 5/6) :
    1/2 ≤ s := by
  obtain ⟨m,k,_,p,b⟩ := e
  have v : (0:ℝ) < 2^m := by positivity
  have nl : 2^m ≤ 6*k := by
    exact_mod_cast (show (2:ℝ)^m ≤ 6*k by
      linarith only [mul_le_mul_of_nonneg_right l v.le,p])
  have nu : 6*k ≤ 5*2^m := by
    exact_mod_cast (show 6*k ≤ 5*(2:ℝ)^m by
      linarith only [mul_le_mul_of_nonneg_right u v.le,p])
  have t : (2:ℝ)^m ≤ 2*(phi m k:ℝ) := by exact_mod_cast wide nl nu
  apply le_of_mul_le_mul_right _ v
  linarith only [p,b,t]

lemma Admissible.center (e : Admissible h s) (l : 7/24 ≤ h) (u : h ≤ 11/24) :
    5/8 ≤ s := by
  obtain ⟨m,k,_,p,b⟩ := e
  have v : (0:ℝ) < 2^m := by positivity
  have nl : 7*2^m ≤ 24*k := by
    exact_mod_cast (show 7*(2:ℝ)^m ≤ 24*k by
      linarith only [mul_le_mul_of_nonneg_right l v.le,p])
  have nu : 24*k ≤ 11*2^m := by
    exact_mod_cast (show 24*k ≤ 11*(2:ℝ)^m by
      linarith only [mul_le_mul_of_nonneg_right u v.le,p])
  have t : 5*(2:ℝ)^m ≤ 8*(phi m k:ℝ) := by exact_mod_cast middle nl nu
  apply le_of_mul_le_mul_right _ v
  linarith only [p,b,t]



lemma Admissible.shoulder (e : Admissible h s) (v : h ≤ 1/4) :
    4*h ≤ s ∨ 1/4+h ≤ s := by
  obtain ⟨m,k,_,p,b⟩ := e
  have w : (0:ℝ) < 2^m := by positivity
  have t : 4*k ≤ 2^m := by
    exact_mod_cast (show 4*k ≤ (2:ℝ)^m by
      linarith only [mul_le_mul_of_nonneg_right v w.le,p])
  rcases corner t with l|l
  · have u : 4*k ≤ (phi m k:ℝ) := by exact_mod_cast l
    left
    apply le_of_mul_le_mul_right _ w
    linarith only [p,b,u]
  have u : (2:ℝ)^m + 4*k ≤ 4*(phi m k:ℝ) := by exact_mod_cast l
  right
  apply le_of_mul_le_mul_right _ w
  linarith only [p,b,u]

lemma Admissible.after (e : Admissible h s) (l : 1/12 ≤ h) (u : h ≤ 1/3) :
    1/4+h ≤ s ∧ 2*h ≤ s := by
  have b := e.small u
  refine ⟨?_,b⟩
  rcases le_total h (1/4) with a|a
  · rcases e.shoulder a with z|z <;> linarith only [l,z]
  linarith only [a,b]

lemma Admissible.before (e : Admissible h s) (u : h ≤ 1/12) : 4*h ≤ s := by
  rcases e.shoulder (by linarith only [u]) with b|b <;> linarith only [b,u]

lemma Admissible.start (e : Admissible h s) (l : 17/60 ≤ h) (u : h ≤ 7/24) :
    h + 8/25 ≤ s := by
  have a := e.quarter (by linarith only [l]) (by linarith only [u])
  have b := a.double (by linarith only [l]) (by linarith only [u])
  have c := b.quarter (by linarith only [l]) (by linarith only [u])
  by_cases r : 32*h-9 ≤ 1/12
  · have z := c.before (by linarith only [r])
    linarith only [z,l]
  have z := (c.after (by linarith only [r]) (by linarith only [u])).1
  linarith only [z,l]

lemma Admissible.right (e : Admissible h s) (l : 11/20 ≤ h) (u : h ≤ 9/16) :
    3/5 ≤ s := by
  have a := e.reflect.double (by linarith only [u]) (by linarith only [l])
  have b := a.reflect.tiny (by linarith only [u])
  linarith only [l,b]

lemma Admissible.center_right (e : Admissible h s) (l : 9/16 ≤ h) (u : h ≤ 17/24) :
    5/8 ≤ s :=
  e.reflect.center (by linarith only [u]) (by linarith only [l])

end Frankl.FinerFC
