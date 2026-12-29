module

public import Frankl.CentralValidity
public import Frankl.ShiftCapacity

/-!
# The divisibility case and the exact upper bound for seven-element sets
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {r : ℕ}

lemma split_parameters (z : 6 ≤ r) (d : (r+1)*r ∣ 2*(2^r-1)) :
    ∃ b u : ℕ, 1 ≤ b ∧ 1 ≤ u ∧
      r = 2*(2*b+1) ∧ 2^r-1 = (r+1)*(2*b+1)*(2*u+1) := by
  obtain ⟨t,e⟩ := d
  have a : ¬2 ∣ r+1 := by
    rintro ⟨i,w⟩
    rw [w,show 2*i*r*t=2*(r*(i*t)) by ring] at e
    exact Critical.nonzero_residue (by omega : 2 ≤ r) ⟨i*t,by omega⟩
  have c : ¬2 ∣ t := by
    rintro ⟨i,w⟩
    rw [w,show (r+1)*r*(2*i)=2*(r*((r+1)*i)) by ring] at e
    exact Critical.nonzero_residue (by omega : 2 ≤ r) ⟨(r+1)*i,by omega⟩
  let h := r/2
  let u := t/2
  have hr : r = 2*h := by dsimp [h];omega
  have tu : t = 2*u+1 := by dsimp [u];omega
  have m : 2^r-1=(r+1)*h*t := by
    have v : (r+1)*r*t=2*((r+1)*h*t) := by rw [hr];ring
    omega
  have l : ¬2 ∣ h := by
    rintro ⟨i,w⟩
    have p : 2 ∣ 2^r := dvd_pow_self 2 (by omega)
    have f : 2 ∣ 2^r-1 := by rw [m,w];exact ⟨(r+1)*i*t,by ring⟩
    have g : 1 ≤ 2^r := Nat.one_le_two_pow
    omega
  have j : 1 ≤ u := by
    have m' : 2^r-1=r*((r+1)*u+h)+h := by rw [m,tu,hr];ring
    have b := larger (by omega : 5 ≤ r) (by omega : h < r) m'
    by_contra! k
    rw [show u=0 by omega,mul_zero] at b
    omega
  exact ⟨h/2,u,by omega,j,by omega,by rw [m,tu,show 2*(h/2)+1=h by omega]⟩

noncomputable def central (b u : ℕ) : Index := ⟨2*b+1,u⟩

lemma choices (z : 6 ≤ r) (d : (r+1)*r ∣ 2*(2^r-1)) :
    ∃ b u : ℕ, 1 ≤ b ∧ 1 ≤ u ∧ Good (central b u) ∧
      (central b u).k = (r+1:ℝ) ∧ (central b u).D = den r := by
  obtain ⟨b,u,h,j,e,g⟩ := split_parameters z d
  have k : (central b u).k = (r+1:ℝ) := by
    dsimp only [central,Index.k]
    rw [e];push_cast;ring
  refine ⟨b,u,h,j,⟨?_,?_,⟨b,u,rfl,rfl⟩⟩,k,?_⟩
  · dsimp only [central]
    linarith only [show (1:ℝ) ≤ b by exact_mod_cast h]
  · dsimp only [central];exact_mod_cast j
  rw [Index.D,k]
  have i := congrArg Nat.cast (α:=ℕ) (β:=ℝ) g
  rw [Nat.cast_sub Nat.one_le_two_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at i
  push_cast at i
  dsimp only [Index.A,central,den]
  linarith only [i]

theorem divisible_complete (v : V.Nonempty) (p : P ⊆ V.powerset) (l : SimpleLinks V P)
    (f : Uniform P r) (z : 6 ≤ r) (d : (r+1)*r ∣ 2*(2^r-1))
    (m : #V*cutValue (r+1:ℝ) (den r) ≤ #P*(r+1:ℝ)) : FC V P := by
  obtain ⟨b,u,_,_,w,g,y⟩ := choices z d
  refine w.sufficient (a:=(r+1)*u+(2*b+1)) (h:=2*b+1) v p l f g ?_ ?_ y m
  · rw [Index.a,g];dsimp only [central];push_cast;rfl
  dsimp only [central];push_cast;rfl

theorem seven (v : V.Nonempty) (p : P ⊆ V.powerset) (l : SimpleLinks V P)
    (f : Uniform P 6) (m : 13575* #V ≤ 9068* #P) : FC V P := by
  refine divisible_complete v p l f (by decide) (by decide) ?_
  have h : 13575*(#V:ℝ) ≤ 9068*(#P:ℝ) := by exact_mod_cast m
  norm_num [cutValue,den]
  linarith only [h]

end Frankl.FourLevels
