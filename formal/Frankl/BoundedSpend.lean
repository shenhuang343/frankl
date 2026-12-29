module

public import Frankl.CutSlabs

/-!
# Uniformly bounded integer certificates after partial deletion
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {c : Finset α → Finset α} {W : Finset α → α → Finset α}
  {r a t : ℕ} {q : ℝ}

def Common (q : ℝ) (r : ℕ) :=
  1 ≤ q ∧ (∃ m : ℤ, q=m) ∧ ∀ j : ℕ, 0 < j → j ≤ r → ∃ m : ℤ, q/den j=m

lemma common_exists (r : ℕ) : ∃ q, Common q r := by
  let v (s : ℕ) := 2^s-1
  let q := (v r).factorial
  have e (s : ℕ) : den s = (v s : ℝ) := by
    rw [den,show v s=2^s-1 from rfl,Nat.cast_sub (one_le_pow₀ (by decide))]
    push_cast
    rfl
  refine ⟨q,by exact_mod_cast Nat.factorial_pos _,⟨q,by simp⟩,fun j x l => ?_⟩
  have m : v j ≤ v r := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) l) 1
  have p := den_pos x
  rw [e] at p ⊢
  obtain ⟨n,u⟩ := Nat.dvd_factorial (show 0 < v j by exact_mod_cast p) m
  refine ⟨n,?_⟩
  rw [div_eq_iff p.ne',mul_comm]
  unfold q
  exact_mod_cast u

noncomputable def contribution (c : Finset α → Finset α) (W : Finset α → α → Finset α)
    (X : Finset α) (i j : α) := if i ∈ c X then FactorCosts.toll (W X i) j else 0

lemma ValidSets.prices (h : ValidSets H c W) (p : H ⊆ V.powerset)
    (y : α → ℝ) (i : α) :
    (∑ X ∈ H, applyTo V (contribution c W X) y i) = spend H c W y i := by
  rw [spend,sum_filter]
  refine sum_congr rfl (fun X x => ?_)
  by_cases k : i ∈ c X
  · rw [ite_eq_left k,← toll_sum (((h X x).2.2 i k).1.trans
      ((erase_subset ..).trans ((h X x).1.trans (mem_powerset.mp (p x)))))]
    exact sum_congr rfl fun j _ => by rw [contribution,ite_eq_left k,mul_comm]
  simp [applyTo,contribution,k]

lemma ValidSets.pieces (h : ValidSets H c W) (v : Uniform H r) (u : Common q r)
    (V : Finset α) : Pieces V H (contribution c W) (den r) q := by
  intro X x i _ j _
  rw [contribution]
  by_cases g : i ∈ c X
  · rw [ite_eq_left g,FactorCosts.toll]
    obtain ⟨l,a⟩ := (h X x).2.2 i g
    by_cases b : j ∈ W X i
    · rw [ite_eq_left b]
      have m := card_le_card (l.trans (erase_subset_erase i (h X x).1))
      rw [card_erase_of_mem ((h X x).1 g),v X x,Nat.add_sub_cancel] at m
      have p := card_pos.mpr a
      have d := den_pos p
      change (∃ m : ℤ, q*(1/den #(W X i))=m) ∧ 0 ≤ 1/den #(W X i) ∧
        (0 < 1/den #(W X i) → 1 ≤ den r*(1/den #(W X i)))
      rw [mul_one_div,mul_one_div,one_le_div d]
      exact ⟨u.2.2 _ p m,by positivity,fun _ => den_mono m⟩
    rw [ite_eq_right b]
    exact ⟨⟨0,by simp⟩,le_rfl,fun x => (lt_irrefl _ x).elim⟩
  rw [ite_eq_right g]
  exact ⟨⟨0,by simp⟩,le_rfl,fun x => (lt_irrefl _ x).elim⟩



noncomputable def ceiling (r a t : ℕ) (q : ℝ) :=
  multiplier q (den r) (a*t) * ((↑(a*t : ℕ):ℝ)+1) * den r ^ ((r+1)*a)

def RestrictedWitness (V : Finset α) (F : CubeFamily α) (B : ℝ) :=
  ∃ c W, ValidSets F c W ∧ ∃ w : α → ℕ, ∀ i ∈ V, 0 < w i ∧
    (w i:ℝ) ≤ B ∧ spend F c W (fun j => w j) i < w i

theorem compress_bounded (p : P ⊆ V.powerset) (v : Uniform P r) (h : 2 ≤ r)
    (g : V.Nonempty) (l : SimpleLinks V P) (f : ¬FC V P)
    (u : Common q r) (z : 0 < a) (e : a ≤ 2^t) :
    ∃ F ⊆ P, a*(#P-#F) ≤ #P+2* #V ∧ RestrictedWitness V F (ceiling r a t q) := by
  obtain ⟨E,w,b,c,W,y,o,d,s⟩ := compress p v h g l f z
  have K := o.pieces (fun X x => v X (w x)) u V
  have L := K.rows u.1 u.2.1 (den_gt h).le d (fun i x => by
    rw [aggregate_sum,o.prices (w.trans p)]
    exact s i x)
  obtain ⟨F,t',m,wt,ww⟩ := K.integral L z e
  have C : ValidSets F c W := fun X x => o X (t' x)
  refine ⟨F,t'.trans w,?_,c,W,C,wt,fun i x => ⟨(ww i x).1,(ww i x).2.1,?_⟩⟩
  · have y := card_le_card w
    have y' := card_le_card t'
    rw [show #P-#F=(#P-#E)+(#E-#F) by omega,Nat.mul_add]
    exact Nat.add_le_add b m
  rw [← C.prices (t'.trans (w.trans p))]
  exact (ww i x).2.2


end Frankl.FiniteThreshold
