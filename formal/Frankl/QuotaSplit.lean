module

public import Frankl.CentralEntries

/-!
# Splitting a rectangle with prescribed integral margins
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

lemma distribute {n : ℕ} (hn : 0 < n) (b : ℕ) :
    ∃ y : Fin n → ℕ, (∑ i, y i) = b ∧
      ∀ i, (∀ m, n*m ≤ b → m ≤ y i) ∧ (∀ m, b ≤ n*m → y i ≤ m) := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (show b%n ≤ #(univ : Finset (Fin n)) by simpa using (Nat.mod_lt b hn).le)
  refine ⟨fun i => b/n + if i ∈ s then 1 else 0,?_,?_⟩
  · simp [sum_add_distrib,hs,Nat.div_add_mod]
  intro i
  constructor
  · intro m hm
    have a := (Nat.le_div_iff_mul_le hn).mpr (show m*n ≤ b by rwa [mul_comm])
    exact a.trans (Nat.le_add_right ..)
  intro m hm
  have h := Nat.div_add_mod b n
  by_cases a : i ∈ s
  · simp only [a,ite_true]
    have l : 0 < b%n := hs ▸ card_pos.mpr ⟨i,a⟩
    exact Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left (show n*(b/n) < n*m by omega))
  simp only [a,ite_false,add_zero]
  exact Nat.le_of_mul_le_mul_left (show n*(b/n) ≤ n*m by omega) hn

def Margins (C : Cell → ℕ) (d t w : ℕ) : Prop :=
  (∑ i, C i)=d ∧ C (true,false)+C (true,true)=t ∧ C (false,true)+C (true,true)=w

lemma split_one {d t w y : ℕ} (a : t+y ≤ d) (b : y ≤ w) (c : w ≤ t+y) :
    Margins (block (d-(t+y)) y (t+y-w) (w-y)) d t w := by
  unfold Margins
  rw [four_sum]
  dsimp only [block]
  omega

variable {n d t w : ℕ} {C D : Cell → ℕ}

lemma Margins.unique (p : Margins C d t w) (q : Margins D d t w)
    (h : C (false,true) = D (false,true)) : C = D := by
  unfold Margins at p q
  rw [four_sum] at p q
  funext ⟨i,j⟩
  cases i <;> cases j <;> omega

lemma Margins.aggregate {x : Fin n → Cell → ℕ} (p : ∀ i, Margins (x i) d t w) :
    Margins (fun c => ∑ i, x i c) (n*d) (n*t) (n*w) := by
  unfold Margins
  rw [sum_comm,← sum_add_distrib,← sum_add_distrib]
  exact ⟨by simp [fun i => (p i).1],by simp [fun i => (p i).2.1],
    by simp [fun i => (p i).2.2]⟩

lemma Margins.split (p : Margins C (n*d) (n*t) (n*w)) (z : 0 < n) :
    ∃ x : Fin n → Cell → ℕ, (∀ i, Margins (x i) d t w) ∧ ∀ c, ∑ i, x i c = C c := by
  obtain ⟨y,s,g⟩ := distribute z (C (false,true))
  let x (i : Fin n) := block (d-(t+y i)) (y i) (t+y i-w) (w-y i)
  have q := p
  unfold Margins at q
  rw [four_sum] at q
  have h : ∀ i, Margins (x i) d t w := by
    intro i
    apply split_one
    · have m : t ≤ d := Nat.le_of_mul_le_mul_left (by omega) z
      have v := (g i).2 (d-t) (by rw [Nat.mul_sub];omega)
      omega
    · exact (g i).2 w (by omega)
    have v := (g i).1 (w-t) (by rw [Nat.mul_sub];omega)
    omega
  exact ⟨x,h,fun c => congrFun ((Margins.aggregate h).unique p s) c⟩

end Frankl.FourLevels
