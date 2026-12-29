module

public import Frankl.CubeEnergy

/-!
# Edge profiles for cuts of density at most seventeen twenty-fourths
-/

@[expose] public section
namespace Frankl.DenseFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {m k : ℕ}

lemma wide (lo : 2^m ≤ 6*k) (hi : 6*k ≤ 5*2^m) :
    (2:ℤ)^m ≤ 2*phi m k := by
  by_cases b : 3*k ≤ 2*2^m
  · exact plateau lo b
  have s := plateau (show 2^m ≤ 6*(2^m-k) by omega)
    (show 3*(2^m-k) ≤ 2*2^m by omega)
  rwa [reflection (by omega)] at s

lemma middle (lo : 7*2^m ≤ 24*k) (hi : 24*k ≤ 11*2^m) :
    5*(2:ℤ)^m ≤ 8*phi m k := by
  rcases m with _|_|m
  · norm_num at lo hi; omega
  · norm_num at lo hi; omega
  rw [pow_succ,pow_succ] at lo hi ⊢
  have w := wide (show 2^m ≤ 6*(2^m*2-k) by omega)
    (show 6*(2^m*2-k) ≤ 5*2^m by omega)
  rw [climb,← reflection (show k ≤ 2^(m+1) by rw [pow_succ];omega),
    pow_succ (2:ℕ),climb]
  have e : (2:ℤ)^m = (↑(2^m:ℕ) : ℤ) := by norm_cast
  rw [e] at w ⊢
  omega

lemma near_half (lo : 16*k ≥ 7*2^m) (hi : k ≤ 2^m) :
    3*(2:ℤ)^m - 4*k ≤ 2*phi m k ∧ (2:ℤ)^m - k ≤ phi m k := by
  have w := minimum (show 3*(2^m-k) ≤ 2*2^m by omega)
  rw [reflection hi] at w
  have e : (2:ℤ)^m = (↑(2^m:ℕ) : ℤ) := by norm_cast
  rw [e]
  by_cases t : 2^m ≤ 2*k
  · omega
  cases m with
  | zero => norm_num at lo t; omega
  | succ m =>
    rw [pow_succ] at t lo w ⊢
    have l := sixth (show 6*(2^m-k) ≤ 2^m by omega)
    rw [reflection (by omega)] at l
    rw [climb] at w ⊢
    omega

lemma profile_floor (r : Rising V A) :
    phi #V #(V.powerset \ A) ≤ (Frankl.incoming V A:ℤ) := by
  rw [Frankl.incoming_eq_boundary,phi]
  have e := r.complement.edge_bound
  omega

lemma profile_mark (a : A ⊆ V.powerset) (r : Rising V A) :
    (phi #V #(V.powerset \ A):ℝ) ≤ ∑ i ∈ V, mark i A := by
  have h : (phi #V #(V.powerset \ A):ℝ) ≤ (Frankl.incoming V A:ℝ) := by
    exact_mod_cast profile_floor r
  refine h.trans_eq ?_
  rw [Frankl.incoming,sum_comm]
  push_cast
  exact sum_congr rfl fun _ i => edges i a r


lemma counts (a : A ⊆ V.powerset) :
    (#(V.powerset \ A):ℝ) = (2:ℝ)^#V - #A := by
  have e := card_sdiff_add_card_eq_card a
  rw [card_powerset] at e
  apply eq_sub_of_add_eq
  exact_mod_cast e

theorem mark_lines (a : A ⊆ V.powerset) (r : Rising V A)
    (lo : 7*(2:ℝ)^#V ≤ 24*((2:ℝ)^#V - #A)) :
    (16*((2:ℝ)^#V - #A) ≤ 7*(2:ℝ)^#V → 5*(2:ℝ)^#V ≤ 8*∑ i ∈ V, mark i A) ∧
    (7*(2:ℝ)^#V ≤ 16*((2:ℝ)^#V - #A) →
      3*(2:ℝ)^#V - 4*((2:ℝ)^#V - #A) ≤ 2*∑ i ∈ V, mark i A ∧
      (#A:ℝ) ≤ ∑ i ∈ V, mark i A) := by
  have p := profile_mark a r
  rw [← counts a] at lo ⊢
  constructor
  · intro s
    have b : 5*(2:ℝ)^#V ≤ 8*(phi #V #(V.powerset \ A):ℝ) := by
      exact_mod_cast middle (m:=#V) (k:=#(V.powerset \ A)) (by exact_mod_cast lo)
        (by exact_mod_cast (show 24*(#(V.powerset \ A):ℝ) ≤ 11*(2:ℝ)^#V by linarith only [s]))
    linarith only [p,b]
  intro s
  have z := card_le_card (sdiff_subset (s:=V.powerset) (t:=A))
  rw [card_powerset] at z
  obtain ⟨l,b⟩ := near_half (by exact_mod_cast s) z
  have l' : 3*(2:ℝ)^#V-4*#(V.powerset \ A) ≤ 2*(phi #V #(V.powerset \ A):ℝ) := by
    exact_mod_cast l
  have b' : (2:ℝ)^#V-#(V.powerset \ A) ≤ (phi #V #(V.powerset \ A):ℝ) := by
    exact_mod_cast b
  constructor <;> linarith only [l',b',counts a,p]

end Frankl.DenseFC
