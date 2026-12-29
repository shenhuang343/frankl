module

public import Frankl.FibreBias

/-!
# Two large proper rows and the short integer threshold
-/

@[expose] public section
namespace Frankl.SignedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {k m w : ℕ}

lemma excluded (cl : Joined P) (h : Strict P) (i : α) (m : 5 ≤ #P) :
    ∃ X ∈ P, i ∉ X ∧ #P < 2*#(P ∩ X.powerset) := by
  let A := {Y ∈ P | i ∉ Y}
  have c : Joined A := by
    intro Y p W q
    obtain ⟨v,t⟩ := mem_filter.mp p
    obtain ⟨e,b⟩ := mem_filter.mp q
    exact mem_filter.mpr ⟨cl _ v _ e,fun k => (mem_union.mp k).elim t b⟩
  have s : #P < 2*#A := by
    have e : degree P i+#A = #P := card_filter_add_card_filter_not (s:=P) (fun Y => i ∈ Y)
    have u := h i
    omega
  obtain ⟨X,x,u⟩ := top_row c (by omega)
  have t : A ⊆ P ∩ X.powerset := subset_inter (filter_subset ..) u
  exact ⟨X,(mem_filter.mp x).1,(mem_filter.mp x).2,
    s.trans_le (Nat.mul_le_mul_left _ (card_le_card t))⟩

lemma two_omissions (cl : Joined P) (h : Strict P) (m : 5 ≤ #P)
    (b : 4 ≤ k) (t : ∀ X, #P < 2*#(P ∩ X.powerset) → k ≤ #X) :
    4*#P+2*k ≤ (∑ X ∈ P, #X)+14 := by
  have r : Reduces P := fun _ => fails_stop cl h
  obtain ⟨S,v,s⟩ := top_row cl (by omega)
  have n := t S (by rw [inter_eq_left.mpr s];omega)
  obtain ⟨i,a⟩ := card_pos.mp (show 0 < #S by omega)
  obtain ⟨X,x,d,g⟩ := excluded cl h i m
  have w := t X g
  obtain ⟨j,f⟩ := card_pos.mp (show 0 < #X by omega)
  obtain ⟨Y,y,e,l⟩ := excluded cl h j m
  have p : X ∈ P.erase S := mem_erase.mpr ⟨fun u => d (u.symm ▸ a),x⟩
  have q : Y ∈ (P.erase S).erase X := mem_erase.mpr ⟨fun u =>
    e (u.symm ▸ f),mem_erase.mpr ⟨fun u => e (u.symm ▸ mem_powerset.mp (s x) f),y⟩⟩
  have u := slack r s v (by omega)
  unfold excessRows at u
  rw [← add_sum_erase _ _ p,← add_sum_erase _ _ q] at u
  have z := t Y l
  omega

theorem nine_rows (cl : Joined P) (h : Strict P) (m : 9 ≤ #P) :
    4*#P ≤ (∑ X ∈ P, #X)+4 := by
  have r : Reduces P := fun _ => fails_stop cl h
  have t (X : Finset α) (x : #P < 2*#(P ∩ X.powerset)) : 5 ≤ #X := by
    have d := (discrete cl r X).count
    by_contra! z
    rcases (show #X=0 ∨ #X=1 ∨ #X=2 ∨ #X=3 ∨ #X=4 by omega)
      with q|q|q|q|q <;> rw [q] at d <;> norm_num [LevelGap.bounds,nextBounds] at d <;> omega
  have v := two_omissions cl h (by omega) (k:=5) (by decide) t
  omega


lemma price_fifths (p : 0 < m) :
    log ((m:ℝ)^(5*m)*2^(18*m)) = 5*((m:ℝ)*lg m+18/5*m)*log 2 := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  unfold lg
  have u := ln
  field_simp

lemma fifths_integer (p : 0 < m) : (m:ℝ)*lg m+18/5*m < 2*w ↔
    m^(5*m)*2^(18*m) < 2^(10*w) := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  have c : m^(5*m)*2^(18*m) < 2^(10*w) ↔
      (m:ℝ)^(5*m)*2^(18*m) < 2^(10*w) := by norm_cast
  conv_rhs => rw [c,← log_lt_log_iff (by positivity) (by positivity),price_fifths p,log_pow]
  push_cast
  rw [mul_lt_mul_iff_left₀ ln]
  constructor <;> intro u <;> linarith only [u]

lemma from_fifths {k : ℕ} (p : 0 < m) (z : m^(5*m)*2^(18*m) < 2^(10*k)) (s : k ≤ w) :
    (m:ℝ)*lg m+18/5*m < 2*w :=
  (fifths_integer p).mpr (z.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))


set_option exponentiation.threshold 600 in
theorem short (rule : QuarterMean.Rule α) (cl : Joined P) (h : Strict P)
    (a : 5 ≤ #P) (b : #P ≤ 14) :
    (#P:ℝ)*lg #P+18/5*#P < 2*AverageGap.mass P := by
  rw [← CountAll.whole_weight]
  rcases lt_or_ge #P 9 with e|e
  · have z := QuarterMean.exact_bound rule cl h a
    have u {k : ℕ} (y : 2^(4*(k-1)) ≤ #P^(2*#P)*2^(7*#P)) :
        k ≤ ∑ X ∈ P, #X := by
      by_contra! w
      exact (y.trans_lt z).not_ge (Nat.pow_le_pow_right (by decide) (by omega))
    rcases (show #P=5 ∨ #P=6 ∨ #P=7 ∨ #P=8 by omega) with q|q|q|q <;> rw [q]
    · exact from_fifths (k:=15) (by decide) (by decide) (u (by rw [q];decide))
    · exact from_fifths (k:=19) (by decide) (by decide) (u (by rw [q];decide))
    · exact from_fifths (k:=23) (by decide) (by decide) (u (by rw [q];decide))
    exact from_fifths (k:=27) (by decide) (by decide) (u (by rw [q];decide))
  have t := nine_rows cl h e
  rcases (show #P=9 ∨ #P=10 ∨ #P=11 ∨ #P=12 ∨ #P=13 ∨ #P=14 by omega) with
    q|q|q|q|q|q <;> rw [q]
  · exact from_fifths (k:=32) (by decide) (by decide) (by omega)
  · exact from_fifths (k:=36) (by decide) (by decide) (by omega)
  · exact from_fifths (k:=40) (by decide) (by decide) (by omega)
  · exact from_fifths (k:=44) (by decide) (by decide) (by omega)
  · exact from_fifths (k:=48) (by decide) (by decide) (by omega)
  exact from_fifths (k:=52) (by decide) (by decide) (by omega)


end Frankl.SignedGap
