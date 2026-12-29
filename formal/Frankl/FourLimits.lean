module

public import Frankl.FirstCorner

/-!
# Limit densities with equality in the fourth supporting line
-/

@[expose] public section
namespace Frankl.SharpGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean DenseLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- Approximation on arbitrarily large finite families, in normalized units. -/
def Approaches (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ m : ℕ,
    ∃ (V : Finset ℕ) (P : CubeFamily ℕ), P ⊆ V.powerset ∧ Joined P ∧ Reduces P ∧
      6 ≤ #V ∧ m ≤ #P ∧
      (x-ε)*2^#V < #P ∧ (#P:ℝ) < (x+ε)*2^#V ∧
      (2/3-ε)*2^#V < ((#V:ℝ)+4)*#P-2*AverageGap.mass P

variable {x : ℝ} {i : ℕ}

lemma Approaches.le (h : Approaches x) : x ≤ 1/3 := by
  by_contra! e
  obtain ⟨V,P,a,c,r,s,_,l,_,_⟩ := h _ (sub_pos.mpr e) 0
  have d := (four c r V (by omega)).1
  rw [inter_eq_left.mpr a] at d
  linarith only [l,d]

lemma Approaches.ge (h : Approaches x) : 5/16 ≤ x := by
  by_contra! e
  let δ := min ((5/16-x)/2) (1/30)
  obtain ⟨V,P,a,c,r,s,_,_,u,t⟩ :=
    h δ (lt_min (by linarith only [e]) (by norm_num)) 0
  have g := mul_le_mul_of_nonneg_right (show δ ≤ (5/16-x)/2 from min_le_left ..)
    (show (0:ℝ) ≤ 2^#V by positivity)
  have q := mul_le_mul_of_nonneg_right (show δ ≤ 1/30 from min_le_right ..)
    (show (0:ℝ) ≤ 2^#V by positivity)
  rcases outset c r a s with z|z
  · linarith only [z,t,q]
  linarith only [u,t,z,g]

lemma Approaches.skip (h : Approaches x) (l : density i < x) : density (i+1) ≤ x := by
  by_contra! e
  let δ := min ((x-density i)/2) ((density (i+1)-x)/2)
  obtain ⟨V,P,a,c,r,s,_,p,u,t⟩ :=
    h δ (lt_min (by linarith only [l]) (by linarith only [e])) 0
  have g := mul_le_mul_of_nonneg_right (show δ ≤ (x-density i)/2 from min_le_left ..)
    (show (0:ℝ) ≤ 2^#V by positivity)
  have q := mul_le_mul_of_nonneg_right (show δ ≤ (density (i+1)-x)/2 from min_le_right ..)
    (show (0:ℝ) ≤ 2^#V by positivity)
  have z := loss c r a s i
  dsimp only at z
  rw [add_min,min_lt_iff] at z
  rcases z with z|z
  · linarith only [z,t,p,g,mul_lt_mul_of_pos_right l (show 0 < (2:ℝ)^#V by positivity)]
  linarith only [z,t,u,q]



lemma close_to_third (u : x < 1/3) : ∃ i, x < density i := by
  have p : 0 < 16-48*x := by linarith only [u]
  obtain ⟨k,h⟩ := exists_nat_gt (1/(16-48*x))
  have a : (k:ℝ) < 2^(2*k) := by
    exact_mod_cast ((Nat.lt_two_pow_self (n:=k)).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ 2*k)))
  have e : 1/(2:ℝ)^(2*k) < 16-48*x :=
    (div_lt_iff₀ (by positivity)).mpr (by
      rw [mul_comm]
      exact (div_lt_iff₀ p).mp (h.trans a))
  exact ⟨k,by unfold density;linarith only [e]⟩

lemma Approaches.list (h : Approaches x) :
    x = 1/3 ∨ ∃ i, x = density i := by
  by_cases q : ∃ i, x = density i
  · exact Or.inr q
  push Not at q
  left
  refine le_antisymm h.le ?_
  by_contra! u
  have f (k : ℕ) : density k ≤ x := by
    induction k with
    | zero => rw [density_first]; exact h.ge
    | succ j ih => exact h.skip (lt_of_le_of_ne ih (Ne.symm (q j)))
  obtain ⟨i,e⟩ := close_to_third u
  exact e.not_ge (f i)

lemma approach_choice {ε : ℝ} (e : 0 < ε) (h : x = 1/3 ∨ ∃ i, x = density i) :
    ∃ k, x-ε < density k ∧ density k < x+ε := by
  rcases h with rfl|⟨k,rfl⟩
  · obtain ⟨i,p⟩ := close_to_third (show (1:ℝ)/3-ε < 1/3 by linarith only [e])
    exact ⟨i,p,by linarith only [(interval i).2,e]⟩
  exact ⟨k,by linarith only [e],by linarith only [e]⟩

lemma contact {m w ε : ℝ} {s : ℕ} (p : 0 < m)
    (d : m = density i*2^s) (e : 0 < ε)
    (g : w/m-lg m/2 < shape (1/density i)+ε) :
    (2/3-ε)*2^s < ((s:ℝ)+4)*m-2*w := by
  have q : (2:ℝ)^s/m = 1/density i := by
    have u : 0 < density i := by linarith only [(interval i).1]
    rw [d]
    field_simp
  rw [← q,shape,log_width _ p] at g
  have l : 3*m ≤ 2^s := by
    linarith only [d,mul_lt_mul_of_pos_right (interval i).2 (show (0:ℝ) < 2^s by positivity)]
  field_simp at g
  linarith only [g,mul_le_mul_of_nonneg_left l e.le,mul_pos e p]



theorem classification (x : ℝ) :
    Approaches x ↔ x = 1/3 ∨ ∃ k : ℕ, x = (16-1/2^(2*k))/48 := by
  refine ⟨Approaches.list,?_⟩
  intro h ε e m
  obtain ⟨k,a,b⟩ := approach_choice e h
  obtain ⟨V,P,g,_,l,d,_,u⟩ := near k (m+10) e
  have p : 0 < (#P:ℝ) := by exact_mod_cast (show 0 < #P by omega)
  have z : (0:ℝ) < 2^#V := by positivity
  have f := counts g.closed g.pass V
    (by rw [inter_eq_left.mpr g.fit];omega)
  refine ⟨V,P,g.fit,g.closed,g.pass,f,by omega,?_,?_,contact p d e u⟩
  · rw [d]
    exact mul_lt_mul_of_pos_right a z
  rw [d]
  exact mul_lt_mul_of_pos_right b z


end Frankl.SharpGap
