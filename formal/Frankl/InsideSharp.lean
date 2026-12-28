module

public import Frankl.FreshBlock

/-!
# Exact supremum of the weighted count at any row cutoff
-/

@[expose] public section
namespace Frankl.FullRows
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation Avoidance

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma propagate_count {q z a b N M : ℕ} (c : M = 2*q*N)
    (s : 3*b+N = 3*q*a+q*N) (w : q*z*N ≤ 3*q*z*a+(q+z)*N) :
    q*(z*2)*M ≤ 3*q*(z*2)*b+(q+z*2)*M := by
  rw [c]
  nlinarith only [Nat.mul_le_mul_left (2*q) w,congrArg (fun k => 2*q*z*k) s]

theorem iteration (u t k : ℕ) : ∃ r D, u ≤ r ∧ Good (range r) D ∧
    5*#(inside (range r) D) ≤ 2^r ∧
    4^t*2^k*2^r ≤ 3*4^t*2^k*#D+(4^t+2^k)*2^r := by
  induction k with
  | zero =>
    have g : Good (range u) ∅ := ⟨empty_subset _, by simp [LocalWeights.Joined],
      reduce_empty, by simp⟩
    refine ⟨u,∅,le_rfl,g,?_,?_⟩
    · rw [complete (empty_high _)]
      simp
    simp only [pow_zero,mul_one,card_empty,mul_zero,zero_add]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  | succ k ih =>
    obtain ⟨r,D,v,p,l,h⟩ := ih
    obtain ⟨n,P,q,g,c,f,e⟩ := advance p l t
    rw [pow_succ]
    exact ⟨n,P,v.trans q,g,e,propagate_count c f h⟩

lemma diagonal {q z a N : ℕ} (p : 0 < q) (e : z ≤ q)
    (d : q*z*N ≤ 3*q*z*a+(q+z)*N) : z*N ≤ 3*z*a+2*N := by
  apply le_of_mul_le_mul_left _ p
  nlinarith only [d,Nat.mul_le_mul_right N e]

lemma many {z a N m : ℕ} (l : 6*m ≤ N) (q : 4 ≤ z)
    (w : z*N ≤ 3*z*a+2*N) : m ≤ a := by
  by_contra! p
  have t : 6*a < N := by omega
  nlinarith only [w,Nat.mul_lt_mul_of_pos_left t (show 0 < z by omega),Nat.mul_le_mul_right N q]

lemma close {z a x N : ℝ} (p : 0 < N) (q : 0 < z)
    (u : 5*x ≤ N) (w : z*N ≤ 3*z*a+2*N) :
    7/15-2/z < (2*a-x)/N := by
  have h : 7/15-2/z = (7*z-30)/(15*z) := by field_simp;ring
  rw [h,div_lt_div_iff₀ (by positivity) p]
  nlinarith only [w,p,mul_le_mul_of_nonneg_left u q.le]

def values (m : ℕ) : Set ℝ :=
  {y | ∃ (V : Finset ℕ) (P : CubeFamily ℕ), 3 ≤ #V ∧ m ≤ #P ∧ P ⊆ V.powerset ∧
    Joined P ∧ Reduces P ∧ y = (2*(#P:ℝ)-#(inside V P))/2^#V}

theorem near (m : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∃ y ∈ values m, 7/15-ε < y := by
  obtain ⟨k,h⟩ := exists_nat_gt (2/ε+4)
  have t : 4 ≤ k := by
    exact_mod_cast (show (4:ℝ) ≤ k by linarith only [h,show 0 < (2:ℝ)/ε by positivity])
  obtain ⟨r,D,v,p,l,s⟩ := iteration (6*m+3) k k
  have d := diagonal (by positivity) (Nat.pow_le_pow_left (show 2 ≤ 4 by decide) k) s
  have q : k < 2^k := Nat.lt_two_pow_self
  have u : r < 2^r := Nat.lt_two_pow_self
  have w : m ≤ #D := many (by omega) (by omega) d
  refine ⟨_,⟨range r,D,by rw [card_range];omega,w,p.fit,p.closed,p.pass,rfl⟩,?_⟩
  rw [card_range]
  have i : 2/ε < (2:ℝ)^k := by
    linarith only [h,show (k:ℝ) < 2^k by exact_mod_cast q]
  have j := (div_lt_iff₀ e).mp i
  have b : 2/(2:ℝ)^k < ε := (div_lt_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  exact (sub_lt_sub_left b _).trans (close (by positivity) (by positivity)
    (by exact_mod_cast l) (by exact_mod_cast d))

theorem supremum (m : ℕ) : IsLUB (values m) (7/15) := by
  constructor
  · rintro _ ⟨V,P,n,_,p,c,r,rfl⟩
    have v := (bound c r p n).main
    have t : 30*(#P:ℝ) ≤ 7*2^#V+15*#(inside V P) := by exact_mod_cast v
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [t])
  intro b h
  by_contra! d
  obtain ⟨y,t,v⟩ := near m (sub_pos.mpr d)
  linarith only [h t,v]

theorem sharp (m : ℕ) : sSup (values m) = 7/15 := (supremum m).sSup_eq

end Frankl.FullRows
