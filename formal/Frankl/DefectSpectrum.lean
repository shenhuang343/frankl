module

public import Frankl.MeanConcentration

/-!
# The density of a near minimizer is close to a dyadic multiple of five sixteenths
-/

@[expose] public section
namespace Frankl.MeanStability
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def level (k : ℕ) : ℝ := (5/16)/2^k

lemma origin : level 0 = 5/16 := by norm_num [level]

lemma half (k : ℕ) : level (k+1) = level k/2 := by
  rw [level,level,pow_succ,← div_div]

lemma antitone_level : Antitone level := by
  intro i j h
  unfold level
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by norm_num) h)

theorem near_density (s : Data α) (cl : Joined P) (r : Reduces P) (p : P ⊆ V.powerset)
    (m : 10 ≤ #P) :
    ∃ k : ℕ, k ≤ #V ∧ |(#P:ℝ)-level k*2^#V| <
      12000*#P*(ClassAverage.gap P-DenseLimit.target/2) := by
  obtain ⟨U,u,t⟩ := stability s cl r p m
  dsimp only at t
  have q := card_le_card u
  have d : level (#V-#U)*2^#V = 5/16*2^#U := by
    unfold level
    rw [show (2:ℝ)^#V=2^#U*2^(#V-#U) by rw [← pow_add,Nat.add_sub_of_le q]]
    field_simp
  have a : (#(P ∩ U.powerset):ℝ) ≤ #P := by exact_mod_cast card_le_card inter_subset_left
  refine ⟨#V-#U,by omega,?_⟩
  rw [d]
  have v := le_abs_self ((#(P ∩ U.powerset):ℝ)-5/16*2^#U)
  have z := neg_le_abs ((#(P ∩ U.powerset):ℝ)-5/16*2^#U)
  exact abs_lt.mpr ⟨by linarith only [t,z,a],by linarith only [t,v]⟩

def Clusters (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ m : ℕ,
    ∃ (V : Finset ℕ) (P : CubeFamily ℕ), P ⊆ V.powerset ∧ Joined P ∧ Reduces P ∧
      m ≤ #P ∧ (x-ε)*2^#V < #P ∧ (#P:ℝ) < (x+ε)*2^#V ∧
      ClassAverage.gap P < DenseLimit.target/2+ε

variable {x ε : ℝ}

lemma Clusters.approx (h : Clusters x) (s : Data ℕ) (e : 0 < ε) :
    ∃ k, x-ε < level k ∧ level k < x+ε := by
  obtain ⟨V,P,p,c,r,m,l,u,t⟩ := h (ε/12001) (by positivity) 10
  obtain ⟨k,_,b⟩ := near_density s c r p m
  have a : (#P:ℝ) ≤ 2^#V := by exact_mod_cast (card_le_card p).trans (card_powerset V).le
  have v := mul_le_mul_of_nonneg_right t.le (show 0 ≤ (#P:ℝ) by positivity)
  have d := mul_le_mul_of_nonneg_left a e.le
  have g : 0 < (2:ℝ)^#V := by positivity
  obtain ⟨i,j⟩ := abs_lt.mp b
  exact ⟨k,lt_of_mul_lt_mul_right (by linarith only [l,j,v,d]) g.le,
    lt_of_mul_lt_mul_right (by linarith only [u,i,v,d]) g.le⟩



lemma small_level (e : 0 < ε) : ∃ k, level k < ε := by
  obtain ⟨k,h⟩ := exists_nat_gt ((5/16)/ε)
  have v : (k:ℝ) < 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k))
  refine ⟨k,(div_lt_iff₀ (by positivity : 0 < (2:ℝ)^k)).mpr ?_⟩
  rw [mul_comm]
  exact (div_lt_iff₀ e).mp (h.trans v)

theorem Clusters.list (h : Clusters x) (s : Data ℕ) :
    x=0 ∨ ∃ k, x=level k := by
  by_cases f : ∃ k, x=level k
  · exact Or.inr f
  push Not at f
  left
  apply le_antisymm
  · by_contra! p
    have g (i : ℕ) : x ≤ level i := by
      induction i with
      | zero =>
        by_contra! q
        obtain ⟨k,a,_⟩ := h.approx s (sub_pos.mpr q)
        linarith only [a,antitone_level (Nat.zero_le k)]
      | succ i ih =>
        by_contra! q
        have z := lt_of_le_of_ne ih (f i)
        obtain ⟨k,a,b⟩ := h.approx s (lt_min (sub_pos.mpr q) (sub_pos.mpr z))
        rcases le_or_gt k i with l|l
        · linarith only [b,min_le_right (x-level (i+1)) (level i-x),antitone_level l]
        linarith only [a,min_le_left (x-level (i+1)) (level i-x),
          antitone_level (show i+1 ≤ k from l)]
    obtain ⟨i,t⟩ := small_level p
    exact t.not_ge (g i)
  by_contra! t
  obtain ⟨k,_,b⟩ := h.approx s (neg_pos.mpr t)
  exact (show 0 < level k by unfold level;positivity).not_ge
    (by linarith only [b])


end Frankl.MeanStability
