module

public import Frankl.MissingRows

/-!
# Telescoping estimates down to two adjacent dimensions
-/

@[expose] public section
namespace Frankl.SignedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {k : ℕ} {d D x L r z a m : ℝ}

noncomputable def gap (P : CubeFamily α) : ℝ :=
  2*AverageGap.mass P-(#P:ℝ)*lg #P

/-- A lower bound on the change at one split. The argument L is
a lower bound for the reciprocal density before splitting. -/
def Rate (α : Type*) [DecidableEq α] (L r z : ℝ) : Prop :=
  ∀ {V : Finset α} {A B : CubeFamily α}, A ⊆ V.powerset → B ⊆ V.powerset →
    Stable A B → 3*#(cone V B) ≤ 2^#V → Controls V A B →
    L*((#A:ℝ)+#B) ≤ 2*2^#V →
    ((#A:ℝ)+#B)*lg (#A+#B)-#A*lg #A+r*#B-z*#A ≤ 2*(AverageGap.mass B+#B)

lemma Rate.mono (e : Rate α L r z) (h : L ≤ d) : Rate α d r z := by
  intro V A B a b j s c u
  exact e a b j s c ((mul_le_mul_of_nonneg_right h (by positivity)).trans u)

lemma select (cl : Joined P) (red : Reduces P) (e : Rate α L r z)
    (s : 1 ≤ #V) (w : L*(#(P ∩ V.powerset):ℝ) ≤ 2^#V) :
    ∃ U : Finset α, #U+1 = #V ∧
      gap (P ∩ U.powerset)+r*(#(P ∩ V.powerset)-(#(P ∩ U.powerset):ℝ))
        -z*#(P ∩ U.powerset) ≤ gap (P ∩ V.powerset) := by
  obtain ⟨i,h,b,j⟩ := minimum red (card_pos.mp s : V.Nonempty)
  refine ⟨V.erase i,card_erase_add_one h,?_⟩
  have t := stack_identity P (notMem_erase i V)
  rw [insert_erase h] at t
  have a : P ∩ (V.erase i).powerset ⊆ (V.erase i).powerset := inter_subset_right
  have p : face₁ i (V.erase i) P ⊆ (V.erase i).powerset := filter_subset ..
  unfold gap
  rw [t,stack_size (notMem_erase i V) a p,Nat.cast_add] at w ⊢
  rw [← card_erase_add_one h,pow_succ,mul_comm _ 2] at w
  rw [mass_stack (notMem_erase i V) a p]
  linarith only [e a p (stable_face cl i _) b.le j w]

theorem descend (cl : Joined P) (red : Reduces P) (e : Rate α L r 0)
    (p : 0 ≤ L) (V : Finset α) (s : k ≤ #V) (w : L*(#P:ℝ) ≤ 2^(k+1)) :
    ∃ U : Finset α, #U=k ∧
      gap (P ∩ U.powerset)+r*(#(P ∩ V.powerset)-(#(P ∩ U.powerset):ℝ)) ≤
        gap (P ∩ V.powerset) := by
  rcases s.eq_or_lt with y|y
  · exact ⟨V,y.symm,by simp⟩
  have d : (#(P ∩ V.powerset):ℝ) ≤ #P := by exact_mod_cast card_le_card inter_subset_left
  have b := (mul_le_mul_of_nonneg_left d p).trans
    (w.trans (pow_le_pow_right₀ (by norm_num) y))
  obtain ⟨X,t,g⟩ := select cl red e (by omega) b
  obtain ⟨U,u,z⟩ := descend cl red e p X (by omega) w
  exact ⟨U,u,by linarith only [z,g]⟩
termination_by #V
decreasing_by omega

omit [DecidableEq α] in
lemma row_scale (p : 0 < #P) : ∃ k : ℕ, 3*(#P:ℝ) ≤ 2^k ∧ (2:ℝ)^k ≤ 6*#P := by
  let j := Nat.log 2 (3*#P)
  have u : 2^j ≤ 3*#P := Nat.pow_log_le_self _ (by omega)
  have v : 3*#P < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨j+1,by exact_mod_cast v.le,?_⟩
  rw [pow_succ]
  exact_mod_cast (show 2^j*2 ≤ 6*#P by omega)



lemma many_points (rule : QuarterMean.Rule α) (cl : Joined P) (h : Strict P)
    (a : P ⊆ V.powerset) (m : 5 ≤ #P) (d : (2:ℝ)^k ≤ 6*#P) : k+1 ≤ #V := by
  have t := max_trace h V
  have f (X : Finset α) (x : X ∈ P) : (#(X ∩ V):ℝ) = #X := by
    rw [inter_eq_left.mpr (mem_powerset.mp (a x))]
  rw [sum_congr rfl f] at t
  have z := QuarterMean.strict_total rule cl h m
  unfold AverageGap.mass at z
  have p : 0 < (#P:ℝ) := by exact_mod_cast (show 0 < #P by omega)
  have u : lg (2^k/(#P:ℝ)) ≤ lg 6 :=
    div_le_div_of_nonneg_right (log_le_log (by positivity) ((div_le_iff₀ p).mpr d)) ln.le
  rw [log_width _ p] at u
  by_contra! e
  have r : (#V:ℝ) ≤ k := by exact_mod_cast (show #V ≤ k by omega)
  linarith only [z,t,mul_le_mul_of_nonneg_right
    (show (#V:ℝ)-lg #P ≤ 1+317/200 by linarith only [r,u,price_six]) p.le,p]


end Frankl.SignedGap
