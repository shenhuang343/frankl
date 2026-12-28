module

public import Frankl.GeneratorMean

/-!
# Induction for the improved mean size criterion
-/

@[expose] public section
namespace Frankl.ClassAverage
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents EdgeStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def gain := 2*lg 3 - 2

noncomputable def correction := 13-15*lg 3/2

noncomputable def target (m : ℝ) := m*lg m/2 + gain*m + correction

theorem ranges : 7/6 ≤ gain ∧ gain ≤ 6/5 ∧ 1 ≤ correction ∧ correction ≤ 9/8 := by
  unfold gain correction
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [precise.1,precise.2]

lemma face_step (a : A ⊆ V.powerset) (p : P ⊆ V.powerset) (h : Stable A P)
    (pos : 0 < #P) (small : 3*#(cone V P) ≤ 2^#V) :
    (((#A:ℝ)+#P)*lg (#A+#P)-#A*lg #A)/2+gain*#P ≤ mass P+#P := by
  let q := max #A (3*#P)
  have h₁ : #A ≤ q := le_max_left ..
  have h₂ : 3*#P ≤ q := le_max_right ..
  have s : q*#(cone V P) ≤ #P*2^#V := by
    unfold q
    rcases le_total #A (3*#P) with x|x
    · rw [max_eq_right x,mul_comm 3 #P,mul_assoc]
      exact Nat.mul_le_mul_left _ small
    rw [max_eq_left x]
    exact UnionImage.stable h a p
  have t := ClassAverage.one_third p h.1 small (by omega) s
  have u := ConeGap.charge (a:=#A) (b:=#P) (q:=q) (by positivity)
    (by exact_mod_cast pos) (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  unfold gain
  linarith only [t,u]

lemma initial (cl : Joined A) (r : Reduces P) (s : A ⊆ P)
    (lo : 3 ≤ #A) (hi : #A ≤ 4) : target #A ≤ mass A := by
  have b := big_mass cl r s lo
  apply le_trans _ b
  unfold target correction gain
  rcases (show #A=3 ∨ #A=4 by omega) with t|t
  · rw [t]
    push_cast
    linarith
  have e : lg 4 = 2 := by have y := log_dyadic 2; norm_num at y; exact y
  rw [t]
  push_cast
  rw [e]
  linarith [precise.2]



lemma tiny_step {a b w t : ℝ} (u : a ≤ 2) (v : 5 ≤ a+b)
    (cost : a*lg a/2 + 2*(a-1) ≤ w) (price : b*lg b/2+5*b/3 ≤ t) :
    target (a+b) ≤ w+t+b := by
  have p : 0 < a+b := by linarith
  have e := mul_le_mul_of_nonneg_left (unit (b/(a+b))) p.le
  rw [scaled_h p] at e
  unfold target
  linarith only [u,v,cost,price,e,ranges.2.2.2,mul_le_mul_of_nonneg_right ranges.2.1 p.le]


lemma combine (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) (h : Stable A B)
    (r : Reduces P) (s : A ⊆ P) (small : 3*#(cone V B) ≤ 2^#V)
    (size : 5 ≤ #A+#B) (ind : 3 ≤ #A → target #A ≤ mass A) :
    target (#A+#B) ≤ mass A + mass B + #B := by
  by_cases z : #B = 0
  · rw [card_eq_zero.mp z]
    simpa [mass] using ind (by omega)
  have pos : 0 < #B := by omega
  rcases lt_or_ge #A 3 with t|t
  · have tiny := small_face r s (by omega)
    exact tiny_step (by exact_mod_cast (show #A ≤ 2 by omega)) (by exact_mod_cast size)
      tiny (by
        have u := mul_le_mul_of_nonneg_right precise.1 (Nat.cast_nonneg (α:=ℝ) #B)
        linarith only [direct b h.1 small pos,u,Nat.cast_nonneg (α:=ℝ) #B])
  have y := face_step a b h pos small
  have g := ind t
  unfold target at *
  linarith only [y,g]

theorem internal (cl : Joined P) (r : Reduces P) (V : Finset α)
    (lo : 3 ≤ #(P ∩ V.powerset)) :
    target #(P ∩ V.powerset) ≤ mass (P ∩ V.powerset) := by
  by_cases hi : #(P ∩ V.powerset) ≤ 4
  · exact initial (closed_part cl V) r inter_subset_left lo hi
  have s : V.Nonempty := by
    by_contra! t
    have c := card_le_card (inter_subset_right (s₁:=P) (s₂:=V.powerset))
    rw [card_powerset,show #V = 0 by simp [t],pow_zero] at c
    omega
  obtain ⟨i,u,b⟩ := pick r s
  have ih := ClassAverage.internal cl r (V.erase i)
  have eq := stack_identity P (notMem_erase i V)
  rw [insert_erase u] at eq
  have a : P ∩ (V.erase i).powerset ⊆ (V.erase i).powerset := inter_subset_right
  have g : face₁ i (V.erase i) P ⊆ (V.erase i).powerset := filter_subset ..
  rw [eq,stack_size (notMem_erase i V) a g] at hi ⊢
  rw [mass_stack (notMem_erase i V) a g,Nat.cast_add]
  exact combine a g (stable_face cl i _) r inter_subset_left b.le (by omega) ih
termination_by #V
decreasing_by exact card_erase_lt_of_mem u

end Frankl.ClassAverage
