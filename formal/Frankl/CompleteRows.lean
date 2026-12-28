module

public import Frankl.InitialRows

/-!
# An internal induction including the empty set
-/

@[expose] public section
namespace Frankl.CountAll
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Truncation WeakBias

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

lemma short (cl : Joined A) (r : Reduces A) (size : #A ≤ 4) :
    (#A:ℝ)*lg #A+4*(#A-1:ℝ) ≤ 2*mass A := by
  rcases le_or_gt #A 2 with s|s
  · linarith only [small_face r (Subset.refl A) s]
  have d := big_mass cl r (Subset.refl A) s
  rcases (show #A=3 ∨ #A=4 by omega) with e|e <;> rw [e] at d ⊢ <;> push_cast at d ⊢
  · linarith only [d,precise.2]
  have g := log_dyadic 2
  norm_num at g
  linarith only [d,g]

lemma short_step {a b x y : ℝ} (u : a ≤ 4) (v : 7 ≤ a+b)
    (cost : a*lg a+4*(a-1) ≤ 2*x) (price : b*(lg b/2+1+lg 3/2) ≤ y) :
    required (a+b) ≤ 2*(x+y+b) := by
  have p : 0 < a+b := by linarith
  have e := mul_le_mul_of_nonneg_left (unit (b/(a+b))) p.le
  rw [scaled_h p] at e
  unfold required
  have t := mul_le_mul_of_nonneg_right precise.1 (show 0 ≤ b by linarith)
  linarith only [u,v,cost,price,e,t]

lemma step (cl : Joined A) (r : Reduces A) (a : A ⊆ V.powerset) (p : B ⊆ V.powerset)
    (j : Stable A B) (s : 3*#(cone V B) ≤ 2^#V) (d : Controls V A B)
    (size : 7 ≤ (#A:ℝ)+#B) (lo : 32*((#A:ℝ)+#B) ≤ 2^#V*2)
    (ih : 5 ≤ #A → required #A ≤ 2*mass A) :
    required ((#A:ℝ)+#B) ≤ 2*(mass A+mass B+#B) := by
  rcases le_or_gt #A 4 with t|t
  · have h : (7:ℕ) ≤ #A+#B := by exact_mod_cast size
    exact short_step (by exact_mod_cast t) size (short cl r t)
      (ClassAverage.direct p j.1 s (by omega))
  have b := Truncation.increment a p j s d lo
  have y := ih t
  unfold required at *
  linarith only [b,y]

theorem internal (cl : Joined P) (r : Reduces P) (V : Finset α)
    (m : 5 ≤ #(P ∩ V.powerset)) :
    required #(P ∩ V.powerset) ≤ 2*mass (P ∩ V.powerset) := by
  have A := ConeGap.closed_part cl V
  have R := downward r (inter_subset_left (s₁:=P) (s₂:=V.powerset))
  rcases le_or_gt #(P ∩ V.powerset) 6 with y|y
  · exact initial A R m y
  have c := discrete cl r V
  rcases le_or_gt #V 7 with a|a
  · rw [← whole_weight]
    exact seven_or_less c a y
  rcases le_total (2^#V) (32*(#(P ∩ V.powerset):ℝ)) with high|low
  · rw [← whole_weight]
    exact (Truncation.dense (as_table c a) high).le
  have v : V.Nonempty := card_pos.mp (by omega)
  obtain ⟨i,u,b,t⟩ := minimum r v
  have ih := internal cl r (V.erase i)
  have eq := stack_identity P (notMem_erase i V)
  rw [insert_erase u] at eq
  have h : P ∩ (V.erase i).powerset ⊆ (V.erase i).powerset := inter_subset_right
  have g : face₁ i (V.erase i) P ⊆ (V.erase i).powerset := filter_subset ..
  rw [eq,stack_size (notMem_erase i V) h g] at low y ⊢
  rw [Nat.cast_add,← card_erase_add_one u,pow_succ] at low
  rw [Nat.cast_add,mass_stack (notMem_erase i V) h g]
  exact step (closed_part cl _) (downward r inter_subset_left) h g (stable_face cl _ _) b.le t
    (by exact_mod_cast (show 7 ≤ #(P ∩ (V.erase i).powerset)+#(face₁ i (V.erase i) P) from y))
    low ih
termination_by #V
decreasing_by exact card_erase_lt_of_mem u

theorem full (cl : Joined P) (r : Reduces P) (m : 5 ≤ #P) :
    required #P ≤ 2*mass P := by
  have h : P ⊆ (P.biUnion id).powerset := fun X x =>
    mem_powerset.mpr fun _ y => mem_biUnion.mpr ⟨X,x,y⟩
  have s := internal cl r (P.biUnion id)
  rw [inter_eq_left.mpr h] at s
  exact s m

end Frankl.CountAll
