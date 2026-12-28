module

public import Frankl.ShadowBudget
public import Frankl.MinimumColumn

/-!
# Simultaneous dimension induction on five affine bounds
-/

@[expose] public section
namespace Frankl.MinimumShadow
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

/-- Here N is 2^n. All counts are over nonempty rows. -/
structure Scores (N n m w : ℝ) : Prop where
  card : 3*m ≤ N
  four : (n+4)*m-2*w ≤ 2*N/3
  three : (n+3)*m-2*w ≤ 5*N/12
  two : (n+2)*m-2*w ≤ N/4
  one : (n+1)*m-2*w ≤ 9*N/64
  zero : n*m-2*w ≤ 367*N/4992

lemma Scores.extend {N n h a b o x y : ℝ} (s : Scores N n a x)
    (f : Facts N h b o (2*y-n*b)) (t : b ≤ h) :
    Scores (N*2) (n+1) (a+b) (x+y+b) := by
  constructor
  · linarith only [s.card,f.small,t]
  · linarith only [s.card,s.four,f.three]
  · linarith only [s.four,f.two]
  · linarith only [s.three,f.one]
  · linarith only [s.two,f.zero]
  · linarith only [s.one,f.neg_one]

theorem scores (cl : Joined P) (r : Reduces P) (e : ∅ ∉ P) (V : Finset α) :
    Scores (2^#V) #V #(P ∩ V.powerset) (mass (P ∩ V.powerset)) := by
  by_cases s : V.Nonempty
  · obtain ⟨i,u,b,t⟩ := minimum r s
    have ih := scores cl r e (V.erase i)
    have eq := stack_identity P (notMem_erase i V)
    rw [insert_erase u] at eq
    have a : P ∩ (V.erase i).powerset ⊆ (V.erase i).powerset := inter_subset_right
    have g : face₁ i (V.erase i) P ⊆ (V.erase i).powerset := filter_subset ..
    have m : face₁ i (V.erase i) P ⊆ cone (V.erase i) (face₁ i (V.erase i) P) :=
      fun X x => mem_cone.mpr ⟨mem_powerset.mp (g x),X,x,Subset.rfl⟩
    rw [eq,stack_size (notMem_erase i V) a g,mass_stack (notMem_erase i V) a g,
      ← card_erase_add_one u,pow_succ,Nat.cast_add,Nat.cast_one,Nat.cast_add]
    exact ih.extend (budget g (stable_face cl i _) t b.le) (by exact_mod_cast card_le_card m)
  have k : P ∩ V.powerset = ∅ := by
    rw [not_nonempty_iff_eq_empty.mp s]
    ext X
    simp only [mem_inter,mem_powerset,subset_empty,notMem_empty,iff_false]
    rintro ⟨p,rfl⟩
    exact e p
  rw [k,not_nonempty_iff_eq_empty.mp s]
  constructor <;> norm_num [mass]
termination_by #V
decreasing_by exact card_erase_lt_of_mem u

end Frankl.MinimumShadow
