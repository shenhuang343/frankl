module

public import Frankl.CutCriterion

/-!
# Integer upper bounds for scores with the empty row present
-/

@[expose] public section
namespace Frankl.CountAll
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Truncation WeakBias

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

/-- Card and the scores in decreasing order of the index. -/
structure Limits where
  count : ℕ
  four : ℕ
  three : ℕ
  two : ℕ
  one : ℕ
  zero : ℕ
deriving DecidableEq

def nextBounds (x : Limits) (N : ℕ) : Limits :=
  ⟨x.count+N/3, x.four+x.count+N/3, x.four+5*N/36,
    x.three+23*N/500, x.two+N/80, x.one+N/192⟩

def bounds : ℕ → Limits
  | 0 => ⟨1,4,3,2,1,0⟩
  | n+1 => nextBounds (bounds n) (2^n)

structure Discrete (n a w : ℕ) : Prop where
  count : a ≤ (bounds n).count
  four : (n+4)*a ≤ 2*w+(bounds n).four
  three : (n+3)*a ≤ 2*w+(bounds n).three
  two : (n+2)*a ≤ 2*w+(bounds n).two
  one : (n+1)*a ≤ 2*w+(bounds n).one
  zero : n*a ≤ 2*w+(bounds n).zero

structure Top (n b y : ℕ) : Prop where
  count : b ≤ 2^n/3
  three : (n+3)*b ≤ 2*y+2^n/3
  two : (n+2)*b ≤ 2*y+5*2^n/36
  one : (n+1)*b ≤ 2*y+23*2^n/500
  zero : n*b ≤ 2*y+2^n/80
  negative : n*b ≤ 2*y+b+2^n/192

variable {n a b x y : ℕ} {h o : ℝ}

lemma int_top (f : Facts (2^n) h b o (2*y-(n:ℝ)*b))
    (t : (b:ℝ) ≤ h) (g : Upper (2^n) b (2*y-(n:ℝ)*b)) : Top n b y := by
  have c : 3*b ≤ 2^n := by exact_mod_cast
    (show 3*(b:ℝ) ≤ 2^n by linarith only [t,f.small])
  have u : 3*((n+3)*b) ≤ 3*(2*y)+2^n := by exact_mod_cast
    (show 3*(((n:ℝ)+3)*b) ≤ 3*(2*y)+2^n by linarith only [f.three])
  have v : 36*((n+2)*b) ≤ 36*(2*y)+5*2^n := by exact_mod_cast
    (show 36*(((n:ℝ)+2)*b) ≤ 36*(2*y)+5*2^n by linarith only [g.two])
  have i : 500*((n+1)*b) ≤ 500*(2*y)+23*2^n := by exact_mod_cast
    (show 500*(((n:ℝ)+1)*b) ≤ 500*(2*y)+23*2^n by linarith only [g.one])
  have j : 80*(n*b) ≤ 80*(2*y)+2^n := by exact_mod_cast
    (show 80*((n:ℝ)*b) ≤ 80*(2*y)+2^n by linarith only [g.zero])
  have k : 192*(n*b) ≤ 192*(2*y+b)+2^n := by exact_mod_cast
    (show 192*((n:ℝ)*b) ≤ 192*(2*y+b)+2^n by linarith only [g.neg])
  constructor <;> omega

lemma extend (lo : Discrete n a x) (hi : Top n b y) :
    Discrete (n+1) (a+b) (x+y+b) := by
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := lo
  obtain ⟨b0,b1,b2,b3,b4,b5⟩ := hi
  constructor <;>
    simp only [bounds,nextBounds,add_mul,mul_add,one_mul] at * <;> omega

omit [DecidableEq α] in
lemma whole_weight (P : CubeFamily α) : (↑(∑ X ∈ P, #X) : ℝ) = mass P := by
  rw [Nat.cast_sum]
  rfl

lemma zero_dimension (P : CubeFamily α) :
    Discrete 0 #(P ∩ (∅ : Finset α).powerset) (∑ X ∈ P ∩ (∅ : Finset α).powerset, #X) := by
  have y := card_le_card (inter_subset_right (s₁:=P) (s₂:=(∅ : Finset α).powerset))
  rw [card_powerset,card_empty,pow_zero] at y
  constructor <;> simp only [bounds] <;> omega

theorem discrete (cl : Joined P) (r : Reduces P) (V : Finset α) :
    Discrete #V #(P ∩ V.powerset) (∑ X ∈ P ∩ V.powerset, #X) := by
  by_cases s : V.Nonempty
  · obtain ⟨i,u,b,t⟩ := minimum r s
    have ih := discrete cl r (V.erase i)
    have eq := stack_identity P (notMem_erase i V)
    rw [insert_erase u] at eq
    let A := P ∩ (V.erase i).powerset
    let B := face₁ i (V.erase i) P
    have a : A ⊆ (V.erase i).powerset := inter_subset_right
    have g : B ⊆ (V.erase i).powerset := filter_subset ..
    have m : B ⊆ cone (V.erase i) B :=
      fun X x => mem_cone.mpr ⟨mem_powerset.mp (g x),X,x,Subset.rfl⟩
    have q : Top #(V.erase i) #B (∑ X ∈ B, #X) := by
      apply int_top (h:=#(cone (V.erase i) B)) (o:=MinimumShadow.cost (dual (V.erase i) B))
      · rw [whole_weight]
        exact budget g (stable_face cl i _) t b.le
      · exact_mod_cast card_le_card m
      rw [whole_weight]
      exact Truncation.upper g (stable_face cl i _) t b.le
    have w : (∑ X ∈ P ∩ V.powerset, #X) = (∑ X ∈ A, #X)+(∑ X ∈ B, #X)+#B := by
      apply Nat.cast_injective (R:=ℝ)
      rw [Nat.cast_add,Nat.cast_add,whole_weight,whole_weight,whole_weight,eq]
      exact mass_stack (notMem_erase i V) a g
    rw [w,eq,stack_size (notMem_erase i V) a g,← card_erase_add_one u]
    exact extend ih q
  rw [not_nonempty_iff_eq_empty.mp s,card_empty]
  exact zero_dimension P
termination_by #V
decreasing_by exact card_erase_lt_of_mem u

end Frankl.CountAll
