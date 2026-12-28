module

public import Frankl.LayerCaps

/-!
# Discrete score induction with parity rounding
-/

@[expose] public section
namespace Frankl.LevelGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- Scores with even coefficients are even integers. -/
def clip (k u : ℕ) := if k%2 = 0 then 2*(u/2) else u

lemma clip_le (k u : ℕ) : clip k u ≤ u := by unfold clip;split <;> omega

lemma clip_score {k m u w : ℕ} (h : k*m ≤ 2*w+u) : k*m ≤ 2*w+clip k u := by
  unfold clip
  split
  · have e : k*m = 2*(k/2*m) := by rw [← mul_assoc,show 2*(k/2)=k by omega]
    omega
  exact h

structure Limits where
  count : ℕ
  four : ℕ
  three : ℕ
  two : ℕ
  one : ℕ
deriving DecidableEq

def nextBounds (x : Limits) (s N : ℕ) : Limits :=
  ⟨x.count+N/3, clip (s+4) (x.four+x.count+N/3), clip (s+3) (x.four+14*N/125),
    clip (s+2) (x.three+37*N/1000), clip (s+1) (x.two+N/100)⟩

def bounds : ℕ → Limits
  | 0 => ⟨1,4,3,2,1⟩
  | n+1 => nextBounds (bounds n) (n+1) (2^n)

structure Discrete (n a w : ℕ) : Prop where
  count : a ≤ (bounds n).count
  four : (n+4)*a ≤ 2*w+(bounds n).four
  three : (n+3)*a ≤ 2*w+(bounds n).three
  two : (n+2)*a ≤ 2*w+(bounds n).two
  one : (n+1)*a ≤ 2*w+(bounds n).one

structure Top (n b y : ℕ) : Prop where
  count : b ≤ 2^n/3
  three : (n+3)*b ≤ 2*y+2^n/3
  two : (n+2)*b ≤ 2*y+14*2^n/125
  one : (n+1)*b ≤ 2*y+37*2^n/1000
  zero : n*b ≤ 2*y+2^n/100

variable {n a b x y : ℕ} {h o : ℝ}

lemma int_top (f : Facts (2^n) h b o (2*y-(n:ℝ)*b))
    (t : (b:ℝ) ≤ h) (g : Targets (2^n) b (2*y-(n:ℝ)*b)) : Top n b y := by
  have c : 3*b ≤ 2^n := by exact_mod_cast
    (show 3*(b:ℝ) ≤ 2^n by linarith only [t,f.small])
  have u : 3*((n+3)*b) ≤ 3*(2*y)+2^n := by exact_mod_cast
    (show 3*(((n:ℝ)+3)*b) ≤ 3*(2*y)+2^n by linarith only [f.three])
  have v : 125*((n+2)*b) ≤ 125*(2*y)+14*2^n := by exact_mod_cast
    (show 125*(((n:ℝ)+2)*b) ≤ 125*(2*y)+14*2^n by linarith only [g.two])
  have i : 1000*((n+1)*b) ≤ 1000*(2*y)+37*2^n := by exact_mod_cast
    (show 1000*(((n:ℝ)+1)*b) ≤ 1000*(2*y)+37*2^n by linarith only [g.one])
  have j : 100*(n*b) ≤ 100*(2*y)+2^n := by exact_mod_cast
    (show 100*((n:ℝ)*b) ≤ 100*(2*y)+2^n by linarith only [g.zero])
  constructor <;> omega

lemma extend (lo : Discrete n a x) (hi : Top n b y) :
    Discrete (n+1) (a+b) (x+y+b) := by
  obtain ⟨a0,a1,a2,a3,a4⟩ := lo
  obtain ⟨b0,b1,b2,b3,b4⟩ := hi
  constructor
  · simp only [bounds,nextBounds]; omega
  all_goals
    simp only [bounds,nextBounds]
    apply clip_score
    simp only [add_mul,mul_add,one_mul] at *
    omega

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
      · rw [CountAll.whole_weight]
        exact budget g (stable_face cl i _) t b.le
      · exact_mod_cast card_le_card m
      rw [CountAll.whole_weight]
      exact targets g (stable_face cl i _) t b.le
    have w : (∑ X ∈ P ∩ V.powerset, #X) = (∑ X ∈ A, #X)+(∑ X ∈ B, #X)+#B := by
      apply Nat.cast_injective (R:=ℝ)
      rw [Nat.cast_add,Nat.cast_add,CountAll.whole_weight,CountAll.whole_weight,CountAll.whole_weight,eq]
      exact mass_stack (notMem_erase i V) a g
    rw [w,eq,stack_size (notMem_erase i V) a g,← card_erase_add_one u]
    exact extend ih q
  rw [not_nonempty_iff_eq_empty.mp s,card_empty]
  exact zero_dimension P
termination_by #V
decreasing_by exact card_erase_lt_of_mem u

end Frankl.LevelGap
