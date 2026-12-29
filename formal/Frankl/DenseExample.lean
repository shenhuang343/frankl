module

public import Frankl.DenseLower

/-!
# An exact nonmonotone family for each even parameter
-/

@[expose] public section
namespace Frankl.DenseLimit
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean Avoidance

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {u x j : ℕ} {t : ℕ}

lemma rising_tail {V : Finset ℕ} (g : #V = 2*t+3) (u0 : u ∈ V) (j0 : j ∈ V)
    (x0 : x ∈ V) (e : x ≠ u) (f : x ≠ j) (l : u ≠ j)
    {A : CubeFamily ℕ} (p : A ⊆ V.powerset) (k : ∀ X ∈ A, u ∈ X) :
    ∃ B, B ⊆ V.powerset ∧ Stable A B ∧ 3*#(cone V B) < 2^#V ∧
      3*#B+1 = 7*2^(2*t) ∧
      3*(2*AverageGap.mass B-(2*(t:ℝ)+3)*#B)+1 = 13*2^(2*t) := by
  have y := mem_erase.mpr ⟨Ne.symm e,u0⟩
  have z := mem_erase.mpr ⟨Ne.symm l,mem_erase.mpr ⟨Ne.symm f,j0⟩⟩
  let W := ((V.erase x).erase u).erase j
  have w : #W = 2*t := by
    have a := card_erase_add_one x0
    have b := card_erase_add_one y
    have c := card_erase_add_one z
    unfold W
    omega
  have r : insert j W = (V.erase x).erase u := insert_erase z
  have s : insert u (insert j W) = V.erase x := by rw [r,insert_erase y]
  have m : insert x (insert u (insert j W)) = V := by rw [s,insert_erase x0]
  have hj : j ∉ W := notMem_erase _ _
  have hu : u ∉ insert j W := by rw [r];exact notMem_erase u _
  have hx : x ∉ insert u (insert j W) := by rw [s];exact notMem_erase x _
  obtain ⟨D,d⟩ := any_model t W w
  have a := cap_full (x:=x) (u:=u) (j:=j) d.1.1
  have b := cap_small d hj hu hx
  have c := cap_counts d hj hu hx
  rw [m] at a b
  rw [w] at c
  push_cast at c
  exact ⟨_,a,cap_stable d.1 (by rwa [m]) e k,b,c⟩

structure Example (t : ℕ) (V : Finset ℕ) (P : CubeFamily ℕ) : Prop extends Good V P where
  dim : #V = 2*t+4
  count : 3*#P+10*2^t = 15*2^(2*t)+1
  total : 3*(2*AverageGap.mass P-(2*(t:ℝ)+4)*#P)+10*2^t+2*t =
    28*2^(2*t)+8*t*2^t
  frequent : 4 ≤ t → ∃ i, #P < 2*degree P i


lemma preferred {A B : CubeFamily ℕ} (i : ℕ) (k : ∀ X ∈ A, u ∈ X)
    (l : 3*#A+10*2^t = 8*2^(2*t)+2) (r : 3*#B+1 = 7*2^(2*t)) (v : 4 ≤ t) :
    #A+#B < 2*degree (stack i A B) u := by
  have m : 16 ≤ 2^t := le_trans (by decide : 16 ≤ 2^4) (Nat.pow_le_pow_right (by decide) v)
  have z : 16*2^t ≤ 2^(2*t) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul_right _ m
  have h : #A ≤ degree (stack i A B) u := by
    apply card_le_card
    exact fun X x => mem_filter.mpr ⟨mem_union_left _ x,k X x⟩
  omega

lemma assemble {A B : CubeFamily ℕ} {V : Finset ℕ} {i : ℕ}
    (a : Good V A) (b : B ⊆ V.powerset) (s : Stable A B) (h : 3*#(cone V B) < 2^#V)
    (v : #V=2*t+3) (m : ∀ X ∈ A, u ∈ X) (hi : i ∉ V)
    (l : 3*#A+10*2^t = 8*2^(2*t)+2) (r : 3*#B+1 = 7*2^(2*t))
    (L : 3*(2*AverageGap.mass A-(2*(t:ℝ)+3)*#A)+2*t = 6*#A + 8*t*2^t)
    (R : 3*(2*AverageGap.mass B-(2*(t:ℝ)+3)*#B)+1 = 13*2^(2*t)) :
    Example t (insert i V) (stack i A B) := by
  have z : Good (insert i V) (stack i A B) :=
    ⟨FullRows.support i a.fit b,FullRows.joined i a.closed s,adjoin hi a.fit b a.pass h,
      nonempty_row i B a.omit_empty⟩
  refine ⟨z,by rw [card_insert_of_notMem hi,v],?_,?_,?_⟩
  · rw [stack_size hi a.fit b]
    omega
  · rw [stack_size hi a.fit b,mass_stack hi a.fit b,Nat.cast_add]
    have p : 3*(#A:ℝ)+10*2^t=8*2^(2*t)+2 := by exact_mod_cast l
    have q : 3*(#B:ℝ)+1=7*2^(2*t) := by exact_mod_cast r
    linarith only [p,q,L,R]
  intro f
  rw [stack_size hi a.fit b]
  exact ⟨u,preferred i m l r f⟩

theorem examples (v : Even t) : ∃ V P, Example t V P := by
  obtain ⟨D,d,l⟩ := fixed_model v
  obtain ⟨M,L,p,_,e⟩ := fixed_product d l t
  let j := t+2+t
  let V := insert j (range (t+2+t))
  have f : j ∉ range (t+2+t) := by simp [j]
  have r := d.2.1
  rw [card_range] at r
  obtain ⟨a,m,g,q⟩ := lower_stats p r e f
  have w : #V = 2*t+3 := by
    unfold V
    rw [card_insert_of_notMem f,card_range]
    omega
  have u : t+1 ∈ V := mem_insert_of_mem (mem_range.mpr (by omega))
  have x : t ∈ V := mem_insert_of_mem (mem_range.mpr (by omega))
  obtain ⟨B,b,s,h,k,z⟩ := rising_tail w u (mem_insert_self j _) x (by omega)
    (by unfold j; omega) (by unfold j; omega) a.fit m
  have hi : j+1 ∉ V := by simp [V,j]
  exact ⟨_,_,assemble a b s h w m hi g k q z⟩

end Frankl.DenseLimit
