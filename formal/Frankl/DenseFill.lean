module

public import Frankl.NestedModels

/-!
# Populating exact dyadic densities while controlling the surplus
-/

@[expose] public section
namespace Frankl.DenseLimit
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean Avoidance

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {u x j : ℕ} {t k r : ℕ}

lemma upper_cut (tk : t=k+r) {V : Finset ℕ} (g : #V = 2*t+3) (u0 : u ∈ V) (j0 : j ∈ V)
    (x0 : x ∈ V) (e : x ≠ u) (f : x ≠ j) (l : u ≠ j)
    {A : CubeFamily ℕ} (p : A ⊆ V.powerset) (fixed : ∀ X ∈ A, u ∈ X) :
    ∃ B, B ⊆ V.powerset ∧ Stable A B ∧ 3*#(cone V B) < 2^#V ∧
      3*#B+2^(2*r)+1 = 8*2^(2*t) ∧
      3*(2*AverageGap.mass B-(2*(t:ℝ)+3)*#B)+3*2^(2*r)+1 = 16*2^(2*t) := by
  have y := mem_erase.mpr ⟨Ne.symm e,u0⟩
  have z := mem_erase.mpr ⟨Ne.symm l,mem_erase.mpr ⟨Ne.symm f,j0⟩⟩
  let W := ((V.erase x).erase u).erase j
  have w : #W = 2*t := by
    have a := card_erase_add_one x0
    have b := card_erase_add_one y
    have c := card_erase_add_one z
    unfold W
    omega
  have row : insert j W = (V.erase x).erase u := insert_erase z
  have s : insert u (insert j W) = V.erase x := by rw [row,insert_erase y]
  have m : insert x (insert u (insert j W)) = V := by rw [s,insert_erase x0]
  have hj : j ∉ W := notMem_erase _ _
  have hu : u ∉ insert j W := by rw [row];exact notMem_erase u _
  have hx : x ∉ insert u (insert j W) := by rw [s];exact notMem_erase x _
  obtain ⟨D,E,d,a0,m0⟩ := nested_models k r W (by rw [w,tk])
  have a := cut_full (x:=x) (u:=u) (j:=j) d.1 a0.high
  have b := cut_small d m0 hj hu hx
  have c := cut_counts d a0 hj hu hx
  rw [m] at a b
  rw [w] at c
  push_cast only [Nat.cast_mul, Nat.cast_ofNat] at c
  exact ⟨_,a,cut_stable d.1 a0.high (by rwa [m]) e fixed,b,c⟩

structure Exact (t r : ℕ) (V : Finset ℕ) (P : CubeFamily ℕ) : Prop extends Good V P where
  dim : #V = 2*t+4
  count : 3*#P+2^(2*r) = 16*2^(2*t)
  loss : 3*(2*AverageGap.mass P-(2*(t:ℝ)+8)*#P)+32*2^(2*t) ≤ (30+28*t)*2^t
  frequent : ∃ i, #P < 2*degree P i

lemma margin (v : t+6 ≤ 2*r) : 64*2^t ≤ 2^(2*r) := by
  calc
    64*2^t = 2^(t+6) := by rw [pow_add];ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) v


lemma loss_control {a b c h z y d n w f : ℝ} (p : 0 ≤ n)
    (low : 3*a+10*h = 8*y+2) (up : 3*b+z+1 = 8*y)
    (add : 3*(c-b)+1=10*h)
    (l : 3*(2*d-(2*n+3)*a)+2*n = 6*a+8*n*h)
    (r : 3*(2*w-(2*n+3)*b)+3*z+1=16*y)
    (q : f ≤ w+(2*n+3)*(c-b)) :
    3*(2*(d+f+c)-(2*n+8)*(a+c))+32*y ≤ (30+28*n)*h := by
  linarith only [p,low,up,congrArg (fun x => x*n) add,l,r,q]

lemma exact_stack {A B : CubeFamily ℕ} {V : Finset ℕ} {i d : ℕ}
    (a : Good V A) (b : B ⊆ V.powerset) (s : Stable A B) (h : 3*#(cone V B) < 2^#V)
    (v : #V=2*t+3) (m : ∀ X ∈ A, u ∈ X) (hi : i ∉ V)
    (l : 3*#A+10*2^t = 8*2^(2*t)+2) (w : 3*#B+2^(2*r)+1 = 8*2^(2*t))
    (L : 3*(2*AverageGap.mass A-(2*(t:ℝ)+3)*#A)+2*t = 6*#A + 8*t*2^t)
    (R : 3*(2*AverageGap.mass B-(2*(t:ℝ)+3)*#B)+3*2^(2*r)+1 = 16*2^(2*t))
    (e : t+6 ≤ 2*r) (q : 3*d+1=10*2^t) :
    ∃ P, Exact t r (insert i V) P := by
  have z := margin e
  have hv : 2^#V = 8*2^(2*t) := by rw [v,pow_add];ring
  have o : 3*(#B+d)<2^#V := by omega
  obtain ⟨C,_,g,j,f,k,y⟩ := fill a.fit b s h (#B+d) (by omega) o
  have p : Good (insert i V) (stack i A C) :=
    ⟨FullRows.support i a.fit g,FullRows.joined i a.closed j,adjoin hi a.fit g a.pass f,
      nonempty_row i C a.omit_empty⟩
  refine ⟨_,p,by rw [card_insert_of_notMem hi,v],?_,?_,?_⟩
  · rw [stack_size hi a.fit g]
    omega
  · rw [stack_size hi a.fit g,Nat.cast_add,mass_stack hi a.fit g]
    rw [v,← k] at y
    push_cast at y
    have q0 : 3*(#C:ℝ)=3*#B+3*d := by rw [k,Nat.cast_add];ring
    have q1 : 3*(d:ℝ)+1=10*2^t := by exact_mod_cast q
    apply loss_control (by positivity) (by exact_mod_cast l) (by exact_mod_cast w)
      (by linarith only [q0,q1]) L R y
  have e : #A ≤ degree (stack i A C) u := by
    apply card_le_card
    exact fun X x => mem_filter.mpr ⟨mem_union_left _ x,m X x⟩
  exact ⟨u,by rw [stack_size hi a.fit g];omega⟩

theorem exact_examples (tk : t=k+r) (e0 : t+6 ≤ 2*r) (v : Even t) :
    ∃ V P, Exact t r V P := by
  obtain ⟨D,d,l⟩ := fixed_model v
  obtain ⟨M,L,p,_,e⟩ := fixed_product d l t
  let j := t+2+t
  let V := insert j (range (t+2+t))
  have f : j ∉ range (t+2+t) := by simp [j]
  have f0 := d.2.1
  rw [card_range] at f0
  obtain ⟨a,m,g,q⟩ := lower_stats p f0 e f
  have w : #V = 2*t+3 := by
    unfold V
    rw [card_insert_of_notMem f,card_range]
    omega
  have u : t+1 ∈ V := mem_insert_of_mem (mem_range.mpr (by omega))
  have x : t ∈ V := mem_insert_of_mem (mem_range.mpr (by omega))
  obtain ⟨B,b,s,h,u0,z⟩ := upper_cut tk w u (mem_insert_self j _) x (by omega)
    (by unfold j; omega) (by unfold j; omega) a.fit m
  have hi : j+1 ∉ V := by simp [V,j]
  have q0 : 3*(#D+2*2^t)+1=10*2^t := by
    rw [pow_add] at f0
    norm_num at f0
    omega
  obtain ⟨P,y⟩ := exact_stack a b s h w m hi g u0 q z e0 q0
  exact ⟨_,P,y⟩

end Frankl.DenseLimit
