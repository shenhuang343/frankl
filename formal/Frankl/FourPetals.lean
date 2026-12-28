module

public import Frankl.FourCharges

/-!
# The exceptional two-point minimum on a quadruple
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {y c : α → ℝ} {r : ℕ} {a b t : α}

lemma Core.min_sum (f : Core y X Y j) (v : W ⊆ X) (h : #Y ≤ #W)
    (p : 0 ≤ y) :
    (∑ i ∈ Y, y i) ≤ ∑ i ∈ W, y i := by
  have d : #(Y \ W) ≤ #(W \ Y) := by
    rw [card_sdiff,card_sdiff,inter_comm]
    omega
  have g : (∑ i ∈ Y \ W, y i) ≤ ∑ i ∈ W \ Y, y i := by
    refine (sum_le_sum (s:=Y \ W) fun i hi => f.small i (mem_sdiff.mp hi).1).trans ?_
    refine le_trans ?_ (sum_le_sum (s:=W \ Y) fun i hi =>
      f.large i (v (mem_sdiff.mp hi).1) (mem_sdiff.mp hi).2)
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast d) (p j)
  have a := sum_union (s₁:=Y \ W) (s₂:=W) (f:=y) sdiff_disjoint
  have b := sum_union (s₁:=W \ Y) (s₂:=Y) (f:=y) sdiff_disjoint
  rw [sdiff_union_self_eq_union] at a b
  rw [union_comm] at b
  linarith only [a,b,g]

lemma rate_full (n : X.Nonempty) (e : #(petal y X) = #X) :
    den #X * rate y X = ∑ i ∈ X, y i := by
  have h := eq_of_subset_of_card_le (optimal y n).1 e.ge
  rw [rate,h,value y n]

lemma Core.cost_three (f : Core y X Y j) (h : #Y = 2) :
    7 * rate y (X.erase j) = 7/3*(∑ i ∈ Y, y i) := by
  rw [f.cost,FactorCosts.price,h]
  ring

lemma Core.first_two (f : Core y X Y j) (u : #X = 4) (h : #Y = 2) (a : i ∈ Y) :
    7/3*((∑ t ∈ Y, y t)-y i+y j) ≤ 7*rate y (X.erase i) ∨
    (∑ t ∈ X, y t)-y i ≤ 7*rate y (X.erase i) := by
  have x := f.inside a
  have d : #(X.erase i) = 3 := by rw [card_erase_of_mem x,u]
  have e := skip_one (show 2 ≤ #X by omega) x
  have b := optimal y e
  have m := f.least i x
  have n := card_le_card b.1
  by_cases r : #(petal y (X.erase i)) = 2
  · have z := f.charge a b.1 m
    rw [← value y b.2.1,← rate,r,den] at z
    left
    linarith only [f.cost_three h,z]
  right
  have g := rate_full (y:=y) e (by omega)
  rw [d,den] at g
  linarith only [g,add_sum_erase X y x]

lemma Core.last_point (f : Core y X Y j) (u : #X = 4) (h : #Y = 2) (p : 0 ≤ y)
    (tX : t ∈ X) (e : X.erase t = insert j Y) :
    3/2*(∑ i ∈ Y, y i) ≤ 7*rate y (X.erase t) := by
  have d : #(X.erase t) = 3 := by rw [card_erase_of_mem tX,u]
  have a := skip_one (show 2 ≤ #X by omega) tX
  have b := optimal y a
  have m := f.least t tX
  have n := card_le_card b.1
  by_cases r : #(petal y (X.erase t)) = 2
  · have z := f.min_sum (b.1.trans (erase_subset ..)) m p
    rw [← value y b.2.1,← rate,r,den] at z
    linarith only [z,sum_nonneg (s:=Y) (fun i _ => p i)]
  have g := rate_full (y:=y) a (by omega)
  rw [d,den,show (∑ i ∈ X.erase t, y i) = y j + ∑ i ∈ Y, y i by
    rw [e,sum_insert f.outside]] at g
  have l := sum_le_sum (s:=Y) f.small
  rw [sum_const,nsmul_eq_mul,h] at l
  push_cast at l
  linarith only [g,l]



lemma Core.four (f : Core y X Y j) (u : #X = 4) (w : 0 ≤ y)
    (g : ∀ i ∈ X, 0 < y i) (v : Range c X) (s : #Y = 2) :
    cross c X ≤ ∑ i ∈ X, costAt 3 y c X i := by
  have e : #(X \ insert j Y) = 1 := by rw [(f.outside_count (r:=3) u).2,s]
  obtain ⟨t,r⟩ := card_eq_one.mp e
  have tm : t ∈ X \ insert j Y := by rw [r];simp
  obtain ⟨tx,to'⟩ := mem_sdiff.mp tm
  have S : X.erase t = insert j Y := by
    symm
    apply eq_of_subset_of_card_le
    · exact subset_erase.mpr ⟨insert_subset f.center f.inside,to'⟩
    rw [card_erase_of_mem tx,u,card_insert_of_notMem f.outside,s]
  obtain ⟨a,b,ab,m⟩ := card_eq_two.mp s
  have h (z : α → ℝ) : ∑ i ∈ Y, z i = z a+z b := by
    rw [m,sum_pair ab]
  have k (z : α → ℝ) : ∑ i ∈ X, z i = z t+(z j+(z a+z b)) := by
    rw [← add_sum_erase X z tx,S,sum_insert f.outside,h]
  have a' : a ∈ Y := by rw [m];simp
  have b' : b ∈ Y := by rw [m];simp
  have ax := f.inside a'
  have bx := f.inside b'
  have A := f.first_two u s a'
  have B := f.first_two u s b'
  have C := f.cost_three s
  have D := f.last_point u s w tx S
  rw [h,k] at A B
  rw [h] at C D
  have M := four_cost (A:=7*rate y (X.erase a)) (B:=7*rate y (X.erase b))
    (C:=7*rate y (X.erase j)) (D:=7*rate y (X.erase t))
    (a:=c a) (b:=c b) (c:=c j) (d:=c t)
    (v a ax) (v b bx) (v j f.center) (v t tx)
    (g a ax) (g b bx) (g j f.center) (g t tx)
    (by rcases A with A|A
        · left;linarith only [A]
        right;linarith only [A])
    (by rcases B with B|B
        · left;linarith only [B]
        right;linarith only [B]) C.ge D
  rw [cross,squares,k,k,k]
  simp only [costAt,show den 3 = 7 by norm_num [den]]
  unfold pairs4 at M
  linarith only [M]

theorem local_bound (u : #X = r+1) (a : 3 ≤ r) (w : 0 ≤ y)
    (b : ∀ i ∈ X, 0 < y i) (v : Range c X)
    (p : ∀ i ∈ X, rate y (X.erase i) < y i) :
    cross c X ≤ ∑ i ∈ X, costAt r y c X i := by
  have sr : 2 ≤ #X := by omega
  obtain ⟨Y,j,f⟩ := core_exists sr y
  have s := f.at_least_two p sr
  by_cases t : #Y = 2 ∧ r = 3
  · obtain ⟨g,rfl⟩ := t
    exact f.four u w b v g
  by_cases t' : #Y = 2 ∧ r = 4
  · obtain ⟨g,rfl⟩ := t'
    exact f.five u w b v g
  exact f.ordinary u sr w b v s (by omega)


end Frankl.DegreeBound
