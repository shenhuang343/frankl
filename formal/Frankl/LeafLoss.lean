module

public import Frankl.SparseVaughan

/-!
# Excluding positive common weights at a private leaf
-/

@[expose] public section
namespace Frankl.SparseFailure
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts Critical

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


open Role
variable {r a h : ℕ} {g : α → Role} {q : α → ℝ}

structure Private (V : Finset α) (P : CubeFamily α) (r a : ℕ) (g : α → Role) : Prop where
  degree : ∀ i ∈ V, deg P i = assign g (a+1) (a+1) 1 i
  leaves : ∀ i ∈ V, countRole P g leaf i = assign g 0 r (r-1) i

lemma leaf_prices (p : Params r a h) (b : Private V P r a g)
    (o : Priced V P q) (hi : i ∈ V) (s : g i = leaf) :
    ∃ T ∈ link P i, #({j ∈ T | g j = leaf}) = r-1 ∧
      q i ≤ price q ({j ∈ T | g j = leaf}) := by
  have d := b.degree i hi
  have k := b.leaves i hi
  simp only [assign,s,deg,countRole] at d k
  obtain ⟨X,x⟩ := card_eq_one.mp d
  rw [x,sum_singleton] at k
  have n : link P i = {X.erase i} := by rw [FactorCosts.link,x,image_singleton]
  obtain ⟨t,_,m,o⟩ := o i hi
  rw [n,sum_singleton] at o
  have y : X.erase i ∈ link P i := by rw [n];simp
  exact ⟨_,y,k,o.trans (m _ y _ (filter_subset ..) (card_pos.mp (by
    rw [k]
    have := p.big
    omega)))⟩

lemma leaf_growth {n : ℕ} (h : 2 ≤ n) : n+1 < 2^n := by
  induction n,h using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ];omega

theorem no_largest_leaf (f : P ⊆ V.powerset) (p : Params r a h) (b : Private V P r a g)
    (o : Priced V P q) (hi : i ∈ V) (s : g i = leaf) (x : 0 < q i)
    (y : ∀ j ∈ V, g j = leaf → q j ≤ q i) : False := by
  obtain ⟨T,t,m,k⟩ := leaf_prices p b o hi s
  let U := T.filter (g · = leaf)
  have g1 := p.big
  have a : 2 ≤ #U := m ▸ (show 2 ≤ r-1 by omega)
  have e : (#U:ℝ) + 1 < (2:ℝ)^#U := by exact_mod_cast leaf_growth a
  have d : 0 < (2:ℝ)^#U-1 := by linarith only [e,Nat.cast_nonneg #U (α:=ℝ)]
  have h : (∑ j ∈ U, q j) ≤ ∑ _j ∈ U, q i := sum_le_sum fun j hj =>
    y _ (mem_of_mem_erase (mem_powerset.mp (link_fit f i t) (mem_filter.mp hj).1))
      (mem_filter.mp hj).2
  rw [sum_const,nsmul_eq_mul] at h
  have v : q i * ((2:ℝ)^#U-1) ≤ (#U:ℝ)*q i := ((le_div_iff₀ d).mp k).trans h
  linarith only [v,mul_lt_mul_of_pos_right e x]


theorem no_leaf_weight (f : P ⊆ V.powerset) (p : Params r a h) (b : Private V P r a g)
    (o : Priced V P q) (w : 0 ≤ q) (hi : i ∈ V) (s : g i = leaf) : q i = 0 := by
  by_contra x
  have y : 0 < q i := lt_of_le_of_ne (w i) (Ne.symm x)
  have e : i ∈ V.filter (g · = leaf) := mem_filter.mpr ⟨hi,s⟩
  obtain ⟨j,yj,m⟩ := exists_max_image _ q ⟨i,e⟩
  obtain ⟨k,v⟩ := mem_filter.mp yj
  exact no_largest_leaf f p b o k v (y.trans_le (m _ e))
    (fun t ht u => m _ (mem_filter.mpr ⟨ht,u⟩))

end Frankl.SparseFailure
