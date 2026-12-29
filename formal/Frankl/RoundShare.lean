module

public import Frankl.ReducedRows

/-!
# Rounding the charges to a single denominator without losing strictness
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {T : ℝ} {M : ℕ} {g : α → ℝ}

omit [DecidableEq α] in
lemma sum_integral {g : α → ℝ} (e : ∀ i ∈ X, ∃ n : ℤ, g i=n) :
    ∃ n : ℤ, (∑ i ∈ X, g i)=n := by
  choose! m h using e
  exact ⟨∑ i ∈ X, m i,by rw [Int.cast_sum];exact sum_congr rfl h⟩

omit [DecidableEq α] in
lemma sum_slack (z : 0 < T) (u : ∃ n : ℤ, T=n)
    (e : ∀ i ∈ X, ∃ n : ℤ, T*g i=n) (s : ∑ i ∈ X, g i < 1) :
    T*(∑ i ∈ X, g i)+1 ≤ T := by
  obtain ⟨m,a⟩ := u
  obtain ⟨n,b⟩ := sum_integral e
  rw [← mul_sum] at b
  have d : (n:ℝ) < m := by rw [← b,← a];exact mul_lt_of_lt_one_right z s
  rw [b,a]
  exact_mod_cast Int.add_one_le_iff.mpr ((Int.cast_lt (R:=ℝ)).mp d)

omit [DecidableEq α] in
lemma ceil_capacity (z : 0 < T) (u : ∃ n : ℤ, T=n)
    (e : ∀ i ∈ X, ∃ n : ℤ, T*g i=n) (v : ∀ i ∈ X, 0 ≤ g i)
    (s : ∑ i ∈ X, g i < 1) (l : (#X:ℝ)*T < M) :
    ∑ i ∈ X, ⌈(M:ℝ)*g i⌉₊ < M := by
  have t := sum_slack z u e s
  have a : (∑ i ∈ X, (⌈(M:ℝ)*g i⌉₊:ℝ)) ≤ ∑ i ∈ X, ((M:ℝ)*g i+1) :=
    sum_le_sum fun i h => (Nat.ceil_lt_add_one
      (mul_nonneg (Nat.cast_nonneg _) (v i h))).le
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at a
  rw [← Nat.cast_lt (α:=ℝ),Nat.cast_sum]
  refine a.trans_lt (lt_of_mul_lt_mul_right ?_ z.le)
  linarith only [l,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg M)]

variable {ι α β σ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
  [DecidableEq β] {r : ℕ}
  (p : LocalRows r ι α β σ)
variable {q B : ℝ} {w : α → ℝ}

lemma LocalRows.menu_bound (i : ι) : 0 < #(p.menu i) ∧ #(p.menu i) ≤ r := by
  have t : p.menu i ⊆ (univ.filter (fun j => p.line j=p.line i)).erase i := by
    refine (p.offer_at i).trans ?_
    exact erase_subset_erase _ (filter_subset_filter _ (subset_univ _))
  have d := card_le_card t
  rw [card_erase_of_mem (show i ∈ univ.filter (fun j => p.line j=p.line i) from
    mem_filter.mpr ⟨mem_univ _,rfl⟩),p.size,Nat.add_sub_cancel] at d
  exact ⟨card_pos.mpr (p.choice i).1,d⟩

lemma LocalRows.integer_cost (c : Common q r)
    (v : ∀ i, p.w (p.slot i)=w (p.pt i))
    (a : ∀ x, ∃ n : ℕ, w x=n ∧ (n:ℝ) ≤ B) (i : ι) :
    ∃ m : ℤ, q*w (p.pt i)*p.cost i=m := by
  have h := p.menu_bound i
  obtain ⟨d,t⟩ := c.2.2 _ h.1 h.2
  obtain ⟨b,m⟩ := sum_integral (X:=p.menu i) (g:=p.w ∘ p.slot) (by
    intro j _
    obtain ⟨n,e,_⟩ := a (p.pt j)
    exact ⟨n,by simp only [Function.comp_apply,v,e,Int.cast_natCast]⟩)
  refine ⟨d*b,?_⟩
  rw [cost,← v i,mul_assoc,mul_div_cancel₀ _ (p.pos _).ne',Int.cast_mul,← t,← m,
    FactorCosts.price,den,div_mul_eq_mul_div,←mul_div_assoc]


noncomputable def LocalRows.label (M : ℕ) (i : ι) := ⌈(M:ℝ)*p.cost i⌉₊

def LocalRows.grid (M : ℕ) :=
  p.efficient ∧ ∀ x, (∑ i ∈ p.live with p.pt i=x, p.label M i) < M

lemma LocalRows.round_share (h : 2 ≤ r) (c : Common q r) (f : p.efficient)
    (v : ∀ i, p.w (p.slot i)=w (p.pt i))
    (a : ∀ x, 0 < w x ∧ ∃ n : ℕ, w x=n ∧ (n:ℝ) ≤ B) (g : den r * (q * B) ≤ M) :
    p.grid M := by
  refine ⟨f,fun x => ?_⟩
  have t : 0 < q := zero_lt_one.trans_le c.1
  obtain ⟨z,n,e,b⟩ := a x
  have p' := mul_pos t z
  apply ceil_capacity (g:=p.cost) p' _ _ (fun i _ => p.cost_nonneg i) (p.cheap x)
  · refine (mul_lt_mul_of_pos_right (p.degree h f x) p').trans_le ?_
    rw [e]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b t.le)
        (den_pos (show 0 < r by omega)).le).trans g
  · obtain ⟨d,u⟩ := c.2.1
    exact ⟨d*n,by rw [e,u,Int.cast_mul,Int.cast_natCast]⟩
  intro i l
  have m := p.integer_cost c v (fun x => (a x).2) i
  rwa [(mem_filter.mp l).2] at m

end Frankl.FiniteThreshold
