module

public import Frankl.PairSharpLimit

/-!
# Small transversals and the first three dimensions
-/

@[expose] public section
namespace Frankl.PairSharp
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}

theorem transversal_mass (v : Dual V A f m) (u : U ⊆ V) (g : A ⊆ touch V U) :
    m ≤ ∑ i ∈ U, f i := by
  have a := v.principal g (touch_cut ..)
  rw [touch_level u,touch_cash u,sub_sub_cancel,mul_one_div] at a
  exact (div_le_div_iff_of_pos_right (by positivity)).mp a

theorem short_transversal [Infinite α] (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (u : U ⊆ V) (h : #U ≤ 2) (g : A ⊆ touch V U) :
    ¬FC (insert p (insert q V)) (together p q A) := by
  intro s
  obtain ⟨f,m,v⟩ := dual_of_fc op oq pq (g.trans (touch_cut ..).fit) s
  have b := sum_le_sum (s:=U) fun i hi => v.third (u hi)
  rw [← mul_sum,sum_const,nsmul_eq_mul] at b
  have a : (#U:ℝ) ≤ 2 := by exact_mod_cast h
  linarith only [transversal_mass v u g,b,mul_le_mul_of_nonneg_right a v.mass.le,v.mass]

lemma tiny_floor (h : n ≤ 2) : ⌊target * 2^n⌋₊ = 2^n-1 := by
  apply (Nat.floor_eq_iff (target_pos _)).mpr
  rcases show n = 0 ∨ n = 1 ∨ n = 2 by omega with rfl|rfl|rfl <;> norm_num <;>
    constructor <;> linarith only [target_bounds.1,target_bounds.2]

theorem tiny_example (h : n ≤ 2) : Pure n ⌊target * 2^n⌋₊ := by
  have d := touch_cut (range n) (range n)
  have a : n+1 ∉ range n := by simp
  have b : n+1 ≠ n := by omega
  have u : #((range n)) ≤ 2 := by rwa [card_range]
  refine ⟨range n,n+1,n,_,card_range _,a,notMem_range_self,b,d.fit,cut_joined d,?_,
    short_transversal a notMem_range_self b Subset.rfl u Subset.rfl⟩
  have z := touch_size (Subset.refl (range n))
  simp at z
  rw [tiny_floor h]
  omega


end Frankl.PairSharp
