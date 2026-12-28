module

public import Frankl.FullRows

/-!
# A sharp constraint on the size of the increasing part
-/

@[expose] public section
namespace Frankl.FullRows
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation Avoidance

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


structure Bound (N a x : ℕ) : Prop where
  third : 3*a ≤ N
  main : 30*a ≤ 7*N+15*x
  holes : 5*a ≤ N+5*x

variable {N a b h x y z : ℕ}

lemma compare (u : 3*h ≤ N) (v : x*h ≤ z*N) (w : x ≤ N) :
    3*h+x ≤ N+3*z := by
  rcases eq_zero_or_pos N with e|e
  · omega
  apply le_of_mul_le_mul_left _ e
  zify at *
  nlinarith only [v,mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr w)]

theorem step (s : Bound N a x) (p : 3*h ≤ N) (d : 2*b ≤ h+y)
    (e : b ≤ h) (t : x*h ≤ z*N) (m : z ≤ y) (q : x ≤ a) :
    Bound (N*2) (a+b) (z+y) := by
  obtain ⟨w,g,_⟩ := s
  have u := compare p t (by omega)
  have f := compare p (show 3*x*h ≤ 3*z*N by
    rw [mul_assoc,mul_assoc]
    exact Nat.mul_le_mul_left 3 t) (by omega)
  constructor <;> omega

lemma base (cl : Joined P) (r : Reduces P) (p : P ⊆ V.powerset) (n : #V = 3) :
    Bound (2^#V) #P #(inside V P) := by
  have d := (LevelGap.discrete cl r V).count
  rw [inter_eq_left.mpr p,n,show (LevelGap.bounds 3).count = 2 by decide] at d
  suffices 2 ≤ #P → 1 ≤ #(inside V P) by
    rw [n]
    constructor <;> omega
  intro q
  have mem : V ∈ P := by
    by_contra h
    have f : P ⊆ {∅} := by
      intro X x
      rcases eq_empty_or_nonempty X with e|e
      · exact mem_singleton.mpr e
      have v := three r x e
      have t := eq_of_subset_of_card_le (mem_powerset.mp (p x)) (by omega)
      exact False.elim (h (t ▸ x))
    have := card_le_card f
    rw [card_singleton] at this
    omega
  exact card_pos.mpr ⟨V,mem_inside.mpr ⟨Subset.rfl,fun Y y v =>
    (Subset.antisymm y v).symm ▸ mem⟩⟩

lemma build (hi : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset)
    (s : Stable A B) (u : 3*#(cone V B) ≤ 2^#V)
    (ih : Bound (2^#V) #A #(inside V A)) :
    Bound (2^#(insert i V)) #(stack i A B) #(inside (insert i V) (stack i A B)) := by
  have c := correlation (A:=A) b
  rw [bridge s] at c
  rw [stacked a b hi,stack_size hi a b,
    stack_size hi (inter_subset_left.trans (high V A).1) (high V B).1,
    card_insert_of_notMem hi,pow_succ]
  exact step ih u (doubles b s.1) (card_le_card (fun X x =>
    mem_cone.mpr ⟨mem_powerset.mp (b x),X,x,Subset.rfl⟩)) c
    (card_le_card inter_subset_right) (card_le_card sub)

theorem bound {P : CubeFamily α} {V : Finset α} (cl : Joined P) (r : Reduces P) (p : P ⊆ V.powerset) (n : 3 ≤ #V) :
    Bound (2^#V) #P #(inside V P) := by
  rcases n.eq_or_lt with e|e
  · exact base cl r p e.symm
  obtain ⟨i,v,u⟩ := pick r (show V.Nonempty by exact card_pos.mp (by omega))
  have a : P ∩ (V.erase i).powerset ⊆ (V.erase i).powerset := inter_subset_right
  have b : face₁ i (V.erase i) P ⊆ (V.erase i).powerset := filter_subset ..
  have t := bound (closed_part cl _) (downward r inter_subset_left) a
    (by have := card_erase_add_one v;omega)
  have d := build (notMem_erase i V) a b (stable_face cl i _) u.le t
  rw [← stack_identity P (notMem_erase i V),insert_erase v,inter_eq_left.mpr p] at d
  exact d
termination_by #V
decreasing_by exact card_erase_lt_of_mem v

end Frankl.FullRows
