module

public import Frankl.PairBinaryEnds

/-!
# The two lowest bits contribute at most three units
-/

@[expose] public section
namespace Frankl.PairCore
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}

lemma Segment.bonus {D : CubeFamily ℕ} (d : Segment n k D) (h : 2 ≤ n) :
    bonusSum (range n) (range 2) D ≤ 3/(2:ℝ)^n := by
  have a := d.bit 0 (mem_range.mpr (by omega))
  have b := d.bit 1 (mem_range.mpr (by omega))
  rw [bonusSum,show range 2 = {0,1} by decide,sum_pair (by decide)]
  rw [QuarterFC.direction,QuarterFC.direction,card_range,← add_div]
  exact div_le_div_of_nonneg_right (by norm_num at a b;linarith only [a,b]) (by positivity)

lemma Segment.cost {D : CubeFamily ℕ} (d : Segment n k D) (h : 2 ≤ n) :
    charge (range n) (range 2) D ≤ (24*phi n k+3:ℝ)/2^n := by
  rw [charge,rim,d.sum,card_range,add_div,mul_div_assoc]
  exact add_le_add le_rfl (d.bonus h)

lemma Segment.excludes {D : CubeFamily ℕ} (d : Segment n (2^n-k) D) (h : 2 ≤ n)
    (b : k ≤ 2^n) (w : 6*phi n k < 25*(k:ℤ)) :
    charge (range n) (range 2) D < 100*(1-QuarterFC.level (range n) D) := by
  have g := d.cost h
  rw [EdgeStability.reflection b] at g
  have e : 24*phi n k+3 < 100*(k:ℤ) := by omega
  have x : (24:ℝ)*phi n k+3 < 100*k := by exact_mod_cast e
  apply lt_of_le_of_lt g
  rw [QuarterFC.level,d.size,card_range,Nat.cast_sub b]
  push_cast
  field_simp
  linarith only [x]

def Bad (n k : ℕ) : Prop :=
  ∃ (V : Finset ℕ) (p q : ℕ) (P : CubeFamily ℕ),
    #V + 2 = n ∧ p ∉ V ∧ q ∉ V ∧ p ≠ q ∧
    P ⊆ (insert p (insert q V)).powerset ∧ ∅ ∈ P ∧ Joined P ∧
    #(top p q V (unions P)) = k ∧ #P = k+1 ∧ ¬FC (insert p (insert q V)) P

theorem bad_of_together {V : Finset ℕ} {p q : ℕ} {A : CubeFamily ℕ}
    (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q) (a : A ⊆ V.powerset)
    (d : Joined A) (n : ¬FC (insert p (insert q V)) (together p q A)) :
    Bad (#V+2) #A := by
  let P := together p q A
  have b := together_fit p q a
  have z : ∅ ∉ P := by
    intro h
    obtain ⟨_,_,e⟩ := together_mem.mp h
    simp at e
  have j : Joined P := fixed_closed p (fixed_closed q d)
  have t : unions (insert ∅ P) = insert ∅ P := by
    have g := generated (empty_joined j) (Subset.rfl (s:=insert ∅ P))
    have l := includes (insert ∅ P)
    simp only [insert_idem] at g l
    exact Subset.antisymm g l
  refine ⟨V,p,q,insert ∅ P,rfl,op,oq,pq,
    insert_subset_iff.mpr ⟨mem_powerset.mpr (empty_subset _),b⟩,mem_insert_self ..,
    empty_joined j,?_,?_,zero_insert n⟩
  · rw [t,top_together op oq a]
  rw [card_insert_of_notMem z,together_card op oq pq a]

end Frankl.PairCore
