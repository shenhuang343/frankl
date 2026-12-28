module

public import Frankl.GeneratorMean

/-!
# An exact sequence of increasing families at the one-third threshold
-/

@[expose] public section
namespace Frankl.ClassAverage
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents EdgeStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def High (V : Finset α) (P : CubeFamily α) :=
  P ⊆ V.powerset ∧ ∀ X ∈ P, ∀ Y ⊆ V, X ⊆ Y → Y ∈ P

lemma High.closed (h : High V P) : Joined P :=
  fun _ x _ y => h.2 _ x _ (union_subset (mem_powerset.mp (h.1 x))
    (mem_powerset.mp (h.1 y))) subset_union_left

lemma High.full (h : High V P) : cone V P = P := by
  ext Y
  rw [mem_cone]
  exact ⟨fun ⟨s,_,x,u⟩ => h.2 _ x Y s u,fun y => ⟨mem_powerset.mp (h.1 y),Y,y,Subset.rfl⟩⟩

omit [DecidableEq α] in
lemma all_high (V : Finset α) : High V V.powerset :=
  ⟨Subset.rfl,fun _ _ _ d _ => mem_powerset.mpr d⟩

omit [DecidableEq α] in
lemma empty_high (V : Finset α) : High V ∅ :=
  ⟨empty_subset _,fun X x => False.elim (notMem_empty X x)⟩

lemma High.build (hi : i ∉ V) (p : High V P) (q : High V Q) (s : P ⊆ Q) :
    High (insert i V) (stack i P Q) := by
  unfold stack
  constructor
  · intro X x
    apply mem_powerset.mpr
    rcases mem_union.mp x with v|v
    · exact (mem_powerset.mp (p.1 v)).trans (subset_insert ..)
    obtain ⟨Y,y,rfl⟩ := mem_image.mp v
    exact insert_subset_insert i (mem_powerset.mp (q.1 y))
  intro X x Y u a
  have b : Y.erase i ⊆ V :=
    fun j v => (mem_insert.mp (u (mem_of_mem_erase v))).resolve_left (ne_of_mem_erase v)
  apply mem_union.mpr
  rcases mem_union.mp x with v|v
  · by_cases hit : i ∈ Y
    · have d : X ⊆ Y.erase i := fun j t => mem_erase.mpr
        ⟨fun e => hi (e ▸ mem_powerset.mp (p.1 v) t),a t⟩
      exact .inr (mem_image.mpr ⟨_,q.2 _ (s v) _ b d,insert_erase hit⟩)
    rw [erase_eq_of_notMem hit] at b
    exact .inl (p.2 _ v _ b a)
  obtain ⟨Z,z,rfl⟩ := mem_image.mp v
  have hit := a (mem_insert_self ..)
  have d : Z ⊆ Y.erase i := fun j t => mem_erase.mpr
    ⟨fun e => hi (e ▸ mem_powerset.mp (q.1 z) t),a (mem_insert_of_mem t)⟩
  exact .inr (mem_image.mpr ⟨_,q.2 _ z _ b d,insert_erase hit⟩)

lemma mass_full (V : Finset α) : 2*mass V.powerset = (#V:ℝ) * 2^#V := by
  have u := Classes.variation V (fun _ => 1)
  simp only [sub_self,sum_const_zero,mul_one,sum_sub_distrib,← mul_sum,sum_const,
    nsmul_eq_mul,card_powerset] at u
  push_cast at u
  unfold mass
  linarith only [u]

def Model (V : Finset α) (P : CubeFamily α) :=
  High V P ∧ 3*#P+1=2^#V ∧ 2*mass P = (#V+2:ℝ)*#P

theorem Model.extend (h : Model V P) (hi : i ∉ V) (hj : j ∉ insert i V) :
    Model (insert j (insert i V)) (stack j ∅ (stack i P V.powerset)) := by
  obtain ⟨p,v,e⟩ := h
  have k := High.build hi p (all_high V) p.1
  have b := stack_size hi p.1 (all_high V).1
  rw [card_powerset] at b
  refine ⟨High.build hj (empty_high _) k (empty_subset _),?_,?_⟩
  · rw [stack_size hj (empty_high _).1 k.1,b,card_empty,card_insert_of_notMem hj,
      card_insert_of_notMem hi,pow_succ,pow_succ]
    omega
  rw [mass_stack hj (empty_high _).1 k.1,stack_size hj (empty_high _).1 k.1,b,
    mass_stack hi p.1 (all_high V).1,card_empty,card_powerset,card_insert_of_notMem hj,
    card_insert_of_notMem hi,show mass (∅ : CubeFamily α) = 0 by simp [mass]]
  push_cast
  linarith only [e,mass_full V]

theorem models (t : ℕ) :
    ∃ P : CubeFamily ℕ, Model (range (2*t)) P := by
  induction t with
  | zero => exact ⟨∅,empty_high _,by simp,by simp [mass]⟩
  | succ t ih =>
    obtain ⟨P,p⟩ := ih
    rw [Nat.mul_succ,range_add_one,range_add_one]
    exact ⟨_,p.extend (by simp) (by simp)⟩


end Frankl.ClassAverage
