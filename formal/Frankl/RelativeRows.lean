module

public import Frankl.RelativeSize
public import Frankl.RankMatching
public import Frankl.WeakBias

/-!
# Relative sizes of fibres, complete edges and upper subfamilies
-/

@[expose] public section
namespace Frankl.UnionImage
open Finset LocalWeights BasePattern WeakBias

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


open Real

lemma upper_stable (h : Joined Q) (u : RankMatching.Upper Q P) : Stable Q P := by
  have v : ∀ X ∈ P, ∀ Y ∈ Q, X ∪ Y ∈ P :=
    fun X x Y y => u.2 X x _ (h _ (u.1 x) Y y) subset_union_left
  exact ⟨fun X x Y y => v X x Y (u.1 y),v⟩

theorem upper_family (a : Q ⊆ V.powerset) (h : Joined Q) (u : RankMatching.Upper Q P)
    (w : P.Nonempty) :
    log #Q / log 2 - log #P / (2*log 2) ≤ (∑ X ∈ P, (#X:ℝ)) / #P :=
  average a (u.1.trans a) (upper_stable h u) (w.mono u.1) w

lemma edge_stable (h : Joined A) (i : α) :
    Stable (without A i) (bases A i) := by
  have v : ∀ X ∈ bases A i, ∀ Y ∈ without A i, X ∪ Y ∈ bases A i := by
    intro X x Y y
    rw [union_comm]
    exact (mem_filter.mp (BasePattern.join h x y)).1
  exact ⟨fun X x Y y => v X x Y (mem_filter.mp y).1,v⟩

theorem edges (a : A ⊆ V.powerset) (h : Joined A) (i : α) (r : ℕ) :
    #(bases A i) * (r+1) * #(without A i) ≤
      ((∑ X ∈ bases A i, #X) + Frankl.F #(bases A i)) * #(without A i) +
        #(bases A i) * 2^r := by
  have q : without A i ⊆ V.powerset := (filter_subset ..).trans a
  exact rank_bound q ((filter_subset ..).trans q) (edge_stable h i) r

/-- A convenient form with a lower bound on the multiplier. -/
theorem edges_at (a : A ⊆ V.powerset) (h : Joined A) {u : ℕ}
    (hu : u ≤ #(without A i)) (r : ℕ) :
    #(bases A i) * (r+1) * u ≤
      ((∑ X ∈ bases A i, #X) + Frankl.F #(bases A i)) * u + #(bases A i) * 2^r := by
  have k := edges a h i r
  let s := (∑ X ∈ bases A i, #X) + Frankl.F #(bases A i)
  let t := #(bases A i) * (r+1)
  by_cases l : t ≤ s
  · exact (Nat.mul_le_mul_right _ l).trans (Nat.le_add_right ..)
  have j := Nat.mul_le_mul_left (t-s) hu
  rw [Nat.sub_mul,Nat.sub_mul] at j
  change t * #(without A i) ≤ s * #(without A i) + _ at k
  change t * u ≤ s * u + _
  omega

def below (A : CubeFamily α) (V Z : Finset α) :=
  (A.filter (fun X => X \ V ⊆ Z)).image (fun X => X ∩ V)

theorem nested_stable (h : Joined A) : Stable (below A V Z) (fibre A V Z) := by
  refine ⟨(fibre_stable (S:=V) (Z:=Z) h (empty_subset _) (empty_subset _)).1,?_⟩
  intro X x Y y
  obtain ⟨D,d,v,rfl⟩ := mem_fibre.mp x
  obtain ⟨E,e,rfl⟩ := mem_image.mp y
  obtain ⟨g,w⟩ := mem_filter.mp e
  refine mem_fibre.mpr ⟨_,h D d E g,?_,union_inter_distrib_right ..⟩
  rw [union_sdiff_distrib,v,union_eq_left.mpr w]

theorem fibre_average (h : Joined A) (w : (fibre A V Z).Nonempty) :
    log #(below A V Z) / log 2 - log #(fibre A V Z) / (2*log 2) ≤
      (∑ X ∈ fibre A V Z, (#X:ℝ)) / #(fibre A V Z) := by
  have a : below A V Z ⊆ V.powerset := by
    intro x hx
    obtain ⟨_,_,rfl⟩ := mem_image.mp hx
    exact mem_powerset.mpr inter_subset_right
  have v : fibre A V Z ⊆ below A V Z := by
    intro x hx
    obtain ⟨X,y,z,rfl⟩ := mem_fibre.mp hx
    exact mem_image.mpr ⟨X,mem_filter.mpr ⟨y,z.le⟩,rfl⟩
  exact average a fibre_internal (nested_stable h) (w.mono v) w


theorem fifteen (a : A ⊆ V.powerset) (h : Joined A)
    (hu : 366 ≤ #(without A i)) (e : #(bases A i) = 15) :
    102 ≤ ∑ X ∈ bases A i, #X := by
  have g := edges_at a h hu 9
  rw [e, show Frankl.F 15 = 28 by
    decide +kernel] at g
  omega

lemma small_cost {e : ℕ} (lo : 5 ≤ e) (hi : e ≤ 26) : 5*Frankl.F e ≤ 11*e := by
  have t : ∀ n ∈ Icc 5 26, 5*Frankl.F n ≤ 11*n := by
    decide +kernel
  exact t e (mem_Icc.mpr ⟨lo,hi⟩)

theorem score (a : A ⊆ V.powerset) (h : Joined A)
    (hu : 366 ≤ #(without A i)) (lo : 5 ≤ #(bases A i))
    (hi : #(bases A i) ≤ 26) :
    5149 + 133 * #(bases A i) < 8 * 731 + 99 + 16 * (∑ X ∈ bases A i, #X) := by
  have g := edges_at a h hu 9
  have b := small_cost lo hi
  omega

end Frankl.UnionImage
