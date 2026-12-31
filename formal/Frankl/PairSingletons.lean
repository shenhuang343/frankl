module

public import Frankl.PairAllModels

/-!
# Two constraints that every failure satisfies in every dimension
-/

@[expose] public section
namespace Frankl.PairAll
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration PairFinite PairFour PairCounting

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

def singles (V : Finset α) (A : CubeFamily α) := V.filter fun i => {i} ∈ A

lemma no_empty (pq : p ≠ q) (fail : ¬FC (insert p (insert q V)) (together p q A)) :
    ∅ ∉ A := by
  intro h
  apply fail
  refine subfamily (PairClosure.full_face (V:=∅) (p:=p) (q:=q)
    (notMem_empty _) (notMem_empty _) pq (A:={∅}) (P:=together p q A) ?_ ?_ ?_)
    (insert_subset_insert _ (insert_subset_insert _ (empty_subset _))) Subset.rfl
  · simp
  · norm_num
  · intro X x
    obtain rfl := mem_singleton.mp x
    exact together_mem.mpr ⟨_,h,rfl⟩

lemma all_nonempty (p q : α) (h : X.Nonempty) (r : ∀ i ∈ X, {i} ∈ A) :
    insert p (insert q X) ∈ unions (together p q A) := by
  induction X using Finset.induction_on with
  | empty => simp at h
  | @insert i X _ ih =>
    have l := FinerFC.includes (together p q A) (mem_insert_of_mem
      (together_mem.mpr ⟨_,r i (mem_insert_self ..),rfl⟩))
    rcases X.eq_empty_or_nonempty with rfl|x
    · exact l
    have k := union_closed _ _ l _ (ih x (fun j v => r j (mem_insert_of_mem v)))
    convert k using 1
    ext
    simp

theorem two_singles (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (fail : ¬FC (insert p (insert q V)) (together p q A)) : #(singles V A) ≤ 2 := by
  by_contra! h
  obtain ⟨U,u,g⟩ := exists_subset_card_eq (show 3 ≤ #(singles V A) from h)
  have v : U ⊆ V := u.trans (filter_subset ..)
  apply fail
  apply from_unions
  refine subfamily (PairClosure.full_face (fun c => op (v c)) (fun c => oq (v c)) pq
    (P:=unions (together p q A)) (A:=U.powerset.erase ∅) (erase_subset ..) ?_ ?_)
    (insert_subset_insert _ (insert_subset_insert _ v)) Subset.rfl
  · rw [card_erase_of_mem (by simp),card_powerset,g]
    norm_num
  intro X x
  obtain ⟨a,b⟩ := mem_erase.mp x
  exact all_nonempty _ _ (ne_empty_iff_nonempty.mp a)
    (fun _ w => (mem_filter.mp (u (mem_powerset.mp b w))).2)


end Frankl.PairAll
