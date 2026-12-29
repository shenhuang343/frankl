module

public import Frankl.LabelRow

/-!
# Allocating active positions to points and preserving their assigned costs
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {T : Type} {c : T → ℝ} {r : ℕ}
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (f : I → LabelRow r c)

abbrev Allowed (c : T → ℝ) := {x : Basket T // x.total c < 1}

lemma allowed_singletons (h : ∀ t, c t < 1) : Singles (fun x : Allowed c => x.val) := by
  intro p v a t
  let x : Basket T := { slots := Unit, draw := fun _ => t }
  have u : x.total c < 1 := by simpa [Basket.total,x] using h t
  simpa [x,Basket.total] using a ⟨x,u⟩

lemma assign [DecidableEq T] [Nonempty J] (g : J → Allowed c) (a : ∀ t, 0 ≤ c t)
    (h : ∀ t, ∑ i, (f i).demand.count t ≤ ∑ j, (g j).val.count t) :
    ∃ owner : Locations f → J, ∀ x, (∑ j ∈ keepLoc f with owner j=x, c (atLoc f j)) < 1 := by
  obtain ⟨w,b⟩ := Basket.distribute (x:=activeList f) (f:=fun i => (g i).val)
    (fun t => by rw [active_count];exact h t) a
  let z : J := Classical.arbitrary J
  let owner := fun i => if t : i ∈ keepLoc f then w ⟨i,t⟩ else z
  refine ⟨owner,fun x => lt_of_le_of_lt ?_ (g x).property⟩
  refine le_trans (le_of_eq ?_) (b x)
  rw [sum_filter,sum_filter]
  change _ = ∑ j : ↥(keepLoc f), if w j=x then c (atLoc f j.val) else 0
  rw [←sum_coe_sort (keepLoc f) (fun i => if owner i=x then c (atLoc f i) else 0)]
  exact sum_congr rfl fun j _ => by simp [owner,j.property]

omit [Fintype I] in
lemma loc_fee (j : Locations f) (a : j.2 ∈ (f j.1).live) :
    FactorCosts.price (locWeight f ∘ id) (locChoice f j)/locWeight f j ≤ c (atLoc f j) := by
  rw [Function.comp_id,loc_price]
  exact (f j.1).paid _ a

noncomputable def locationsTable {owner : Locations f → J}
    (h : ∀ x, (∑ j ∈ keepLoc f with owner j=x, c (atLoc f j)) < 1) :
    LocalRows r (Locations f) J I (Locations f) where
  pt := owner
  line := Sigma.fst
  live := keepLoc f
  slot := id
  w := locWeight f
  pos := fun j => (f j.1).pos j.2
  menu := locChoice f
  size := loc_size f
  choice := by
    intro i
    obtain ⟨v,u⟩ := (f i.1).choice i.2
    refine ⟨v.image _,?_,?_⟩
    · intro j a
      obtain ⟨l,m,rfl⟩ := mem_image.mp a
      exact mem_filter.mpr ⟨mem_univ _,mem_of_mem_erase (u m)⟩
    intro j a
    obtain ⟨l,m,rfl⟩ := mem_image.mp a
    refine ⟨rfl,?_⟩
    intro e
    exact (mem_erase.mp (u m)).1 (eq_of_heq (Sigma.mk.inj e).2)
  cheap := fun x => lt_of_le_of_lt (sum_le_sum fun j u =>
    loc_fee f j (mem_filter.mp (mem_filter.mp u).1).2) (h x)

end Frankl.FiniteThreshold
