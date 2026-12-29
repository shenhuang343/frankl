module

public import Frankl.AssignList

/-!
# Reading a finite list of labeled positions on one row
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


structure LabelRow (r : ℕ) {T : Type} (c : T → ℝ) where
  slots : Type
  [fin : Fintype slots]
  [eq : DecidableEq slots]
  size : Fintype.card slots=r+1
  live : Finset slots
  w : slots → ℝ
  pos : ∀ i, 0 < w i
  menu : slots → Finset slots
  choice : ∀ i, (menu i).Nonempty ∧ menu i ⊆ live.erase i
  label : slots → T
  paid : ∀ i ∈ live, FactorCosts.price w (menu i)/w i ≤ c (label i)

attribute [instance] LabelRow.fin LabelRow.eq

variable {T : Type} {c : T → ℝ} {r : ℕ}
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (f : I → LabelRow r c)

def LabelRow.demand (e : LabelRow r c) : Basket T where
  slots := ↥e.live
  draw := fun i => e.label i.val

lemma LabelRow.live_nonempty (e : LabelRow r c) : e.live.Nonempty := by
  have t : 0 < Fintype.card e.slots := by rw [e.size];omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp t
  exact (e.choice i).1.mono ((e.choice i).2.trans (erase_subset ..))

abbrev Locations := Σ i, (f i).slots

def keepLoc : Finset (Locations f) :=
  univ.filter fun j => j.2 ∈ (f j.1).live

def atLoc (j : Locations f) := (f j.1).label j.2

def activeList : Basket T where
  slots := ↥(keepLoc f)
  draw := fun j => atLoc f j.val

omit [DecidableEq I] in
lemma active_count [DecidableEq T] (t : T) :
    (activeList f).count t = ∑ i, (f i).demand.count t := by
  rw [Basket.count,card_filter]
  change (∑ i : ↥(keepLoc f), if atLoc f i.val=t then 1 else 0) = _
  rw [sum_coe_sort (keepLoc f) (fun i => if atLoc f i=t then 1 else 0),
    keepLoc,sum_filter,Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Basket.count,card_filter]
  change (∑ j, if j ∈ (f i).live then (if (f i).label j=t then 1 else 0) else 0) =
    (∑ j : ↥(f i).live, if (f i).label j.val=t then 1 else 0)
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_coe_sort (f i).live
    (fun j => if (f i).label j=t then 1 else 0)]

noncomputable def locWeight (j : Locations f) := (f j.1).w j.2

def locChoice (j : Locations f) : Finset (Locations f) := ((f j.1).menu j.2).image
    (Sigma.mk j.1)

omit [Fintype I] in
lemma loc_price (j : Locations f) :
    FactorCosts.price (locWeight f) (locChoice f j) =
      FactorCosts.price (f j.1).w ((f j.1).menu j.2) := by
  exact copy_price (fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj e).2) (fun _ _ => rfl)

lemma loc_size (i : I) : #(univ.filter fun j : Locations f => j.1=i) = r+1 := by
  have t : (univ.filter fun j : Locations f => j.1=i) =
      univ.image (Sigma.mk (β:=fun i => (f i).slots) i) := by
    ext ⟨l,j⟩
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro rfl
      exact ⟨j,rfl⟩
    rintro ⟨_,m⟩
    exact (congrArg Sigma.fst m).symm
  rw [t,card_image_of_injective _ (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2),
    card_univ,(f i).size]

end Frankl.FiniteThreshold
