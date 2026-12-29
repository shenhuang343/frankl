module

public import Frankl.ListPrices

/-!
# Matching by multiplicities with unused seats allowed
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {T : Type} [DecidableEq T] {R C : Type*}
  {d : R → Basket T} {b : C → Basket T}
  {k v : ℝ} {S : Finset T}

variable {I : Type} [Fintype I] {x y : Basket T}

def Basket.join (f : I → Basket T) : Basket T where
  slots := Σ i, (f i).slots
  draw := fun j => (f j.1).draw j.2

lemma Basket.count_join (f : I → Basket T) (t : T) :
    (Basket.join f).count t = ∑ i, (f i).count t := by
  rw [Basket.count,card_filter]
  change (∑ i : Σ j, (f j).slots, if (f i.fst).draw i.snd=t then 1 else 0) = _
  rw [Fintype.sum_sigma]
  exact sum_congr rfl (fun i _ => (card_filter _ _).symm)

lemma Basket.matching (h : ∀ t, x.count t ≤ y.count t) :
    ∃ e : x.slots ↪ y.slots, ∀ i, y.draw (e i)=x.draw i := by
  have m (t : T) : Nonempty ({i // x.draw i=t} ↪ {j // y.draw j=t}) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact h t
  let e := fun t => (m t).some
  let g := fun i => e (x.draw i) ⟨i,rfl⟩
  have j : Function.Injective (fun i => (g i).val) := by
    intro i k l
    have d : x.draw i=x.draw k :=
      (g i).property.symm.trans ((congrArg y.draw l).trans (g k).property)
    change (e (x.draw i) ⟨i,rfl⟩).val=(e (x.draw k) ⟨k,rfl⟩).val at l
    have s : (e (x.draw i) ⟨i,rfl⟩).val=(e (x.draw i) ⟨k,d.symm⟩).val := by
      exact l.trans (by generalize x.draw i = u at d ⊢;subst u;rfl)
    exact congrArg Subtype.val ((e (x.draw i)).injective (Subtype.ext s))
  exact ⟨⟨_,j⟩,fun i => (g i).property⟩

variable [DecidableEq I] {c : T → ℝ} {f : I → Basket T}

lemma Basket.distribute (h : ∀ t, x.count t ≤ ∑ i, (f i).count t)
    (a : ∀ t, 0 ≤ c t) :
    ∃ g : x.slots → I, ∀ i, (∑ j with g j=i, c (x.draw j)) ≤ (f i).total c := by
  classical
  obtain ⟨e,b⟩ := Basket.matching (x:=x) (y:=Basket.join f)
    (fun t => by rw [Basket.count_join];exact h t)
  let r := fun j => (e j).1
  refine ⟨r,fun i => ?_⟩
  let z (j : Σ w, (f w).slots) := if j.1=i then c ((f j.1).draw j.2) else 0
  have u : ∑ j, z j = (f i).total c := by
    rw [Fintype.sum_sigma]
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [z,Basket.total]
    intro j _ h
    simp [z,h]
  rw [← u]
  refine sum_le_sum_of_injOn (fun j => e j) e.injective.injOn (subset_univ _) ?_ ?_
  · intro j p
    exact le_of_eq (by
      rw [show z (e j) = c ((Basket.join f).draw (e j)) from
        ite_eq_left (show (e j).1=i from (mem_filter.mp p).2),b])
  intro j _ _
  unfold z
  split
  · exact a _
  exact le_rfl

end Frankl.FiniteThreshold
