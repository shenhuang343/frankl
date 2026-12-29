module

public import Frankl.LiftProfile
public import Frankl.CriticalSystem

/-!
# A connected induced subsystem retaining every incident edge
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound Critical

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

def Sealed (P : CubeFamily α) (V : Finset α) :=
  ∀ i ∈ V, ∀ X ∈ P, i ∈ X → X ⊆ V

def part (P : CubeFamily α) (V : Finset α) := P.filter (· ⊆ V)

lemma part_fit (P : CubeFamily α) (V : Finset α) : part P V ⊆ V.powerset :=
  fun _ h => mem_powerset.mpr (mem_filter.mp h).2

lemma Sealed.same (h : Sealed P V) (a : i ∈ V) :
    (part P V).filter (i ∈ ·) = P.filter (i ∈ ·) := by
  ext E
  simp only [part,mem_filter]
  exact ⟨fun x => ⟨x.1.1,x.2⟩,fun x => ⟨⟨x.1,h i a E x.1 x.2⟩,x.2⟩⟩

lemma component (a : (P.biUnion id).Nonempty) :
    ∃ V ⊆ P.biUnion id, V.Nonempty ∧ Sealed P V ∧ Connected V (part P V) := by
  classical
  let C := (P.biUnion id).powerset.filter fun V => V.Nonempty ∧ Sealed P V
  have h : P.biUnion id ∈ C :=
    mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,a,fun _ _ X hx _ i hi =>
      mem_biUnion.mpr ⟨X,hx,hi⟩⟩
  obtain ⟨V,v,least⟩ := exists_min_image C card ⟨_,h⟩
  obtain ⟨s,y,z⟩ := mem_filter.mp v
  have b := mem_powerset.mp s
  refine ⟨V,b,y,z,?_⟩
  intro W d n w
  have j : Sealed P W := fun i hi X hx e =>
    w i hi X (mem_filter.mpr ⟨hx,z i (d hi) X hx e⟩) e
  have l := least W (mem_filter.mpr ⟨mem_powerset.mpr (d.trans b),n,j⟩)
  exact (eq_of_subset_of_card_le d l).ge

omit [DecidableEq α] in
lemma Profile.present {f : α → Cell} {d t w : ℝ} (p : Profile X f d t w)
    (a : 0 < t) (b : t < d) (s : Bool) : ∃ i ∈ X, (f i).1=s := by
  by_contra! e
  cases s
  · have j : ∀ i ∈ X, digit (f i).1 = 1 := by
      intro i hi
      simp [digit,show (f i).1 = true by simpa using e i hi]
    rw [← p.first,sum_congr rfl j,sum_const,nsmul_eq_mul,mul_one,p.size] at b
    exact lt_irrefl _ b
  have j : ∀ i ∈ X, digit (f i).1 = 0 := by
    intro i hi
    simp [digit,e i hi]
  rw [← p.first,sum_eq_zero j] at a
  exact lt_irrefl _ a

end Frankl.FourLevels
