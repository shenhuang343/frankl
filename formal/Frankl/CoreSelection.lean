module

public import Frankl.TripleCharge

/-!
# Selecting a three- or four-point subset before setting test weights
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {y : α → ℝ}

def Selected (y : α → ℝ) (X R : Finset α) : Prop :=
  R ⊆ X ∧ 2 ≤ #R ∧ ∀ (x : ℝ) (c : α → ℝ), 0 ≤ x → (∀ i ∈ X, x ≤ c i) →
    (#R = 4 ∧ cross c R ≤ ∑ i ∈ X, costAt 3 y c X i) ∨
    ∃ a b j, a ≠ b ∧ j ∉ ({a,b} : Finset α) ∧ R=insert j {a,b} ∧
     shortLimit x (c a) (c b) (c j) ≤ (∑ i ∈ X, costAt 3 y c X i)+
       ((c a)^2+(c b)^2+(c j)^2)

theorem select_core (u : #X = 4) (w : 0 ≤ y) (g : ∀ i ∈ X, 0 < y i)
    (p : ∀ i ∈ X, rate y (X.erase i) < y i) : ∃ R, Selected y X R := by
  have sr : 2 ≤ #X := by omega
  obtain ⟨Y,j,f⟩ := core_exists sr y
  have s := f.at_least_two p sr
  obtain ⟨d,z⟩ := f.outside_count (r:=3) u
  by_cases l : #Y=2
  · have e : #(X \ insert j Y)=1 := by omega
    obtain ⟨t,r⟩ := card_eq_one.mp e
    have tm : t ∈ X \ insert j Y := by rw [r];simp
    obtain ⟨tx,to'⟩ := mem_sdiff.mp tm
    have S : X.erase t = insert j Y := by
      symm
      apply eq_of_subset_of_card_le
      · exact subset_erase.mpr ⟨insert_subset f.center f.inside,to'⟩
      rw [card_erase_of_mem tx,u,card_insert_of_notMem f.outside,l]
    obtain ⟨a,b,ab,m⟩ := card_eq_two.mp l
    refine ⟨insert j Y,insert_subset f.center f.inside,
      by rw [card_insert_of_notMem f.outside,l];decide,?_⟩
    intro x c h v
    exact Or.inr ⟨a,b,j,ab,m ▸ f.outside,by rw [m],short_bound u w g p f l ab m tx S h c v⟩
  have k : #Y=3 := by omega
  have h : insert j Y = X := eq_of_subset_of_card_le (insert_subset f.center f.inside)
    (by rw [card_insert_of_notMem f.outside];omega)
  refine ⟨X,Subset.rfl,sr,?_⟩
  intro x c _ _
  have b := f.square (r:=3) (a:=1) u sr g c (by rw [k];simp)
  rw [one_mul,add_comm,← sum_insert f.outside,h] at b
  simp only [paid,sum_add_distrib] at b
  exact Or.inl ⟨u,by rw [cross,squares,sub_le_iff_le_add];exact b⟩

lemma distinct_selections (p : P ⊆ V.powerset) (l : SimpleLinks V P)
    {f : Finset α → Finset α} (h : ∀ X ∈ P, Selected y X (f X)) :
    Set.InjOn f (P : Set (Finset α)) := by
  intro X hx Y hy e
  have x := h X hx
  have y' := h Y hy
  obtain ⟨i,u,j,v,d⟩ := one_lt_card.mp x.2.1
  have ix := x.1 u
  have iy := y'.1 (e ▸ u)
  have a := mem_powerset.mp (p hx) ix
  have b := mem_powerset.mp (p hx) (x.1 v)
  have g := card_le_one.mp (l i a j (mem_erase.mpr ⟨d.symm,b⟩))
  have k := g (X.erase i) (mem_filter.mpr ⟨mem_image.mpr
    ⟨X,mem_filter.mpr ⟨hx,ix⟩,rfl⟩,mem_erase.mpr ⟨d.symm,x.1 v⟩⟩) (Y.erase i)
    (mem_filter.mpr ⟨mem_image.mpr ⟨Y,mem_filter.mpr ⟨hy,iy⟩,rfl⟩,
      mem_erase.mpr ⟨d.symm,y'.1 (e ▸ v)⟩⟩)
  exact erase_inj P i (mem_filter.mpr ⟨hx,ix⟩) (mem_filter.mpr ⟨hy,iy⟩) k


end Frankl.FourLevels
