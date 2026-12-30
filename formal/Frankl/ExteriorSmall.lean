module

public import Frankl.ExteriorMinimum

/-!
# The optimum outer peak for the first two equality sizes
-/

@[expose] public section
namespace Frankl.Exterior
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {g : Cells → CubeFamily α} {n t : ℕ}

lemma two_hits (c : Joined H) (l : 3 ≤ #H) : ∃ i, 2 ≤ degree H i := by
  obtain ⟨U,u,f,_⟩ := top_row c (by omega)
  have n : ¬H ⊆ {∅,U} := by
    intro h
    have s := card_le_card h
    have v := card_insert_le (∅ : Finset α) {U}
    rw [card_singleton] at v
    omega
  obtain ⟨X,x,z⟩ := not_subset.mp n
  simp only [mem_insert,mem_singleton,not_or] at z
  obtain ⟨i,w⟩ := ne_empty_iff_nonempty.mp z.1
  have g := mem_powerset.mp (f x) w
  have v : {X,U} ⊆ H.filter (i ∈ ·) := insert_subset (mem_filter.mpr ⟨x,w⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨u,g⟩))
  exact ⟨i,by simpa only [card_pair z.2,degree] using card_le_card v⟩

theorem first_peak [Infinite α] (e : Fin 4 ↪ α) :
    IsLeast {t | Outer e 0 t} 68 := by
  have a : Profile α 2 1 := four_profile e (B:={∅,univ}) (by
    unfold LocalWeights.Joined;decide) (by decide) (by decide)
  exact minimum e 0 (q:=1) ⟨a,fun _ h => Profile.pos h (by decide)⟩

theorem second_peak [Infinite α] (e : Fin 4 ↪ α) :
    IsLeast {t | Outer e 1 t} 123 := by
  have a : Profile α 3 2 := four_profile e (B:={∅,spine,univ}) (by
    unfold LocalWeights.Joined;decide) (by decide) (by decide)
  refine minimum e 1 (q:=2) ⟨a,?_⟩
  rintro t ⟨F,c,n,h⟩
  obtain ⟨i,d⟩ := two_hits c (by omega)
  exact d.trans (h i)

theorem sharp137 (e : Fin 4 ↪ α) [Infinite α] : ∃ H, Joined H ∧ Triples e H ∧ #H=137 ∧
    (∀ j, degree H (e j) = 68) ∧ (∀ i ∈ outside e H, degree H i ≤ 123) ∧
    ∃ i ∈ outside e H, degree H i = 123 := by
  obtain ⟨H,r,d⟩ := (second_peak e).1
  have f : Forces α (1+2) 2 := fun _ c n => two_hits c (by omega)
  obtain ⟨i,u,y⟩ := transfer e f (by decide) H r
  exact ⟨H,r.closed,r.triples,r.size,r.all_counts,d,i,u,le_antisymm (d i u) y⟩


end Frankl.Exterior
