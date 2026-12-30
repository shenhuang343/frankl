module

public import Frankl.NearTable

/-!
# Realizing a table on fresh external columns
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}
variable {I : Plan n} {a b : Entry n} {f : Fin n ↪ α} {N : ℕ}

def piece (e : Fin 4 ↪ α) (f : Fin n ↪ α) (a : Entry n) :=
  (value a.1).image (fun T => a.2.map f ∪ T.map e)

def realization (e : Fin 4 ↪ α) (f : Fin n ↪ α) (I : Plan n) := I.biUnion (piece e f)

lemma mem_piece : X ∈ piece e f a ↔ ∃ T ∈ value a.1, a.2.map f ∪ T.map e = X := mem_image

lemma realize_mem : X ∈ realization e f I ↔ ∃ a ∈ I, ∃ T ∈ value a.1,
    a.2.map f ∪ T.map e = X := by simp only [realization,mem_biUnion,mem_piece]

lemma Example.closed (r : Example I N) (e : Fin 4 ↪ α) (f : Fin n ↪ α) :
    Joined (realization e f I) := by
  intro X x Y y
  obtain ⟨a,v,T,t,rfl⟩ := realize_mem.mp x
  obtain ⟨b,w,D,d,rfl⟩ := realize_mem.mp y
  obtain ⟨g,h,j,l,m⟩ := r.close a v b w
  refine realize_mem.mpr ⟨g,h,_,part_closed _ _ (ordered l t) _ (ordered m d),?_⟩
  rw [← j,map_union,map_union,union_union_union_comm]

lemma Example.base (r : Example I N) (e : Fin 4 ↪ α) (f : Fin n ↪ α) (x : T ∈ core) :
    T.map e ∈ realization e f I :=
  realize_mem.mpr ⟨_,r.fits.1,T,x,by simp⟩

lemma Example.triples (r : Example I N) (e : Fin 4 ↪ α) (f : Fin n ↪ α) :
    OnlyTwo e (realization e f I) := by
  ext X
  rw [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨x,v⟩
    obtain ⟨a,w,T,t,rfl⟩ := realize_mem.mp x
    rcases r.fits.2.1 _ w with h|h
    · subst a
      change T ∈ core at t
      simp only [map_empty,empty_union,card_map] at v ⊢
      rcases (show ∀ T ∈ core, #T=3 → T=left ∨ T=right by decide) _ t v with rfl|rfl <;> simp
    have z := card_le_card (show a.2.map f ⊆ a.2.map f ∪ T.map e from subset_union_left)
    rw [card_map] at z
    omega
  rintro (rfl|rfl)
  · exact ⟨r.base e f (by decide),by rw [card_map];decide⟩
  exact ⟨r.base e f (by decide),by rw [card_map];decide⟩

lemma fits_outside (I : Plan n) (e : Fin 4 ↪ α) (f : Fin n ↪ α) :
    #(outside e (realization e f I)) ≤ n := by
  have v : outside e (realization e f I) ⊆ points f := by
    intro i x
    obtain ⟨y,w⟩ := mem_sdiff.mp x
    obtain ⟨X,u,d⟩ := mem_biUnion.mp y
    obtain ⟨a,_,T,_,rfl⟩ := realize_mem.mp u
    exact (map_subset_map.mpr (subset_univ a.2))
      ((mem_union.mp d).resolve_right (fun h => w (map_fit _ _ h)))
  simpa [points] using card_le_card v


end Frankl.NearOverlap
