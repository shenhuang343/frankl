module

public import Frankl.ProductBalance

/-!
# Cyclic rotations put every component in every test position
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights StopEvents Classes SingleFace Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {β γ ι : Type*} {I : Finset ι} {v : ι → Finset α}
  {b : ι → CubeFamily α} {h : ι → β → CubeFamily α} {R : β → CubeFamily α}

lemma ListOn.reindex (l : ListOn V B R) (f : γ → β) : ListOn V B (R ∘ f) :=
  ⟨l.fit,l.closed,l.empty,fun _ => l.fits _,fun _ => l.joins _,fun _ => l.sub _⟩

lemma Products.reindex (g : Products I v b h B R) (f : γ → β) :
    Products I v b (fun i => h i ∘ f) B (R ∘ f) :=
  ⟨g.listed.reindex f,g.includes,g.size,fun _ => g.sizes _,g.baseMark,fun _ => g.testMark _⟩

variable [Fintype β] [AddGroup β] {a : β → Finset α} {E : β → CubeFamily α}
  {T D : β → β → CubeFamily α} {s t : β → ℕ}

def turn (R : β → β → CubeFamily α) (i w : β) := R i (i+w)

omit [Fintype β] in
lemma turned_list (p : ∀ i, ListOn (a i) (E i) (T i)) (i : β) :
    ListOn (a i) (E i) (turn T i) := (p i).reindex (fun w => i+w)

omit [DecidableEq α] in
lemma turned_size (y : ∀ i w, #(T i w) = s w) (w : β) :
    (∏ i, #(turn T i w)) = ∏ i, s i := by
  simp only [turn,y]
  exact Equiv.prod_comp (Equiv.addRight w) s

lemma turned_total (T : β → β → CubeFamily α) (i : β) (j : α) :
    (∑ w, relative j (turn T i w)) = ∑ w, relative j (T i w) :=
  Equiv.sum_comp (Equiv.addLeft i) (fun w => relative j (T i w))

theorem one_rotation (d : (Set.univ : Set β).PairwiseDisjoint a)
    (p : ∀ i, ListOn (a i) (E i) (T i)) (y : ∀ i w, #(T i w) = s w)
    (l : ∀ i, ∀ j ∈ a i, (∑ w, relative j (T i w)) ≤ -1) :
    ∃ B R, Products univ a E (turn T) B R ∧ Wins (univ.biUnion a) B R := by
  have f : ∀ i ∈ (univ : Finset β), ListOn (a i) (E i) (turn T i) :=
    fun i _ => turned_list p i
  obtain ⟨B,R,g⟩ := product_lists (by simpa using d) f
  exact ⟨B,R,g,total_nonpos g f (turned_size y) (fun i _ j u => by
    rw [turned_total];exact l i j u)⟩


theorem two_rotations (d : (Set.univ : Set β).PairwiseDisjoint a)
    (p : ∀ i, ListOn (a i) (E i) (T i)) (q : ∀ i, ListOn (a i) (E i) (D i))
    (y : ∀ i w, #(T i w) = s w) (z : ∀ i w, #(D i w) = t w)
    (l : ∀ i, ∀ j ∈ a i, ((∏ w, s w):ℕ)*(∑ w, relative j (T i w)) +
      ((∏ w, t w):ℕ)*(∑ w, relative j (D i w)) ≤ -((∏ k, #(E k):ℕ):ℝ)) :
    ∃ (B : CubeFamily α) (R : β ⊕ β → CubeFamily α), ListOn (univ.biUnion a) B R ∧
      (∀ i, E i ⊆ B) ∧ Wins (univ.biUnion a) B R := by
  let H := fun i => Sum.elim (turn T i) (turn D i)
  have f : ∀ i ∈ (univ : Finset β), ListOn (a i) (E i) (H i) := by
    intro i _
    refine ⟨(p i).fit,(p i).closed,(p i).empty,?_,?_,?_⟩
    · rintro (w|w)
      · exact (turned_list p i).fits w
      exact (turned_list q i).fits w
    · rintro (w|w)
      · exact (turned_list p i).joins w
      exact (turned_list q i).joins w
    rintro (w|w)
    · exact (turned_list p i).sub w
    exact (turned_list q i).sub w
  obtain ⟨B,R,g⟩ := product_lists (by simpa using d) f
  refine ⟨B,R,g.listed,fun i => g.includes i (mem_univ _),?_⟩
  have u : Products univ a E (turn T) B (R ∘ Sum.inl) := g.reindex Sum.inl
  have v : Products univ a E (turn D) B (R ∘ Sum.inr) := g.reindex Sum.inr
  have e : R = fun x => Sum.elim (R ∘ Sum.inl) (R ∘ Sum.inr) x := by
    funext x
    cases x <;> rfl
  rw [e]
  refine two_sizes u (fun i _ => turned_list p i) (turned_size y) v
    (fun i _ => turned_list q i) (turned_size z) (fun i _ j hj => ?_)
  rw [turned_total,turned_total,g.size]
  exact l i j hj

end Frankl.RepeatedBlocks
