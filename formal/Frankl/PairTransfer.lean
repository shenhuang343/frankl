module

public import Frankl.PairLiftCosts

/-!
# A reduced certificate on a face over two marks
-/

@[expose] public section
namespace Frankl.PairLimit
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

theorem Recipe.lifted (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (h : Recipe V A f) (ep : f p = 270) (eq : f q = 270)
    (hi : i ∈ insert p (insert q V))
    (y : Cut ((insert p (insert q V)).erase i) D)
    (l : ∀ X ∈ A, (insert p (insert q X)).erase i ∈ D ∨ i ∉ insert p (insert q X)) :
    f i*(1-QuarterFC.level ((insert p (insert q V)).erase i) D) ≤
      cash ((insert p (insert q V)).erase i) D f := by
  have op' : p ∉ insert q V := by simp [pq,op]
  rcases mem_insert.mp hi with hi'|r
  · subst i
    rw [erase_insert op'] at y ⊢
    rw [ep]
    apply h.marked oq eq y
    intro X x
    have a := mem_powerset.mp (h.fit x)
    have b := (l X x).resolve_right (by simp)
    rw [erase_insert (show p ∉ insert q X by exact fun w => op' (insert_subset_insert _ a w))] at b
    exact mem_face₁.mpr ⟨a,b⟩
  rcases mem_insert.mp r with hi'|r
  · subst i
    have oq' : q ∉ insert p V := by simp [pq.symm,oq]
    rw [insert_comm p q V,erase_insert oq'] at y ⊢
    rw [eq]
    apply h.marked op ep y
    intro X x
    have a := mem_powerset.mp (h.fit x)
    have b := (l X x).resolve_right (by simp)
    rw [insert_comm p q X,erase_insert (show q ∉ insert p X by
      exact fun w => oq' (insert_subset_insert _ a w))] at b
    exact mem_face₁.mpr ⟨a,b⟩
  have ip : p ≠ i := fun e => op (e.symm ▸ r)
  have iq : q ≠ i := fun e => oq (e.symm ▸ r)
  rw [erase_insert_of_ne ip,erase_insert_of_ne iq] at y ⊢
  apply h.auxiliary r op' oq ep eq y
  intro X x
  obtain ⟨a,b⟩ := mem_face₁.mp x
  have z := (l (insert i X) b).resolve_right (by simp)
  rw [erase_insert_of_ne ip,erase_insert_of_ne iq,erase_insert (show i ∉ X from
    fun v => notMem_erase i V (a v))] at z
  exact top_iff.mpr ⟨a,z⟩

theorem Recipe.face_test (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (h : Recipe V A f) (ep : f p = 270) (eq : f q = 270)
    (m : P ⊆ (insert p (insert q V)).powerset)
    (l : ∀ X ∈ A, insert p (insert q X) ∈ P) :
    FaceTest (insert p (insert q V)) P f := by
  intro i hi B a r
  have b : B ⊆ ((insert p (insert q V)).erase i).powerset := a.trans (filter_subset ..)
  have d : Cut ((insert p (insert q V)).erase i) (model ((insert p (insert q V)).erase i) B) :=
    ⟨SingleFace.fit,rising_model b r⟩
  apply model_cost b r
  refine h.lifted op oq pq ep eq hi d ?_
  intro X x
  by_cases u : i ∈ insert p (insert q X)
  · exact Or.inl (lifted_model hi a (contained m hi (l X x) u))
  exact Or.inr u

end Frankl.PairLimit
