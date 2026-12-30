module

public import Frankl.PairRemaining
public import Frankl.FourthDensity

/-!
# One weight vector for every face containing a dense pair section
-/

@[expose] public section
namespace Frankl.PairFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ}

theorem cases_of_cut (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (h : Rich V A f) (ep : f p = 33) (eq : f q = 33)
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
    apply first h oq eq y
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
    apply first h op ep y
    intro X x
    have a := mem_powerset.mp (h.fit x)
    have b := (l X x).resolve_right (by simp)
    rw [insert_comm p q X,erase_insert (show q ∉ insert p X by
      exact fun w => oq' (insert_subset_insert _ a w))] at b
    exact mem_face₁.mpr ⟨a,b⟩
  have ip : p ≠ i := fun e => op (e.symm ▸ r)
  have iq : q ≠ i := fun e => oq (e.symm ▸ r)
  rw [erase_insert_of_ne ip,erase_insert_of_ne iq] at y ⊢
  apply remaining h r op' oq ep eq y
  intro X x
  obtain ⟨a,b⟩ := mem_face₁.mp x
  have z := (l (insert i X) b).resolve_right (by simp)
  rw [erase_insert_of_ne ip,erase_insert_of_ne iq,erase_insert (show i ∉ X from
    fun v => notMem_erase i V (a v))] at z
  exact top_iff.mpr ⟨a,z⟩

lemma contained (w : P ⊆ V.powerset) (_hi : i ∈ V)
    (m : X ∈ P) (e : i ∈ X) : X.erase i ∈ lifted V P i := by
  refine mem_face₁.mpr ⟨erase_subset_erase i (mem_powerset.mp (w m)),?_⟩
  rw [insert_erase e]
  exact TripleFC.coverAt_sub w _ (mem_filter.mpr ⟨m,e⟩)


theorem passes (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (h : Rich V A f) (ep : f p = 33) (eq : f q = 33)
    (m : P ⊆ (insert p (insert q V)).powerset)
    (l : ∀ X ∈ A, insert p (insert q X) ∈ P) :
    FaceTest (insert p (insert q V)) P f := by
  intro i hi B a r
  have b : B ⊆ ((insert p (insert q V)).erase i).powerset := a.trans (filter_subset ..)
  have d : Cut ((insert p (insert q V)).erase i) (model ((insert p (insert q V)).erase i) B) :=
    ⟨SingleFace.fit,rising_model b r⟩
  apply model_cost b r
  refine cases_of_cut op oq pq h ep eq hi d ?_
  intro X x
  by_cases u : i ∈ insert p (insert q X)
  · exact Or.inl (lifted_model hi a (contained m hi (l X x) u))
  exact Or.inr u

noncomputable def weights (p q : α) (V : Finset α) (A : CubeFamily α) (i : α) :=
  if i = p ∨ i = q then (33:ℝ) else
    6+16*QuarterFC.level (V.erase i) (face₁ i (V.erase i) A)

lemma rich_weights (op : p ∉ V) (oq : q ∉ V) (a : A ⊆ V.powerset)
    (n : 7*2^#V ≤ 8*#A) : Rich V A (weights p q V A) := by
  refine ⟨a,?_,fun i hi => ite_eq_right ?_⟩
  · rw [QuarterFC.level,le_div_iff₀ (by positivity)]
    have v : 7*(2:ℝ)^#V ≤ 8*#A := by exact_mod_cast n
    linarith only [v]
  exact fun h => h.elim (fun t => op (t ▸ hi)) (fun t => oq (t ▸ hi))

theorem certificate (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q) (a : A ⊆ V.powerset)
    (n : 7*2^#V ≤ 8*#A) (m : P ⊆ (insert p (insert q V)).powerset)
    (l : ∀ X ∈ A, insert p (insert q X) ∈ P) :
    FaceTest (insert p (insert q V)) P (weights p q V A) ∧
    ∀ i ∈ insert p (insert q V), 18 ≤ weights p q V A i ∧ weights p q V A i ≤ 33 := by
  have h := rich_weights op oq a n
  have u : weights p q V A p = 33 := by simp [weights]
  have v : weights p q V A q = 33 := by simp [weights]
  refine ⟨passes op oq pq h u v m l,?_⟩
  intro i hi
  rcases mem_insert.mp hi with x|x
  · rw [x,u];norm_num
  rcases mem_insert.mp x with y|y
  · rw [y,v];norm_num
  exact ⟨h.minimum i y,(h.prices y).2.2.trans (by norm_num)⟩

end Frankl.PairFC
