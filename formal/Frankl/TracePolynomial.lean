module

public import Frankl.SignedSupport
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Low-degree functions on union-closed families

The variables of a monomial indicate absence of a point. This basis
represents ordinary polynomials on the Boolean cube in any characteristic.
-/
@[expose] public section
namespace Frankl.TracePolynomial
open Finset LocalWeights Transversal

variable {α R : Type*} [DecidableEq α] [CommRing R] {d e t : ℕ}
  {P : Finset (Finset α)} {A B T S : Finset α} {f g : Finset α → R}

def term (A : Finset α) (c : R) (X : Finset α) : R :=
  if Disjoint X A then c else 0

inductive Degree (d : ℕ) : (Finset α → R) → Prop where
  | monomial (A : Finset α) (c : R) (small : #A ≤ d) : Degree d (term A c)
  | add {f g : Finset α → R} (hf : Degree d f) (hg : Degree d g) :
      Degree d (fun X => f X + g X)

lemma Degree.const (c : R) : Degree d (fun _ : Finset α => c) := by
  have eq : (fun _ : Finset α => c) = term ∅ c := by funext X; simp [term]
  rw [eq]
  exact .monomial ∅ c (by simp)

lemma Degree.raise (h : Degree d f) (le : d ≤ e) : Degree e f := by
  induction h with
  | monomial A c s => exact .monomial A c (s.trans le)
  | add _ _ a b => exact .add a b

lemma Degree.mul (hf : Degree d f) (hg : Degree e g) :
    Degree (d+e) (fun X => f X * g X) := by
  induction hf with
  | @add f h _ _ a b =>
    simp only [add_mul]
    exact .add a b
  | monomial A c sa =>
    induction hg with
    | @add g h _ _ a b =>
      simp only [mul_add]
      exact .add a b
    | monomial B u sb =>
      have eq : (fun X => term A c X * term B u X) = term (A ∪ B) (c*u) := by
        funext X
        by_cases a : Disjoint X A <;> by_cases b : Disjoint X B <;>
          simp [term, a, b]
      rw [eq]
      exact .monomial _ _ ((card_union_le A B).trans (Nat.add_le_add sa sb))

lemma Degree.neg (h : Degree d f) : Degree d (fun X => -f X) := by
  simpa using (Degree.const (d := 0) (-1 : R)).mul h

lemma Degree.indicator (i : α) :
    Degree 1 (fun X : Finset α => if i ∈ X then (1 : R) else 0) := by
  have h := (Degree.const (α := α) (d := 1) (1 : R)).add
    (Degree.monomial (d := 1) {i} (-1 : R) (by simp))
  convert h using 1
  funext X
  by_cases hi : i ∈ X <;> simp [term, hi]

lemma Degree.sum {β : Type*} (I : Finset β) (F : β → Finset α → R)
    (h : ∀ i ∈ I, Degree d (F i)) : Degree d (fun X => ∑ i ∈ I, F i X) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (Degree.const (α := α) (d := d) (0 : R))
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma Degree.rank (V : Finset α) :
    Degree 1 (fun X : Finset α => (#(V ∩ X) : R)) := by
  have h := Degree.sum V (fun i X => if i ∈ X then (1 : R) else 0)
    (fun i _ => Degree.indicator i)
  simpa [sum_boole,filter_mem_eq_inter] using h

def merge (B : Finset (Finset α)) : Finset α := B.biUnion id

lemma merge_mem (hp : Joined P) (zero : ∅ ∈ P) {B : Finset (Finset α)}
    (hb : B ⊆ P.erase ∅) : merge B ∈ P := by
  induction B using Finset.induction_on with
  | empty => simpa [merge] using zero
  | @insert X B _ ih =>
    have hx := mem_of_mem_erase (hb (mem_insert_self _ _))
    simpa [merge] using hp X hx _ (ih ((subset_insert X B).trans hb))

def score (P : Finset (Finset α)) (f : Finset α → R) : R :=
  ∑ B ∈ (P.erase ∅).powerset, (-1 : R)^#B * f (merge B)

lemma cancel_term (miss : ¬Cover P S) (c : R) : score P (term S c) = 0 := by
  unfold Cover at miss
  push Not at miss
  obtain ⟨A,ha,ne,h⟩ := miss
  have dis : Disjoint A S := disjoint_left.mpr h
  have mem : A ∈ P.erase ∅ := mem_erase.mpr ⟨ne_empty_iff_nonempty.mpr ne,ha⟩
  let W := (P.erase ∅).erase A
  have out : A ∉ W := notMem_erase _ _
  have eq : P.erase ∅ = insert A W := (insert_erase mem).symm
  unfold score
  rw [eq,sum_powerset_insert out,← sum_add_distrib]
  apply sum_eq_zero
  intro B hb
  have ab : A ∉ B := fun z => out (mem_powerset.mp hb z)
  have same : term S c (merge (insert A B)) = term S c (merge B) := by
    by_cases agree : Disjoint (B.biUnion id) S <;> simp [merge,term,dis,agree]
  rw [same,card_insert_of_notMem ab,pow_succ]
  ring

theorem annihilate (ht : ∀ Z, Cover P Z → t ≤ #Z)
    (hf : Degree d f) (small : d < t) : score P f = 0 := by
  induction hf with
  | monomial A c size => exact cancel_term (fun cov => small.not_ge ((ht _ cov).trans size)) c
  | add _ _ h k =>
    unfold score at *
    simp only [mul_add,sum_add_distrib,h,k,add_zero]

def mass (P : Finset (Finset α)) (T : Finset α) (f : Finset α → R) (Y : Finset α) : R :=
  ∑ B ∈ (P.erase ∅).powerset with merge B ∩ T = Y, (-1 : R)^#B * f (merge B)

lemma mass_empty (cov : Cover P T) (f : Finset α → R) :
    mass P T f ∅ = f ∅ := by
  have eq : {B ∈ (P.erase ∅).powerset | merge B ∩ T = ∅} = {∅} := by
    ext B
    simp only [mem_filter,mem_powerset,mem_singleton]
    constructor
    · rintro ⟨sub,h⟩
      by_contra ne
      obtain ⟨A,ha⟩ := ne_empty_iff_nonempty.mp ne
      obtain ⟨na,pa⟩ := mem_erase.mp (sub ha)
      obtain ⟨i,hi,it⟩ := cov A pa na
      have : i ∈ merge B ∩ T :=
        mem_inter.mpr ⟨mem_biUnion.mpr ⟨A,ha,hi⟩,it⟩
      simp [h] at this
    · rintro rfl
      simp [merge]
  unfold mass
  rw [eq]
  simp [merge]

lemma aggregate (P : Finset (Finset α)) (f : Finset α → R) (sub : S ⊆ T) :
    (∑ Y ∈ T.powerset with Disjoint Y S, mass P T f Y) =
      score P (fun X => f X * term S 1 X) := by
  let r := fun B => merge B ∩ T
  have maps (B) (_ : B ∈ (P.erase ∅).powerset) : r B ∈ T.powerset :=
    mem_powerset.mpr inter_subset_right
  let v := fun B => (-1 : R)^#B * (f (merge B) * term S 1 (merge B))
  change _ = ∑ B ∈ (P.erase ∅).powerset, v B
  rw [← sum_fiberwise_of_maps_to maps v,sum_filter]
  apply sum_congr rfl
  intro Y _
  have same (B) (hB : B ∈ {B ∈ (P.erase ∅).powerset | r B = Y}) :
      Disjoint (merge B) S ↔ Disjoint Y S := by
    rw [← (mem_filter.mp hB).2]
    constructor
    · exact fun h => h.mono_left inter_subset_left
    · intro h
      exact disjoint_left.mpr fun i im is => disjoint_left.mp h (mem_inter.mpr ⟨im,sub is⟩) is
  by_cases h : Disjoint Y S
  · rw [ite_eq_left h]
    unfold mass
    apply sum_congr rfl
    intro B hb
    have ok := (same B hb).mpr h
    simp [v,term,ok]
  · rw [ite_eq_right h]
    symm
    apply sum_eq_zero
    intro B hb
    have no := mt (same B hb).mp h
    simp [v,term,no]

noncomputable def visible (P : Finset (Finset α)) (T : Finset α) (f : Finset α → R) :
    Finset (Finset α) := by
  classical
  exact (P.filter (fun X => f X ≠ 0)).image (fun X => X ∩ T)

lemma mass_visible (hp : Joined P) (zero : ∅ ∈ P) (nz : mass P T f A ≠ 0) :
    A ∈ visible P T f := by
  classical
  unfold visible
  by_contra miss
  apply nz
  apply sum_eq_zero
  intro B hb
  obtain ⟨sub,h⟩ := mem_filter.mp hb
  have eq : f (merge B) = 0 := by
    by_contra bad
    exact miss (mem_image.mpr
      ⟨merge B,mem_filter.mpr ⟨merge_mem hp zero (mem_powerset.mp sub),bad⟩,h⟩)
  rw [eq,mul_zero]

/-- Count distinct traces on any hitting set, even a nonminimal one. -/
theorem patterns (hp : Joined P) (zero : ∅ ∈ P) (cov : Cover P T)
    (ht : ∀ Z, Cover P Z → t ≤ #Z)
    (hf : Degree d f) (nz : f ∅ ≠ 0) : 2^(t-d) ≤ #(visible P T f) := by
  classical
  let D := T.powerset.filter (fun Y => mass P T f Y ≠ 0)
  have sub : D ⊆ T.powerset := filter_subset _ _
  have ne : D.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by rw [mass_empty cov]; exact nz⟩⟩
  have ok (Y) (hy : Y ∈ D) : mass P T f Y ≠ 0 := (mem_filter.mp hy).2
  have proj : D ⊆ visible P T f := fun _ hy => mass_visible hp zero (ok _ hy)
  refine (SignedSupport.count sub ne ok ?_).trans (card_le_card proj)
  intro S st short
  have hs : Degree #S (term S (1 : R)) := .monomial _ _ le_rfl
  have cancel := annihilate ht (hf.mul hs) (by omega)
  rw [← aggregate P f st] at cancel
  rw [← cancel]
  have inc : {X ∈ D | Disjoint X S} ⊆ {X ∈ T.powerset | Disjoint X S} := by
    intro X hx
    obtain ⟨xd,dis⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨sub xd,dis⟩
  apply sum_subset inc
  intro X hx miss
  by_contra bad
  obtain ⟨xp,dis⟩ := mem_filter.mp hx
  exact miss (mem_filter.mpr ⟨mem_filter.mpr ⟨xp,bad⟩,dis⟩)

theorem support [DecidableEq R] (hp : Joined P) (zero : ∅ ∈ P) (cov : Cover P T)
    (ht : ∀ Z, Cover P Z → t ≤ #Z)
    (hf : Degree d f) (nz : f ∅ ≠ 0) : 2^(t-d) ≤ #{X ∈ P | f X ≠ 0} := by
  have h := patterns hp zero cov ht hf nz
  unfold visible at h
  convert h.trans card_image_le using 2
  ext X
  simp only [mem_filter]

end Frankl.TracePolynomial
