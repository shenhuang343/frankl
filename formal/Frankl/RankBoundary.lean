module

public import Frankl.UpperRanks

/-!
# Retaining the exit edges at a stop

A generator y corresponds to the largest row X disjoint from it.
Its exits from the downset correspond exactly to coordinates common
to every subrow of X. The input here is the boundary estimate with
those exits retained. The file includes the tail and rank arguments.
-/
@[expose] public section
namespace Frankl.RankBoundary
open Finset LocalWeights StoppedFibre UpperRanks

variable {α : Type*} [DecidableEq α] {P H : Finset (Finset α)}
    {V X y : Finset α} {j : ℕ} {i : α}

def forced (H : Finset (Finset α)) (X : Finset α) :=
  X.filter fun i => ∀ Y ∈ H, Y ⊆ X → i ∈ Y

def Generates (H : Finset (Finset α)) (y X : Finset α) : Prop :=
  X ∈ H ∧ Disjoint y X ∧ ∀ Y ∈ H, Disjoint y Y → Y ⊆ X

lemma generated (c : Joined H) (h : ∃ X ∈ H, Disjoint y X) :
    ∃ X, Generates H y X := by
  let S := H.filter (fun X => Disjoint y X)
  obtain ⟨A,a,b⟩ := h
  obtain ⟨X,x,g⟩ := exists_max_image S card ⟨A,mem_filter.mpr ⟨a,b⟩⟩
  obtain ⟨hx,dx⟩ := mem_filter.mp x
  refine ⟨X,hx,dx,?_⟩
  intro Y hy dy
  have hxy : X ∪ Y ∈ S := mem_filter.mpr ⟨c _ hx _ hy,disjoint_union_right.mpr ⟨dx,dy⟩⟩
  have e := eq_of_subset_of_card_le subset_union_left (g _ hxy)
  exact union_eq_left.mp e.symm

lemma witness (st : Stable P H) (g : Generates H y X) :
    i ∈ X ↔ ∃ Y ∈ P ∪ H, i ∈ Y ∧ Disjoint y Y := by
  constructor
  · exact fun a => ⟨X,mem_union_right _ g.1,a,g.2.1⟩
  rintro ⟨Y,h,iY,d⟩
  rcases mem_union.mp h with hy|hy
  · exact g.2.2 _ (st.2 _ g.1 _ hy) (disjoint_union_right.mpr ⟨g.2.1,d⟩)
      (mem_union_right _ iY)
  exact g.2.2 _ hy d iY

theorem exits (g : Generates H y X) :
    i ∈ forced H X ↔ ¬ ∃ Y ∈ H, Disjoint (insert i y) Y := by
  constructor
  · rintro h ⟨Y,hy,d⟩
    obtain ⟨neg,dy⟩ := disjoint_insert_left.mp d
    exact neg ((mem_filter.mp h).2 Y hy (g.2.2 _ hy dy))
  intro h
  have a (Y : Finset α) (hy : Y ∈ H) (d : Disjoint y Y) : i ∈ Y := by
    by_contra u
    exact h ⟨Y,hy,disjoint_insert_left.mpr ⟨u,d⟩⟩
  exact mem_filter.mpr ⟨a X g.1 g.2.1, fun Y hy sub => a Y hy (g.2.1.mono_right sub)⟩

/-- Summed boundary inequalities, with all quantities in a common unit. -/
theorem keep_exits {a b e c t : ℚ} (var : 2*b+e ≤ a) (entry : t ≤ b)
    (identity : c = a-2*t) : e ≤ c := by linarith

def BoundaryTest (P : Finset (Finset α)) (V : Finset α) : Prop :=
  ∀ H ⊆ V.powerset, Stable P H →
    (∑ X ∈ H, (#(forced H X) : ℤ)) ≤ ∑ X ∈ H, bill V X

def tail (H : Finset (Finset α)) (j : ℕ) := H.filter fun X => j ≤ #X

def level (H : Finset (Finset α)) (j : ℕ) : ℤ := #{X ∈ H | #X = j}

lemma stable_tail (st : Stable P H) (j : ℕ) : Stable P (tail H j) := by
  constructor
  · intro A a B b
    obtain ⟨ha,ja⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨st.1 A ha B (mem_filter.mp b).1,ja.trans (card_le_card subset_union_left)⟩
  intro A a B b
  obtain ⟨ha,ja⟩ := mem_filter.mp a
  exact mem_filter.mpr ⟨st.2 A ha B b,ja.trans (card_le_card subset_union_left)⟩

lemma minimal (h : ∀ Y ∈ H, Y ⊆ X → X ⊆ Y) : forced H X = X :=
  Subset.antisymm (filter_subset _ _) (fun _ a => mem_filter.mpr ⟨a,fun _ b c => h _ b c a⟩)

lemma first_layer (eq : #X = j) : forced (tail H j) X = X := by
  apply minimal
  intro Y hy sub
  exact (eq_of_subset_of_card_le sub (eq ▸ (mem_filter.mp hy).2 : #X ≤ #Y)).ge

omit [DecidableEq α] in
theorem rank_split (hv : H ⊆ V.powerset) (j : ℕ) (a : ℕ → ℤ) :
    (∑ k ∈ Icc j #V, a k * level H k) = ∑ X ∈ tail H j, a #X := by
  have incl (X) (hx : X ∈ tail H j) : #X ∈ Icc j #V :=
    mem_Icc.mpr ⟨(mem_filter.mp hx).2,card_le_card (mem_powerset.mp (hv (mem_filter.mp hx).1))⟩
  rw [← sum_fiberwise_of_maps_to (g := card) incl (fun X => a #X)]
  refine sum_congr rfl fun k hk => ?_
  have eq : {X ∈ tail H j | #X = k} = {X ∈ H | #X = k} := by
    ext X
    simp only [tail,mem_filter]
    have := (mem_Icc.mp hk).1
    grind
  rw [eq]
  calc
    _ = ∑ _X ∈ {X ∈ H | #X = k}, a k := by simp [level,mul_comm]
    _ = _ := sum_congr rfl fun _ h => congrArg a (mem_filter.mp h).2.symm

theorem ranks (test : BoundaryTest P V) (hv : H ⊆ V.powerset) (st : Stable P H) (j : ℕ) :
    (j : ℤ)*level H j ≤ cost (level H) #V j := by
  have b := test _ (Subset.trans (filter_subset _ _) hv) (stable_tail st j)
  have sub : {X ∈ H | #X = j} ⊆ tail H j := by
    intro X hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.ge⟩
  have z := sum_le_sum_of_subset_of_nonneg (f := fun X => (#(forced (tail H j) X) : ℤ))
    sub (fun _ _ _ => Int.natCast_nonneg _)
  unfold cost mass
  rw [rank_split hv]
  refine le_trans (le_of_eq ?_) (z.trans b)
  calc
    _ = ∑ _X ∈ {X ∈ H | #X = j}, (j : ℤ) := by simp [level,mul_comm]
    _ = _ := by
      apply sum_congr rfl
      intro X hx
      have e := (mem_filter.mp hx).2
      rw [first_layer e,e]

theorem boolean (test : BoundaryTest P V) (hv : H ⊆ V.powerset) (st : Stable P H)
    (h : j ≤ #V) :
    (j * cube #V j)*(#(tail H j) : ℤ) ≤ mass (cube #V) #V j * (∑ X ∈ tail H j, bill V X) := by
  have b := compare_tail (f := level H) h (fun k _ _ => ranks test hv st k)
  have a := rank_split hv j (fun _ => 1)
  simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at a
  unfold cost mass at b
  rw [rank_split hv,a] at b
  exact b

lemma small_row (a : X ∈ H) : ∃ A ∈ H, A ⊆ X ∧ forced H A = A := by
  let S := H.filter (fun A => A ⊆ X)
  obtain ⟨A,h,g⟩ := exists_min_image S card ⟨X,mem_filter.mpr ⟨a,Subset.rfl⟩⟩
  obtain ⟨ha,sub⟩ := mem_filter.mp h
  refine ⟨A,ha,sub,minimal ?_⟩
  intro Y hy ya
  have z := g _ (mem_filter.mpr ⟨hy,ya.trans sub⟩)
  exact (eq_of_subset_of_card_le ya z).ge

theorem missing_empty (v : 2 ≤ #V) (top : V ∈ H) (no : ∅ ∉ H) :
    (2 : ℤ) ≤ ∑ X ∈ H, (#(forced H X) : ℤ) := by
  have pos {A} (a : A ∈ H) : 1 ≤ #A :=
    card_pos.mpr (ne_empty_iff_nonempty.mp fun h => no (h ▸ a))
  obtain ⟨A,a,_,e⟩ := small_row top
  let f := fun X => (#(forced H X) : ℤ)
  have ok (X) : 0 ≤ f X := Int.natCast_nonneg _
  have p : 1 ≤ f A := by unfold f; rw [e]; exact_mod_cast pos a
  by_cases large : 2 ≤ #A
  · exact le_trans (show 2 ≤ f A by unfold f; rw [e]; exact_mod_cast large)
      (single_le_sum (fun X _ => ok X) a)
  have av : V ≠ A := by intro h; rw [h] at v; omega
  have ex : ∃ B ∈ H.erase A, 1 ≤ f B := by
    by_cases h : ∀ Y ∈ H, A ⊆ Y
    · have sub : A ⊆ forced H V :=
        fun _ z => mem_filter.mpr ⟨h _ top z,fun _ hy _ => h _ hy z⟩
      refine ⟨V,mem_erase.mpr ⟨av,top⟩,?_⟩
      unfold f
      exact_mod_cast (pos a).trans (card_le_card sub)
    push Not at h
    obtain ⟨Y,y,u⟩ := h
    obtain ⟨B,b,by',e'⟩ := small_row y
    refine ⟨B,mem_erase.mpr ⟨fun eq => u (eq ▸ by'),b⟩,?_⟩
    unfold f
    rw [e']
    exact_mod_cast pos b
  obtain ⟨B,b,hb⟩ := ex
  have h := single_le_sum (f := f) (fun X _ => ok X) b
  change 2 ≤ ∑ X ∈ H, f X
  rw [← sum_erase_add H f a]
  omega

end Frankl.RankBoundary
