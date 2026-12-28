module

public import Frankl.BlockMinimum

/-!
# Link components and removal of unused coordinates
-/

@[expose] public section
namespace Frankl.FactorCosts
open Finset LocalWeights StopEvents Classes SingleFace Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q : α → ℝ} {s t u : ℝ}

def link (P : CubeFamily α) (i : α) : CubeFamily α :=
  (P.filter (i ∈ ·)).image (fun X => X.erase i)

def hit (V : Finset α) (P : CubeFamily α) :=
  V.powerset.filter fun X => ∀ Z ∈ P, ¬Disjoint X Z

lemma hit_mem : X ∈ hit V P ↔ X ⊆ V ∧ ∀ Z ∈ P, ¬Disjoint X Z := by
  rw [hit,mem_filter,mem_powerset]

lemma hit_fit : hit V P ⊆ V.powerset := filter_subset ..

lemma hit_rising (V : Finset α) (P : CubeFamily α) : Rising V (hit V P) := by
  intro X x i h
  obtain ⟨s,r⟩ := hit_mem.mp x
  exact hit_mem.mpr ⟨insert_subset h s,fun Z a b => r Z a ((disjoint_insert_left.mp b).2)⟩

lemma hit_nonempty (p : P ⊆ V.powerset) (n : ∅ ∉ P) : (hit V P).Nonempty := by
  refine ⟨V,hit_mem.mpr ⟨Subset.rfl,fun Z z h => n ?_⟩⟩
  have l : Z = ∅ := eq_empty_of_forall_notMem fun j hj =>
    disjoint_left.mp h (mem_powerset.mp (p z) hj) hj
  rwa [← l]

lemma refinement (p : ∀ Z ∈ P, ∃ T ∈ Q, T ⊆ Z) :
    hit V Q ⊆ hit V P := by
  intro X x
  obtain ⟨h,g⟩ := hit_mem.mp x
  refine hit_mem.mpr ⟨h,fun Z z d => ?_⟩
  obtain ⟨T,t,m⟩ := p _ z
  exact g T t (d.mono_right m)

theorem link_hit (V : Finset α) (P : CubeFamily α) (i : α) :
    event V P i = hit (V.erase i) (link P i) := by
  ext X
  rw [event_mem,hit_mem,subset_erase]
  constructor
  · rintro ⟨x,y,b⟩
    refine ⟨⟨x,y⟩,fun T t d => ?_⟩
    obtain ⟨Z,z,rfl⟩ := mem_image.mp t
    obtain ⟨f,g⟩ := mem_filter.mp z
    exact b ⟨Z,f,g,disjoint_left.mpr fun j h u => disjoint_left.mp d h
      (mem_erase.mpr ⟨fun e => y (e ▸ h),u⟩)⟩
  rintro ⟨⟨a,b⟩,c⟩
  refine ⟨a,b,?_⟩
  rintro ⟨Z,z,f,g⟩
  exact c _ (mem_image.mpr ⟨Z,mem_filter.mpr ⟨z,f⟩,rfl⟩) (g.mono_right (erase_subset ..))

theorem hit_product (p : P ⊆ V.powerset) (h : Q ⊆ W.powerset) :
    hit (V ∪ W) (P ∪ Q) = box (hit V P) (hit W Q) := by
  ext X
  constructor
  · intro x
    obtain ⟨g,s⟩ := hit_mem.mp x
    rw [← split_row g]
    refine box_intro (hit_mem.mpr ⟨inter_subset_right,fun Z z a =>
      s _ (mem_union_left _ z) ?_⟩) (hit_mem.mpr ⟨inter_subset_right,fun Z z a =>
      s _ (mem_union_right _ z) ?_⟩)
    · exact disjoint_left.mpr fun j y u => disjoint_left.mp a
        (mem_inter.mpr ⟨y,mem_powerset.mp (p z) u⟩) u
    exact disjoint_left.mpr fun j y u => disjoint_left.mp a
      (mem_inter.mpr ⟨y,mem_powerset.mp (h z) u⟩) u
  intro x
  obtain ⟨U,u,T,t,rfl⟩ := box_elim x
  obtain ⟨a,b⟩ := hit_mem.mp u
  obtain ⟨c,e⟩ := hit_mem.mp t
  refine hit_mem.mpr ⟨union_subset_union a c,fun Z z l => ?_⟩
  rw [disjoint_union_left] at l
  exact (mem_union.mp z).elim (fun y => b _ y l.1) (fun y => e _ y l.2)

theorem component_split (d : Disjoint V W) (p : P ⊆ V.powerset) (h : Q ⊆ W.powerset)
    (a : ∅ ∉ P) (b : ∅ ∉ Q) (w : 0 ≤ q) :
    Route (V ∪ W) q u (hit (V ∪ W) (P ∪ Q)) ↔
      ∃ s t : ℝ, Route V q s (hit V P) ∧ Route W q t (hit W Q) ∧ u ≤ s+t := by
  rw [hit_product p h]
  exact split_route d hit_fit hit_fit (hit_rising _ _) (hit_rising _ _)
    (hit_nonempty p a) (hit_nonempty h b) w


theorem free (w : 0 ≤ q) (W : Finset α) : Minimum W W.powerset q 0 := by
  refine ⟨?_,W.powerset,Subset.rfl,?_,⟨∅,mem_powerset.mpr (empty_subset _)⟩,?_⟩
  · intro H _ _
    rw [zero_mul]
    exact sum_nonneg fun j hj => mul_nonneg (w j) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  · exact fun _ x _ j => mem_powerset.mpr (insert_subset j (mem_powerset.mp x))
  rw [cube_score,zero_mul]

theorem unused (d : Disjoint V W) (p : P ⊆ V.powerset) (a : ∅ ∉ P) (w : 0 ≤ q) :
    Route (V ∪ W) q u (hit (V ∪ W) P) ↔ Route V q u (hit V P) := by
  have h : hit (V ∪ W) P = box (hit V P) W.powerset := by
    simpa [show hit W ∅ = W.powerset by simp [hit]] using
      hit_product p (empty_subset W.powerset)
  obtain ⟨s,m⟩ := exists_minimum hit_fit (hit_rising V P) (hit_nonempty p a) q
  have g : Rising W W.powerset :=
    fun _ x _ j => mem_powerset.mpr (insert_subset j (mem_powerset.mp x))
  rw [h,route_iff w (box_fit hit_fit Subset.rfl) (product_rising (hit_rising V P) g),
    route_iff w hit_fit (hit_rising V P),
    (product_minimum d hit_fit Subset.rfl m (free w W)).bound (box_fit hit_fit Subset.rfl),
    m.bound hit_fit,add_zero]

end Frankl.FactorCosts
