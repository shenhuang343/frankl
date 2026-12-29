module

public import Frankl.AtomTransfer

/-!
# Weights of transversals and the total weight of minimal rows
-/

@[expose] public section
namespace Frankl.AtomFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {T : CubeFamily α} {q : α → ℝ} {k : ℕ}

/-- A set meeting every row through i must have total weight at least q i. -/
lemma cover_weight (p : ∀ j ∈ V, 0 ≤ q j) (f : FaceTest V P q)
    (hi : i ∈ V) (u : U ⊆ V.erase i)
    (t : ∀ X ∈ P, i ∈ X → ¬ Disjoint U X) : q i ≤ ∑ j ∈ U, q j := by
  let B := (V.erase i).powerset.filter fun X => U ⊆ X
  have r : Rising (V.erase i) B := by
    intro X x j hj
    obtain ⟨s,m⟩ := mem_filter.mp x
    exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hj,mem_powerset.mp s⟩),
      m.trans (subset_insert ..)⟩
  have b : B ⊆ avoid V P ∅ i := by
    intro X x
    obtain ⟨s,m⟩ := mem_filter.mp x
    refine mem_filter.mpr ⟨s,?_⟩
    rintro ⟨Y,y,z,d⟩
    rw [union_empty] at y
    exact t Y y z (Disjoint.mono_left m d)
  have o (j) (_hj : j ∈ V.erase i) (a : j ∉ U) :
      q j * ∑ X ∈ (V.erase i).powerset, (enter B X j:ℝ) = 0 := by
    have g (X) (x : X ∈ (V.erase i).powerset) : (enter B X j:ℝ) = 0 := by
      have e : ¬ (X ∉ B ∧ insert j X ∈ B) := by
        rintro ⟨z,w⟩
        refine z (mem_filter.mpr ⟨x,fun k hk => ?_⟩)
        exact (mem_insert.mp ((mem_filter.mp w).2 hk)).resolve_left (fun h => a (h ▸ hk))
      simp [enter,e]
    rw [sum_eq_zero g,mul_zero]
  have y := f i hi B b r
  rw [cost,← sum_subset u o] at y
  have m : (0:ℝ) < #B := by
    exact_mod_cast card_pos.mpr (show B.Nonempty from
      ⟨U,mem_filter.mpr ⟨mem_powerset.mpr u,Subset.rfl⟩⟩)
  apply le_of_mul_le_mul_right _ m
  rw [sum_mul]
  refine y.trans (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_
    (p j (mem_of_mem_erase (u hj))))
  rw [edges (u hj) (show B ⊆ (V.erase i).powerset from filter_subset ..) r,mark_eq]
  have a : (#(B.filter (j ∈ ·)):ℝ) ≤ #B := by exact_mod_cast card_filter_le _ _
  linarith only [a]

lemma atoms_exist (x : X ∈ H) (a : X.Nonempty) :
    ∃ Y ⊆ X, Atom H Y := by
  let T := H.filter (fun Z => Z.Nonempty ∧ Z ⊆ X)
  have t : T.Nonempty := ⟨X,mem_filter.mpr ⟨x,a,Subset.rfl⟩⟩
  obtain ⟨Y,y,m⟩ := exists_min_image T card t
  obtain ⟨u,v,w⟩ := mem_filter.mp y
  refine ⟨Y,w,u,v,?_⟩
  intro Z z d
  rcases Z.eq_empty_or_nonempty with b|b
  · exact .inl b
  exact .inr (eq_of_subset_of_card_le d (m Z (mem_filter.mpr ⟨z,b,d.trans w⟩)))

noncomputable def atoms (H : CubeFamily α) : CubeFamily α := by
  classical
  exact H.filter (Atom H)

omit [DecidableEq α] in
lemma mem_atoms : X ∈ atoms H ↔ Atom H X := by
  classical
  exact mem_filter.trans ⟨And.right,fun a => ⟨a.mem,a⟩⟩


lemma image_weight {g : Finset α → α} (p : ∀ X ∈ T, 0 ≤ q (g X)) :
    ∑ j ∈ T.image g, q j ≤ ∑ X ∈ T, q (g X) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert X T x ih =>
    have t := ih fun Y y => p Y (mem_insert_of_mem y)
    rw [image_insert,sum_insert x]
    by_cases m : g X ∈ T.image g
    · rw [insert_eq_of_mem m]
      exact t.trans (le_add_of_nonneg_left (p _ (mem_insert_self ..)))
    rw [sum_insert m]
    exact add_le_add le_rfl t

lemma minimum_cover (k : H ⊆ V.powerset) (d : P ⊆ H) (p : ∀ j ∈ V, 0 ≤ q j)
    (f : FaceTest V P q) (hi : i ∈ V) {g : Finset α → α}
    (u : ∀ X ∈ atoms H, g X ∈ X) :
    q i ≤ ∑ X ∈ atoms H, q (g X) := by
  have m (X) (x : X ∈ atoms H) := mem_powerset.mp (k (mem_atoms.mp x).mem) (u _ x)
  have t := image_weight (q:=q) (g:=g) (T:=atoms H) fun X x => p _ (m X x)
  let U := (atoms H).image g
  have b : U ⊆ V := by
    intro j hj
    obtain ⟨X,x,rfl⟩ := mem_image.mp hj
    exact m X x
  refine le_trans ?_ t
  by_cases z : i ∈ U
  · exact single_le_sum (fun _ y => p _ (b y)) z
  refine cover_weight p f hi (subset_erase.mpr ⟨b,z⟩) ?_
  intro Y y w c
  obtain ⟨X,l,a⟩ := atoms_exist (d y) ⟨i,w⟩
  have x := mem_atoms.mpr a
  exact disjoint_left.mp c (mem_image_of_mem g x) (l (u X x))

/-- The weight of atoms, with the weight of each occurrence counted, controls
every single weight. This also applies when some weights vanish. -/
theorem atom_mass (h : H ⊆ V.powerset) (d : P ⊆ H) (p : ∀ j ∈ V, 0 ≤ q j)
    (f : FaceTest V P q) (hi : i ∈ V) (r : ∀ X ∈ atoms H, k ≤ #X) :
    k * q i ≤ ∑ X ∈ atoms H, ∑ j ∈ X, q j := by
  classical
  let _ : Nonempty α := ⟨i⟩
  choose! g u m using fun X (x : X ∈ atoms H) => exists_min_image X q (mem_atoms.mp x).pos
  refine le_trans (mul_le_mul_of_nonneg_left (minimum_cover h d p f hi u)
    (Nat.cast_nonneg k)) ?_
  rw [mul_sum]
  refine sum_le_sum fun X x => ?_
  have z := p _ (mem_powerset.mp (h (mem_atoms.mp x).mem) (u X x))
  have e := sum_le_sum (s:=X) (m X x)
  rw [sum_const,nsmul_eq_mul] at e
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (r X x)) z).trans e

end Frankl.AtomFC
