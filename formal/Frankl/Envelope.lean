module

public import Frankl.Tent
public import Frankl.Fibre
public import Frankl.Projection
public import Frankl.Slice

/-!
# An elementary envelope for an intersection-closed section

Integrate a capped reciprocal generator count, keeping a separate half
of the weight on classes with just one generator.
-/

@[expose] public section
noncomputable section
namespace Frankl
open Finset

/-- An unnormalised score per row. -/
def rankScore {α : Type*} (d : ℕ) (a : ℝ) (x : Finset α) : ℝ := a + 2*(#x:ℝ) - d

/-- A sufficient test for an upper bound on ideal scores. -/
def LineBound (a h m : ℝ) : Prop :=
  0 ≤ m ∧ ∀ x y e : ℕ, EdgeLines x y e → (x:ℝ) ≤ h*((x:ℝ)+y) →
    a*(x:ℝ)-e ≤ m*((x:ℝ)+y)

variable {α : Type*} [DecidableEq α] {A B : CubeFamily α} {I X : Finset α}

theorem IsIdeal.line_bound {a h m : ℝ} (ideal : IsIdeal I A) (test : LineBound a h m)
    (small : (#A:ℝ) ≤ h*2^#I) :
    ∑ x ∈ A, rankScore #I a x ≤ m*2^#I := by
  let y := 2^#I-#A
  have size : #A+y = 2^#I := Nat.add_sub_of_le ideal.card
  have cast : (#A:ℝ)+(y:ℝ) = 2^#I := by exact_mod_cast size
  obtain ⟨e,eq,_,lines,_⟩ := F_edge_lines #I _ _ size
  have le := test.2 _ _ _ lines (by rwa [cast])
  rw [cast] at le
  have hF : (#I:ℝ)*(#A:ℝ) = 2*(F #A:ℝ)+e := by exact_mod_cast eq
  have hsum : ∑ x ∈ A, (#x:ℝ) ≤ (F #A:ℝ) := by exact_mod_cast ideal.total_size
  simp only [rankScore, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  linarith

theorem gen_disjoint (sub : B ⊆ A) : (↑B : Set (Finset α)).PairwiseDisjoint (gens A) := by
  intro X hx Y hy ne
  exact disjoint_left.mpr fun _ a b => ne (gen_unique (sub hx) (sub hy) a b)

theorem gen_subset_shadow (sub : B ⊆ A) : B.biUnion (gens A) ⊆ shadowPoints A := by
  intro y hy
  obtain ⟨X,hx,g⟩ := mem_biUnion.mp hy
  exact mem_shadowPoints.mpr ⟨X,sub hx,(mem_gens.mp g).1⟩

/-- Class size j gets weight 1/j, capped at 1/2. -/
def cappedGen (A : CubeFamily α) (X : Finset α) : ℝ :=
  min (1/2) (1/(#(gens A X):ℝ))

theorem capped_ideal (h : Closed A) (box : ∀ X ∈ A, X ⊆ I) (t : ℝ) :
    IsIdeal I ((A.filter fun X => t ≤ cappedGen A X).biUnion (gens A)) := by
  intro y hy
  obtain ⟨X,hx,g⟩ := mem_biUnion.mp hy
  obtain ⟨ax,le⟩ := mem_filter.mp hx
  have sub := (mem_gens.mp g).1
  refine ⟨sub.trans (box X ax),?_⟩
  intro z hz
  obtain ⟨Y,ay,p⟩ := h.gen_exists ⟨X,ax,hz.trans sub⟩
  have inc := (mem_gens.mp p).2 X ax (hz.trans sub)
  refine mem_biUnion.mpr ⟨Y,mem_filter.mpr ⟨ay,le.trans ?_⟩,p⟩
  exact min_le_min le_rfl (one_div_le_one_div_of_le (by exact_mod_cast gen_pos A Y)
    (by exact_mod_cast gen_mono A inc))

theorem gen_omissions (A : CubeFamily α) (X : Finset α) :
    4 * (∑ y ∈ gens A X, #(X \ y)) ≤ #(gens A X) * #(gens A X) := by
  have inj : Set.InjOn (fun y => X \ y) (↑(gens A X) : Set (Finset α)) := by
    intro x hx y hy e
    have eq := congrArg (fun t => X \ t) e
    simpa only [Finset.sdiff_sdiff_eq_self (mem_gens.mp hx).1,
      Finset.sdiff_sdiff_eq_self (mem_gens.mp hy).1] using eq
  have h := (gen_holes A X).total_size
  rw [sum_image inj, card_image_of_injOn inj] at h
  exact (Nat.mul_le_mul_left _ h).trans (F_quarter _)

/-- On one class, replace the closure by its generators. -/
theorem cap_one (A : CubeFamily α) (X : Finset α) (d : ℕ) (a : ℝ) :
    rankScore d a X ≤ (#(gens A X):ℝ)/2 +
      (if #(gens A X) ≤ 1 then (∑ y ∈ gens A X, rankScore d (a-1) y)/2 else 0) +
      cappedGen A X * ∑ y ∈ gens A X, rankScore d a y := by
  by_cases small : #(gens A X) ≤ 1
  · have eq : gens A X = {X} := by
      symm
      apply eq_of_subset_of_card_le
      · exact singleton_subset_iff.mpr (mem_gens.mpr ⟨Subset.rfl,fun _ _ u => u⟩)
      · simpa only [card_singleton] using small
    simp only [cappedGen,eq,sum_singleton,card_singleton,Nat.cast_one,le_refl,
      ite_true,div_one,min_eq_left (by norm_num : (1:ℝ)/2 ≤ 1),rankScore]
    linarith
  have jp : 0 < (#(gens A X):ℝ) := by exact_mod_cast gen_pos A X
  have two : (2:ℝ) ≤ #(gens A X) := by
    exact_mod_cast (show 2 ≤ #(gens A X) by omega)
  have cnt : 4 * (∑ y ∈ gens A X, (#(X \ y):ℝ)) ≤
      (#(gens A X):ℝ) * (#(gens A X):ℝ) := by exact_mod_cast gen_omissions A X
  have avg : (∑ y ∈ gens A X, rankScore d a y) + 2 * (∑ y ∈ gens A X, (#(X \ y):ℝ)) =
      (#(gens A X):ℝ) * rankScore d a X := by
    rw [mul_sum,← sum_add_distrib,← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro y g
    have h : (#(X \ y):ℝ) + #y = #X := by
      exact_mod_cast card_sdiff_add_card_eq_card (mem_gens.mp g).1
    unfold rankScore
    linarith
  rw [ite_eq_right small,add_zero,cappedGen,min_eq_right (one_div_le_one_div_of_le (by norm_num) two)]
  field_simp
  linarith

theorem capped_sum {a h m : ℝ} (closed : Closed A) (box : ∀ X ∈ A, X ⊆ I)
    (test : LineBound a h m) (small : (#(shadowPoints A):ℝ) ≤ h*2^#I) :
    ∑ X ∈ A, cappedGen A X * ∑ y ∈ gens A X, rankScore #I a y ≤ (1/2)*(m*2^#I) := by
  have pos := test.1
  refine integrate_levels A (cappedGen A) (fun X => ∑ y ∈ gens A X, rankScore #I a y)
    (fun _ _ => by unfold cappedGen; positivity)
    (fun _ _ => min_le_left ..) (by norm_num) (by positivity) ?_
  intro t _ _
  have sub : (A.filter fun X => t ≤ cappedGen A X) ⊆ A := filter_subset ..
  rw [← sum_biUnion (gen_disjoint sub)]
  apply (capped_ideal closed box t).line_bound test
  exact le_trans (by exact_mod_cast card_le_card (gen_subset_shadow sub)) small

/-- An absolute score estimate on every intersection-closed family in a cube.
The parameter b bounds the mass of size-one generator classes. -/
theorem score_envelope {a h b m v : ℝ} (closed : Closed A) (box : ∀ X ∈ A, X ⊆ I)
    (test : LineBound a h m) (first : LineBound (a-1) b v)
    (small : (#(shadowPoints A):ℝ) ≤ h*2^#I) (few : (#(level A 1):ℝ) ≤ b*2^#I) :
    ∑ X ∈ A, rankScore #I a X ≤ (h + m + v)/2 * 2^#I := by
  have lo : ∑ X ∈ A, (#(gens A X):ℝ) ≤ h*2^#I := by
    rw [← Nat.cast_sum,← card_biUnion (gen_disjoint (A:=A) (Subset.refl A))]
    exact le_trans (by exact_mod_cast card_le_card (gen_subset_shadow (A:=A) (Subset.refl A))) small
  have base := (level_ideal closed box 1).line_bound first few
  unfold level at base
  rw [sum_biUnion (gen_disjoint (filter_subset _ _))] at base
  have hi := capped_sum closed box test small
  have raw := sum_le_sum (s:=A) fun X _ => cap_one A X #I a
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_filter, ← sum_div] at raw
  linarith

theorem LineBound.baseline {a h : ℝ} (ha : 2 ≤ a) (hh : 0 ≤ h) (third : h ≤ 1/3) :
    LineBound a h ((a-2)*h) := by
  have pos := sub_nonneg.mpr ha
  refine ⟨mul_nonneg pos hh,?_⟩
  intro x y e lines small
  have hx : 3*(x:ℝ) ≤ (x:ℝ)+y := by
    linarith [mul_le_mul_of_nonneg_right third (by positivity : (0:ℝ) ≤ (x:ℝ)+y)]
  have lower : 2*(x:ℝ) ≤ (e:ℝ) := by exact_mod_cast lines.1 (by exact_mod_cast hx)
  linarith [mul_le_mul_of_nonneg_left small pos]

/-- Linear dependence on the number of size-one classes, with no other
information on class sizes. Taking b = h recovers the large-parameter bound. -/
theorem Closed.large_parameter {a h b : ℝ}
    (closed : Closed A) (box : ∀ X ∈ A, X ⊆ I)
    (ha : 3 ≤ a) (hh : h ≤ 1/3) (hb : b ≤ 1/3)
    (small : (#(shadowPoints A):ℝ) ≤ h*2^#I) (few : (#(level A 1):ℝ) ≤ b*2^#I) :
    ∑ X ∈ A, rankScore #I a X ≤ ((a-1)*h+(a-3)*b)/2 * 2^#I := by
  have pos : (0:ℝ) < 2^#I := by positivity
  have hp : 0 ≤ h := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans small) pos
  have bp : 0 ≤ b := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans few) pos
  have le := score_envelope closed box
    (LineBound.baseline (a:=a) (by linarith) hp hh)
    (LineBound.baseline (by linarith) bp hb) small few
  convert le using 1
  ring

end Frankl
