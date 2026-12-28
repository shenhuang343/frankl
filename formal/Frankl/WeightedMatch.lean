module

public import Frankl.RankMatching

/-!
# Inequalities from a single injection

Arbitrary scores on absent incidences are allowed. Each present incidence
is priced above its possible preimages. For row scores we take the least
nonnegative price. Increasing scores yield a nonnegative weighted excess.
-/
@[expose] public section
noncomputable section
namespace Frankl.RankMatching
open Finset LocalWeights StoppedFibre

variable {α : Type*} [DecidableEq α] {P H : CubeFamily α} {V X Y : Finset α}
variable {w : Finset α → ℝ} {i : α}

/-- Any feasible choice of prices bounds the sum of the input scores. -/
theorem prices (m : Match V H) (a b : Finset α → α → ℝ)
    (lo : ∀ X ∈ H, ∀ i ∈ X, 0 ≤ b X i)
    (ok : ∀ Y ∈ H, ∀ j ∈ V \ Y, ∀ X ∈ H, Y ⊆ X → ∀ i ∈ X \ Y, a Y j ≤ b X i) :
    ∑ Y ∈ H, ∑ j ∈ V \ Y, a Y j ≤ ∑ X ∈ H, ∑ i ∈ X, b X i := by
  obtain ⟨f,inj,e⟩ := m
  let dst : Finset (Cell α) := H.sigma fun X => X
  let left := fun p : Cell α => a p.1 p.2
  let right := fun p : Cell α => b p.1 p.2
  have t : ∑ p ∈ (holes V H).attach, left p.val ≤ ∑ q ∈ dst, right q := by
    apply sum_le_sum_of_injOn f (Set.injOn_of_injective inj)
    · intro q hq
      obtain ⟨p,_,rfl⟩ := mem_image.mp hq
      exact mem_sigma.mpr ⟨(e p).1,(mem_sdiff.mp (e p).2.2).1⟩
    · intro p _
      obtain ⟨y,j⟩ := mem_sigma.mp p.property
      obtain ⟨x,u,i⟩ := e p
      exact ok _ y _ j _ x u _ i
    · intro q hq _
      exact lo _ (mem_sigma.mp hq).1 _ (mem_sigma.mp hq).2
  rw [sum_attach,holes,sum_sigma] at t
  unfold dst at t
  rw [sum_sigma] at t
  exact t

def candidates (H : CubeFamily α) (w : Finset α → ℝ) (X : Finset α) (i : α) :=
  insert 0 ((H.filter fun Y => Y ⊆ X ∧ i ∉ Y).image w)

def cap (H : CubeFamily α) (w : Finset α → ℝ) (X : Finset α) (i : α) : ℝ :=
  (candidates H w X i).max' ⟨0,mem_insert_self ..⟩

lemma cap_nonneg (H : CubeFamily α) (w : Finset α → ℝ) (X : Finset α) (i : α) :
    0 ≤ cap H w X i := le_max' _ _ (mem_insert_self ..)

lemma cap_ge (w : Finset α → ℝ) (y : Y ∈ H) (u : Y ⊆ X) (miss : i ∉ Y) :
    w Y ≤ cap H w X i :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨y,u,miss⟩)))

lemma cap_le {c : ℝ} (z : 0 ≤ c)
    (le : ∀ Y ∈ H, Y ⊆ X → i ∉ Y → w Y ≤ c) : cap H w X i ≤ c := by
  apply max'_le
  intro t ht
  rcases mem_insert.mp ht with rfl|g
  · exact z
  obtain ⟨Y,y,rfl⟩ := mem_image.mp g
  obtain ⟨a,b,d⟩ := mem_filter.mp y
  exact le Y a b d

lemma forced_zero (w : Finset α → ℝ) (u : i ∈ RankBoundary.forced H X) :
    cap H w X i = 0 :=
  le_antisymm (cap_le le_rfl fun Y y sub n => (n ((mem_filter.mp u).2 Y y sub)).elim)
    (cap_nonneg ..)

theorem capacity (m : Match V H) (w : Finset α → ℝ) :
    ∑ Y ∈ H, (#(V \ Y):ℝ)*w Y ≤ ∑ X ∈ H, ∑ i ∈ X, cap H w X i := by
  simpa only [sum_const,nsmul_eq_mul] using prices m (fun Y _ => w Y) (cap H w)
    (fun _ _ _ _ => cap_nonneg ..)
    (fun _ y _ _ _ _ u _ i => cap_ge w y u (mem_sdiff.mp i).2)

theorem difference (m : Match V H) (h : H ⊆ V.powerset) (w : Finset α → ℝ) :
    (∑ X ∈ H, ∑ i ∈ X, (w X - cap H w X i)) ≤
      ∑ X ∈ H, w X * (2*(#X:ℝ)-#V) := by
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul]
  refine (sub_le_sub_left (capacity m w) _).trans_eq ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun X x => ?_
  have e : (#(V \ X):ℝ)+#X = #V := by
    exact_mod_cast card_sdiff_add_card_eq_card (mem_powerset.mp (h x))
  rw [← e]
  ring

theorem all_scores (s : Stops P V) (h : H ⊆ V.powerset) (st : Stable P H)
    (w : Finset α → ℝ) :
    (∑ X ∈ H, ∑ i ∈ X, (w X - cap H w X i)) ≤
      ∑ X ∈ H, w X * (2*(#X:ℝ)-#V) :=
  difference (exists_matching s h st) h w

theorem weighted (s : Stops P V) (h : H ⊆ V.powerset) (st : Stable P H)
    (lo : ∀ X ∈ H, 0 ≤ w X)
    (inc : ∀ Y ∈ H, ∀ X ∈ H, Y ⊆ X → w Y ≤ w X) :
    0 ≤ ∑ X ∈ H, w X * (2*(#X:ℝ)-#V) :=
  le_trans (sum_nonneg fun X x => sum_nonneg fun _ _ =>
    sub_nonneg.mpr (cap_le (lo X x) fun Y y u _ => inc Y y X x u)) (all_scores s h st w)

theorem weight_test (V : Finset α) : WeightTest V := by
  intro H h c _ _ s w pos inc
  have t := weighted (w:=fun X => (w X:ℝ)) s h ⟨c,c⟩
    (fun X x => by exact_mod_cast (pos X x).le)
    (fun Y y X x u => by exact_mod_cast inc Y y X x u)
  unfold bill
  exact_mod_cast t

theorem local_sum {F : CubeFamily α} (f : Joined F) (e : ∅ ∈ F)
    (s : Stops (fibre F V ∅) V) :
    0 ≤ ∑ X ∈ fibre F V ∅, bill V X ∧
    (∑ X ∈ fibre F V ∅, bill V X) ≤ ∑ i ∈ V, (2*(WeakBias.degree F i:ℤ) - #F) :=
  local_stop (weight_test V) f e s

end Frankl.RankMatching
