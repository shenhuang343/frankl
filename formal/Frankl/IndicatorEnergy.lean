module

public import Frankl.SectionMoments

/-!
# The energy of an arbitrary binary function on a cube
-/

@[expose] public section
namespace Frankl.SharpFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def edgeSum (V : Finset α) (f : Finset α → ℝ) :=
  ∑ j ∈ V, squares (diffPart f j) V

variable {f : Finset α → ℝ}

lemma edge_split (o : i ∉ V) (f : Finset α → ℝ) :
    edgeSum (insert i V) f =
      squares (diffPart f i) V + (edgeSum V f + edgeSum V (fun X => f (insert i X))) := by
  rw [edgeSum,sum_insert o,diff_squares f o,edgeSum,edgeSum,← sum_add_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun j _ => ?_)
  rw [squares,sum_powerset_insert o,squares,squares]
  simp only [diffPart,insert_comm i j]

lemma vertical (i : α)
    (e : ∀ X ∈ (insert i V).powerset, f X = flag P X) :
    squares (diffPart f i) V + 2*#(face₀ V P ∩ face₁ i V P) =
      (#(face₀ V P):ℝ) + #(face₁ i V P) := by
  have m (B : CubeFamily α) (s : B ⊆ V.powerset) := (moments s).1
  rw [← m (face₀ V P ∩ face₁ i V P) (inter_subset_left.trans (filter_subset ..)),
    ← m (face₀ V P) (filter_subset ..),← m (face₁ i V P) (filter_subset ..)]
  rw [squares,DenseFC.mass,DenseFC.mass,DenseFC.mass,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun X x => ?_
  have u := mem_powerset.mp x
  have l : X ∈ (insert i V).powerset := mem_powerset.mpr (u.trans (subset_insert ..))
  have r : insert i X ∈ (insert i V).powerset := mem_powerset.mpr (insert_subset_insert i u)
  rw [diffPart,e _ l,e _ r]
  by_cases a : X ∈ P <;> by_cases b : insert i X ∈ P <;> norm_num [flag,u,a,b]

theorem identity (p : P ⊆ V.powerset)
    (e : ∀ X ∈ V.powerset, f X = flag P X) :
    edgeSum V f + EdgeStability.arcs P = (#V:ℝ)*#P := by
  induction V using Finset.induction_on generalizing P f with
  | empty =>
    rcases EdgeStability.tiny p with rfl|rfl
    · simp [edgeSum,arcs_zero]
    simp [edgeSum,arcs_one]
  | @insert i V o ih =>
    have a : face₀ V P ⊆ V.powerset := filter_subset ..
    have b : face₁ i V P ⊆ V.powerset := filter_subset ..
    have z := vertical i e
    have l := ih a (f:=f) (fun X x => by
      have u := mem_powerset.mp x
      rw [e X (mem_powerset.mpr (u.trans (subset_insert ..)))]
      simp [flag,u])
    have t := ih b (f:=fun X => f (insert i X)) (fun X x => by
      have u := mem_powerset.mp x
      rw [e _ (mem_powerset.mpr (insert_subset_insert i u))]
      simp [flag,u])
    rw [edge_split o,EdgeStability.split o p,stack_arcs o a b,stack_size o a b,
      card_insert_of_notMem o]
    push_cast
    linarith only [z,l,t]


lemma indicator_profile (p : P ⊆ V.powerset)
    (e : ∀ X ∈ V.powerset, f X = flag P X) :
    Admissible ((#P:ℝ) / 2^#V) (edgeSum V f / 2^#V) := by
  have h := identity p e
  have m : (0:ℝ) < 2^#V := by positivity
  refine ⟨#V,#P,(card_le_card p).trans_eq (card_powerset V),
    div_mul_cancel₀ _ m.ne',?_⟩
  have a : (EdgeStability.arcs P:ℝ) ≤ 2 * Frankl.F #P := by exact_mod_cast edge_max p
  rw [div_mul_cancel₀ _ m.ne',phi]
  push_cast
  linarith only [h,a]

lemma difference (r : Rising (insert i V) P) :
    ∃ A ⊆ V.powerset, ∀ X ∈ V.powerset, diffPart (flag P) i X = flag A X := by
  refine ⟨face₁ i V P \ face₀ V P,sdiff_subset.trans (filter_subset ..),?_⟩
  intro X x
  have u := mem_powerset.mp x
  by_cases a : X ∈ P
  · simp [diffPart,flag,u,a,r X a i (mem_insert_self ..)]
  simp [diffPart,flag,u,a]

lemma side_profile (o : i ∉ V) (p : P ⊆ (insert i V).powerset) (r : Rising (insert i V) P) :
    Admissible (mark i P / 2^#V) (edgeSum V (diffPart (flag P) i) / 2^#V) := by
  obtain ⟨A,a,b⟩ := difference r
  have x := (edge_moments p r (mem_insert_self i V)).1
  rw [diff_mass _ o,DenseFC.mass,sum_congr rfl b] at x
  have y : (#A:ℝ) = mark i P := (moments a).1.symm.trans x
  rw [← y]
  exact indicator_profile a b

end Frankl.SharpFC
