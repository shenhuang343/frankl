module

public import Frankl.AtomGain

/-!
# Adding the gains of all large minimal rows
-/

@[expose] public section
namespace Frankl.AtomFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {T : CubeFamily α} {E : α → CubeFamily α} {q : α → ℝ}

lemma profit_floor (c : Closed A) (v : V ∈ A) (e : V.erase i ∉ A) (X : Finset α) :
    0 ≤ profit A i X V := by
  by_cases a : X ∈ arrows A V i
  · have b := arrow_count_extra c v a e
    have r := (Nat.mul_le_mul_left #(gens A X)
      (Nat.add_le_add_right (twice_le_power #(extra i X V)) 1)).trans b
    have p : (0:ℝ) < #(gens A V) := by exact_mod_cast gen_pos A V
    have t : (2*(#(extra i X V):ℝ)+1)*sizeRatio A V X ≤ 1 := by
      rw [sizeRatio,← mul_div_assoc,div_le_iff₀ p,one_mul]
      rw [Nat.mul_comm] at r
      exact_mod_cast r
    rw [profit,ite_eq_left a]
    linarith only [t]
  simp [profit,a]

lemma atoms_top (h : H ⊆ V.powerset) (c : Joined H) (e : ∅ ∈ H)
    (t : ∀ X ∈ T, Atom H X ∧ 3 ≤ #X) (hi : i ∈ V) :
    (∑ X ∈ T, if i ∈ X then gain #X else 0) ≤
      ∑ Z ∈ dual V H, profit (dual V H) i Z V := by
  have v : V ∈ dual V H := mem_image.mpr ⟨∅,e,sdiff_empty⟩
  by_cases z : V.erase i ∈ dual V H
  · obtain ⟨Y,y,u⟩ := mem_image.mp z
    have w := congrArg (fun W => V \ W) u
    rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp (h y))] at w
    have b : Y = {i} := by
      rw [w]
      ext j
      simp only [mem_sdiff,mem_erase,mem_singleton]
      by_cases a : j = i
      · simp [a,hi]
      tauto
    have f (X) (x : X ∈ T) : i ∉ X := by
      intro a
      obtain ⟨m,n⟩ := t X x
      rcases m.least _ y (by rw [b]; exact singleton_subset_iff.mpr a) with k|k
      · simp [b] at k
      rw [← k,b,card_singleton] at n
      omega
    rw [sum_eq_zero (fun _ x => ite_eq_right (f _ x))]
    exact destination (dual_closed V c) v i
  have g := profit_floor (dual_closed V c) v z
  have b : T ⊆ H := fun _ x => (t _ x).1.mem
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (Finset.image_mono (fun X => V \ X) b :
    dual V T ⊆ dual V H) (fun Z _ _ => g Z))
  rw [dual,sum_image (dual_inj (b.trans h))]
  refine sum_le_sum fun X x => ?_
  by_cases a : i ∈ X
  · rw [ite_eq_left a]
    exact (t X x).1.profit_bound h a
  rw [ite_eq_right a]
  exact g _

lemma top_direction (c : Closed A) (m : Matches V A E) (h : A ⊆ V.powerset) (v : V ∈ A)
    (i : α) :
    (∑ X ∈ A, profit A i X V) ≤ ∑ y ∈ V.powerset, resid V A E y i := by
  rw [by_class h _ fun _ u => unsupported c u]
  rw [sum_congr (rfl : A = A) (fun _ x => class_flow c m h x i)]
  rw [sum_add_distrib,sum_comm (s:=A) (t:=A)]
  exact le_add_of_nonneg_of_le (sum_nonneg fun _ _ => by unfold loss; split <;> norm_num)
    (single_le_sum (fun _ z => destination c z i) v)

theorem top_payment (c : Closed A) (m : Matches V A E) (h : A ⊆ V.powerset) (v : V ∈ A)
    (p : ∀ i ∈ V, 0 ≤ q i)
    (t : ∀ j ∈ V, E j ⊆ (V.erase j).powerset ∧ Rising (V.erase j) (E j) ∧
      SingleFace.Pays (V.erase j) q (q j) (E j)) :
    (∑ i ∈ V, q i * ∑ X ∈ A, profit A i X V) ≤ -score V q A := by
  have d := SingleFace.total c p t
  have g (i : α) (hi : i ∈ V) :=
    mul_le_mul_of_nonneg_left (top_direction c m h v i) (p i hi)
  have f (i : α) (hi : i ∈ V) := congrArg (q i * ·) (adjustment m h hi)
  have b := sum_congr (rfl : V = V) f
  have u := sum_le_sum g
  simp only [resid,sum_sub_distrib,← mul_sum,mul_sub,mul_neg,sum_neg_distrib,
    mul_left_comm (q _) (2:ℝ)] at u b
  unfold score
  linarith only [d,u,b]


theorem atom_bound (h : H ⊆ V.powerset) (s : Stable P H) (e : ∅ ∈ H)
    (p : ∀ i ∈ V, 0 ≤ q i) (f : FaceTest V P q)
    (t : ∀ X ∈ T, Atom H X ∧ 3 ≤ #X) :
    (∑ X ∈ T, gain #X * ∑ i ∈ X, q i) ≤ score V q H := by
  have v : V ∈ dual V H := mem_image.mpr ⟨∅,e,sdiff_empty⟩
  have d := top_payment (dual_closed V s.1) (records h s) (dual_cube _ _) v p
    (fun j hj => ⟨filter_subset ..,rising _ _ _ _,restricted f _ hj⟩)
  have a := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (atoms_top h s.1 e t hi) (p i hi)
  refine le_trans (le_of_eq ?_) ((a.trans d).trans_eq ?_)
  · simp_rw [mul_sum]
    rw [sum_comm (s:=V) (t:=T)]
    refine sum_congr rfl fun X x => ?_
    have k := mem_powerset.mp (h (t X x).1.mem)
    rw [← sum_subset k (f:=fun i => q i * if i ∈ X then gain #X else 0)
      (fun _ _ u => by simp [u])]
    exact sum_congr rfl fun i hi => by simp only [ite_eq_left hi,mul_comm]
  unfold score
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i hi => by rw [dual_mark h hi,mul_neg,neg_neg]

theorem extension_bound (k : P ⊆ V.powerset) (s : P ⊆ H) (c : Joined H) (e : ∅ ∈ H)
    (p : ∀ i ∈ V, 0 ≤ q i) (f : FaceTest V P q)
    (t : ∀ X ∈ T, Atom (H ∩ V.powerset) X ∧ 3 ≤ #X) :
    (∑ X ∈ T, gain #X * ∑ i ∈ X, q i) ≤ score V q H := by
  have u : ∅ ∈ H.image (fun x => x \ V) := mem_image.mpr ⟨∅,e,empty_sdiff V⟩
  have g (Z) (_ : Z ∈ H.image (fun x => x \ V)) :
      0 ≤ score V q (fibre H V Z) :=
    SingleFace.sufficient p f _ fibre_internal (fibre_stable c s k)
  have z := single_le_sum g u
  rw [inside,← distribute] at z
  refine (atom_bound inter_subset_right ?_ ?_ p f t).trans z
  · rw [← inside]
    exact fibre_stable c s k
  exact mem_inter.mpr ⟨e,mem_powerset.mpr (empty_subset _)⟩

end Frankl.AtomFC
