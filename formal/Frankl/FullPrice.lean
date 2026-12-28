module

public import Frankl.RegularThreshold

/-!
# When the entire petal minimizes the local price
-/

@[expose] public section
namespace Frankl.Critical
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q : α → ℝ} {r : ℕ}

def Comparable (V : Finset α) (q : α → ℝ) :=
  ∀ i ∈ V, ∀ j ∈ V, q i ≤ 2*q j

lemma add_price (p : 0 ≤ q) (v : Comparable V q) (a : X ⊆ V)
    (x : X.Nonempty) (h : i ∈ V) (o : i ∉ X) :
    price q (insert i X) ≤ price q X := by
  have g := card_pos.mpr x
  have b : 0 < (2:ℝ)^#X-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) g.ne')
  have z : 0 < (2:ℝ)^(#X+1)-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have m : (#X:ℝ)*q i ≤ 2*∑ j ∈ X, q j := by
    rw [mul_sum]
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s:=X) (fun j u => v i h j (a u))
  unfold FactorCosts.price
  rw [card_insert_of_notMem o,sum_insert o,div_le_div_iff₀ z b]
  by_cases f : #X = 1
  · rw [f] at m ⊢
    norm_num at m ⊢
    linarith only [m]
  have y : (2:ℝ) ≤ #X := by exact_mod_cast (show 2 ≤ #X by omega)
  have t : q i ≤ ∑ j ∈ X, q j := by
    linarith only [m,mul_le_mul_of_nonneg_right y (p i)]
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_right t b.le, sum_nonneg (s:=X) (fun j _ => p j)]

theorem full_price (p : 0 ≤ q) (v : Comparable V q) (a : X ⊆ V)
    (s : W ⊆ X) (n : W.Nonempty) : price q X ≤ price q W := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases h : X ⊆ W
    · rw [Subset.antisymm h s]
    obtain ⟨i,hx,hi⟩ := not_subset.mp h
    have e := subset_erase.mpr ⟨s,hi⟩
    have u := add_price p v ((erase_subset i X).trans a) (n.mono e)
      (a hx) (notMem_erase i X)
    rw [insert_erase hx] at u
    exact u.trans (ih _ (erase_ssubset hx) ((erase_subset i X).trans a) e)


noncomputable def neighbours (P : CubeFamily α) (q : α → ℝ) (i : α) :=
  ∑ X ∈ P with i ∈ X, ∑ j ∈ X.erase i, q j

def Tight (V : Finset α) (P : CubeFamily α) (r : ℕ) (q : α → ℝ) :=
  ∀ i ∈ V, neighbours P q i = ((2:ℝ)^r-1)*q i

theorem priced_by_vector (f : P ⊆ V.powerset) (u : Uniform P r) (z : 0 < r)
    (w : 0 ≤ q) (v : Comparable V q)
    (y : ∀ i ∈ V, ((2:ℝ)^r-1)*q i ≤ neighbours P q i) :
    Priced V P q := by
  intro i hi
  refine ⟨FactorCosts.price q,fun _ _ => price_nonneg w _,fun X h W a b =>
    full_price w v ((mem_powerset.mp (link_fit f i h)).trans (erase_subset ..)) a b,?_⟩
  rw [sum_congr (rfl : link P i = link P i) (g:=fun W =>
    (∑ j ∈ W, q j)/((2:ℝ)^r-1)) (fun W h => by rw [FactorCosts.price,size_on_link u h]),
    FactorCosts.link,sum_image (erase_inj P i),← sum_div,
    le_div_iff₀ (sub_pos.mpr (one_lt_pow₀ (by norm_num) z.ne')),mul_comm]
  exact y _ hi

theorem vector_fc (a : V.Nonempty) (f : P ⊆ V.powerset) (u : Uniform P r) (z : 0 < r)
    (l : SimpleLinks V P) (w : 0 ≤ q) (g : ∀ i ∈ V, 0 < q i) (v : Comparable V q)
    (y : ∀ i ∈ V, ((2:ℝ)^r-1)*q i ≤ neighbours P q i) : FC V P := by
  have e := linear_suffices f w l (priced_by_vector f u z w v y)
  exact fun _ h t => abundant f (fun _ _ => w _) (sum_pos g a) e h t

theorem half_ratio_iff (f : P ⊆ V.powerset) (u : Uniform P r) (z : 0 < r)
    (l : SimpleLinks V P) (w : 0 ≤ q) (v : Comparable V q) :
    Extensions V P q ↔ ∀ i ∈ V, ((2:ℝ)^r-1)*q i ≤ neighbours P q i := by
  rw [extension_faces f (fun i _ => w i)]
  exact ⟨fun t i hi => local_energy f (fun _ _ => w _) (necessary_original t) hi u z,
    fun y => linear_suffices f w l (priced_by_vector f u z w v y)⟩

end Frankl.Critical
