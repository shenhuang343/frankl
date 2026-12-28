module

public import Frankl.RepeatedMark

/-!
# Exact completeness at the spectral threshold
-/

@[expose] public section
namespace Frankl.Critical
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {w q : α → ℝ} {r : ℕ} {c : ℝ}

def Cheapest (V : Finset α) (P : CubeFamily α) (q : α → ℝ) :=
  ∀ i ∈ V, ∀ X ∈ link P i, ∀ Y ⊆ X, Y.Nonempty → price q X ≤ price q Y

lemma tight_priced (u : Uniform P r) (z : 0 < r) (t : Tight V P r q)
    (b : Cheapest V P q) (w : 0 ≤ q) : Priced V P q :=
  fun i hi => ⟨FactorCosts.price q,fun _ _ => price_nonneg w _,b i hi,(sum_of_prices u z t hi).ge⟩

lemma link_nonempty (u : Uniform P r) (z : 0 < r) (i : α) : ∅ ∉ link P i := by
  intro h
  have e := size_on_link u h
  rw [card_empty] at e
  exact z.ne e

theorem tight_cheapest (u : Uniform P r) (z : 0 < r) (t : Tight V P r q)
    (p : Priced V P q) : Cheapest V P q := by
  intro i hi X x Y y k
  obtain ⟨b,_,m,h⟩ := p i hi
  have d : ∀ Z ∈ link P i, b Z ≤ price q Z := fun Z hz =>
    m Z hz Z Subset.rfl (ne_empty_iff_nonempty.mp (fun e => link_nonempty u z i (e ▸ hz)))
  have e := (sum_eq_sum_iff_of_le d).mp
    (le_antisymm (sum_le_sum d) ((sum_of_prices u z t hi).le.trans h)) X x
  exact e.ge.trans (m X x Y y k)

lemma scale_tight (f : P ⊆ V.powerset) (t : Tight V P r w)
    (e : ∀ i ∈ V, q i = c*w i) : Tight V P r q := by
  intro i hi
  rw [e i hi,mul_left_comm,← t i hi,neighbours,neighbours,mul_sum]
  refine sum_congr rfl fun X x => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j hj => e _ (mem_powerset.mp (f (mem_filter.mp x).1)
    (mem_of_mem_erase hj))

omit [DecidableEq α] in
lemma scale_price (e : ∀ i ∈ V, q i = c*w i) (a : X ⊆ V) :
    price q X = c*price w X := by
  unfold FactorCosts.price
  rw [← mul_div_assoc,mul_sum]
  exact congrArg (· / ((2:ℝ)^#X-1)) (sum_congr rfl (fun j hj => e _ (a hj)))

theorem critical_iff [Infinite α] (v : V.Nonempty) (f : P ⊆ V.powerset)
    (u : Uniform P r) (z : 0 < r) (p : 0 ≤ w) (g : ∀ j ∈ V, 0 < w j)
    (s : Tight V P r w) (o : Connected V P) :
    FC V P ↔ SimpleLinks V P ∧ Cheapest V P w := by
  constructor
  · intro h
    obtain ⟨q,y,b⟩ := (iff_certificate f v).mp h
    have orig := necessary_original b
    obtain ⟨_,_,c,cp,e⟩ := equality_forces_all f u z g s o Subset.rfl f Subset.rfl
      (q:=q) (by rw [show ∑ i ∈ V, q i = 1 from y.2];norm_num)
      (fun i _ => y.1.1 i) orig
    have pos : ∀ i ∈ V, 0 < q i := fun i hi => by rw [e i hi];exact mul_pos cp (g _ hi)
    have t := scale_tight f s e
    refine ⟨linear_if_tight f u z pos orig t,?_⟩
    intro i hi X x Y a k
    have d := (mem_powerset.mp (link_fit f i x)).trans (erase_subset ..)
    have l := tight_cheapest u z t (necessity f y.1.1 b (fun i _ =>
      link_nonempty u z i)) i hi X x Y a k
    rw [scale_price e d,scale_price e (a.trans d)] at l
    exact le_of_mul_le_mul_left l cp
  rintro ⟨l,k⟩
  have b := linear_suffices f p l (tight_priced u z s k p)
  exact fun _ h t => abundant f (fun _ _ => p _) (sum_pos g v) b h t

end Frankl.Critical
