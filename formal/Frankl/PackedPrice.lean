module

public import Frankl.AssembleRows

/-!
# A simultaneous choice of prices from every upper bound for the tables
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {T : Type} [DecidableEq T] {c : T → ℝ} {r : ℕ} {v : ℝ}

def Feeds (c : T → ℝ) {ι α β σ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    [DecidableEq β] (p : LocalRows r ι α β σ) :=
  ∃ l : ι → T, (∀ i ∈ p.live, p.cost i ≤ c (l i)) ∧
    ∀ x, (∑ i ∈ p.live with p.pt i=x, c (l i)) < 1

def Limits (r : ℕ) (c : T → ℝ) (v : ℝ) :=
  ∀ {ι α β σ : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    [Nonempty α] [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ]
    (p : LocalRows r ι α β σ), Feeds c p →
    (Fintype.card β:ℝ)*((r:ℝ)+1) ≤ v*Fintype.card α

lemma empty_capacity {A B : Type} [Fintype A] [Fintype B] [IsEmpty B]
    (f : A → LabelRow r c) (g : B → Allowed c)
    (h : ∀ t, ∑ i, (f i).demand.count t ≤ ∑ j, (g j).val.count t) :
    IsEmpty A := by
  constructor
  intro i
  obtain ⟨u,l⟩ := (f i).live_nonempty
  let j : (f i).demand.slots := ⟨u,l⟩
  let t := (f i).demand.draw j
  have d := h t
  rw [show ∑ j, (g j).val.count t=0 from sum_of_isEmpty _] at d
  have x := single_le_sum (s:=univ) (f:=fun i => (f i).demand.count t)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  have a : 0 < (f i).demand.count t := card_pos.mpr
    ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  exact a.not_ge (x.trans d)

theorem respects_lists (h : Limits r c v) (a : ∀ t, 0 ≤ c t) :
    Respects (fun x : LabelRow r c => x.demand) (fun x : Allowed c => x.val) (r+1) v := by
  classical
  intro A B _ _ f g l
  cases isEmpty_or_nonempty B with
  | inl u =>
    have _ := empty_capacity f g l
    simp
  | inr _ =>
    obtain ⟨w,y⟩ := assign f g a l
    exact h (locationsTable f y) ⟨atLoc f,fun j m => loc_fee f j (mem_filter.mp m).2,y⟩

def Prices (r : ℕ) (c p : T → ℝ) (v : ℝ) :=
  ValidPrice (fun x : LabelRow r c => x.demand) (fun x : Allowed c => x.val) (r+1) v p

theorem price_exists (h : Limits r c v) (a : ∀ t, 0 ≤ c t) (g : ∀ t, c t < 1) :
    ∃ p, Prices r c p v :=
  list_prices (respects_lists h a) (allowed_singletons g)

end Frankl.FiniteThreshold
