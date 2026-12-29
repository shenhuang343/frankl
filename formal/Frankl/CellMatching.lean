module

public import Frankl.QuotaSplit

/-!
# Matching the two sides of a finite table of incidences
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

abbrev Labels (N : Cell → ℕ) := Σ i, Fin (N i)
abbrev Positions (C : Cell → Cell → ℕ) := Σ i, Σ j, Fin (C i j)

def turn (C : Cell → Cell → ℕ) : Positions C ≃ Positions (Function.swap C) where
  toFun s := ⟨s.2.1,s.1,s.2.2⟩
  invFun s := ⟨s.2.1,s.1,s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

structure Allocation (N : Cell → ℕ) (C : Cell → Cell → ℕ) where
  amount : ∀ i, Fin (N i) → Cell → ℕ
  total : ∀ i c, ∑ v, amount i v c = C i c

variable {N : Cell → ℕ} {C : Cell → Cell → ℕ} (p : Allocation N C)

noncomputable def Allocation.assign (i c : Cell) :
    Fin (C i c) ≃ (Σ v : Fin (N i), Fin (p.amount i v c)) :=
  Fintype.equivOfCardEq (by simp [Fintype.card_sigma,p.total])

noncomputable def Allocation.owner (s : Positions C) : Labels N :=
  ⟨s.1,(p.assign s.1 s.2.1 s.2.2).1⟩

lemma Allocation.at (s : Positions C) : (p.owner s).1 = s.1 := rfl

lemma Allocation.one (i c : Cell) (f : Labels N → Cell → ℝ) :
    (∑ a : Fin (C i c), f (p.owner ⟨i,c,a⟩) c) =
      ∑ v : Fin (N i), (p.amount i v c:ℝ)*f ⟨i,v⟩ c := by
  unfold Allocation.owner
  rw [Equiv.sum_comp (p.assign i c) (fun a => f ⟨i,a.1⟩ c),Fintype.sum_sigma]
  simp

lemma Allocation.sum (f : Labels N → Cell → ℝ) :
    ∑ s, f (p.owner s) s.2.1 =
      ∑ v : Labels N, ∑ c, (p.amount v.1 v.2 c:ℝ)*f v c := by
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sigma]
  dsimp only
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun a c =>
    (p.amount i a c:ℝ)*f ⟨i,a⟩ c)]
  exact sum_congr rfl fun c _ => p.one i c f

lemma Allocation.fiber (v : Labels N) (f : Cell → ℝ) :
    ∑ s : Positions C with p.owner s = v, f s.2.1 =
      ∑ c, (p.amount v.1 v.2 c:ℝ)*f c := by
  rw [sum_filter,p.sum (fun w j => if w=v then f j else 0)]
  simp_rw [mul_ite,mul_zero,← ite_sum_zero]
  simp

structure Profile (X : Finset α) (label : α → Cell) (d t w : ℝ) : Prop where
  size : (#X:ℝ) = d
  first : ∑ i ∈ X, digit (label i).1 = t
  second : ∑ i ∈ X, digit (label i).2 = w

lemma Allocation.profile (v : Labels N) {d t w : ℕ}
    (h : Margins (p.amount v.1 v.2) d t w) :
    Profile (univ.filter (fun s => p.owner s = v)) (fun s => s.2.1) d t w := by
  constructor
  · have r := p.fiber v (fun _ => 1)
    simpa [← Nat.cast_sum,h.1] using r
  · rw [p.fiber v (fun c => digit c.1),four_sum,← h.2.1]
    simp [digit]
  rw [p.fiber v (fun c => digit c.2),four_sum,← h.2.2]
  simp [digit]

lemma allocate (z : ∀ i, 0 < N i) (d t w : Cell → ℕ)
    (e : ∀ i, Margins (C i) (N i*d i) (N i*t i) (N i*w i)) :
    ∃ p : Allocation N C, ∀ v : Labels N,
      Profile (univ.filter (fun s => p.owner s = v)) (fun s => s.2.1)
        (d v.1) (t v.1) (w v.1) := by
  choose x h g using fun i => (e i).split (z i)
  exact ⟨⟨x,g⟩,fun v => Allocation.profile _ v (h v.1 v.2)⟩

end Frankl.FourLevels
