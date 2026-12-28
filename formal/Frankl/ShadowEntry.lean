module

public import Frankl.FractionalEntry

/-!
# Two explicit rational rates from a minimum shadow
-/

@[expose] public section
namespace Frankl.MinimumShadow
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability StopProfile

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def Controls (V : Finset α) (A B : CubeFamily α) :=
  ∀ j ∈ V, 2*#(avoid V A B j) + #(cone V B) ≤ 2^#V

variable {u v N h r k : ℕ}

lemma cut_fraction (dim : N = 2*2^r) (low : N ≤ 6*h) (bound : 2*k+h ≤ N)
    (uv : u ≤ v)
    (rate : (u=N ∧ v=2*(N-h)) ∨ (u=2*h ∧ v=N-h)) :
    u*k + v*(2*Frankl.F (2^r-k)) ≤ v*(r*(2^r-k)) := by
  by_cases s : 3*k ≤ 2*2^r
  · have t := Nat.mul_le_mul_left v (test r k s)
    rw [Nat.mul_add] at t
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right k uv) _).trans t
  have b := plateau (r:=r) (k:=2^r-k) (by omega) (by omega)
  have t := third (r:=r) (k:=2^r-k) (by omega)
  unfold phi at b t
  rw [show (2:ℤ)^r=(↑(2^r:ℕ):ℤ) by norm_cast] at b
  let e := r*(2^r-k) - 2*Frankl.F (2^r-k)
  have ep : e + 2*Frankl.F (2^r-k) = r*(2^r-k) := by unfold e;omega
  have x : N ≤ 4*e := by unfold e;omega
  have y : h ≤ e := by unfold e;omega
  have z : u*k ≤ v*e := by
    rcases rate with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · nlinarith only [Nat.mul_le_mul_right k x,Nat.mul_le_mul_right e (show 2*k ≤ u-h by omega)]
    nlinarith only [Nat.mul_le_mul_right k y,Nat.mul_le_mul_right e (show 2*k ≤ N-h by omega)]
  rw [← ep,Nat.mul_add]
  exact Nat.add_le_add_right z _

theorem rates (d : Controls V A B) (low : 2^#V ≤ 6*#(cone V B))
    (small : 3*#(cone V B) ≤ 2^#V) :
    Admits V (avoid V A B) (2^#V) (2*(2^#V-#(cone V B))) ∧
    Admits V (avoid V A B) (2*#(cone V B)) (2^#V-#(cone V B)) := by
  have eq (j : α) (hj : j ∈ V) : 2^#V = 2*2^#(V.erase j) := by
    rw [← pow_succ',card_erase_add_one hj]
  constructor
  · intro j hj
    refine ⟨filter_subset ..,rising V A B j,fun k s => ?_⟩
    have := d j hj
    exact cut_fraction (eq j hj) low (by omega) (by omega) (.inl ⟨rfl,rfl⟩)
  intro j hj
  refine ⟨filter_subset ..,rising V A B j,fun k s => ?_⟩
  have := d j hj
  exact cut_fraction (eq j hj) low (by omega) (by omega) (.inr ⟨rfl,rfl⟩)

theorem controls_entry (p : B ⊆ V.powerset) (st : Stable A B) (d : Controls V A B)
    (low : 2^#V ≤ 6*#(cone V B)) (small : 3*#(cone V B) ≤ 2^#V) :
    let M := (2:ℝ)^#V
    let t : ℝ := #(cone V B)
    (2*t-M)*cost (dual V B) ≤ 2*(M-t)*surplus V B ∧
    (3*t-M)*cost (dual V B) ≤ (M-t)*surplus V B := by
  obtain ⟨a,b⟩ := rates d low small
  have x := lower_by_entry p st a (by omega)
  have y := lower_by_entry p st b (by omega)
  rw [Nat.cast_mul,Nat.cast_sub (by omega)] at x
  rw [Nat.cast_sub (by omega)] at y
  push_cast at x y
  dsimp only
  constructor <;> linarith only [x,y]


end Frankl.MinimumShadow
