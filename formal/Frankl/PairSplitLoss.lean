module

public import Frankl.PairAll

/-!
# The loss in the edge count under splitting and doubling
-/

@[expose] public section
namespace Frankl.PairSecond
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration PairFinite PairFour PairCounting PairAll

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

def loss (n k : ℕ) : ℤ :=
  (Frankl.F n:ℤ)-Frankl.F k-Frankl.F (n-k)-k

lemma loss_pos (a : 2*k ≤ n) : 0 ≤ loss n k := by
  have s := F_join k (n-k)
  rw [min_eq_left (by omega),show k+(n-k)=n by omega] at s
  unfold loss
  omega

lemma loss_double (h : k ≤ n) : loss (2*n) (2*k) = 2*loss n k := by
  unfold loss
  rw [← Nat.mul_sub_left_distrib,F_even,F_even,F_even]
  push_cast
  omega

lemma loss_between (a : k < n) :
    loss (2*n) (2*k+1) = loss n k+loss n (k+1)+1 := by
  unfold loss
  rw [show 2*n-(2*k+1)=2*(n-(k+1))+1 by omega,F_even,F_odd,F_odd,
    show n-(k+1)+1=n-k by omega]
  omega

lemma loss_price (a : 2*k ≤ n) :
    phi 14 n + 2*loss n k ≤ (↑(n-2*k:ℕ):ℤ)+edges 13 k+edges 13 (n-k) := by
  have x : phi 13 k ≤ (edges 13 k:ℤ) := Int.self_le_toNat _
  have y : phi 13 (n-k) ≤ (edges 13 (n-k):ℤ) := Int.self_le_toNat _
  unfold phi loss at *
  omega



def gaps (n m : ℕ) : Prop :=
  ∀ k : ℕ, 2*k ≤ 62*n → k = 0 ∨ k = 30*n ∨ k = 31*n ∨ (m:ℤ) ≤ loss (62*n) k

theorem lift_gaps (g : gaps n k) (h : 1 ≤ k) (t : r₀ ≤ k+1)
    (v : 2 ≤ n ∨ r₀ ≤ 1) : gaps (2*n) r₀ := by
  intro j b
  rw [show 62*(2*n)=2*(62*n) by omega]
  by_cases y : j%2 = 0
  · obtain ⟨l,e⟩ : ∃ l, j = 2*l := ⟨j/2,by omega⟩
    rw [e,loss_double (by omega)]
    have u := g l (by omega)
    omega
  obtain ⟨l,e⟩ : ∃ l, j = 2*l+1 := ⟨j/2,by omega⟩
  right; right; right
  rw [e,loss_between (by omega)]
  have x := g l (by omega)
  have z := g (l+1) (by omega)
  have u := loss_pos (k:=l) (n:=62*n) (by omega)
  have w := loss_pos (k:=l+1) (n:=62*n) (by omega)
  omega

def baseCheck (k : ℕ) : Bool :=
  (k == 0 || k == 30 || k == 31) || decide (1 ≤ loss 62 k)

theorem base_check : (List.range 32).all baseCheck = true := by decide +kernel

theorem base_gaps : gaps 1 1 := by
  intro k h
  have z := List.all_eq_true.mp base_check k (List.mem_range.mpr (by omega))
  simp [baseCheck] at z
  norm_num
  tauto

theorem last_gaps : gaps 16 4 := by
  have g : gaps 2 1 := lift_gaps base_gaps (by decide) (by decide) (by decide)
  have f : gaps 4 2 := lift_gaps g (by decide) (by decide) (by decide)
  have v : gaps 8 3 := lift_gaps f (by decide) (by decide) (by decide)
  exact lift_gaps v (by decide) (by decide) (by decide)


end Frankl.PairSecond
