module

public import Frankl.PairObstructions

/-!
# The least sufficient number of internal unions through twelve marks
-/

@[expose] public section
namespace Frankl.PairCore
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}

theorem sharp_range (l : 2 ≤ n) (h : n ≤ 9) :
    Bad (n+3) ((433*2^(n+1)+511)/512-1) := by
  have two := segment_obstruction (n:=2) (k:=1) (by decide) (by decide)
    (by rw [ones_profile];norm_num)
  have three := segment_obstruction (n:=3) (k:=1) (by decide) (by decide)
    (by rw [ones_profile];norm_num)
  rcases show n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two
  · exact three
  · exact segment_obstruction (n:=4) (k:=1) (by decide) (by decide) (initial_failure 0)
  · exact segment_obstruction (n:=5) (k:=2) (by decide) (by decide) (initial_failure 1)
  · exact segment_obstruction (n:=6) (k:=4) (by decide) (by decide) (initial_failure 2)
  · exact segment_obstruction (n:=7) (k:=8) (by decide) (by decide) (initial_failure 3)
  · exact eleven_bad
  exact twelve_bad

def Count (n k : ℕ) : Prop :=
  Bad n (k-1) ∧ ∀ (V : Finset ℕ) (p q : ℕ) (P : CubeFamily ℕ), #V + 2 = n →
    p ∉ V → q ∉ V → p ≠ q → k ≤ #(top p q V (unions P)) →
    FC (insert p (insert q V)) P

theorem exact_five_twelve (l : 5 ≤ n) (h : n ≤ 12) :
    Count n ((433*2^(n-2)+511)/512) := by
  constructor
  · have a := sharp_range (n:=n-3) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (show 3 ≤ n by omega),show n-3+1=n-2 by omega] at a
  intro V p q P c op oq pq t
  rw [show n-2 = #V by omega] at t
  apply PairClosure.prescribed op oq pq
  omega

theorem eleven : Count 11 433 := exact_five_twelve (by decide) (by decide)

theorem twelve : Count 12 866 := exact_five_twelve (by decide) (by decide)

end Frankl.PairCore
