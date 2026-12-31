module

public import Frankl.PairSharpCount

/-!
# All attainable numbers of rows in failures
-/

@[expose] public section
namespace Frankl.PairSharp
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}

lemma smaller (c : Joined A) (h : A.Nonempty) :
    ∃ X ∈ A, Joined (A.erase X) := by
  obtain ⟨X,x,m⟩ := exists_min_image A card h
  refine ⟨X,x,?_⟩
  intro Y y Z z
  obtain ⟨a,b⟩ := mem_erase.mp y
  refine mem_erase.mpr ⟨?_,c _ b _ (mem_of_mem_erase z)⟩
  intro e
  exact a (eq_of_subset_of_card_le (e ▸ subset_union_left) (m _ b))

lemma down_one (h : Pure n (k+1)) : Pure n k := by
  obtain ⟨V,p,q,A,u,op,oq,pq,a,r,l,d⟩ := h
  obtain ⟨X,x,c⟩ := smaller r (card_pos.mp (by omega))
  refine ⟨V,p,q,_,u,op,oq,pq,(erase_subset ..).trans a,c,?_,?_⟩
  · rw [card_erase_of_mem x,l,Nat.add_sub_cancel]
  intro g
  apply d
  apply subfamily g Subset.rfl
  intro Y y
  obtain ⟨Z,z,rfl⟩ := together_mem.mp y
  exact together_mem.mpr ⟨Z,mem_of_mem_erase z,rfl⟩

lemma down (h : Pure n k) (e : m' ≤ k) : Pure n m' := by
  induction k,e using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih (down_one h)

theorem attainable : Pure n k ↔ k ≤ ⌊target * 2^n⌋₊ := by
  rw [← maximum]
  exact ⟨fun h => h.le_peak,down (extremal n)⟩

theorem all_failures : Bad (n+2) k ↔ (k:ℝ) < target * 2^n := by
  rw [← pure_iff]
  exact ⟨fun h => (div_lt_iff₀ (by positivity)).mp (strict_max h),
    fun h => attainable.mpr (Nat.le_floor h.le)⟩


end Frankl.PairSharp
