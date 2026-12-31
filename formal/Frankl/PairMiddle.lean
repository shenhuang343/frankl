module

public import Frankl.PairPlateau

/-!
# All failures at the maximum are given by one pair of coordinate sets
-/

@[expose] public section
namespace Frankl.PairCounting
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration PairFinite PairFour

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

lemma touch_layout (iV : i ∈ V) (j : J ⊆ V.erase i) (k : #J = 2)
    (w : W ⊆ V.erase i) (t : #W = 4) (u : #V ≤ 9) :
    Layout V (gate i (V.erase i) J (touch (V.erase i) W)) i J (touch (V.erase i) W) := by
  have a : 4 ≤ #(V.erase i) := t ▸ card_le_card w
  have b : #(V.erase i) ≤ 8 := by rw [card_erase_of_mem iV];omega
  refine ⟨iV,j,k,touch_cut ..,?_,rfl⟩
  have h := equal_limit a b
  rw [PairLimits.lo] at h
  have x : (first #(V.erase i):ℝ)/(2*2^#(V.erase i)) = 1/32 := by linarith only [h]
  rw [div_eq_iff (by positivity)] at x
  apply Nat.cast_injective (R:=ℝ)
  rw [missing_count (touch_cut ..).fit,touch16 w t,x]
  ring

lemma form_model (u : #V ≤ 9) (z : Form V A) : Model V A := by
  obtain ⟨i,a,J,j,g,W,w,k,rfl⟩ := z
  have b := touch_layout a j g w k u
  exact ⟨i,a,J,j,g,_,b.cut,b.size,touch_test w k j g,rfl⟩

theorem middle_iff [Infinite α] (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (a : 5 ≤ #V) (b : #V ≤ 9) (fit : A ⊆ V.powerset) :
    #A = peak #V ∧ ¬FC (insert p (insert q V)) (together p q A) ↔ Form V A :=
  ⟨fun h => PairFour.necessary op oq pq (lower_level a b fit h.1.ge) h.2,
    fun m => ⟨size_eq a b m,m.failure op oq pq⟩⟩

theorem all_models [Infinite α] (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (fit : A ⊆ V.powerset) (a : 5 ≤ #V) :
    #A = peak #V ∧ ¬FC (insert p (insert q V)) (together p q A) ↔ Model V A := by
  rcases le_or_gt 10 #V with h|h
  · exact characterization op oq pq fit h
  exact ⟨fun v => form_model (by omega) ((middle_iff op oq pq a (by omega) fit).mp v),
    fun m => ⟨m.cardinality,m.fails op oq pq⟩⟩


end Frankl.PairCounting
