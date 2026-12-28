module

public import Frankl.IdealDistance

/-!
# A quarter gap at powers of two, and a one-third alternative
-/

@[expose] public section
namespace Frankl.EdgeStability
open Finset LocalWeights AverageGap UnionImage Real WeakBias

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {d : ℕ} {f : Finset α → Finset α}

lemma dense_case (a : Representation P V V f) (m : #P=2^d) (g : 5 ≤ #P)
    (s : Sparse P) (l : 2*excess (turned V (P.image f)) < #P) :
    (#P:ℝ)*lg #P + 2*#P/3 ≤ 2*mass P := by
  let H := turned V (P.image f)
  have h : IsIdeal V H := turn a.high a.box
  have w : #H = #P := turned_size a
  obtain ⟨S,v,b,c⟩ := cover_cost h (w.trans m) (by rw [w]; exact l)
  have y := missing_line a v s g (by rw [b,m];push_cast;linarith [show 0 < (2:ℝ)^d by positivity])
  have e : (2:ℝ)^#S = (#P:ℝ) := by rw [b,m]; norm_cast
  have k : lg #P = #S := by
    rw [← e,b]
    have j := log_width d (m:=1) (by norm_num)
    simpa [show lg 1 = 0 by simp [lg]] using j
  rw [ideal_excess h,defect,w,k] at c
  rw [e,balance] at y
  rw [k]
  change 2*(#(S.powerset \ turned V (P.image f)):ℝ) ≤
    (#P:ℝ)*#S - 2*mass (turned V (P.image f)) at c
  linarith only [y,c]

theorem gap_power (p : P ⊆ V.powerset) (cl : Joined P) (m : #P = 2^d)
    (g : 5 ≤ #P) (s : Sparse P) :
    log #P/(2*log 2)+1/4 ≤ (∑ X ∈ P, (#X:ℝ))/#P := by
  obtain ⟨f,a⟩ := rise p cl Subset.rfl
  have z : 0 < (#P:ℝ) := by exact_mod_cast (by omega : 0 < #P)
  apply (le_div_iff₀ z).mpr
  rw [show log #P / (2*log 2) = lg #P / 2 by unfold lg; ring]
  change (lg #P/2+1/4)*(#P:ℝ) ≤ mass P
  rcases lt_or_ge (2*excess (turned V (P.image f))) (#P:ℝ) with l|l
  · linarith only [z,dense_case a m g s l]
  rw [ideal_excess (turn a.high a.box),defect,turned_size a] at l
  have y := jensen a (card_pos.mp (by omega))
  linarith only [y,l]

theorem frequent_power (cl : Joined P) (m : #P = 2^d) (z : ∃ X ∈ P, X.Nonempty)
    (low : (∑ X ∈ P, (#X:ℝ)) / #P < log #P / (2 * log 2) + 1/4) :
    ∃ i, #P ≤ 2 * degree P i := by
  have p : P ⊆ (P.biUnion id).powerset :=
    fun X x => mem_powerset.mpr fun _ u => mem_biUnion.mpr ⟨X,x,u⟩
  by_contra! r
  exact (gap_power p cl m (five cl r z) (sparse cl r)).not_gt low

end Frankl.EdgeStability
