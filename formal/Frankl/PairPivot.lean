module

public import Frankl.PairCanonical

/-!
# The direction separating the two sections is unique
-/

@[expose] public section
namespace Frankl.PairUnique
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}

lemma Layout.dense (c : Layout V A i J E) (v : 5 ≤ #V) :
    7/8 < QuarterFC.level (V.erase i) E := by
  have h : 4 ≤ #(V.erase i) := by rw [card_erase_of_mem c.mem]; omega
  have a : PairLimits.lo 4 = 27/32 := by
    rw [PairLimits.lo,show first 4 = 1 by decide +kernel]
    norm_num
  have k := a.ge.trans (lo_mono h)
  rw [PairLimits.lo,← c.size,missing_count c.cut.fit] at k
  rw [show lack (V.erase i) E*2^#(V.erase i)/(2*2^#(V.erase i)) =
    lack (V.erase i) E/2 by field_simp] at k
  unfold lack at k
  linarith only [k]

lemma Layout.hit (c : Layout V A i J E) (h : X ∈ A) : i ∈ X ∨ ∃ k ∈ J, k ∈ X := by
  rw [c.form] at h
  rcases mem_union.mp h with t|t
  · exact .inr (touch_iff.mp t).2
  obtain ⟨Y,_,rfl⟩ := mem_image.mp t
  exact .inl (mem_insert_self ..)

lemma Layout.direction (c : Layout V A i J E) (v : 5 ≤ #V) (a : j ∈ V) (b : j ∉ J)
    (h : ∀ X ∈ A, j ∈ X ∨ ∃ k ∈ J, k ∈ X) : j = i := by
  by_contra e
  have r := insert_subset (mem_erase.mpr ⟨e,a⟩) c.coords
  have g : E ⊆ touch (V.erase i) (insert j J) := by
    intro X x
    have y := h (insert i X) (by
      rw [c.form]
      exact mem_union_right _ (mem_image.mpr ⟨X,x,rfl⟩))
    apply touch_iff.mpr
    refine ⟨mem_powerset.mp (c.cut.fit x),?_⟩
    rcases y with l|⟨k,u,t⟩
    · exact ⟨j,mem_insert_self ..,(mem_insert.mp l).resolve_left e⟩
    exact ⟨k,mem_insert_of_mem u,(mem_insert.mp t).resolve_left (fun z => c.off (z ▸ u))⟩
  have l := level_mono (V.erase i) g
  rw [touch_level r,card_insert_of_notMem b,c.two] at l
  linarith only [l,c.dense v]

theorem Layout.unique (c : Layout V A i J E) (d : Layout V A j S G) (n : 5 ≤ #V) :
    i = j ∧ J = S ∧ E = G := by
  have e : J = S := by
    ext k
    exact c.single.symm.trans d.single
  subst S
  have a := c.direction n d.mem d.off fun _ h => d.hit h
  subst j
  exact ⟨rfl,rfl,c.section.symm.trans d.section⟩


end Frankl.PairUnique
