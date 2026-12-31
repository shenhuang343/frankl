module

public import Frankl.PairSharpModels

/-!
# Reading the two distinguished coordinates from singleton rows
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

structure Layout (V : Finset α) (A : CubeFamily α) (i : α) (J : Finset α)
    (E : CubeFamily α) : Prop where
  mem : i ∈ V
  coords : J ⊆ V.erase i
  two : #J = 2
  cut : Cut (V.erase i) E
  size : #((V.erase i).powerset \ E) = first #(V.erase i)
  form : A = gate i (V.erase i) J E

lemma Layout.off (c : Layout V A i J E) : i ∉ J :=
  fun h => notMem_erase _ _ (c.coords h)

lemma Layout.not_full (c : Layout V A i J E) : ∅ ∉ E := by
  intro e
  obtain ⟨X,x⟩ := card_pos.mp (show 0 < #((V.erase i).powerset \ E) by
    rw [c.size]
    exact first_pos _)
  obtain ⟨p,q⟩ := mem_sdiff.mp x
  exact q (SingleFace.upward c.cut.rises e (empty_subset _) (mem_powerset.mp p))

lemma Layout.single (c : Layout V A i J E) : {j} ∈ A ↔ j ∈ J := by
  rw [c.form]
  constructor
  · intro x
    rcases mem_union.mp x with t|t
    · obtain ⟨_,k,u,h⟩ := touch_iff.mp t
      exact (mem_singleton.mp h) ▸ u
    obtain ⟨Y,y,z⟩ := mem_image.mp t
    have a : i = j := mem_singleton.mp (z ▸ mem_insert_self i Y)
    subst j
    have h : Y = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t k
      have b : t = i := mem_singleton.mp (z ▸ mem_insert_of_mem k)
      exact (mem_erase.mp (mem_powerset.mp (c.cut.fit y) k)).1 b
    exact (c.not_full (h ▸ y)).elim
  intro b
  exact mem_union_left _ (touch_iff.mpr ⟨singleton_subset_iff.mpr (c.coords b),
    j,b,mem_singleton_self j⟩)

lemma Layout.section (c : Layout V A i J E) : face₁ i (V.erase i) A = E := by
  rw [c.form]
  apply Subset.antisymm (gate_high (notMem_erase i V) J c.cut)
  intro X x
  exact mem_face₁.mpr ⟨mem_powerset.mp (c.cut.fit x),
    mem_union_right _ (mem_image.mpr ⟨X,x,rfl⟩)⟩


end Frankl.PairUnique
