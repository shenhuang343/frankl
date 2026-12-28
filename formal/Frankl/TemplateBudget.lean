module

public import Frankl.ParallelCopies

/-!
# Budgets from local lists on one type of component
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights StopEvents Classes SingleFace Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {ι : Type*} {I : Finset ι} {v : ι → Finset α} {b : ι → CubeFamily α}
  {n t k M N : ℕ}

def Short (I : Finset ι) (v : ι → Finset α) (b : ι → CubeFamily α) (k M : ℕ) :=
  ∀ r, 0 < r → r < k → ∃ c ≤ M, Power I v b r c

lemma Short.all (d : (I : Set ι).PairwiseDisjoint v) (s : Short I v b k M)
    (r : ℕ) (h : r < k) : Cover I v b r M := by
  by_cases z : r = 0
  · subst r
    exact zero_cover I v b M
  obtain ⟨c,l,g⟩ := s r (Nat.pos_of_ne_zero z) h
  exact (g.apply d).more l

lemma no_components (v : ι → Finset α) (b : ι → CubeFamily α) (M : ℕ) :
    Fits ((∅ : Finset ι).biUnion v) ((∅ : Finset ι).biUnion b) M :=
  zero_cover ∅ v b M _ Subset.rfl rfl

theorem ordinary (d : (I : Set ι).PairwiseDisjoint v)
    (f : ∀ i ∈ I, #(v i) = n) (z : Rotation I v b t)
    (h : 0 < t) (s : Short I v b t (3*t)) :
    Fits (I.biUnion v) (I.biUnion b) (3*t) := by
  rcases eq_empty_or_nonempty I with r|r
  · subst I
    exact no_components _ _ _
  exact simple_count d (z.periodic d f h r) h (s.all d) #I I Subset.rfl rfl

theorem long_path (d : (I : Set ι).PairwiseDisjoint v)
    (f : ∀ i ∈ I, #(v i) = n) (z : Rotation I v b t)
    (p : Pair I v b k) (a : Parameters t k M N)
    (s : Short I v b k M ∨ (k ≤ 34 ∧ Short I v b 18 (M/2)))
    (u : Short I v b ((k-1)/4) N) :
    Fits (I.biUnion v) (I.biUnion b) M := by
  rcases eq_empty_or_nonempty I with r|r
  · subst I
    exact no_components _ _ _
  have h : 0 < t := by unfold Parameters at a;omega
  have j : 0 < k := by unfold Parameters at a;omega
  have small (u : ℕ) (l : u < k) : Cover I v b u M := by
    rcases s with y|⟨w,y⟩
    · exact y.all d u l
    have e : u = u/2+(u-u/2) := by omega
    have v1 := Cover.add d (y.all d (u/2) (by omega)) (y.all d (u-u/2) (by omega))
    rw [← e] at v1
    exact v1.more (by omega)
  exact wide_count d (z.periodic d f h r) a small
    (fun m hm => u.all d m (by omega)) (fun _ x => p.extend d f j x) #I I Subset.rfl rfl

end Frankl.RepeatedBlocks
