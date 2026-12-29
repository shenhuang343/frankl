module

public import Frankl.PairRetraction

/-!
# At most two non-singleton columns on a dense marked cube
-/

@[expose] public section
namespace Frankl.EqualFaces
open Finset LocalWeights StopEvents Classes SingleFace DenseFC SharpFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma trivial_trace (z : NoSingle V H) (v : #V ≤ 2) (x : X ∈ H) (s : X ⊆ V) :
    X ∈ ({∅,V} : CubeFamily α) := by
  by_cases e : X = ∅
  · exact mem_insert.mpr (.inl e)
  exact mem_insert_of_mem (mem_singleton.mpr
    (eq_of_subset_of_card_le s (v.trans (large_row z x s e))))

lemma tiny_counts (z : NoSingle V H) (l : 1 ≤ #V) (v : #V ≤ 2) :
    2*#(H ∩ V.powerset) ≤ 2^#V := by
  rcases (show #V = 1 ∨ #V = 2 by omega) with b|b
  · have s : H ∩ V.powerset ⊆ {∅} := by
      intro X x
      refine mem_singleton.mpr ?_
      by_contra u
      have p := mem_powerset.mp (mem_inter.mp x).2
      have := large_row z (mem_inter.mp x).1 p u
      have := card_le_card p
      omega
    have e := card_le_card s
    rw [card_singleton] at e
    rw [b]
    omega
  have s : H ∩ V.powerset ⊆ {∅,V} :=
    fun _ x => trivial_trace z v (mem_inter.mp x).1 (mem_powerset.mp (mem_inter.mp x).2)
  have t := (card_le_card s).trans (card_insert_le ..)
  rw [card_singleton] at t
  rw [b]
  omega

lemma pair_slice (z : NoSingle V H) (c : Joined H) (r : AtMostHalf V H)
    (u : U ⊆ V) (k : #U = 2) (f : ∀ X ∈ H, X \ U ∈ H)
    (b : #(V \ U) ≤ 1 ∨ (#(V \ U) = 2 ∧ V \ U ∈ H)) (x : X ∈ H) (s : X ⊆ V) :
    X ∩ U ∈ ({∅,U} : CubeFamily α) := by
  refine trivial_trace (z.mono u) k.le ?_ inter_subset_right
  rcases b with a|⟨a,w⟩
  · have h : X \ U = ∅ := by
      by_contra t
      have v := sdiff_subset_sdiff s (Subset.rfl : U ⊆ U)
      have := large_row (z.mono sdiff_subset) (f X x) v t
      have := card_le_card v
      omega
    rwa [inter_eq_left.mpr (sdiff_eq_empty_iff_subset.mp h)]
  obtain ⟨i,j,_,g⟩ := card_eq_two.mp a
  have y : ({i,j} : Finset α) ⊆ V := g ▸ sdiff_subset
  have t := insert_subset_iff.mp y
  have q := retract_pair c r t.1 (singleton_subset_iff.mp t.2) (g ▸ w) x
  have m : X \ (V \ U) = X ∩ U := by
    ext l
    simp only [mem_sdiff,mem_inter]
    exact ⟨fun h => ⟨h.1,by_contra fun e => h.2 ⟨s h.1,e⟩⟩,
      fun h => ⟨h.1,fun v => v.2 h.2⟩⟩
  rwa [← g,m] at q


/-- The density condition survives deleting any balanced pair. Recursing
on the complement makes a second independent pair impossible. -/
theorem residual (z : NoSingle V H) (d : Dense V H)
    (c : Joined H) (a : ∅ ∈ H) (r : AtMostHalf V H) :
    #V ≤ 1 ∨ (#V = 2 ∧ V ∈ H) := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases l : #V ≤ 1
    · exact Or.inl l
    obtain ⟨i,hi,j,hj,b⟩ := pair_forced z (by omega) d c a r
    let U : Finset α := {i,j}
    have v := mem_erase.mp hj
    have u : U ⊆ V := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr v.2⟩
    have k : #U = 2 := card_pair v.1.symm
    have g := card_sdiff_add_card_eq_card u
    have f (X) (x : X ∈ H) : X \ U ∈ H := retract_pair c r hi v.2 b x
    have sub : V \ U ⊂ V :=
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hi)).2 (mem_insert_self ..)⟩
    have t := ih _ sub (z.mono sdiff_subset) (Dense.drop d u f) (r.mono sdiff_subset)
    have h : #(V \ U) = 0 := by
      by_contra y
      have m := tiny_counts (z.mono (sdiff_subset (s:=V) (t:=U))) (by omega) (by rcases t with e|e <;> omega)
      have p := split_bound f (fun _ x s => pair_slice z c r u k f t x s)
      rw [card_insert_of_notMem (show ∅ ∉ ({U} : CubeFamily α) by
        simp only [mem_singleton]
        exact fun w => by rw [← w,card_empty] at k; omega),card_singleton] at p
      unfold Dense at d
      rw [← g,k,pow_add] at d
      have : 0 < (2:ℕ)^#(V \ U) := by positivity
      omega
    have e := eq_of_subset_of_card_le u (by omega)
    exact Or.inr ⟨by omega,e ▸ b⟩

end Frankl.EqualFaces
