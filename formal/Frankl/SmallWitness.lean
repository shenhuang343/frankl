module

public import Frankl.CodedWitness

/-!
# A quadratic bound on the number of new points needed to refute FC
-/

@[expose] public section
namespace Frankl.SmallExtension
open Finset LocalWeights StopEvents Classes SingleFace Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {L : Finset α}

/-- Test only extensions on the prescribed finite ambient set L. -/
def On (L V : Finset α) (P : CubeFamily α) : Prop :=
  ∀ F ⊆ L.powerset, Joined F → P ⊆ F → ∃ i ∈ V, #F ≤ 2*#(F.filter (i ∈ ·))

theorem coded_witness (p : P ⊆ V.powerset) (v : V.Nonempty) (f : ¬Certificate V P)
    {s r : ℕ} (h : V ⊆ L) (n : #V + ((#V-1)^2 + s) ≤ #L) (u : 0 < r) (l : #V ≤ s.choose r) :
    ∃ F ⊆ L.powerset, Joined F ∧ P ⊆ F ∧ ∀ j ∈ V, 2*#(F.filter (j ∈ ·)) < #F := by
  obtain ⟨T,c,t,b,z⟩ := negative_counts p v f
  obtain ⟨F,m,k,g,w⟩ := encode_on t (start_fit V P) (start_closed V P)
    (fun i hi => start_in hi (t i hi)) h n u l b
  refine ⟨F,m,k,(start_has p).trans g,fun j hj => ?_⟩
  have y := (w j hj).trans_lt (z j hj)
  rw [mark_eq,sub_neg] at y
  exact_mod_cast y

theorem coded_iff (p : P ⊆ V.powerset) (v : V.Nonempty)
    {s r : ℕ} (h : V ⊆ L) (n : #V + ((#V-1)^2 + s) ≤ #L) (u : 0 < r) (l : #V ≤ s.choose r) :
    On L V P ↔ Certificate V P := by
  refine ⟨fun a => ?_,fun f F _ => certificate_suffices p f F⟩
  by_contra f
  obtain ⟨F,m,k,g,r⟩ := coded_witness p v f h n u l
  obtain ⟨i,e,w⟩ := a F m k g
  exact (r i e).not_ge w

theorem witness (p : P ⊆ V.powerset) (v : V.Nonempty) (f : ¬Certificate V P)
    (h : V ⊆ L) (n : #V + ((#V-1)^2+#V) ≤ #L) :
    ∃ F ⊆ L.powerset, Joined F ∧ P ⊆ F ∧ ∀ j ∈ V, 2*#(F.filter (j ∈ ·)) < #F :=
  coded_witness p v f h n (by decide : 0 < 1) (by simp)

theorem on_iff (p : P ⊆ V.powerset) (v : V.Nonempty)
    (h : V ⊆ L) (n : #V + ((#V-1)^2+#V) ≤ #L) : On L V P ↔ Certificate V P :=
  coded_iff p v h n (by decide : 0 < 1) (by simp)

theorem finite_iff (p : P ⊆ V.powerset) (v : V.Nonempty)
    (h : V ⊆ L) (n : #V + ((#V-1)^2+#V) ≤ #L) : FC V P ↔ On L V P :=
  ⟨fun a F _ => a F,fun a => certificate_suffices p ((on_iff p v h n).mp a)⟩

theorem fixed_ambient [Fintype α] (p : P ⊆ V.powerset) (v : V.Nonempty)
    (n : #V + ((#V-1)^2+#V) ≤ Fintype.card α) : FC V P ↔ Certificate V P := by
  have r : #V + ((#V-1)^2+#V) ≤ #(univ : Finset α) := by rwa [card_univ]
  exact (finite_iff p v (subset_univ _) r).trans (on_iff p v (subset_univ _) r)

theorem small_extension [Infinite α] (p : P ⊆ V.powerset) (v : V.Nonempty) (f : ¬FC V P) :
    ∃ L : Finset α, V ⊆ L ∧ #(L \ V) = ((#V-1)^2+#V) ∧
      ∃ F ⊆ L.powerset, Joined F ∧ P ⊆ F ∧ ∀ i ∈ V, 2*#(F.filter (i ∈ ·)) < #F := by
  obtain ⟨L,h,n⟩ := Infinite.exists_superset_card_eq V (#V + ((#V-1)^2+#V)) (by omega)
  exact ⟨L,h,by rw [card_sdiff_of_subset h,n,Nat.add_sub_cancel_left],
    witness p v (fun z => f (certificate_suffices p z)) h n.ge⟩

end Frankl.SmallExtension
