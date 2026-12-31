module

public import Frankl.PairSmallList

/-!
# All maximum pair projections, with realizability in every dimension
-/

@[expose] public section
namespace Frankl.PairAll
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration PairFinite PairFour PairCounting

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

def Shape (V : Finset α) (A : CubeFamily α) : Prop :=
  if #V ≤ 2 then A = smallRows V V else Model V A

lemma Shape.closed (s : Shape V A) : Joined A := by
  unfold Shape at s
  split at s
  · exact s ▸ small_closed _ _
  exact s.closed

theorem required (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (a : A ⊆ V.powerset) (e : #A = peak #V)
    (fail : ¬FC (insert p (insert q V)) (together p q A)) : Shape V A := by
  unfold Shape
  rcases le_or_gt #V 4 with d|d
  · obtain ⟨J,j,k,rfl⟩ := small_required op oq pq a d e fail
    split
    next h => rw [eq_of_subset_of_card_le j (by omega)]
    next h => exact small_model (by omega) d j (by omega)
  rw [ite_eq_right (by omega)]
  rcases le_or_gt 10 #V with u|u
  · exact model_of_failure op oq pq a u (by rw [AtLeast,e,PairSharp.maximum]) fail
  exact form_model (by omega) (PairFour.necessary op oq pq (lower_level d (by omega) a e.ge) fail)

theorem pure [Infinite α] (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q) :
    Shape V A ↔ A ⊆ V.powerset ∧ #A = peak #V ∧
      ¬FC (insert p (insert q V)) (together p q A) := by
  refine ⟨?_,fun h => required op oq pq h.1 h.2.1 h.2.2⟩
  intro s
  unfold Shape at s
  split at s
  next h => exact (small_class op oq pq (by omega)).mpr ⟨V,Subset.rfl,by omega,s⟩
  exact ⟨s.fit,s.cardinality,s.fails op oq pq⟩

theorem projection (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (e : #(top p q V (unions P)) = peak #V) (fail : ¬FC (insert p (insert q V)) P) :
    Shape V (top p q V (unions P)) := by
  apply required op oq pq (fun _ x => mem_powerset.mpr (top_iff.mp x).1) e
  intro a
  apply fail
  apply from_unions
  apply subfamily a Subset.rfl
  intro X x
  obtain ⟨Y,y,rfl⟩ := together_mem.mp x
  exact (top_iff.mp y).2

theorem realizable [Infinite α] (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q) :
    Shape V A ↔ #A = peak #V ∧ ∃ P,
      ¬FC (insert p (insert q V)) P ∧ top p q V (unions P) = A := by
  constructor
  · intro s
    obtain ⟨a,e,f⟩ := (pure op oq pq).mp s
    refine ⟨e,together p q A,f,?_⟩
    have t := generated (fixed_closed p (fixed_closed q s.closed))
      (Subset.rfl (s:=together p q A))
    rw [Subset.antisymm t (includes _)]
    exact top_together op oq a
  rintro ⟨e,P,f,rfl⟩
  exact projection op oq pq e f


end Frankl.PairAll
