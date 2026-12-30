module

public import Frankl.Pair433
public import Frankl.SevenObstruction

/-!
# Inserting required coordinates into all rows of a family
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

def fixedAt (i : α) (A : CubeFamily α) := A.image (insert i)
def together (p q : α) (A : CubeFamily α) := fixedAt p (fixedAt q A)

lemma fixed_eq (i : α) (A : CubeFamily α) : fixedAt i A = stack i ∅ A := by
  simp [fixedAt,stack]

lemma fixed_fit (i : α) (a : A ⊆ V.powerset) :
    fixedAt i A ⊆ (insert i V).powerset := by
  rw [fixed_eq]
  exact stack_fit i (empty_subset _) a

lemma fixed_card (o : i ∉ V) (a : A ⊆ V.powerset) : #(fixedAt i A) = #A :=
  card_image_of_injOn (lift_inj o a)

lemma together_fit (p q : α) (a : A ⊆ V.powerset) :
    together p q A ⊆ (insert p (insert q V)).powerset := fixed_fit p (fixed_fit q a)

lemma together_mem : X ∈ together p q A ↔ ∃ Y ∈ A, insert p (insert q Y) = X := by
  simp [together,fixedAt]

lemma together_card (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q) (a : A ⊆ V.powerset) :
    #(together p q A) = #A := by
  rw [together,fixed_card (by simp [op,pq]) (fixed_fit q a),fixed_card oq a]

lemma fixed_closed (i : α) (a : Joined A) : Joined (fixedAt i A) := by
  intro X x Y y
  obtain ⟨R,r,rfl⟩ := mem_image.mp x
  obtain ⟨S,s,rfl⟩ := mem_image.mp y
  exact mem_image.mpr ⟨_,a _ r _ s,by ext; simp⟩

lemma fixed_cut (i : α) (d : Cut V D) : Cut (insert i V) (fixedAt i D) := by
  refine ⟨fixed_fit _ d.fit,?_⟩
  intro X x j hj
  obtain ⟨Y,y,rfl⟩ := mem_image.mp x
  rcases mem_insert.mp hj with rfl|r
  · simpa [fixedAt] using mem_image_of_mem (insert j) y
  rw [insert_comm]
  exact mem_image_of_mem _ (d.rises _ y _ r)

lemma top_together (op : p ∉ V) (oq : q ∉ V) (a : A ⊆ V.powerset) :
    top p q V (insert ∅ (together p q A)) = A := by
  ext X
  rw [top_iff]
  constructor
  · rintro ⟨l,h⟩
    obtain ⟨Y,y,g⟩ := together_mem.mp ((mem_insert.mp h).resolve_left (by simp))
    have b := mem_powerset.mp (a y)
    have t := congrArg (fun Z : Finset α => Z ∩ V) g
    have f (Z : Finset α) (z : Z ⊆ V) : insert p (insert q Z) ∩ V = Z := by
      ext i
      simp
      grind
    rw [f Y b,f X l] at t
    exact t ▸ y
  intro x
  exact ⟨mem_powerset.mp (a x),mem_insert_of_mem (together_mem.mpr ⟨X,x,rfl⟩)⟩

end Frankl.PairCore
