module

public import Frankl.PairSections

/-!
# Passing the cut for any point other than the distinguished pair
-/

@[expose] public section
namespace Frankl.PairFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ}

def top (p q : α) (V : Finset α) (D : CubeFamily α) :=
  face₁ q V (face₁ p (insert q V) D)

lemma top_iff : X ∈ top p q V D ↔ X ⊆ V ∧ insert p (insert q X) ∈ D := by
  rw [top,mem_face₁,mem_face₁]
  exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,insert_subset_insert _ a.1,a.2⟩⟩

theorem split_four (op : p ∉ insert q V) (oq : q ∉ V) (ep : f p = 33) (eq : f q = 33)
    (y : Cut (insert p (insert q V)) D) (l : ∀ i ∈ V, 18 ≤ f i)
    (a : 1-QuarterFC.level V (top p q V D) ≤ 1/4)
    (b : w ≤ 22-16*(1-QuarterFC.level V (top p q V D))) (c : 18 ≤ w) :
    w*(1-QuarterFC.level (insert p (insert q V)) D) ≤ cash (insert p (insert q V)) D f := by
  have z := four_bills y.low.low y.low.high y.high.low y.high.high
    y.low.included (low_face_mono V y.included) (nested_high q V y.included)
    y.high.included a b c l
  obtain ⟨u,v⟩ := y.decompose op f
  obtain ⟨s,t⟩ := y.low.decompose oq f
  obtain ⟨x,r⟩ := y.high.decompose oq f
  rw [ep] at v
  rw [eq] at t r
  linarith only [z,v,t,r,u,s,x,congrArg (w * ·) u,congrArg (w * ·) s,congrArg (w * ·) x]

theorem remaining (h : Rich V A f) (hi : i ∈ V)
    (op : p ∉ insert q V) (oq : q ∉ V) (ep : f p = 33) (eq : f q = 33)
    (y : Cut (insert p (insert q (V.erase i))) D)
    (l : face₁ i (V.erase i) A ⊆ top p q (V.erase i) D) :
    f i*(1-QuarterFC.level (insert p (insert q (V.erase i))) D) ≤
      cash (insert p (insert q (V.erase i))) D f := by
  obtain ⟨a,b⟩ := h.member hi l
  exact split_four (fun x => op (insert_subset_insert _ (erase_subset i V) x))
    (fun x => oq (mem_of_mem_erase x)) ep eq y
    (fun j x => h.minimum j (mem_of_mem_erase x)) a b (h.minimum i hi)

end Frankl.PairFC
