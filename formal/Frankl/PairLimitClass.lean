module

public import Frankl.PairLimitDigits

/-!
# Extremal counts agree for arbitrary inputs and pure two-coordinate faces
-/

@[expose] public section
namespace Frankl.PairLimits
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {n k b j r : ℕ} {s t u : ℝ}

lemma union_closed (P : CubeFamily α) : Joined (unions P) := by
  intro X x Y y
  obtain ⟨A,a,rfl⟩ := mem_image.mp x
  obtain ⟨B,b,rfl⟩ := mem_image.mp y
  exact mem_image.mpr ⟨A ∪ B,mem_powerset.mpr
    (union_subset (mem_powerset.mp a) (mem_powerset.mp b)),by rw [union_biUnion]⟩

lemma top_closed (V : Finset α) (p q : α) (c : Joined P) : Joined (top p q V P) := by
  intro X x Y y
  obtain ⟨a,h⟩ := top_iff.mp x
  obtain ⟨b,k⟩ := top_iff.mp y
  have e : insert p (insert q X) ∪ insert p (insert q Y) = insert p (insert q (X ∪ Y)) := by
    ext
    simp
  exact top_iff.mpr ⟨union_subset a b,e ▸ c _ h _ k⟩

def Pure (n k : ℕ) : Prop :=
  ∃ (V : Finset ℕ) (p q : ℕ) (A : CubeFamily ℕ),
    #V = n ∧ p ∉ V ∧ q ∉ V ∧ p ≠ q ∧
    A ⊆ V.powerset ∧ Joined A ∧ #A = k ∧ ¬FC (insert p (insert q V)) (together p q A)

lemma pure_failure {V : Finset ℕ} {p q : ℕ} {P : CubeFamily ℕ}
    (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (h : ¬FC (insert p (insert q V)) P) :
    Pure #V #(top p q V (unions P)) := by
  refine ⟨V,p,q,_,rfl,op,oq,pq,?_,top_closed V p q (union_closed P),rfl,?_⟩
  · exact fun _ x => mem_powerset.mpr (top_iff.mp x).1
  intro c
  apply h
  apply from_unions
  apply subfamily c Subset.rfl
  intro X x
  obtain ⟨Y,y,rfl⟩ := together_mem.mp x
  exact (top_iff.mp y).2

theorem pure_iff : Pure n k ↔ Bad (n+2) k := by
  constructor
  · rintro ⟨V,p,q,A,rfl,op,oq,pq,a,d,rfl,t⟩
    exact bad_of_together op oq pq a d t
  rintro ⟨V,p,q,P,v,op,oq,pq,_,_,_,rfl,_,t⟩
  have b := pure_failure op oq pq t
  rwa [show #V=n by omega] at b

lemma Pure.capacity (h : Pure n k) : 512*k < 433*2^n := by
  obtain ⟨V,p,q,A,rfl,op,oq,pq,a,_,rfl,g⟩ := h
  exact lt_of_not_ge fun z => g (PairClosure.full_face op oq pq a z
    (fun X x => together_mem.mpr ⟨X,x,rfl⟩))

lemma Pure.bounded (h : Pure n k) : k ≤ 2^n := by
  have := h.capacity
  omega

end Frankl.PairLimits
