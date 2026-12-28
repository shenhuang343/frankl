module

public import Frankl.DyadicCube

/-!
# From ordered internal edges to the ordinary edge boundary
-/

@[expose] public section
namespace Frankl.EdgeStability
open Finset LocalWeights

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma union_links (C : CubeFamily α) (d : Disjoint A B) :
    links (A ∪ B) C = links A C + links B C := by
  rw [links_symm,links_union _ d,links_symm C A,links_symm C B]

lemma parallel (hi : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) :
    links (A.image (insert i)) (B.image (insert i)) = links A B := by
  unfold links
  rw [sum_image (lift_inj hi a)]
  apply sum_congr rfl
  intro X x
  rw [sum_image (lift_inj hi b)]
  refine sum_congr rfl fun Y y => ?_
  rw [fixed_bit (off hi a x) (off hi b y)]

lemma whole (hi : i ∉ V) :
    (insert i V).powerset = stack i V.powerset V.powerset := by
  have a : face₀ V (insert i V).powerset = V.powerset := by
    ext X
    simp only [mem_face₀,mem_powerset]
    exact ⟨fun p => p.1,fun p => ⟨p,p.trans (subset_insert ..)⟩⟩
  have b : face₁ i V (insert i V).powerset = V.powerset := by
    ext X
    simp only [mem_face₁,mem_powerset]
    exact ⟨fun p => p.1,fun p => ⟨p,insert_subset_insert i p⟩⟩
  exact (split hi Subset.rfl).trans (by rw [a,b])

lemma links_all (a : A ⊆ V.powerset) : links A V.powerset = #V * #A := by
  induction V using Finset.induction_on generalizing A with
  | empty =>
    rcases tiny a with rfl|rfl <;> simp [links,dist]
  | @insert i V hi ih =>
    have p : face₀ V A ⊆ V.powerset := filter_subset ..
    have q : face₁ i V A ⊆ V.powerset := filter_subset ..
    rw [split hi a,whole hi,stack_size hi p q,stack,stack,
      union_links _ (independent hi p _),links_union _ (independent hi Subset.rfl _),
      links_union _ (independent hi Subset.rfl _),lift_links hi p Subset.rfl,
      parallel hi q Subset.rfl,links_symm ((face₁ i V A).image (insert i)) V.powerset,lift_links hi Subset.rfl q,
      inter_eq_left.mpr p,inter_eq_right.mpr q,ih p,ih q,card_insert_of_notMem hi]
    ring

def edgeBoundary (V : Finset α) (A : CubeFamily α) := links A (V.powerset \ A)

theorem edge_identity (a : A ⊆ V.powerset) :
    edgeBoundary V A + arcs A = #V*#A := by
  have q := pieces V.powerset A
  rw [inter_eq_right.mpr a] at q
  rw [edgeBoundary,arcs,← links_union _ q.1,q.2,links_all a]

omit [DecidableEq α] in
theorem size_log {d : ℕ} (a : A ⊆ V.powerset) (m : #A = 2^d) : d ≤ #V := by
  have b := card_le_card a
  rw [card_powerset,m] at b
  by_contra! n
  have v := Nat.pow_le_pow_right (by decide : 0 < 2) (show #V+1 ≤ d by omega)
  rw [pow_succ] at v
  have k : 0 < 2^#V := by positivity
  omega

/-- With ordinary edge-boundary notation, the conjectured dyadic lower bound. -/
theorem lower_bound {d j₀ : ℕ} (a : A ⊆ V.powerset) (m : #A = 2^d) (p : 0 < j₀)
    (far : ∀ C, Box V C → #C = #A → #A ≤ 2^j₀*dist A C) :
    2^j₀*((#V-d)*#A)+j₀*#A ≤ 2^j₀ * edgeBoundary V A := by
  have f : (#V-d)*#A+d*#A = #V*#A := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (size_log a m)]
  have h := edge_identity a
  have b := dyadic a m p far
  nlinarith only [b,congrArg (fun x => 2^j₀*x) (f.trans h.symm)]


lemma erase_cube (u : X ⊆ V) :
    arcs (V.powerset.erase X) + 2*#V = #V*2^#V := by
  have h : Disjoint ({X} : CubeFamily α) (V.powerset.erase X) := by simp
  have m : ({X} : CubeFamily α) ⊆ V.powerset := singleton_subset_iff.mpr (mem_powerset.mpr u)
  have g : ({X} : CubeFamily α) ∪ (V.powerset.erase X) = V.powerset := by
    rw [singleton_union,insert_erase (mem_powerset.mpr u)]
  have l := links_union {X} h
  rw [g,links_all m,card_singleton,Nat.mul_one,
    show links {X} {X} = 0 from arcs_one X] at l
  rw [zero_add] at l
  have a := arcs_union h
  rw [g,arcs_one,zero_add,← l] at a
  rw [← a,arcs,links_all Subset.rfl,card_powerset]

end Frankl.EdgeStability
