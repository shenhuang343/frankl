module

public import Frankl.ExteriorTags

/-!
# Assembling a minimizer with an upper bound on every exterior degree
-/

@[expose] public section
namespace Frankl.Exterior
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {g : Cells → CubeFamily α} {n t : ℕ}

lemma combine (d : Disjoint Z (points e)) (v : Z = U ∪ V ∪ W)
    (x : Disjoint U V) (y : Disjoint U W) (z : Disjoint V W)
    (a : Suitable Z U A k t 7) (p : Suitable Z V P k t 10) (q : Suitable Z W Q k t 10)
    (na : #A = 5*k+6) (np : #P = k+1) (nq : #Q = k+1) (live : Z ≠ ∅) :
    Outer e k (58 + 45*k + 10*t) := by
  have r := assemble live a.toValid p.toValid q.toValid (a.meet p.toVaries x)
    (a.meet q.toVaries y) (p.meet q.toVaries z) na np nq
  let H := pack e Z (assign A P Q)
  have h : Extremal e H k := r.attains d
  refine ⟨H,h,?_⟩
  intro i u
  rw [h.actual (r.full d)] at u
  have j := by_group (r.pattern d) u
  rw [r.group_eq d (show choices middle from .inl rfl),
    r.group_eq d (show choices wingL from .inr (.inl rfl)),
    r.group_eq d (show choices wingR from .inr (.inr rfl)),assign_m,assign_l,assign_r] at j
  change holes H i = _ at j
  have b := split H i
  have f := h.size
  rw [v,mem_union,mem_union] at u
  rcases u with (u|u)|u
  · have w := a.enough i u
    omega
  · have w := p.enough i u
    omega
  have w := q.enough i u
  omega

theorem to_outer [Infinite α] (e : Fin 4 ↪ α) (p : Profile α (k+2) t) :
    Outer e k (58 + 45*k + 10*t) := by
  obtain ⟨U,A,d,a⟩ := (middle_profile e p).off (by omega) (points e)
  obtain ⟨V,P,m,b⟩ := p.off (by omega) (points e ∪ U)
  obtain ⟨W,Q,l,c⟩ := p.off (by omega) (points e ∪ U ∪ V)
  rw [disjoint_union_left] at m
  rw [disjoint_union_left,disjoint_union_left] at l
  let Z := U ∪ V ∪ W
  have u : U ⊆ Z := subset_union_left.trans subset_union_left
  have v : V ⊆ Z := subset_union_right.trans subset_union_left
  have w : W ⊆ Z := subset_union_right
  have i : Disjoint Z (points e) := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨d.symm,m.1.symm⟩,l.1.1.symm⟩
  have n : #Z = #U + #V + #W := by
    rw [show Z = U ∪ V ∪ W from rfl,card_union_of_disjoint (disjoint_union_left.mpr ⟨l.1.2,l.2⟩),
      card_union_of_disjoint m.2]
  have r := card_pos.mpr a.live
  have s := card_pos.mpr b.live
  have h := card_pos.mpr c.live
  obtain ⟨aa,na⟩ := middle_tags a u (by omega)
  obtain ⟨bb,nb⟩ := wing_tags b v (by omega)
  obtain ⟨cc,nc⟩ := wing_tags c w (by omega)
  exact combine i rfl m.2 l.1.2 l.2 aa bb cc na nb nc (a.live.mono u).ne_empty


end Frankl.Exterior
