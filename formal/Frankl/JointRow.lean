module

public import Frankl.RareBlock

/-!
# Balanced deletion below a minimal joint row

This proves the deletion step of Section 4 of Long's five-edge note.
The ground set may include isolated points. The minimality input is
only used for a smaller family with at least two distinct members.
-/
@[expose] public section
namespace Frankl.JointRow
open Finset LocalWeights WeakBias
open scoped FinsetFamily

variable {α : Type*} [DecidableEq α] {G F P A B : Finset (Finset α)}
  {L E X Y : Finset α} {y z : α} {D s : ℕ}

def Earlier (A P : Finset (Finset α)) :=
  A ⊆ P ∧ ∀ X ∈ A, ∀ Y ∈ P, Y ⊆ X → Y ∈ A

lemma initial (h : s ≤ #P) : ∃ A, Earlier A P ∧ #A = s := by
  induction s with
  | zero => exact ⟨∅,⟨empty_subset _,by simp⟩,rfl⟩
  | succ t ih =>
    obtain ⟨A,⟨sub,down⟩,num⟩ := ih (by omega)
    have eq := card_sdiff_add_card_eq_card sub
    obtain ⟨X,hX,small⟩ := exists_min_image (P \ A) card (card_pos.mp (by omega))
    obtain ⟨xp,xa⟩ := mem_sdiff.mp hX
    refine ⟨insert X A,⟨insert_subset xp sub,?_⟩,by rw [card_insert_of_notMem xa,num]⟩
    intro Z hz Y hy yz
    rcases mem_insert.mp hz with rfl|ha
    · by_cases ya : Y ∈ A
      · exact mem_insert_of_mem ya
      have eq' := eq_of_subset_of_card_le yz (small Y (mem_sdiff.mpr ⟨hy,ya⟩))
      exact mem_insert.mpr (.inl eq')
    exact mem_insert_of_mem (down Z ha Y hy yz)

def Minimal (G : Finset (Finset α)) (E : Finset α) (y z : α) :=
  E ∈ G ∧ y ∈ E ∧ z ∈ E ∧ ∀ X ∈ G, X ⊆ E → y ∈ X → z ∈ X → X = E

def side (G : Finset (Finset α)) (E : Finset α) (y z : α) :=
  G.filter fun X => X ⊆ E ∧ y ∈ X ∧ z ∉ X

lemma side_iff : X ∈ side G E y z ↔ X ∈ G ∧ X ⊆ E ∧ y ∈ X ∧ z ∉ X := mem_filter

omit [DecidableEq α] in
lemma flip (h : Minimal G E y z) : Minimal G E z y :=
  ⟨h.1,h.2.2.1,h.2.1,fun X hx sub a b => h.2.2.2 X hx sub b a⟩

lemma cross (hc : Joined G) (h : Minimal G E y z)
    (hx : X ∈ side G E y z) (hy : Y ∈ side G E z y) : X ∪ Y = E := by
  obtain ⟨gx,sx,a,_⟩ := side_iff.mp hx
  obtain ⟨gy,sy,b,_⟩ := side_iff.mp hy
  exact h.2.2.2 _ (hc _ gx _ gy) (union_subset sx sy)
    (mem_union_left _ a) (mem_union_right _ b)

lemma sides_disjoint (sa : A ⊆ side G E y z) (sb : B ⊆ side G E z y) : Disjoint A B :=
  disjoint_left.mpr fun _ ha hb => (side_iff.mp (sa ha)).2.2.2 (side_iff.mp (sb hb)).2.2.1

lemma tip_out (h : Minimal G E y z) (sa : A ⊆ side G E y z) : E ∉ A :=
  fun he => (side_iff.mp (sa he)).2.2.2 h.2.2.1

lemma earlier_union (sa : Earlier A (side G E y z)) (gx : X ∈ G) (gy : Y ∈ G)
    (ha : X ∪ Y ∈ A) : X ∈ A ∨ Y ∈ A := by
  obtain ⟨_,sub,inY,out⟩ := side_iff.mp (sa.1 ha)
  rcases mem_union.mp inY with u|v
  · have a : X ⊆ E := subset_union_left.trans sub
    exact Or.inl (sa.2 _ ha _ (side_iff.mpr
      ⟨gx,a,u,fun zz => out (mem_union_left _ zz)⟩) subset_union_left)
  have a : Y ⊆ E := subset_union_right.trans sub
  exact Or.inr (sa.2 _ ha _ (side_iff.mpr
    ⟨gy,a,v,fun zz => out (mem_union_right _ zz)⟩) subset_union_right)

lemma tip_union (h : Minimal G E y z) (gx : X ∈ G) (gy : Y ∈ G)
    (nx : X ≠ E) (ny : Y ≠ E) (e : X ∪ Y = E) :
    X ∈ side G E y z ∨ Y ∈ side G E y z := by
  rcases mem_union.mp (e.symm ▸ h.2.1 : y ∈ X ∪ Y) with u|v
  · have a : X ⊆ E := e ▸ subset_union_left
    exact Or.inl (side_iff.mpr ⟨gx,a,u,fun w => nx (h.2.2.2 X gx a u w)⟩)
  have a : Y ⊆ E := e ▸ subset_union_right
  exact Or.inr (side_iff.mpr ⟨gy,a,v,fun w => ny (h.2.2.2 Y gy a v w)⟩)

theorem retained (hc : Joined G) (h : Minimal G E y z)
    (sa : Earlier A (side G E y z)) (sb : Earlier B (side G E z y))
    (full : A = side G E y z ∨ B = side G E z y) :
    Joined (G \ insert E (A ∪ B)) := by
  intro X hx Y hy
  obtain ⟨gx,dx⟩ := mem_sdiff.mp hx
  obtain ⟨gy,dy⟩ := mem_sdiff.mp hy
  have nx : X ≠ E := fun eq => dx (mem_insert.mpr (.inl eq))
  have ny : Y ≠ E := fun eq => dy (mem_insert.mpr (.inl eq))
  have left : ¬(X ∈ A ∨ Y ∈ A) :=
    fun q => q.elim (fun a => dx (mem_insert_of_mem (mem_union_left _ a)))
      (fun a => dy (mem_insert_of_mem (mem_union_left _ a)))
  have right : ¬(X ∈ B ∨ Y ∈ B) :=
    fun q => q.elim (fun a => dx (mem_insert_of_mem (mem_union_right _ a)))
      (fun a => dy (mem_insert_of_mem (mem_union_right _ a)))
  refine mem_sdiff.mpr ⟨hc _ gx _ gy,fun q => ?_⟩
  rcases mem_insert.mp q with e|ab
  · rcases full with rfl|rfl
    · exact left (tip_union h gx gy nx ny e)
    · exact right (tip_union (flip h) gx gy nx ny e)
  exact (mem_union.mp ab).elim (fun a => left (earlier_union sa gx gy a))
    (fun b => right (earlier_union sb gx gy b))

lemma costs (hc : Joined G) (h : Minimal G E y z)
    (sa : A ⊆ side G E y z) (sb : B ⊆ side G E z y)
    (na : #A = s) (nb : #B = s) {x : α} (xe : x ∈ E) :
    s+1 ≤ degree (insert E (A ∪ B)) x := by
  have out : E ∉ A ∪ B := fun m => (mem_union.mp m).elim
    (tip_out h sa) (tip_out (flip h) sb)
  have all : (∀ X ∈ A, x ∈ X) ∨ (∀ Y ∈ B, x ∈ Y) := by
    by_contra! fail
    obtain ⟨⟨X,hx,ox⟩,⟨Y,hy,oy⟩⟩ := fail
    exact (mem_union.mp ((cross hc h (sa hx) (sb hy)).symm ▸ xe : x ∈ X ∪ Y)).elim ox oy
  have low : s ≤ #{X ∈ A ∪ B | x ∈ X} := by
    rcases all with u|v
    · rw [← na]
      exact card_le_card (fun _ m => mem_filter.mpr ⟨mem_union_left _ m,u _ m⟩)
    rw [← nb]
    exact card_le_card (fun _ m => mem_filter.mpr ⟨mem_union_right _ m,v _ m⟩)
  unfold degree
  rw [filter_insert,ite_eq_left xe,card_insert_of_notMem (fun a => out (mem_filter.mp a).1)]
  omega

lemma degree_delete (sub : A ⊆ G) (x : α) :
    degree (G \ A) x + degree A x = degree G x := by
  unfold degree
  have eq : {X ∈ G \ A | x ∈ X} = {X ∈ G | x ∈ X} \ {X ∈ A | x ∈ X} := by
    ext X
    simp only [mem_filter,mem_sdiff]
    tauto
  rw [eq]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ sub)

def Smaller (G : Finset (Finset α)) : Prop :=
  ∀ H : Finset (Finset α), Joined H → 2 ≤ #H → #H < #G → ∃ x, #H ≤ 2*degree H x

theorem both_large (hc : Joined G) (h : Minimal G E y z)
    (size : #G + 4 = 2*D) (many : 6 ≤ D) (minG : Smaller G)
    (cap : ∀ x, degree G x + 2 ≤ D)
    (outside : ∀ x, x ∉ E → degree G x + 5 ≤ D) :
    3 ≤ min #(side G E y z) #(side G E z y) := by
  let t := min #(side G E y z) #(side G E z y)
  change 3 ≤ t
  by_contra! lt
  obtain ⟨A,sa,na⟩ := initial (show t ≤ #(side G E y z) from min_le_left ..)
  obtain ⟨B,sb,nb⟩ := initial (show t ≤ #(side G E z y) from min_le_right ..)
  have full : A = side G E y z ∨ B = side G E z y := by
    rcases le_total #(side G E y z) #(side G E z y) with a|b
    · exact .inl (eq_of_subset_of_card_le sa.1 (by rw [na]; exact le_min le_rfl a))
    · exact .inr (eq_of_subset_of_card_le sb.1 (by rw [nb]; exact le_min b le_rfl))
  let K := insert E (A ∪ B)
  have sub : K ⊆ G := insert_subset h.1
    (union_subset (sa.1.trans (filter_subset _ _)) (sb.1.trans (filter_subset _ _)))
  have tip : E ∉ A ∪ B := fun a => (mem_union.mp a).elim
    (tip_out h sa.1) (tip_out (flip h) sb.1)
  have num : #K = t + t + 1 := by
    rw [show K = _ from rfl,card_insert_of_notMem tip,
      card_union_of_disjoint (sides_disjoint sa.1 sb.1),na,nb]
  have left := card_sdiff_add_card_eq_card sub
  obtain ⟨x,hx⟩ := minG _ (retained hc h sa sb full)
    (show 2 ≤ #(G \ K) by omega) (by change #(G \ K) < #G; omega)
  change #(G \ K) ≤ 2 * degree (G \ K) x at hx
  have balance := degree_delete sub x
  have dx := cap x
  by_cases xe : x ∈ E
  · have low : t+1 ≤ degree K x := costs hc h sa.1 sb.1 na nb xe
    omega
  have := outside x xe
  omega

/-- Two opposite rows have union E. Their intersections distinguish all
pairs in the four functions inequality, even after restricting to L. -/
theorem four (hc : Joined G) (h : Minimal G E y z)
    (large : 3 ≤ min #(side G E y z) #(side G E z y))
    (same : ∀ X ∈ side G E y z, ∀ Y ∈ side G E z y, ∀ W ∈ side G E y z,
      ∀ V ∈ side G E z y, (X ∩ Y) \ L = (W ∩ V) \ L) :
    4 ≤ #(E ∩ L) := by
  let A := side G E y z
  let B := side G E z y
  have sup : A ⊻ B ⊆ {E} := by
    intro X hx
    obtain ⟨W,hw,V,hv,rfl⟩ := mem_sups.mp hx
    exact mem_singleton.mpr (cross hc h hw hv)
  have eq (X) (hx : X ∈ A ⊼ B) (Y) (hy : Y ∈ A ⊼ B) : X \ L = Y \ L := by
    obtain ⟨U,hu,V,hv,rfl⟩ := mem_infs.mp hx
    obtain ⟨W,hw,Z,hz,rfl⟩ := mem_infs.mp hy
    exact same _ hu _ hv _ hw _ hz
  have inf : #(A ⊼ B) ≤ 2^#(E ∩ L) := by
    rw [← card_powerset]
    apply card_le_card_of_injOn (fun X => X ∩ L)
    · intro X hx
      obtain ⟨U,hu,V,hv,rfl⟩ := mem_infs.mp hx
      exact mem_powerset.mpr (inter_subset_inter
        (inter_subset_left.trans (side_iff.mp hu).2.1) (Subset.refl _))
    intro X hx Y hy same'
    exact (sdiff_union_inter X L).symm.trans
      ((congrArg₂ (· ∪ ·) (eq X hx Y hy) same').trans (sdiff_union_inter Y L))
  have m : 3*3 ≤ #A*#B := Nat.mul_le_mul (le_min_iff.mp large).1 (le_min_iff.mp large).2
  have b := m.trans ((le_card_infs_mul_card_sups A B).trans (Nat.mul_le_mul inf (card_le_card sup)))
  rw [card_singleton,mul_one] at b
  by_contra! small
  exact (by decide : ¬ (3*3 ≤ (2:ℕ)^3))
    (b.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))

end Frankl.JointRow
