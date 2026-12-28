module

public import Frankl.SignatureBands

/-!
# A top-degree point of a one-column projection

If the projected family has an abundant point, every point of
maximum projected degree occurs in at least two complete bases.
We give the deletion proof with a variable number of removed rows.
-/
@[expose] public section
namespace Frankl.MinimumProjection
open Finset WeakBias LocalWeights BasePattern SixEdges JointRow EdgeSignature

variable {α : Type*} [DecidableEq α] {F G P : Finset (Finset α)}
  {X M : Finset α} {i y z : α} {D d : ℕ}

lemma insert_count (sub : P ⊆ without F i) : #(P.image (insert i)) = #P := by
  apply card_image_of_injOn
  intro X hx Y hy eq
  have a := (missing.mp (sub hx)).2
  have b := (missing.mp (sub hy)).2
  simpa [a,b] using congrArg (fun V : Finset α => V.erase i) eq

lemma preimage (hx : X ∈ dropCol F i) (ns : X ∉ single F i) : insert i X ∈ F := by
  obtain ⟨R,hr,rfl⟩ := mem_image.mp hx
  by_cases r : i ∈ R
  · rwa [insert_erase r]
  have no := erase_eq_of_notMem r
  rw [no] at ns ⊢
  have p : R ∈ bases F i :=
    by_contra fun o => ns (mem_sdiff.mpr ⟨missing.mpr ⟨hr,r⟩,o⟩)
  exact (both.mp p).2

theorem unpaired (F : Finset (Finset α)) (i y : α) :
    degree (dropCol F i) y + #(bases F i) ≤
      degree (single F i) y + degree F i + degree (bases F i) y := by
  let G := dropCol F i
  let P := bases F i
  let A := Marked G y \ Marked (single F i) y
  let B := without P y
  have sub : G ⊆ without G i := by
    intro X hx
    refine missing.mpr ⟨hx,?_⟩
    obtain ⟨W,_,rfl⟩ := mem_image.mp hx
    exact notMem_erase _ _
  have a : A ⊆ G := sdiff_subset.trans (filter_subset _ _)
  have b : B ⊆ G := fun _ h => projected (mem_filter.mp (missing.mp h).1).1
  have joined : A ∪ B ⊆ without G i := (union_subset a b).trans sub
  have dis : Disjoint A B := disjoint_left.mpr
    fun _ h g => (missing.mp g).2 (mem_filter.mp (mem_sdiff.mp h).1).2
  have maps : (A ∪ B).image (insert i) ⊆ Marked F i := by
    intro X hx
    obtain ⟨R,hr,rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨?_,mem_insert_self ..⟩
    rcases mem_union.mp hr with l|r
    · obtain ⟨m,o⟩ := mem_sdiff.mp l
      obtain ⟨g,r⟩ := mem_filter.mp m
      exact preimage g (fun h => o (mem_filter.mpr ⟨h,r⟩))
    exact (both.mp (missing.mp r).1).2
  have cnt := card_le_card maps
  rw [insert_count joined,card_union_of_disjoint dis] at cnt
  change #A + #B ≤ degree F i at cnt
  have eq : degree P y + #B = #P := card_filter_add_card_filter_not (s := P) (fun X => y ∈ X)
  have s : Marked (single F i) y ⊆ Marked G y := by
    intro X hx
    obtain ⟨n,m⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨projected (mem_sdiff.mp n).1,m⟩
  have mass : #A + degree (single F i) y = degree G y := card_sdiff_add_card_eq_card s
  change degree G y + #P ≤ degree (single F i) y + degree F i + degree P y
  omega

lemma lower_rows (hc : Joined F) (i y : α) :
    Earlier (Marked (single F i) y) (Marked (dropCol F i) y) := by
  constructor
  · intro X hx
    obtain ⟨n,m⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨projected (mem_sdiff.mp n).1,m⟩
  intro X hx Y hy sub
  obtain ⟨g,yx⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨under hc (mem_filter.mp hx).1 g sub,yx⟩

lemma inherit (small : Smaller F) (sub : #G ≤ #F) : Smaller G :=
  fun H hc pos lt => small H hc pos (lt_of_lt_of_le lt sub)

lemma no_axis (F : Finset (Finset α)) (i : α) : degree (dropCol F i) i = 0 := by
  unfold degree
  rw [card_eq_zero]
  ext X
  simp only [mem_filter,notMem_empty,iff_false]
  rintro ⟨a,b⟩
  obtain ⟨W,_,rfl⟩ := mem_image.mp a
  exact notMem_erase _ _ b

structure Peak (F : Finset (Finset α)) (i y : α) (D : ℕ) : Prop where
  hc : Joined F
  size : #F = 2*D+1
  cap : ∀ x, degree F x ≤ D
  small : Smaller F
  ne : y ≠ i
  high : ∀ x, degree (dropCol F i) x ≤ degree (dropCol F i) y
  abundant : #(dropCol F i) ≤ 2*degree (dropCol F i) y

lemma peak_of_max (hc : Joined F) (size : #F = 2*D+1) (big : 1 ≤ D)
    (cap : ∀ x, degree F x ≤ D) (small : Smaller F)
    (pos : 1 ≤ #(bases F i)) (high : ∀ x, degree (dropCol F i) x ≤ degree (dropCol F i) y) :
    Peak F i y D := by
  have le : #(bases F i) ≤ D := by
    obtain ⟨n,sub⟩ := FiveBottom.upper_rows F i
    rw [n]
    exact (card_le_card sub).trans (cap i)
  have eq := SixEdges.count F i
  obtain ⟨v,hv⟩ := small _ (SixEdges.closed hc i) (by omega) (by omega)
  have t := high v
  have ne : y ≠ i := by
    intro yi
    subst y
    rw [no_axis] at t
    omega
  exact ⟨hc,size,cap,small,ne,high,by omega⟩

lemma pick_peak (hc : Joined F) (size : #F = 2*D+1) (big : 1 ≤ D)
    (cap : ∀ x, degree F x ≤ D) (small : Smaller F)
    (pos : 1 ≤ #(bases F i)) : ∃ y, Peak F i y D := by
  let G := dropCol F i
  let V := insert i (G.biUnion id)
  obtain ⟨y,_,best⟩ := exists_max_image V (degree G) (insert_nonempty ..)
  refine ⟨y,peak_of_max hc size big cap small pos (fun x => ?_)⟩
  by_cases m : x ∈ V
  · exact best x m
  have n : degree G x = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro p
    obtain ⟨X,hx⟩ := card_pos.mp p
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact m (mem_insert_of_mem (mem_biUnion.mpr ⟨X,a,b⟩))
  change degree G x ≤ _
  rw [n]
  exact Nat.zero_le _

variable (p : Peak F i y D)
include p

lemma edge_le : #(bases F i) ≤ D := by
  obtain ⟨n,sub⟩ := FiveBottom.upper_rows F i
  rw [n]
  exact (card_le_card sub).trans (p.cap i)

lemma balance : degree (dropCol F i) y + degree (bases F i) y ≤ D ∧
    2*(D-degree (dropCol F i) y) < #(bases F i) := by
  have a := (SixEdges.loss F p.ne).le.trans (p.cap y)
  have := p.abundant
  have := p.size
  have := SixEdges.count F i
  omega

lemma inside (pm : M ∈ bases F i) (top : ∀ X ∈ without F i, X ⊆ M) :
    y ∈ M ∧ 1 ≤ degree (bases F i) y := by
  have ym : y ∈ M := by
    by_contra miss
    have zero (A : Finset (Finset α)) (sub : A ⊆ without F i) : degree A y = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro h
      obtain ⟨X,hx⟩ := card_pos.mp h
      obtain ⟨a,b⟩ := mem_filter.mp hx
      exact miss (top _ (sub a) b)
    have := zero (single F i) sdiff_subset
    have := zero (bases F i) (filter_subset _ _)
    have := unpaired F i y
    have := p.cap i
    have := balance p
    omega
  exact ⟨ym,card_pos.mpr ⟨M,mem_filter.mpr ⟨pm,ym⟩⟩⟩

/-- Some missing lower row through y omits a coordinate too expensive
    to ignore after the full deletion. -/
theorem witness_missed : ∃ X ∈ single F i, y ∈ X ∧ ∃ z, z ∉ X ∧
    D - #(bases F i) + (D - degree (dropCol F i) y) < degree (dropCol F i) z := by
  let G := dropCol F i
  let P := bases F i
  let d := D - degree G y
  let t := #P - 2*d
  let h := D - #P + d
  obtain ⟨a,c⟩ := balance p
  obtain ⟨M,pm,top⟩ := choose_top p.hc (card_pos.mp (by omega : 0 < #(bases F i)))
  have j := (inside p pm top).2
  have e := edge_le p
  have n := p.size
  have u := unpaired F i y
  have l := p.cap i
  have eq := SixEdges.count F i
  have many : t ≤ #(Marked (single F i) y) := by
    change #(bases F i) - 2*(D - degree (dropCol F i) y) ≤ degree (single F i) y
    omega
  obtain ⟨K,k,num⟩ := initial many
  have cl := DeletionLists.cut_closed (SixEdges.closed p.hc i)
    (DeletionLists.chain k (lower_rows p.hc i y))
  have size : #G = 2*h + 1 + t ∧ 1 ≤ h ∧ 1 ≤ t ∧ h + t = degree G y := by
    unfold h t d G P
    omega
  have sub : K ⊆ G := (DeletionLists.chain k (lower_rows p.hc i y)).1.trans (filter_subset _ _)
  have cnt := card_sdiff_add_card_eq_card sub
  obtain ⟨z,hz⟩ := p.small _ cl (show 2 ≤ #(G \ K) by omega)
    (show #(G \ K) < #F by have hw : #G ≤ #F := card_image_le; omega)
  change #(G \ K) ≤ 2*degree (G \ K) z at hz
  have loss := degree_delete sub z
  have topz : degree G z ≤ degree G y := p.high z
  have parts : degree K z + #{X ∈ K | z ∉ X} = #K :=
    card_filter_add_card_filter_not (s := K) (fun X => z ∈ X)
  obtain ⟨X,hx⟩ := card_pos.mp (show 0 < #{X ∈ K | z ∉ X} by omega)
  obtain ⟨m,miss⟩ := mem_filter.mp hx
  obtain ⟨s,b⟩ := mem_filter.mp (k.1 m)
  exact ⟨X,s,b,z,miss,show h < degree G z by omega⟩

theorem two : 2 ≤ degree (bases F i) y := by
  obtain ⟨a,c⟩ := balance p
  obtain ⟨M,pm,top⟩ := choose_top p.hc (card_pos.mp (by omega : 0 < #(bases F i)))
  obtain ⟨ym,_⟩ := inside p pm top
  obtain ⟨X,hx,yx,z,zx,high⟩ := witness_missed p
  have ne : z ≠ i := by
    intro t
    subst z
    rw [no_axis] at high
    omega
  have yrow : M ∈ Marked (bases F i) y := mem_filter.mpr ⟨pm,ym⟩
  have ub := p.cap z
  have cnt := SixEdges.loss F ne
  have q : X ∈ without F i := (mem_sdiff.mp hx).1
  have zm : z ∈ M := by
    by_contra no
    have zero (A : Finset (Finset α)) (sub : A ⊆ without F i) : degree A z = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro h
      obtain ⟨Y,hy⟩ := card_pos.mp h
      obtain ⟨b,t⟩ := mem_filter.mp hy
      exact no (top _ (sub b) t)
    have := zero (single F i) sdiff_subset
    have := zero (bases F i) (filter_subset _ _)
    have := unpaired F i z
    have := p.cap i
    omega
  have part : degree (bases F i) z + #(without (bases F i) z) = #(bases F i) :=
    card_filter_add_card_filter_not (s := bases F i) (fun Y => z ∈ Y)
  obtain ⟨Y,hY⟩ := card_pos.mp (show 0 < #(without (bases F i) z) by omega)
  obtain ⟨py,zy⟩ := missing.mp hY
  have other : X ∪ Y ∈ (Marked (bases F i) y).erase M := by
    have neq : X ∪ Y ≠ M := fun eq =>
      (mem_union.mp (eq.symm ▸ zm : z ∈ X ∪ Y)).elim zx zy
    exact mem_erase.mpr ⟨neq,mem_filter.mpr
      ⟨(mem_filter.mp (BasePattern.join p.hc py q)).1,mem_union_left _ yx⟩⟩
  have b := card_pos.mpr ⟨_,other⟩
  rw [card_erase_of_mem yrow] at b
  change 2 ≤ #(Marked (bases F i) y)
  omega

theorem five : 5 ≤ #(bases F i) := by
  have := balance p
  have := two p
  omega

theorem low (atMost : #(bases F i) ≤ 6) :
    degree F y = D ∧ degree (bases F i) y = 2 := by
  have := balance p
  have := two p
  have := SixEdges.loss F p.ne
  omega

theorem signature (dy : degree F y = D) (maxY : MaximalCol F y)
    (apart : Apart F i y) :
    4 ≤ degree (bases F i) y ∧ 9 ≤ #(bases F i) ∧
      (degree (bases F i) y = 4 → #(bases F i) = 9) ∧
      2 * #(bases F i) ≤ 2 * degree (bases F i) y + 2^(degree (bases F i) y - 1) + 4 := by
  have ge := five p
  obtain ⟨M,pm,top⟩ := choose_top p.hc (card_pos.mp (by omega : 0 < #(bases F i)))
  have ym := (inside p pm top).1
  have b := balance p
  have eq := SixEdges.loss F p.ne
  have small : 2*degree (bases F i) y < #(bases F i) := by omega
  have h : SignatureBands.Data F i y D M :=
    ⟨p.hc,p.size,p.cap,p.ne.symm,dy,maxY,apart,top,pm,ym,p.high,
      inherit p.small card_image_le⟩
  obtain ⟨a,s,t⟩ := SignatureBands.four_and_nine h small ge
  exact ⟨a,s,fun f => (t f).1,SignatureBands.half h small⟩

theorem tight_joint (atMost : #(bases F i) ≤ 8) (dy : degree F y = D)
    (maxY : MaximalCol F y) : ∃ A, Generator F A ∧ i ∈ A ∧ y ∈ A := by
  by_contra! bad
  exact (signature p dy maxY bad).2.1.not_gt (by omega)

omit p in
lemma maximal_near (cap : ∀ v, degree F v ≤ D) (large : D ≤ degree F y + 1)
    (edges : 2 ≤ #(bases F y)) : MaximalCol F y := by
  intro x xy
  by_contra! none
  have sub : Marked F y ∪ bases F y ⊆ Marked F x := by
    intro X hx
    rcases mem_union.mp hx with a|a
    · obtain ⟨f,m⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨f,none _ f m⟩
    obtain ⟨⟨fx,_⟩,up⟩ := both.mp a
    have t := none _ up (mem_insert_self y X)
    exact mem_filter.mpr ⟨fx,(mem_insert.mp t).resolve_left xy⟩
  have dis : Disjoint (Marked F y) (bases F y) := disjoint_left.mpr
    (fun _ a b => (both.mp b).1.2 (mem_filter.mp a).2)
  have lim := card_le_card sub
  rw [card_union_of_disjoint dis] at lim
  change degree F y + _ ≤ degree F x at lim
  have := cap x
  omega

theorem near_joint (atMost : #(bases F i) ≤ 8) (edges : 2 ≤ #(bases F y)) :
    D ≤ degree F y + 1 ∧ ∃ A, Generator F A ∧ i ∈ A ∧ y ∈ A := by
  have := balance p
  have := two p
  have eq := SixEdges.loss F p.ne
  have a := p.cap y
  have close : D ≤ degree F y + 1 := by omega
  have m := maximal_near p.cap close edges
  refine ⟨close,?_⟩
  by_cases t : degree F y = D
  · exact tight_joint p atMost t m
  exact joint p.hc m p.ne.symm (five p) (by omega)

omit p in
theorem three_tight (hc : Joined F) (size : #F = 2*D+1) (big : 2 ≤ D)
    (cap : ∀ x, degree F x ≤ D) (small : Smaller F) (pos : ∀ x, 1 ≤ #(bases F x))
    (all : ∀ w, degree F w = D → w = i ∨ w = y ∨ w = z)
    (dy : degree F y = D) (dz : degree F z = D) :
    7 ≤ #(bases F i) ∧
    (#(bases F i) ≤ 8 → ∀ x, Peak F i x D → degree F x + 1 = D ∧
      degree (bases F i) x = 2 ∧ ∃ A, Generator F A ∧ i ∈ A ∧ x ∈ A) := by
  have any (x : α) := pick_peak hc size (show 1 ≤ D by omega) cap small (pos x)
  have strict (x) (hx : Peak F i x D) (n : #(bases F i) ≤ 8) :
      degree F x + 1 = D ∧ degree (bases F i) x = 2 ∧
      ∃ A, Generator F A ∧ i ∈ A ∧ x ∈ A := by
    obtain ⟨w,q⟩ := any x
    have r := five q
    obtain ⟨cl,h⟩ := near_joint hx n (by omega)
    obtain ⟨A,gen,ia,xa⟩ := h
    have no : degree F x ≠ D := by
      intro f
      rcases all x f with e|e|e
      · exact hx.ne e
      · exact apart_three hc size big cap small all dz _ gen ia (e ▸ xa)
      · have flip : ∀ v, degree F v = D → v = i ∨ v = z ∨ v = y := by
          intro v ev
          have := all v ev
          tauto
        exact apart_three hc size big cap small flip dy _ gen ia (e ▸ xa)
    have := balance hx
    have := two hx
    have := SixEdges.loss F hx.ne
    have := cap x
    exact ⟨by omega,by omega,A,gen,ia,xa⟩
  refine ⟨?_,fun n x hx => strict x hx n⟩
  obtain ⟨x,hx⟩ := any i
  by_contra! less
  have := (strict x hx (by omega)).1
  have := (low hx (by omega)).1
  omega

omit p in
theorem four_through (hc : Joined F) (size : #F = 2*D+1) (big : 2 ≤ D)
    (cap : ∀ x, degree F x ≤ D) (small : Smaller F) (pos : ∀ x, 1 ≤ #(bases F x))
    (all : ∀ w, degree F w = D → w = i ∨ w = y ∨ w = z)
    (dy : degree F y = D) (dz : degree F z = D) (ne : y ≠ i) :
    4 ≤ degree (bases F i) y := by
  have trip := three_tight hc size big cap small pos all dy dz
  have enough : 1 ≤ D := by omega
  have apart := apart_three hc size big cap small all dz
  obtain ⟨v,pv⟩ := pick_peak hc size enough cap small (pos y)
  have m := maximal_near cap (show D ≤ degree F y + 1 by omega)
    (by have := five pv; omega)
  obtain ⟨M,pm,top⟩ := choose_top hc (card_pos.mp (pos i))
  obtain ⟨W,qw,yw,_⟩ := avoid apart m ne.symm
  have ub := EdgeSignature.capacity hc apart m (fun _ t => top _ (mem_filter.mp t).1)
    pm (top _ qw yw)
  by_contra! few
  have e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : degree (bases F i) y - 1 ≤ 2)
  norm_num at e
  have lowE : #(bases F i) ≤ 8 := by omega
  obtain ⟨x,hx⟩ := pick_peak hc size enough cap small (pos i)
  obtain ⟨a,b,_⟩ := trip.2 lowE x hx
  have l := SixEdges.loss F hx.ne
  have l' := SixEdges.loss F ne
  have high : ∀ w, degree (dropCol F i) w ≤ degree (dropCol F i) y :=
    fun w => (hx.high w).trans (by omega)
  have t := peak_of_max hc size enough cap small (pos i) high
  have := (trip.2 lowE y t).1
  omega

/-- Minimality first by number of members and then by ground size.
    Here α is exactly the original ground, so a family on the same type
    with an unused point has strictly smaller support. -/
structure Global (F : Finset (Finset α)) (D : ℕ) : Prop where
  hc : Joined F
  size : #F = 2*D+1
  big : 2 ≤ D
  cap : ∀ x, degree F x ≤ D
  small : Smaller F
  same : ∀ H : Finset (Finset α), Joined H → #H = #F →
    (∃ z, degree H z = 0) → ∃ x, #H ≤ 2*degree H x

omit p
variable (g : Global F D)
include g

theorem positive (i : α) : 1 ≤ #(bases F i) := by
  by_contra! none
  have e := SixEdges.count F i
  have eq : #(dropCol F i) = #F := by omega
  obtain ⟨x,hx⟩ := g.same _ (SixEdges.closed g.hc i) eq ⟨i,no_axis F i⟩
  have u := g.size
  by_cases n : x = i
  · subst x
    rw [no_axis] at hx
    omega
  have := SixEdges.loss F n
  have := g.cap x
  omega

theorem every_direction (i : α) : 5 ≤ #(bases F i) := by
  obtain ⟨x,hx⟩ := pick_peak g.hc g.size (by have := g.big; omega) g.cap g.small (positive g i)
  exact five hx

theorem top_effect (dy : degree F y = D)
    (high : ∀ x, degree (dropCol F i) x ≤ degree (dropCol F i) y) (a : Apart F i y) :
    4 ≤ degree (bases F i) y ∧ 9 ≤ #(bases F i) ∧
      (degree (bases F i) y = 4 → #(bases F i) = 9) ∧
      2 * #(bases F i) ≤ 2 * degree (bases F i) y + 2^(degree (bases F i) y - 1) + 4 := by
  have n := g.big
  have q := peak_of_max g.hc g.size (by omega) g.cap g.small (positive g i) high
  have m := maximal_near g.cap (show D ≤ degree F y + 1 by omega)
    (by have := every_direction g y; omega)
  exact signature q dy m a

theorem triple (all : ∀ w, degree F w = D → w = i ∨ w = y ∨ w = z)
    (dy : degree F y = D) (dz : degree F z = D) (ne : y ≠ i) :
    7 ≤ #(bases F i) ∧ 4 ≤ degree (bases F i) y ∧
    (#(bases F i) ≤ 8 → ∀ x, (∀ w, degree (dropCol F i) w ≤ degree (dropCol F i) x) →
      degree F x + 1 = D ∧ degree (bases F i) x = 2 ∧
        ∃ A, Generator F A ∧ i ∈ A ∧ x ∈ A) := by
  have t := three_tight g.hc g.size g.big g.cap g.small (positive g) all dy dz
  have k := four_through g.hc g.size g.big g.cap g.small (positive g) all dy dz ne
  exact ⟨t.1,k,fun n x h => t.2 n x (peak_of_max g.hc g.size
    (by have := g.big; omega) g.cap g.small (positive g i) h)⟩

end Frankl.MinimumProjection
