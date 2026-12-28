module

public import Frankl.FiveBottom
public import Frankl.TwoMarks

/-!
# A second near-maximum point on one side

The two smallest unpaired one-sided rows can be deleted simultaneously.
A remaining projection with only two points close to half could then be
completed within the original size budget.
-/
@[expose] public section
namespace Frankl.SidePair
open Finset LocalWeights WeakBias BasePattern SixEdges JointRow FiveBottom

variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
  {L N B C M A R X : Finset α} {i y z x : α} {D : ℕ}

lemma delete_degree (ha : A ∈ G) (x : α) :
    degree (G.erase A) x + (if x ∈ A then 1 else 0) = degree G x := by
  by_cases a : x ∈ A
  · rw [ite_eq_left a]
    exact TwoMarks.drop_one ha a
  rw [ite_eq_right a,add_zero]
  have n : A ∉ {X ∈ G | x ∈ X} := fun t => a (mem_filter.mp t).2
  unfold degree
  rw [filter_erase,erase_eq_of_notMem n]

theorem third_point (a : A ∈ G) (r : R ∈ G) (ya : y ∈ A) (yr : y ∉ R)
    (zr : z ∈ R) (za : z ∉ A) (ac : Joined (G.erase A)) (rc : Joined (G.erase R))
    (empty : ∅ ∈ G) (ny : {y} ∉ G) (nz : {z} ∉ G)
    (half : #G + 4 = 2 * D) (many : 6 ≤ D)
    (hy : degree G y + 2 = D) (hz : degree G z + 2 = D)
    (no : ∀ K : Finset (Finset α), TwoMarks.Failure K → #K < #G + 5 → False) :
    ∃ x, x ≠ y ∧ x ≠ z ∧ D + (if x ∈ A then 1 else 0) +
      (if x ∈ R then 1 else 0) ≤ degree G x + 4 := by
  let K := (G.erase A).erase R
  have ra : R ∈ G.erase A := mem_erase.mpr ⟨fun e => yr (e.symm ▸ ya),r⟩
  have cnt : #K + 2 = #G := by
    unfold K
    rw [card_erase_of_mem ra,card_erase_of_mem a]
    omega
  have sub : K ⊆ G := (erase_subset ..).trans (erase_subset ..)
  have sm (X) (h : X ∈ K) : X ∈ G.erase R := mem_erase.mpr ⟨(mem_erase.mp h).1,sub h⟩
  have ck : Joined K := by
    intro X hx Y hy'
    exact mem_erase.mpr ⟨(mem_erase.mp (rc _ (sm X hx) _ (sm Y hy'))).1,
      ac _ (mem_erase.mp hx).2 _ (mem_erase.mp hy').2⟩
  have ek : ∅ ∈ K := mem_erase.mpr ⟨fun e => notMem_empty z (e.symm ▸ zr),
    mem_erase.mpr ⟨fun e => notMem_empty y (e.symm ▸ ya),empty⟩⟩
  have deg (x) : degree K x + (if x ∈ R then 1 else 0) +
      (if x ∈ A then 1 else 0) = degree G x := by
    unfold K
    rw [delete_degree ra,delete_degree a]
  have left := deg y
  have right := deg z
  rw [ite_eq_right yr,ite_eq_left ya] at left
  rw [ite_eq_left zr,ite_eq_right za] at right
  by_contra! bad
  obtain ⟨H,fail,small⟩ := TwoMarks.two ck ek (by omega)
    (fun t => ny (sub t)) (fun t => nz (sub t))
    (by omega) (by omega) (fun w sy sz => by have := deg w; have := bad w sy sz; omega)
  exact no _ fail (by omega)

variable (h : Diagram F i y z D L N B C M)
include h

lemma mirror : Diagram F i z y D L N C B M where
  hc := h.hc
  size := h.size
  deg := h.deg
  lower := h.lower
  many := h.many
  low := h.low
  second := h.second
  five := h.five
  shape := by intro X hx; have := h.shape X hx; tauto
  ln := h.ln
  nb := h.nc
  nc := h.nb
  bc := (union_comm ..).trans h.bc
  left := h.right
  right := h.left
  cap := h.cap
  minG := h.minG

lemma has_first (py : degree F y = D) (gy : degree (dropCol F i) y + 2 = D)
    (m : M ∈ bases F i) : ∃ A, First F i y A := by
  have yi : y ≠ i := fun e => (both.mp m).1.2 (e ▸ (marks h).2.2.2.2.1)
  have bp : degree (bases F i) y = 2 := by have := loss F yi; omega
  let T := (bases F i).image (insert i)
  let H := {X ∈ bases F i | y ∈ X}
  obtain ⟨u,v⟩ := upper_rows F i
  have cnt : #T = 5 := u.symm.trans h.five
  have lim : #({X ∈ F | i ∈ X} \ T) + #T = degree F i := card_sdiff_add_card_eq_card v
  apply choose_first
  by_contra! none
  have sub : {X ∈ F | y ∈ X} ⊆ ({X ∈ F | i ∈ X} \ T) ∪ H ∪ H.image (insert i) := by
    intro X hx
    obtain ⟨fx,yx⟩ := mem_filter.mp hx
    by_cases ix : i ∈ X
    · by_cases t : X ∈ T
      · obtain ⟨W,hw,rfl⟩ := mem_image.mp t
        exact mem_union_right _ (mem_image.mpr ⟨W,
          mem_filter.mpr ⟨hw,(mem_insert.mp yx).resolve_left yi⟩,rfl⟩)
      exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨fx,ix⟩,t⟩))
    have p : X ∈ bases F i := by_contra fun n =>
      none X (mem_sdiff.mpr ⟨missing.mpr ⟨fx,ix⟩,n⟩) yx
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨p,yx⟩))
  have ub := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) card_image_le))
  change degree F y ≤ _ + #H + #H at ub
  have up := h.deg i
  change #H = 2 at bp
  omega

theorem one_sided (first : First F i y A) : z ∉ A ∧ A ∪ L = B := by
  have q := (mem_sdiff.mp first.1).1
  have tip (za : z ∈ A) : False := by
    have small (X) (gx : X ∈ dropCol F i) (sub : X ⊆ A) (yx : y ∈ X) : X = A :=
      eq_of_subset_of_card_le sub (first.2.2 X (under h.hc first.1 gx sub) yx)
    have mn : Minimal (dropCol F i) A y z :=
      ⟨projected q,first.2.1,za,fun X gx sub yx _ => small X gx sub yx⟩
    have sz := SixEdges.count F i
    rw [h.five,h.size] at sz
    have e := (kind h q).2.2 first.2.1 za
    have b := both_large (SixEdges.closed h.hc i) mn
      (show #(dropCol F i) + 4 = 2*D by omega) (by have := h.many; omega)
      h.minG h.cap (fun _ miss => off_joint h e miss)
    obtain ⟨X,hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (le_min_iff.mp b).1)
    obtain ⟨gx,sub,yx,zx⟩ := side_iff.mp hx
    exact zx ((small X gx sub yx).symm ▸ za)
  exact ⟨tip,(kind h q).1 first.2.1 tip⟩

lemma degree_floor (b : B ∈ bases F i) (c : C ∈ bases F i) (m : M ∈ bases F i)
    (xm : x ∈ M) :
    1 + (if x ∈ B then 1 else 0) + (if x ∈ C then 1 else 0) ≤ degree (bases F i) x := by
  obtain ⟨_,_,_,_,ym,zm⟩ := marks h
  have bm : B ≠ M := fun e => h.right.2 (e.symm ▸ zm)
  have cm : C ≠ M := fun e => h.left.2 (e.symm ▸ ym)
  have cb : C ≠ B := fun e => h.left.2 (e.symm ▸ h.left.1)
  have bx : B ∉ ({M} : Finset (Finset α)) := by simpa using bm
  have cx : C ∉ ({B,M} : Finset (Finset α)) := by simp [cb,cm]
  have sub : ({C,B,M} : Finset (Finset α)) ⊆ bases F i :=
    insert_subset c (insert_subset b (singleton_subset_iff.mpr m))
  have z := TwoMarks.deg_mono sub x
  unfold degree at z
  rw [card_filter, sum_insert cx,sum_insert bx,sum_singleton,ite_eq_left xm] at z
  unfold degree
  omega

omit h in
lemma hit (e : A ∪ L = B) (xl : x ∉ L) : x ∈ A ↔ x ∈ B := by
  rw [← e,mem_union,or_iff_left xl]

theorem side_point (b : B ∈ bases F i) (c : C ∈ bases F i) (m : M ∈ bases F i)
    (e : A ∪ L = B) (f : R ∪ L = C)
    (near : D + (if x ∈ A then 1 else 0) +
      (if x ∈ R then 1 else 0) ≤ degree (dropCol F i) x + 4) :
    D ≤ degree F x + 1 ∧ (x ∈ B \ C ∨ x ∈ C \ B) := by
  have xm : x ∈ M := by_contra fun a => by have := exterior h a; omega
  have ne : x ≠ i := fun a => (both.mp m).1.2 (a ▸ xm)
  have q := loss F ne
  have up := h.deg x
  have xl : x ∉ L := by
    intro p
    have d : degree (bases F i) x = 5 := by
      unfold degree
      rw [filter_true_of_mem (fun _ t => (between h t).1 p),h.five]
    omega
  have eq := hit e xl
  have eq' := hit f xl
  have lb := degree_floor h b c m xm
  have side := mem_union.mp (h.bc.symm ▸ xm : x ∈ B ∪ C)
  simp only [mem_sdiff]
  simp only [eq,eq'] at near
  split_ifs at near lb <;> first | omega | (constructor <;> first | omega | tauto)

theorem coincide (p : x ∈ B \ C) (qx : X ∈ without F i) : x ∈ X ↔ y ∈ X := by
  obtain ⟨xb,xc⟩ := mem_sdiff.mp p
  obtain ⟨yl,_,yn,_,ym,_⟩ := marks h
  obtain ⟨yb,yc⟩ := h.left
  have xn : x ∉ N := fun v => xc (h.nc v)
  have xl : x ∉ L := fun v => xn (h.ln.1 v)
  have xm : x ∈ M := h.bc ▸ mem_union_left C xb
  have xe : x ∈ X ∪ L ↔ x ∈ X := by simp [xl]
  have ye : y ∈ X ∪ L ↔ y ∈ X := by simp [yl]
  rcases type_of h qx with e|e|e|e|e <;> rw [e] at xe ye <;> tauto

/-- The extra point has the same entire column on the lower half, and its
    full degree is at most one below that of the point paired with it. -/
theorem pair (b : B ∈ bases F i) (c : C ∈ bases F i) (m : M ∈ bases F i)
    (empty : ∅ ∈ dropCol F i) (ny : {y} ∉ dropCol F i) (nz : {z} ∉ dropCol F i)
    (py : degree F y = D) (pz : degree F z = D)
    (gy : degree (dropCol F i) y + 2 = D) (gz : degree (dropCol F i) z + 2 = D)
    (minF : Smaller F) :
    ∃ x, x ≠ y ∧ x ≠ z ∧ D ≤ degree F x + 1 ∧
      ((x ∈ B \ C ∧ ∀ X ∈ without F i, x ∈ X ↔ y ∈ X) ∨
       (x ∈ C \ B ∧ ∀ X ∈ without F i, x ∈ X ↔ z ∈ X)) := by
  obtain ⟨A,fa⟩ := has_first h py gy m
  obtain ⟨R,fr⟩ := has_first (mirror h) pz gz m
  obtain ⟨za,ae⟩ := one_sided h fa
  obtain ⟨yr,re⟩ := one_sided (mirror h) fr
  have sz := SixEdges.count F i
  rw [h.five] at sz
  have no (K : Finset (Finset α)) (fail : TwoMarks.Failure K) (lt : #K < #(dropCol F i)+5) :
      False := by
    obtain ⟨x,hx⟩ := minF K fail.1 fail.2.1 (by omega)
    exact hx.not_gt (fail.2.2 x)
  have := h.size
  obtain ⟨x,xy,xz,near⟩ := third_point
    (projected (mem_sdiff.mp fa.1).1) (projected (mem_sdiff.mp fr.1).1)
    fa.2.1 yr fr.2.1 za (remove_first h.hc fa) (remove_first h.hc fr)
    empty ny nz (by omega) (by have := h.many; omega) gy gz no
  obtain ⟨close,p⟩ := side_point h b c m ae re near
  refine ⟨x,xy,xz,close,?_⟩
  exact p.elim (fun s => .inl ⟨s,fun _ t => coincide h s t⟩)
    (fun s => .inr ⟨s,fun _ t => coincide (mirror h) s t⟩)

end Frankl.SidePair
