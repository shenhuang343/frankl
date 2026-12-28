module

public import Frankl.JointRow

/-!
# The bottom of the five-edge diagram

Inputs are recorded in Diagram. The two structural inputs on the
projection are its degree cap and Frankl's conclusion for its strict
subfamilies. The size bound on internal seven-point rows is separate.
-/
@[expose] public section
namespace Frankl.FiveBottom
open Finset LocalWeights WeakBias BasePattern SixEdges JointRow RareBlock

variable {α : Type*} [DecidableEq α] {F P Q : Finset (Finset α)}
  {L N B C M V X Y : Finset α} {i y z : α} {D : ℕ}

def cell (Q : Finset (Finset α)) (L V : Finset α) := Q.filter (fun X => X ∪ L = V)

lemma cell_mem : X ∈ cell Q L V ↔ X ∈ Q ∧ X ∪ L = V := mem_filter

lemma cell_size (Q : Finset (Finset α)) (L V : Finset α) :
    #(traces (cell Q L V) L) = #(cell Q L V) := by
  apply card_image_of_injOn
  intro X hx Y hy eq
  have ext : X \ L = Y \ L := by
    rw [← recover X L,(cell_mem.mp hx).2,← (cell_mem.mp hy).2,recover]
  exact (sdiff_union_inter X L).symm.trans
    ((congrArg₂ (· ∪ ·) ext eq).trans (sdiff_union_inter Y L))

lemma trace_space (Q : Finset (Finset α)) (L : Finset α) :
    traces Q L ⊆ L.powerset := by
  intro X hx
  obtain ⟨Y,_,rfl⟩ := mem_image.mp hx
  exact mem_powerset.mpr inter_subset_right

theorem two_sides (hq : Joined Q) (bc : B ∪ C = M) (L : Finset α) :
    #(cell Q L B) + #(cell Q L C) ≤ 2^#L + #(cell Q L M) := by
  let U := traces (cell Q L B) L
  let W := traces (cell Q L C) L
  have low : U ∩ W ⊆ traces (cell Q L M) L := by
    intro T ht
    obtain ⟨a,b⟩ := mem_inter.mp ht
    obtain ⟨X,hx,xe⟩ := mem_image.mp a
    obtain ⟨Y,hy,ye⟩ := mem_image.mp b
    obtain ⟨qx,bx⟩ := cell_mem.mp hx
    obtain ⟨qy,cy⟩ := cell_mem.mp hy
    have e : X ∪ Y ∪ L = M := by
      rw [← bc,← bx,← cy,union_union_union_comm,union_self]
    exact mem_image.mpr ⟨X ∪ Y,cell_mem.mpr ⟨hq _ qx _ qy,e⟩,by
      rw [union_inter_distrib_right,xe,ye,union_self]⟩
  have high : U ∪ W ⊆ L.powerset := union_subset (trace_space ..) (trace_space ..)
  have c := Nat.add_le_add (card_le_card high) (card_le_card low)
  rw [card_union_add_card_inter,card_powerset,cell_size] at c
  simpa only [U,W,cell_size] using c

theorem half_cube (space : P ⊆ L.powerset) (big : ∀ X ∈ P, #L < 2*#X) :
    #P + #P ≤ 2^#L := by
  let W := P.image (fun X => L \ X)
  have sub : W ⊆ L.powerset := by
    intro X hx
    obtain ⟨Y,_,rfl⟩ := mem_image.mp hx
    exact mem_powerset.mpr sdiff_subset
  have d : Disjoint P W := by
    apply disjoint_left.mpr
    intro X hx hw
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hw
    have := card_sdiff_add_card_eq_card (mem_powerset.mp (space hy))
    have := big _ hx
    have := big _ hy
    omega
  have cnt : #W = #P := by
    apply card_image_of_injOn
    intro X hx Y hy eq
    have e (Z) (hz : Z ∈ P) : L \ (L \ Z) = Z := by
      ext z
      have h : z ∈ Z → z ∈ L := fun t => mem_powerset.mp (space hz) t
      simp only [mem_sdiff]
      tauto
    exact (e _ hx).symm.trans ((congrArg (fun D => L \ D) eq).trans (e _ hy))
  have u := card_le_card (union_subset space sub)
  rwa [card_union_of_disjoint d,cnt,card_powerset] at u

structure Diagram (F : Finset (Finset α)) (i y z : α) (D : ℕ) (L N B C M : Finset α) : Prop where
  hc : Joined F
  size : #F = 2 * D + 1
  deg : ∀ x, degree F x ≤ D
  lower : 327 ≤ #(without F i)
  many : 326 ≤ D
  low : L ∈ bases F i
  second : N ∈ bases F i
  five : #(bases F i) = 5
  shape : ∀ X ∈ bases F i, X = L ∨ X = N ∨ X = B ∨ X = C ∨ X = M
  ln : L ⊂ N
  nb : N ⊆ B
  nc : N ⊆ C
  bc : B ∪ C = M
  left : y ∈ B ∧ y ∉ C
  right : z ∈ C ∧ z ∉ B
  cap : ∀ x, degree (dropCol F i) x + 2 ≤ D
  minG : Smaller (dropCol F i)

variable (h : Diagram F i y z D L N B C M)
include h

lemma type_of (hx : X ∈ without F i) :
    X ∪ L = L ∨ X ∪ L = N ∨ X ∪ L = B ∨ X ∪ L = C ∨ X ∪ L = M :=
  h.shape _ (mem_filter.mp (BasePattern.join h.hc h.low hx)).1

lemma between (hx : X ∈ bases F i) : L ⊆ X ∧ X ⊆ M := by
  have lo := h.ln.1
  have bm : B ⊆ M := h.bc ▸ subset_union_left
  have cm : C ⊆ M := h.bc ▸ subset_union_right
  have nm := h.nb.trans bm
  rcases h.shape _ hx with rfl|rfl|rfl|rfl|rfl
  · exact ⟨Subset.refl _,lo.trans nm⟩
  · exact ⟨lo,nm⟩
  · exact ⟨lo.trans h.nb,bm⟩
  · exact ⟨lo.trans h.nc,cm⟩
  · exact ⟨lo.trans nm,Subset.refl _⟩

lemma marks : y ∉ L ∧ z ∉ L ∧ y ∉ N ∧ z ∉ N ∧ y ∈ M ∧ z ∈ M := by
  have yn : y ∉ N := fun a => h.left.2 (h.nc a)
  have zn : z ∉ N := fun a => h.right.2 (h.nb a)
  exact ⟨fun a => yn (h.ln.1 a),fun a => zn (h.ln.1 a),yn,zn,
    h.bc ▸ mem_union_left C h.left.1,h.bc ▸ mem_union_right B h.right.1⟩

theorem kind (hx : X ∈ without F i) :
    (y ∈ X → z ∉ X → X ∪ L = B) ∧ (z ∈ X → y ∉ X → X ∪ L = C) ∧
    (y ∈ X → z ∈ X → X ∪ L = M) := by
  obtain ⟨yl,zl,yn,zn,ym,zm⟩ := marks h
  have yx : y ∈ X ∪ L ↔ y ∈ X := by simp [yl]
  have zx : z ∈ X ∪ L ↔ z ∈ X := by simp [zl]
  have ⟨yb,yc⟩ := h.left
  have ⟨zc,zb⟩ := h.right
  rcases type_of h hx with e|e|e|e|e <;> rw [e] at yx zx <;> tauto

omit h in
lemma upper_rows (F : Finset (Finset α)) (i : α) : #(bases F i) = #((bases F i).image (insert i)) ∧
    (bases F i).image (insert i) ⊆ {X ∈ F | i ∈ X} := by
  constructor
  · symm
    apply card_image_of_injOn
    intro X hx Y hy eq
    have nx := (both.mp hx).1.2
    have ny := (both.mp hy).1.2
    simpa [nx,ny] using congrArg (fun Z : Finset α => Z.erase i) eq
  intro X hx
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
  exact mem_filter.mpr ⟨(both.mp hy).2,mem_insert_self ..⟩

theorem exterior {x : α} (out : x ∉ M) : degree (dropCol F i) x + 5 ≤ D := by
  by_cases e : x = i
  · subst x
    have absent : {X ∈ dropCol F i | i ∈ X} = ∅ := by
      ext X
      simp only [mem_filter,notMem_empty,iff_false]
      rintro ⟨hx,ix⟩
      obtain ⟨Y,_,rfl⟩ := mem_image.mp hx
      exact notMem_erase _ _ ix
    unfold degree
    rw [absent,card_empty]
    have := h.many
    omega
  let T := (bases F i).image (insert i)
  have sub : {X ∈ F | x ∈ X} ⊆ {X ∈ F | i ∈ X} \ T := by
    intro X hx
    obtain ⟨fx,xx⟩ := mem_filter.mp hx
    have ix : i ∈ X := by
      by_contra oi
      have mem := (mem_filter.mp (BasePattern.join h.hc h.low (missing.mpr ⟨fx,oi⟩))).1
      exact out ((between h mem).2 (mem_union_left _ xx))
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨fx,ix⟩,fun t => ?_⟩
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp t
    exact out ((between h hy).2 ((mem_insert.mp xx).resolve_left e))
  obtain ⟨u,v⟩ := upper_rows F i
  have b := card_le_card sub
  have a : #T = 5 := u.symm.trans h.five
  have c : #({X ∈ F | i ∈ X} \ T) + #T = degree F i := card_sdiff_add_card_eq_card v
  change degree F x ≤ _ at b
  have := loss F e
  have := h.deg i
  omega

theorem off_joint {x : α} (eq : X ∪ L = M) (miss : x ∉ X) :
    degree (dropCol F i) x + 5 ≤ D := by
  by_cases xm : x ∈ M
  · have xl : x ∈ L := (mem_union.mp (eq.symm ▸ xm : x ∈ X ∪ L)).resolve_left miss
    have ne : x ≠ i := fun a => (both.mp h.low).1.2 (a ▸ xl)
    have n : degree (bases F i) x = 5 := by
      unfold degree
      rw [filter_true_of_mem (fun Y hy => (between h hy).1 xl),h.five]
    have := loss F ne
    have := h.deg x
    omega
  exact exterior h xm

theorem joint_mass (seven : #L = 7) (hx : X ∈ cell (without F i) L M) :
    4 ≤ #(X ∩ L) := by
  obtain ⟨qx,eq⟩ := cell_mem.mp hx
  obtain ⟨yl,zl,_,_,ym,zm⟩ := marks h
  have yx : y ∈ X := (mem_union.mp (eq.symm ▸ ym : y ∈ X ∪ L)).resolve_right yl
  have zx : z ∈ X := (mem_union.mp (eq.symm ▸ zm : z ∈ X ∪ L)).resolve_right zl
  let T := (without F i).filter (fun W => W ⊆ X ∧ y ∈ W ∧ z ∈ W)
  obtain ⟨E,he,small⟩ := exists_min_image T card
    ⟨X,mem_filter.mpr ⟨qx,Subset.refl _,yx,zx⟩⟩
  obtain ⟨qe,ex,ye,ze⟩ := mem_filter.mp he
  have tip := (kind h qe).2.2 ye ze
  have inside : E ∩ L ⊆ X ∩ L := inter_subset_inter ex (Subset.refl _)
  refine le_trans ?_ (card_le_card inside)
  by_cases pe : E ∈ bases F i
  · rw [inter_eq_right.mpr (between h pe).1,seven]
    decide
  have sub (W) (hw : W ∈ dropCol F i) (sw : W ⊆ E) : W ∈ without F i :=
    (mem_sdiff.mp (under h.hc (mem_sdiff.mpr ⟨qe,pe⟩) hw sw)).1
  have mn : Minimal (dropCol F i) E y z := by
    refine ⟨projected qe,ye,ze,fun W hw sw yw zw => ?_⟩
    exact eq_of_subset_of_card_le sw
      (small W (mem_filter.mpr ⟨sub W hw sw,sw.trans ex,yw,zw⟩))
  have sz := SixEdges.count F i
  rw [h.five,h.size] at sz
  have sideB (W) (hw : W ∈ side (dropCol F i) E y z) : W \ L = B \ L := by
    obtain ⟨a,b,c,d⟩ := side_iff.mp hw
    rw [← recover W L,(kind h (sub W a b)).1 c d]
  have sideC (W) (hw : W ∈ side (dropCol F i) E z y) : W \ L = C \ L := by
    obtain ⟨a,b,c,d⟩ := side_iff.mp hw
    rw [← recover W L,(kind h (sub W a b)).2.1 c d]
  have low := both_large (closed h.hc i) mn (show #(dropCol F i) + 4 = 2*D by omega)
    (by have := h.many; omega) h.minG h.cap (fun _ miss => off_joint h tip miss)
  apply four (closed h.hc i) mn low
  intro A ha R hr U hu W hw
  have d (I J : Finset α) : (I ∩ J) \ L = (I \ L) ∩ (J \ L) := by
    ext x
    simp only [mem_inter,mem_sdiff]
    tauto
  rw [d,d,sideB _ ha,sideB _ hu,sideC _ hr,sideC _ hw]

theorem joint_cap (seven : #L = 7) : #(cell (without F i) L M) ≤ 64 := by
  have big (X) (hx : X ∈ traces (cell (without F i) L M) L) : #L < 2*#X := by
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    have := joint_mass h seven hy
    omega
  have s := half_cube (trace_space ..) big
  rw [cell_size,seven] at s
  norm_num at s
  omega

def present (F : Finset (Finset α)) (i : α) := F.filter (fun X => i ∈ X)

lemma parts : #(present F i) + #(without F i) = 2*D+1 :=
  (card_filter_add_card_filter_not (s := F) (fun X => i ∈ X)).trans h.size

theorem rare {x : α} (hx : x ∈ N \ L) :
    degree (present F i) x + #(without F i) ≤ D + #(cell (without F i) L L) := by
  obtain ⟨xn,xl⟩ := mem_sdiff.mp hx
  have cover : without F i ⊆ cell (without F i) L L ∪ {X ∈ without F i | x ∈ X} := by
    intro X hx
    have lifts (xx : x ∈ X ∪ L) : X ∈ cell (without F i) L L ∪ {Z ∈ without F i | x ∈ Z} := mem_union_right (cell (without F i) L L)
      (mem_filter.mpr ⟨hx,(mem_union.mp xx).resolve_right xl⟩)
    rcases type_of h hx with a|a|a|a|a
    · exact mem_union_left _ (cell_mem.mpr ⟨hx,a⟩)
    · exact lifts (a.symm ▸ xn)
    · exact lifts (a.symm ▸ h.nb xn)
    · exact lifts (a.symm ▸ h.nc xn)
    · exact lifts (a.symm ▸ (h.bc ▸ mem_union_left C (h.nb xn) : x ∈ M))
  have u := (card_le_card cover).trans (card_union_le ..)
  change #(without F i) ≤ #(cell (without F i) L L) + degree (without F i) x at u
  have eq : degree (present F i) x + degree (without F i) x = degree F x := by
    unfold degree present without
    simpa only [filter_filter,and_comm] using
      card_filter_add_card_filter_not (s := {X ∈ F | x ∈ X}) (fun X => i ∈ X)
  have := h.deg x
  omega

theorem second_product {c k : ℕ} (bias : D + #(cell (without F i) L L) ≤ #(without F i) + c)
    (small : c < 2^k) (sparse : k*c ≤ #(present F i)) :
    (#(present F i)-c) * #(cell (without F i) L N) ≤ 2^#L*c := by
  have hr : Joined (present F i) := by
    intro X hx Y hy
    exact mem_filter.mpr ⟨h.hc _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1,
      mem_union_left _ (mem_filter.mp hx).2⟩
  have pos : (allOf (present F i) (N \ L)).Nonempty :=
    ⟨insert i N,mem_filter.mpr ⟨mem_filter.mpr ⟨(both.mp h.second).2,mem_insert_self ..⟩,
      sdiff_subset.trans (subset_insert ..)⟩⟩
  have ne : (N \ L).Nonempty := by
    obtain ⟨x,xn,xl⟩ := not_subset.mp h.ln.2
    exact ⟨x,mem_sdiff.mpr ⟨xn,xl⟩⟩
  refine capacity hr ne (fun x hx => ?_) small sparse pos ?_ ?_
  · have := rare h hx
    omega
  · intro X hx
    have eq := (cell_mem.mp hx).2
    rw [sdiff_union_of_subset h.ln.1]
    constructor
    · rw [← eq,recover]
      exact sdiff_subset
    · exact eq ▸ subset_union_left
  intro X hx Y hy
  obtain ⟨fx,ix⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h.hc _ fx _ (missing.mp (cell_mem.mp hy).1).1,mem_union_left _ ix⟩

theorem second_cap (seven : #L = 7) (localCap : #(cell (without F i) L L) ≤ 48) :
    #(cell (without F i) L N) ≤ 21 := by
  let c := D + #(cell (without F i) L L) - #(without F i)
  have presentCap : #(present F i) ≤ D := h.deg i
  have sum := parts h
  have many := h.many
  obtain ⟨x,xn,xl⟩ := not_subset.mp h.ln.2
  have a := rare h (mem_sdiff.mpr ⟨xn,xl⟩)
  have upper : c ≤ 47 := by unfold c; omega
  have lower : 279 ≤ #(present F i)-c := by unfold c; omega
  have b := second_product (k := 6) (c := c) h (by unfold c; omega)
    (by norm_num; omega) (by omega)
  rw [seven] at b
  have lim := (Nat.mul_le_mul_right _ lower).trans
    (b.trans (Nat.mul_le_mul_left _ upper))
  norm_num at lim
  omega

theorem eight (localCap : #L = 7 → #(cell (without F i) L L) ≤ 48) : 8 ≤ #L := by
  have lb := BasePattern.five h.hc h.low h.five.le (le_trans (by decide) h.lower)
  by_contra! low
  have seven : #L = 7 := by omega
  let Q := without F i
  have qh : Joined Q := by
    intro X hx Y hy
    obtain ⟨fx,ix⟩ := missing.mp hx
    obtain ⟨fy,iy⟩ := missing.mp hy
    exact missing.mpr ⟨h.hc _ fx _ fy,by simp [ix,iy]⟩
  have sub : Q ⊆ (cell Q L L ∪ cell Q L N) ∪ (cell Q L B ∪ cell Q L C) ∪ cell Q L M := by
    intro X hx
    simp only [mem_union,cell_mem]
    have := type_of h hx
    tauto
  have tot := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (le_trans (card_union_le ..)
      (Nat.add_le_add (card_union_le ..) (card_union_le ..))) le_rfl))
  have a := localCap seven
  have b := second_cap h seven a
  have m := joint_cap h seven
  have sides := two_sides qh h.bc L
  rw [seven] at sides
  norm_num at sides
  have := h.lower
  unfold Q at tot sides
  omega

end Frankl.FiveBottom
