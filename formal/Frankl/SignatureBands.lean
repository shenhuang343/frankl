module

public import Frankl.DeletionLists

/-!
# Deletion lists obtained from shattered pairs of edge signatures

A proper marked base B which shatters a pair with every other
proper marked base supplies a list of projected rows. Their omissions
in the variable part of the diagram are all outside B.
-/
@[expose] public section
namespace Frankl.SignatureBands
open Finset LocalWeights WeakBias EdgeSignature BasePattern SixEdges JointRow ShatteredPairs

variable {α : Type*} [DecidableEq α] {F G P : Finset (Finset α)}
  {A B C E M X W : Finset α} {i y z x : α} {D : ℕ}

abbrev vertices (F : Finset (Finset α)) (i y : α) (M : Finset α) := proper (bases F i) y M
def records (F : Finset (Finset α)) (i y : α) (M : Finset α) :=
  (without (bases F i) y).image (sig (vertices F i y M))
abbrev active (F : Finset (Finset α)) (i y : α) (M : Finset α) :=
  good (records F i y M) (vertices F i y M)

def budget (F : Finset (Finset α)) (i y : α) (M B : Finset α) :=
  #{Z ∈ records F i y M | B ∉ Z} - 1

def band (G : Finset (Finset α)) (y : α) (M B : Finset α) :=
  G.filter (fun X => y ∈ X ∧ ∃ x ∈ M \ B, x ∉ X)

lemma band_iff : X ∈ band G y M B ↔ X ∈ G ∧ y ∈ X ∧ ∃ x ∈ M \ B, x ∉ X := mem_filter

lemma down (G : Finset (Finset α)) (y : α) (M B : Finset α) :
    Earlier (band G y M B) (Marked G y) := by
  constructor
  · exact fun _ t => mem_filter.mpr ⟨(band_iff.mp t).1,(band_iff.mp t).2.1⟩
  intro X hx Y hy sub
  obtain ⟨_,_,x,xb,miss⟩ := band_iff.mp hx
  exact band_iff.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2,x,xb,fun p => miss (sub p)⟩

lemma vert : B ∈ vertices F i y M ↔ B ≠ M ∧ B ∈ bases F i ∧ y ∈ B := by
  simp only [vertices,proper,Marked,mem_erase,mem_filter]

lemma act (hb : B ∈ active F i y M) : B ≠ M ∧ B ∈ bases F i ∧ y ∈ B :=
  vert.mp (good_mem.mp hb).1

lemma space (F : Finset (Finset α)) (i y : α) (M : Finset α) :
    records F i y M ⊆ (vertices F i y M).powerset := by
  intro X h
  obtain ⟨A,_,rfl⟩ := mem_image.mp h
  exact mem_powerset.mpr (filter_subset _ _)

lemma separates (hb : B ∈ active F i y M) (hc : C ∈ vertices F i y M)
    (ne : C ≠ B) : ¬ B ⊆ C ∧ ¬ C ⊆ B := by
  have h := (good_mem.mp hb).2 C hc ne
  have imp (U V : Finset α) (hu : U ∈ vertices F i y M) (hv : V ∈ vertices F i y M)
      (p : V ≠ U) (s : (records F i y M).Shatters {U,V}) : ¬ U ⊆ V := by
    intro uv
    obtain ⟨Z,hz,eq⟩ := s.exists_inter_eq_singleton (mem_insert_self ..)
    obtain ⟨A,_,rfl⟩ := mem_image.mp hz
    have u : U ∈ sig (vertices F i y M) A := (mem_inter.mp
      (eq.symm ▸ mem_singleton_self U : U ∈ ({U,V} : Finset (Finset α)) ∩ _)).2
    have v : V ∈ sig (vertices F i y M) A := mem_filter.mpr ⟨hv,(mem_filter.mp u).2.trans uv⟩
    exact p (mem_singleton.mp (eq ▸ mem_inter.mpr
      ⟨mem_insert_of_mem (mem_singleton_self V),v⟩))
  exact ⟨imp B C (good_mem.mp hb).1 hc ne h,
    imp C B hc (good_mem.mp hb).1 ne.symm (ShatteredPairs.swap h)⟩

lemma shared (hb : B ∈ active F i y M) (hc : C ∈ vertices F i y M)
    (ne : C ≠ B) : ∃ A ∈ bases F i, A ⊆ B ∧ A ⊆ C := by
  have h := (good_mem.mp hb).2 C hc ne
  obtain ⟨Z,hz,sub⟩ := h.exists_superset
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hz
  exact ⟨A,(missing.mp ha).1,(mem_filter.mp (sub (mem_insert_self ..))).2,
    (mem_filter.mp (sub (mem_insert_of_mem (mem_singleton_self C)))).2⟩

structure Data (F : Finset (Finset α)) (i y : α) (D : ℕ) (M : Finset α) : Prop where
  hc : Joined F
  size : #F = 2*D+1
  cap : ∀ x, degree F x ≤ D
  ti : i ≠ y
  dy : degree F y = D
  maxY : MaximalCol F y
  apart : Apart F i y
  top : ∀ X ∈ without F i, X ⊆ M
  pm : M ∈ bases F i
  ym : y ∈ M
  high : ∀ x, degree (dropCol F i) x ≤ degree (dropCol F i) y
  minG : Smaller (dropCol F i)


variable (h : Data F i y D M)
include h

lemma room : #(bases F i) ≤ D := by
  obtain ⟨e,s⟩ := FiveBottom.upper_rows F i
  rw [e]
  exact (card_le_card s).trans (h.cap i)

lemma top_base (p : A ∈ bases F i) : A ⊆ M := h.top _ (mem_filter.mp p).1

lemma mass : #(records F i y M) + degree (bases F i) y = #(bases F i) := by
  unfold records
  rw [card_image_of_injOn (EdgeSignature.injective h.hc h.apart h.maxY (fun _ t => top_base h t)),
    add_comm]
  exact card_filter_add_card_filter_not (s := bases F i) (fun X => y ∈ X)

omit h in
lemma private_base (hb : B ∈ active F i y M)
    (p : C ∈ bases F i) (yc : y ∈ C) (sub : B ⊆ C ∨ C ⊆ B)
    (out : C ≠ M) : C = B := by
  by_contra n
  have k := separates hb (vert.mpr ⟨out,p,yc⟩) n
  exact sub.elim k.1 k.2

lemma under_base (hb : B ∈ active F i y M) (xm : x ∈ M \ B)
    (q : W ∈ without F i) (xw : x ∉ W) : W ⊆ B := by
  obtain ⟨_,pb,yb⟩ := act hb
  obtain ⟨m,b⟩ := mem_sdiff.mp xm
  have n : W ∪ B ≠ M := fun e => (mem_union.mp (e.symm ▸ m : x ∈ W ∪ B)).elim xw b
  have p := (mem_filter.mp (BasePattern.join h.hc pb q)).1
  have eq := private_base hb p (mem_union_right _ yb) (.inl subset_union_right) n
  exact union_eq_right.mp eq

lemma force (hb : B ∈ active F i y M) (hx : X ∈ band (dropCol F i) y M B)
    (zb : z ∈ B) (pa : A ∈ bases F i) (za : z ∉ A) : z ∈ X := by
  obtain ⟨g,yx,x,xm,out⟩ := band_iff.mp hx
  obtain ⟨W,q,yw,wx⟩ := below h.apart g yx
  have wb := under_base h hb xm q (fun t => out (wx t))
  by_contra miss
  let C := W ∪ A
  have pc : C ∈ bases F i := (mem_filter.mp (BasePattern.join h.hc pa q)).1
  have zc : z ∉ C := fun t => (mem_union.mp t).elim (fun v => miss (wx v)) za
  have ne : C ≠ B := fun e => zc (e.symm ▸ zb)
  have nc : C ≠ M := fun e => zc (e.symm ▸ top_base h (act hb).2.1 zb)
  have cv : C ∈ vertices F i y M := vert.mpr ⟨nc,pc,mem_union_left _ yw⟩
  obtain ⟨U,pu,ub,uc⟩ := shared hb cv ne
  have p := (mem_filter.mp (BasePattern.join h.hc pu q)).1
  have u : W ∪ U ⊆ B := union_subset wb ub
  have n : W ∪ U ≠ M := fun e => (act hb).1
    (Subset.antisymm (top_base h (act hb).2.1) (e ▸ u))
  have eq := private_base hb p (mem_union_left _ yw) (.inr u) n
  exact (separates hb cv ne).1 (eq ▸ union_subset (show W ⊆ C from subset_union_left) uc)

theorem disjoint_bands :
    (↑(active F i y M) : Set (Finset α)).PairwiseDisjoint (band (dropCol F i) y M) := by
  apply pairwiseDisjoint_iff.mpr
  intro B hb C hc p
  obtain ⟨X,hx⟩ := p
  obtain ⟨a,b⟩ := mem_inter.mp hx
  obtain ⟨_,_,x,xc,xx⟩ := band_iff.mp b
  by_contra n
  have notsub := (separates hb (good_mem.mp hc).1 (Ne.symm n)).1
  have xb : x ∈ B := by_contra fun o =>
    notsub (under_base h hc xc (mem_filter.mp (act hb).2.1).1 o)
  exact xx (force h hb a xb (act hc).2.1 (mem_sdiff.mp xc).2)

theorem missing_count (hb : B ∈ active F i y M) (xb : x ∈ M \ B) :
    #(without (bases F i) x) ≤ 1 + #{Z ∈ records F i y M | B ∈ Z} := by
  let P := bases F i
  let S := (without P x).erase B
  have sub : S ⊆ without P y := by
    intro A ha
    obtain ⟨ne,ha⟩ := mem_erase.mp ha
    obtain ⟨p,n⟩ := missing.mp ha
    have inside := under_base h hb xb (mem_filter.mp p).1 n
    have out : A ≠ M := fun e => n (e.symm ▸ (mem_sdiff.mp xb).1)
    exact missing.mpr ⟨p,fun ya => ne (private_base hb p ya (.inr inside) out)⟩
  have maps : Set.MapsTo (sig (vertices F i y M)) ↑S ↑{Z ∈ records F i y M | B ∈ Z} := by
    intro A ha
    obtain ⟨p,n⟩ := missing.mp (mem_erase.mp ha).2
    exact mem_filter.mpr ⟨mem_image_of_mem _ (sub ha),
      mem_filter.mpr ⟨(good_mem.mp hb).1,under_base h hb xb (mem_filter.mp p).1 n⟩⟩
  have inj := EdgeSignature.injective h.hc h.apart h.maxY (fun _ t => top_base h t)
  have cnt := card_le_card_of_injOn _ maps (inj.mono (coe_subset.mpr sub))
  have e : #S = #(without (bases F i) x)-1 := card_erase_of_mem
    (missing.mpr ⟨(act hb).2.1,(mem_sdiff.mp xb).2⟩)
  omega

lemma degree_cost (hb : B ∈ active F i y M) (xb : x ∈ M \ B) :
    degree (dropCol F i) x + budget F i y M B ≤ degree (dropCol F i) y := by
  have nx : x ≠ i := fun e => (both.mp h.pm).1.2 (e ▸ (mem_sdiff.mp xb).1)
  have px : degree (bases F i) x + #(without (bases F i) x) = #(bases F i) :=
    card_filter_add_card_filter_not (s := bases F i) (fun X => x ∈ X)
  have sum := mass h
  have left := SixEdges.loss F nx
  have right := SixEdges.loss F h.ti.symm
  have price := missing_count h hb xb
  have cnt := card_filter_add_card_filter_not (s := records F i y M) (fun Z => B ∈ Z)
  have upper := h.cap x
  have mx := h.high x
  have dy := h.dy
  unfold budget
  omega

theorem enough_rows (hb : B ∈ active F i y M) :
    budget F i y M B ≤ #(band (dropCol F i) y M B) := by
  obtain ⟨ne,p,_⟩ := act hb
  have ns : ¬ M ⊆ B := fun t => ne (Subset.antisymm (top_base h p) t)
  obtain ⟨x,xm,xb⟩ := not_subset.mp ns
  have m := mem_sdiff.mpr ⟨xm,xb⟩
  have sub : Marked (dropCol F i) y ⊆ Marked (dropCol F i) x ∪ band (dropCol F i) y M B := by
    intro X hx
    obtain ⟨g,yx⟩ := mem_filter.mp hx
    by_cases a : x ∈ X
    · exact mem_union_left _ (mem_filter.mpr ⟨g,a⟩)
    exact mem_union_right _ (band_iff.mpr ⟨g,yx,x,m,a⟩)
  have s := (card_le_card sub).trans (card_union_le ..)
  change degree (dropCol F i) y ≤ degree (dropCol F i) x + _ at s
  have := degree_cost h hb m
  omega

theorem exterior {z : α} (outside : z ∉ M) :
    degree (dropCol F i) z + #(bases F i) ≤ D := by
  by_cases e : z = i
  · subst z
    have no : {X ∈ dropCol F i | i ∈ X} = ∅ := by
      ext X
      simp only [mem_filter,notMem_empty,iff_false]
      rintro ⟨g,t⟩
      obtain ⟨A,_,rfl⟩ := mem_image.mp g
      exact notMem_erase _ _ t
    unfold degree
    rw [no,card_empty,zero_add]
    exact room h
  let H := (bases F i).image (insert i)
  obtain ⟨cnt,sub⟩ := FiveBottom.upper_rows F i
  have inR : {X ∈ F | z ∈ X} ⊆ {X ∈ F | i ∈ X} \ H := by
    intro X hx
    obtain ⟨fx,zx⟩ := mem_filter.mp hx
    have ix : i ∈ X := by_contra fun oi => outside (h.top _ (missing.mpr ⟨fx,oi⟩) zx)
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨fx,ix⟩,fun t => ?_⟩
    obtain ⟨A,ha,rfl⟩ := mem_image.mp t
    exact outside (top_base h ha ((mem_insert.mp zx).resolve_left e))
  have lim := card_le_card inR
  have n : #({X ∈ F | i ∈ X} \ H) + #H = degree F i := card_sdiff_add_card_eq_card sub
  change degree F z ≤ _ at lim
  change #(bases F i) = #H at cnt
  have := h.cap i
  have := SixEdges.loss F e
  omega

theorem hit (hb : B ∈ active F i y M) (hx : X ∈ band (dropCol F i) y M B)
    (miss : z ∉ X) (cost : D - #(bases F i) + degree (bases F i) y < degree (dropCol F i) z) :
    z ∈ M \ B := by
  have zm : z ∈ M := by_contra fun o => by have := exterior h o; omega
  have ne : z ≠ i := fun e => (both.mp h.pm).1.2 (e ▸ zm)
  by_contra no
  have zb : z ∈ B := by_contra fun t => no (mem_sdiff.mpr ⟨zm,t⟩)
  have all (A) (p : A ∈ bases F i) : z ∈ A :=
    by_contra fun t => miss (force h hb hx zb p t)
  have q : degree (bases F i) z = #(bases F i) := by
    unfold degree
    rw [filter_true_of_mem all]
  have := SixEdges.loss F ne
  have := h.cap z
  omega

theorem insufficient (small : 2 * degree (bases F i) y < #(bases F i)) :
    degree (bases F i) y + ∑ B ∈ active F i y M, budget F i y M B <
      #(records F i y M) := by
  let P := bases F i
  let d := D - #P + degree P y
  let s := #P - 2*degree P y
  let G := dropCol F i
  have loss : degree G y + degree P y = D := (SixEdges.loss F h.ti.symm).trans h.dy
  have num : #G + #P = 2*D+1 := (SixEdges.count F i).trans h.size
  have r : #P ≤ D := room h
  have pos : 0 < degree P y := card_pos.mpr ⟨M,mem_filter.mpr ⟨h.pm,h.ym⟩⟩
  change 2*degree P y < #P at small
  have ds : d+s = degree G y := by unfold d s; omega
  have cnt : #G = 2*d+s+1 := by unfold d s; omega
  have bound : (∑ B ∈ active F i y M, budget F i y M B) < s := by
    apply DeletionLists.obstruction (SixEdges.closed h.hc i) h.minG cnt
      (by unfold d; omega) (by unfold s; omega) (fun _ _ => down _ y _ _) (disjoint_bands h)
      (fun _ hb => enough_rows h hb)
    · rw [ds]
      exact h.high
    intro B hb X hx x miss cost
    have xb := hit h hb hx miss cost
    refine ⟨(degree_cost h hb xb).trans ds.ge,?_⟩
    intro Y hy out
    obtain ⟨C,_,t⟩ := mem_biUnion.mp hy
    obtain ⟨gy,yy,_⟩ := band_iff.mp t
    exact band_iff.mpr ⟨gy,yy,x,xb,out⟩
  have eq : #(records F i y M) + degree P y = #P := mass h
  unfold s at bound
  change degree P y + _ < _
  omega

lemma dimensions : #(vertices F i y M) + 1 = degree (bases F i) y := by
  have m : M ∈ Marked (bases F i) y := mem_filter.mpr ⟨h.pm,h.ym⟩
  have a := card_pos.mpr ⟨M,m⟩
  unfold vertices proper
  rw [card_erase_of_mem m]
  change _ = #(Marked (bases F i) y)
  omega

theorem few_good (small : 2*degree (bases F i) y < #(bases F i))
    (high : 2^#(vertices F i y M) < 2*#(records F i y M)) :
    #(active F i y M) ≤ 1 := by
  by_contra! two
  have ub := ShatteredPairs.enough (space F i y M) high two
  rw [dimensions h] at ub
  exact (insufficient h small).not_ge ub

/-- Half the trivial cube capacity, up to two further records. -/
theorem half (small : 2 * degree (bases F i) y < #(bases F i)) :
    2 * #(bases F i) ≤ 2 * degree (bases F i) y + 2^(degree (bases F i) y - 1) + 4 := by
  have ub : 2*#(records F i y M) ≤ 2^#(vertices F i y M)+4 := by
    by_contra! more
    have t := ShatteredPairs.many_good (space F i y M) more
    have gap := few_good h small (by omega)
    exact (by decide : ¬ (2:ℕ) ≤ 1) (t.trans gap)
  have n := dimensions h
  have e : degree (bases F i) y - 1 = #(vertices F i y M) := by omega
  rw [e]
  have := mass h
  omega

/-- On a cube of at most three positions, fewer than two good points
cannot support more than half the cube plus a single extra pattern
under the deletion obstruction. -/
lemma tiny (small : 2*degree (bases F i) y < #(bases F i))
    (high : 2^#(vertices F i y M) < 2*#(records F i y M))
    (dim : #(vertices F i y M) ≤ 3) : active F i y M = ∅ := by
  by_contra bad
  let V := vertices F i y M
  let T := records F i y M
  let K := good T V
  let W := V \ K
  have pos : 0 < #K := card_pos.mpr (ne_empty_iff_nonempty.mp bad)
  have ub : #K ≤ 1 := few_good h small high
  have n : #K = 1 := by omega
  have eq : #W + #K = #V := card_sdiff_add_card_eq_card (show K ⊆ V from filter_subset _ _)
  change #V ≤ 3 at dim
  have w : #W ≤ 2 := by omega
  have price : #(traces T W) ≤ #V := by
    have a : 2*#(traces T W) ≤ 2^#W+2 := exterior_cap T V
    have p := card_le_card (FiveBottom.trace_space T W)
    rw [card_powerset] at p
    have choices : #W = 0 ∨ #W = 1 ∨ #W = 2 := by omega
    rcases choices with t|t|t <;> rw [t] at p a <;> norm_num at p a <;> omega
  obtain ⟨B,b⟩ := card_eq_one.mp n
  have cap : #{X ∈ T | B ∈ X} ≤ #V := by
    refine le_trans ?_ price
    have sub : {X ∈ T | B ∈ X} ⊆ {X ∈ T | K \ X = ∅} := by
      intro X hx
      obtain ⟨tx,bx⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨tx,sdiff_eq_empty_iff_subset.mpr (by rw [b];exact singleton_subset_iff.mpr bx)⟩
    exact (card_le_card sub).trans (fixed (space F i y M) K ∅)
  have less := insufficient h small
  change degree (bases F i) y + ∑ A ∈ K, budget F i y M A < #T at less
  rw [b,sum_singleton,← dimensions h] at less
  change #V + 1 + (#{X ∈ T | B ∉ X} - 1) < #T at less
  have := card_filter_add_card_filter_not (s := T) (fun X => B ∈ X)
  omega

lemma small_bound (small : 2*degree (bases F i) y < #(bases F i))
    (dim : #(vertices F i y M) ≤ 3) :
    2*#(records F i y M) ≤ 2^#(vertices F i y M)+2 := by
  by_cases high : 2^#(vertices F i y M) < 2*#(records F i y M)
  · have u := product_bound (space F i y M) (active F i y M)
    have v := exterior_cap (records F i y M) (vertices F i y M)
    unfold active at *
    have ne := tiny h small high dim
    unfold active at ne
    rw [ne,card_empty,pow_zero,one_mul,sdiff_empty] at u
    rw [ne,sdiff_empty] at v
    omega
  omega

theorem four_and_nine (small : 2*degree (bases F i) y < #(bases F i))
    (five : 5 ≤ #(bases F i)) :
    4 ≤ degree (bases F i) y ∧ 9 ≤ #(bases F i) ∧
      (degree (bases F i) y = 4 → #(bases F i) = 9 ∧ active F i y M = ∅) := by
  have j := dimensions h
  have k := mass h
  have a := EdgeSignature.three_bases h.hc h.apart h.maxY h.ti five
  have low : 4 ≤ degree (bases F i) y := by
    by_contra! nt
    have e : #(vertices F i y M) = 2 := by omega
    have q := small_bound h small (by omega)
    rw [e] at q
    norm_num at q
    omega
  refine ⟨low,by omega,fun f => ?_⟩
  have e : #(vertices F i y M) = 3 := by omega
  have q := small_bound h small e.le
  rw [e] at q
  norm_num at q
  refine ⟨by omega,tiny h small ?_ e.le⟩
  rw [e]
  norm_num
  omega

end Frankl.SignatureBands
