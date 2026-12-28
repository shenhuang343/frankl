module

public import Frankl.JointRow

/-!
# Completing two marked columns

A special case of Long's trace completion theorem with no singleton
at either mark. At a maximal missing bare base U we add just U and close
under unions. All new rows are then at this same base.
-/
@[expose] public section
namespace Frankl.TwoMarks
open Finset LocalWeights WeakBias BasePattern JointRow

variable {α : Type*} [DecidableEq α] {G K : Finset (Finset α)}
  {X U V T W : Finset α} {y z : α}

def fill (G : Finset (Finset α)) (U : Finset α) :=
  G ∪ G.image (fun X => U ∪ X)

def extra (G : Finset (Finset α)) (U : Finset α) := fill G U \ G

def Failure (G : Finset (Finset α)) := Joined G ∧ 2 ≤ #G ∧ ∀ x, 2*degree G x < #G

lemma sub (G : Finset (Finset α)) (U : Finset α) : G ⊆ fill G U := subset_union_left

theorem closed (hc : Joined G) (U : Finset α) : Joined (fill G U) := by
  intro X hx Y hy
  rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b
  · exact sub G U (hc _ a _ b)
  · obtain ⟨W,hw,rfl⟩ := mem_image.mp b
    exact mem_union_right _ (mem_image.mpr ⟨X ∪ W,hc _ a _ hw,union_left_comm ..⟩)
  · obtain ⟨W,hw,rfl⟩ := mem_image.mp a
    exact mem_union_right _ (mem_image.mpr ⟨W ∪ Y,hc _ hw _ b,(union_assoc ..).symm⟩)
  obtain ⟨W,hw,rfl⟩ := mem_image.mp a
  obtain ⟨V,hv,rfl⟩ := mem_image.mp b
  exact mem_union_right _ (mem_image.mpr ⟨W ∪ V,hc _ hw _ hv,by
    rw [union_union_union_comm U W U V,union_self]⟩)

lemma gain (G : Finset (Finset α)) (U : Finset α) :
    #(extra G U) + #G = #(fill G U) ∧
    ∀ x, degree (extra G U) x + degree G x = degree (fill G U) x :=
  ⟨card_sdiff_add_card_eq_card (sub ..),degree_delete (sub ..)⟩

/-- Any missing projection has a maximal missing projection. -/
theorem local_fill (hc : Joined G) (empty : ∅ ∈ G) (hw : W ∈ G) (absent : W \ T ∉ G) :
    ∃ U, U ∈ extra G U ∧ Disjoint U T ∧
      ∀ X ∈ extra G U, X \ T = U ∧ ¬T ⊆ X := by
  let P := G.filter (fun X => X \ T ∉ G)
  obtain ⟨B,hb,big⟩ := exists_max_image P (fun X => #(X \ T))
    ⟨W,mem_filter.mpr ⟨hw,absent⟩⟩
  obtain ⟨gb,miss⟩ := mem_filter.mp hb
  let U := B \ T
  refine ⟨U,mem_sdiff.mpr ⟨mem_union_right _ (mem_image.mpr
    ⟨∅,empty,union_empty U⟩),miss⟩,disjoint_sdiff_self_left,?_⟩
  intro X hx
  obtain ⟨m,o⟩ := mem_sdiff.mp hx
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp ((mem_union.mp m).resolve_left o)
  have eq : (B ∪ Y) \ T ∪ Y = U ∪ Y := by
    rw [union_sdiff_distrib,union_assoc,union_eq_right.mpr sdiff_subset]
  have notin : (B ∪ Y) \ T ∉ G := fun a => o (eq ▸ hc _ a _ hy)
  have b := big _ (mem_filter.mpr ⟨hc _ gb _ hy,notin⟩)
  have ext : U = (B ∪ Y) \ T :=
    eq_of_subset_of_card_le (sdiff_subset_sdiff subset_union_left (Subset.refl _)) b
  constructor
  · have us : U \ T = U := by ext; simp [U]
    rw [union_sdiff_distrib,us]
    exact (union_sdiff_distrib ..).symm.trans ext.symm
  intro all
  have bs : B ⊆ U ∪ Y := by
    intro x h
    by_cases xt : x ∈ T
    · exact all xt
    exact mem_union_left _ (mem_sdiff.mpr ⟨h,xt⟩)
  have same : B ∪ Y = U ∪ Y := Subset.antisymm (union_subset bs subset_union_right)
    (union_subset (sdiff_subset.trans subset_union_left) subset_union_right)
  exact o (same ▸ hc _ gb _ hy)

lemma missing_erase (empty : ∅ ∈ G) (ns : {y} ∉ G) (half : #G ≤ 2*degree G y) :
    ∃ X ∈ G, y ∈ X ∧ X.erase y ∉ G := by
  by_contra! all
  let S := {X ∈ G | y ∈ X}
  let R := without G y
  have m : ∅ ∈ R := missing.mpr ⟨empty,notMem_empty y⟩
  have f : Set.MapsTo (fun X : Finset α => X.erase y) ↑S ↑(R.erase ∅) := by
    intro X hx
    obtain ⟨gx,yx⟩ := mem_filter.mp hx
    have e : X.erase y ≠ ∅ := fun h => ns (by
      have a := insert_erase yx
      rw [h] at a
      change insert y (∅ : Finset α) ∈ G
      rwa [a])
    exact mem_erase.mpr ⟨e,missing.mpr ⟨all _ gx yx,notMem_erase _ _⟩⟩
  have inj : Set.InjOn (fun X : Finset α => X.erase y) ↑S := by
    intro X hx Y hy eq
    exact (insert_erase (mem_filter.mp hx).2).symm.trans
      ((congrArg (insert y) eq).trans (insert_erase (mem_filter.mp hy).2))
  have b := card_le_card_of_injOn _ f inj
  have eq : degree G y + #R = #G := card_filter_add_card_filter_not (s := G) (fun X => y ∈ X)
  change degree G y ≤ _ at b
  rw [card_erase_of_mem m] at b
  have := card_pos.mpr ⟨∅,m⟩
  omega

lemma deg_bound (G : Finset (Finset α)) (x : α) : degree G x ≤ #G :=
  card_le_card (filter_subset _ _)

lemma deg_mono (h : K ⊆ G) (x : α) : degree K x ≤ degree G x :=
  card_le_card (filter_subset_filter _ h)

theorem one (hc : Joined G) (empty : ∅ ∈ G) (size : 2 ≤ #G)
    (ns : {y} ∉ G) (cap : 2*degree G y ≤ #G)
    (ext : ∀ x, x ≠ y → 2*degree G x + 2 ≤ #G) :
    ∃ K : Finset (Finset α), Failure K ∧ #K ≤ #G + 1 := by
  by_cases a : #G ≤ 2 * degree G y
  · obtain ⟨X,hx,_,miss⟩ := missing_erase empty ns a
    have bare : X \ {y} ∉ G := by simpa only [sdiff_singleton_eq_erase] using miss
    obtain ⟨U,u,dis,loc⟩ := local_fill hc empty hx bare
    have eq : extra G U = {U} := by
      ext W
      rw [mem_singleton]
      constructor
      · intro hw
        obtain ⟨e,notall⟩ := loc _ hw
        have ny : y ∉ W := fun t => notall (singleton_subset_iff.mpr t)
        rwa [sdiff_singleton_eq_erase,erase_eq_of_notMem ny] at e
      exact fun e => e.symm ▸ u
    have n : #(extra G U) = 1 := by rw [eq,card_singleton]
    obtain ⟨cnt,g⟩ := gain G U
    refine ⟨fill G U,⟨closed hc U,by omega,fun x => ?_⟩,by omega⟩
    have q := g x
    by_cases e : x = y
    · subst x
      have no : y ∉ U := fun hy => disjoint_left.mp dis hy (mem_singleton_self y)
      have zero : degree (extra G U) y = 0 := by simp [eq,degree,no]
      omega
    have := ext _ e
    have := deg_bound (extra G U) x
    omega
  refine ⟨G,⟨hc,size,fun x => ?_⟩,by omega⟩
  by_cases e : x = y
  · subst x
    omega
  have := ext x e
  omega

/-- If W has no y-deletion despite the presence of its bare base,
    a smallest z-row below W is a joint generator. -/
theorem remove_joint (hc : Joined G) (hw : W ∈ G) (miss : W.erase y ∉ G)
    (bare : W \ {y,z} ∈ G) : ∃ X ∈ G, y ∈ X ∧ z ∈ X ∧ Joined (G.erase X) := by
  have zw : z ∈ W := by
    by_contra no
    have eq : W \ {y,z} = W.erase y := by
      ext x
      simp only [mem_sdiff,mem_insert,mem_singleton,mem_erase]
      grind
    exact miss (eq ▸ bare)
  let S := G.filter (fun X => X ⊆ W ∧ z ∈ X)
  obtain ⟨X,hx,least⟩ := exists_min_image S card
    ⟨W,mem_filter.mpr ⟨hw,Subset.refl _,zw⟩⟩
  obtain ⟨gx,xw,zx⟩ := mem_filter.mp hx
  have yx : y ∈ X := by
    by_contra no
    have eq : W \ {y,z} ∪ X = W.erase y := by
      ext x
      have h : x ∈ X → x ∈ W := fun t => xw t
      simp only [mem_union,mem_sdiff,mem_insert,mem_singleton,mem_erase]
      grind
    exact miss (eq ▸ hc _ bare X gx)
  have ban (A) (ha : A ∈ G.erase X) (ax : A ⊆ X) (za : z ∈ A) : False :=
    (mem_erase.mp ha).1 (eq_of_subset_of_card_le ax
      (least _ (mem_filter.mpr ⟨(mem_erase.mp ha).2,ax.trans xw,za⟩)))
  refine ⟨X,gx,yx,zx,fun A ha B hb => mem_erase.mpr
    ⟨fun e => ?_,hc _ (mem_erase.mp ha).2 _ (mem_erase.mp hb).2⟩⟩
  exact (mem_union.mp (e.symm ▸ zx : z ∈ A ∪ B)).elim
    (ban _ ha (e ▸ subset_union_left)) (ban _ hb (e ▸ subset_union_right))

lemma drop_one (hx : X ∈ G) {x : α} (m : x ∈ X) : degree (G.erase X) x + 1 = degree G x := by
  have h : X ∈ {Y ∈ G | x ∈ Y} := mem_filter.mpr ⟨hx,m⟩
  unfold degree
  rw [filter_erase,card_erase_of_mem h]
  have := card_pos.mpr ⟨X,h⟩
  omega

lemma patterns (loc : ∀ X ∈ K, X \ {y,z} = U ∧ ¬({y,z} : Finset α) ⊆ X)
    (x : α) (pair : x = y ∨ x = z) (hx : X ∈ K) (xx : x ∈ X) : X = insert x U := by
  obtain ⟨e,b⟩ := loc _ hx
  have no : ¬(y ∈ X ∧ z ∈ X) := fun h =>
    b (insert_subset h.1 (singleton_subset_iff.mpr h.2))
  rw [← e]
  ext t
  simp only [mem_insert,mem_sdiff,mem_singleton]
  grind

theorem two_counts (u : U ∈ K)
    (loc : ∀ X ∈ K, X \ {y,z} = U ∧ ¬({y,z} : Finset α) ⊆ X) :
    1 ≤ #K ∧ #K ≤ 3 ∧ degree K y ≤ 1 ∧ degree K z ≤ 1 ∧
      degree K y + degree K z + 1 ≤ #K := by
  have both (X) (hx : X ∈ K) (a : y ∈ X) (b : z ∈ X) : False :=
    (loc _ hx).2 (insert_subset a (singleton_subset_iff.mpr b))
  have low (x) (p : x = y ∨ x = z) : degree K x ≤ 1 := by
    have sub : {X ∈ K | x ∈ X} ⊆ {insert x U} :=
      fun _ h => mem_singleton.mpr (patterns loc x p (mem_filter.mp h).1 (mem_filter.mp h).2)
    simpa only [degree,card_singleton] using card_le_card sub
  have no (x) (p : x = y ∨ x = z) : x ∉ U := by
    have mem : x ∈ ({y,z} : Finset α) := by simpa using p
    have t := (loc U u).1
    exact fun h => (mem_sdiff.mp (t.symm ▸ h : x ∈ U \ {y,z})).2 mem
  let A := {X ∈ K | y ∈ X}
  let B := {X ∈ K | z ∈ X}
  have dis : Disjoint A B := disjoint_left.mpr fun _ a b =>
    both _ (mem_filter.mp a).1 (mem_filter.mp a).2 (mem_filter.mp b).2
  have out : U ∉ A ∪ B := fun t => (mem_union.mp t).elim
    (fun a => no y (.inl rfl) (mem_filter.mp a).2)
    (fun b => no z (.inr rfl) (mem_filter.mp b).2)
  have eq : K = insert U (A ∪ B) := by
    refine Subset.antisymm ?_ (insert_subset u (union_subset (filter_subset _ _) (filter_subset _ _)))
    intro X hx
    by_cases a : y ∈ X
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hx,a⟩))
    by_cases b : z ∈ X
    · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hx,b⟩))
    have d : X \ {y,z} = X := by
      ext x
      simp only [mem_sdiff,mem_insert,mem_singleton]
      grind
    exact mem_insert.mpr (.inl (d.symm.trans (loc _ hx).1))
  have cnt : #K = degree K y + degree K z + 1 :=
    (congrArg card eq).trans (by rw [card_insert_of_notMem out,card_union_of_disjoint dis]; rfl)
  have := low y (.inl rfl)
  have := low z (.inr rfl)
  omega

theorem two (hc : Joined G) (empty : ∅ ∈ G) (size : 3 ≤ #G)
    (ny : {y} ∉ G) (nz : {z} ∉ G)
    (hy : 2*degree G y = #G) (hz : 2*degree G z = #G)
    (ext : ∀ x, x ≠ y → x ≠ z → 2*degree G x + 4 ≤ #G) :
    ∃ K : Finset (Finset α), Failure K ∧ #K ≤ #G + 3 := by
  obtain ⟨W,hw,_,miss⟩ := missing_erase empty ny hy.ge
  by_cases bare : W \ {y,z} ∈ G
  · obtain ⟨X,hx,yx,zx,ok⟩ := remove_joint hc hw miss bare
    have cnt := card_erase_of_mem hx
    refine ⟨G.erase X,⟨ok,by omega,fun x => ?_⟩,by omega⟩
    by_cases a : x = y
    · subst x
      have := drop_one hx yx
      omega
    by_cases b : x = z
    · subst x
      have := drop_one hx zx
      omega
    have := ext x a b
    have := deg_mono (erase_subset X G) x
    omega
  obtain ⟨U,u,dis,loc⟩ := local_fill hc empty hw bare
  obtain ⟨lo,hi,d,e,f⟩ := two_counts u loc
  obtain ⟨cnt,g⟩ := gain G U
  have a := g y
  have b := g z
  have e0 := sub G U empty
  have no (x) (p : x = y ∨ x = z) (n : {x} ∉ G) : {x} ∉ fill G U := by
    intro m
    have bad := (loc _ (mem_sdiff.mpr ⟨m,n⟩)).1
    have su : ({x} : Finset α) ⊆ {y,z} := singleton_subset_iff.mpr (by simpa using p)
    rw [sdiff_eq_empty_iff_subset.mpr su] at bad
    exact (mem_sdiff.mp u).2 (bad ▸ empty)
  have other (x) (r : x ≠ y) (s : x ≠ z) :
      2*degree (fill G U) x + 4 ≤ #(fill G U) + #(extra G U) := by
    have := ext x r s
    have := g x
    have := deg_bound (extra G U) x
    omega
  by_cases ytop : #(fill G U) ≤ 2*degree (fill G U) y
  · obtain ⟨K,fail,lk⟩ := one (closed hc U) e0 (by omega) (no _ (.inl rfl) ny)
      (by omega) (by
        intro x r
        by_cases s : x = z
        · subst x
          omega
        have := other x r s
        omega)
    exact ⟨K,fail,by omega⟩
  by_cases ztop : #(fill G U) ≤ 2*degree (fill G U) z
  · obtain ⟨K,fail,lk⟩ := one (closed hc U) e0 (by omega) (no _ (.inr rfl) nz)
      (by omega) (by
        intro x s
        by_cases r : x = y
        · subst x
          omega
        have := other x r s
        omega)
    exact ⟨K,fail,by omega⟩
  refine ⟨fill G U,⟨closed hc U,by omega,fun x => ?_⟩,by omega⟩
  by_cases r : x = y
  · subst x
    omega
  by_cases s : x = z
  · subst x
    omega
  have := other x r s
  omega

end Frankl.TwoMarks
