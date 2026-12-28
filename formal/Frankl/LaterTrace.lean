module

public import Frankl.TraceReduction

/-!
# Filling a second missing trace at a larger exterior base
-/
@[expose] public section
namespace Frankl.LaterTrace
open Finset LocalWeights WeakBias BasePattern JointRow TwoMarks EdgeSignature TraceReduction

variable {α : Type*} [DecidableEq α] {F G H K : Finset (Finset α)}
  {X Y U V T W : Finset α} {a b c i j k x : α}


/-- The old family may be supplemented with the bare row U at no other base. -/
structure Place (G : Finset (Finset α)) (T U : Finset α) : Prop where
  fresh : U ∈ TwoMarks.extra G U
  dis : Disjoint U T
  loc : ∀ X ∈ TwoMarks.extra G U, X \ T = U ∧ ¬ T ⊆ X
  upper : ∀ X ∈ fill G U, U ⊆ X → X \ T ∈ fill G U

theorem start (hc : Joined G) (ep : ∅ ∈ G) (hw : W ∈ G) (absent : W \ T ∉ G) :
    ∃ U, Place G T U := by
  let P := G.filter (fun X => X \ T ∉ G)
  obtain ⟨B,hb,big⟩ := exists_max_image P (fun X => #(X \ T))
    ⟨W,mem_filter.mpr ⟨hw,absent⟩⟩
  obtain ⟨gb,miss⟩ := mem_filter.mp hb
  let U := B \ T
  have d : Disjoint U T := disjoint_sdiff_self_left
  have u : U ∈ TwoMarks.extra G U :=
    mem_sdiff.mpr ⟨mem_union_right _ (mem_image.mpr ⟨∅,ep,union_empty U⟩),miss⟩
  have eq (X) (gx : X ∈ G) (no : X \ T ∉ G) (sub : U ⊆ X) : X \ T = U := by
    refine (eq_of_subset_of_card_le ?_ (big X (mem_filter.mpr ⟨gx,no⟩))).symm
    exact fun x h => mem_sdiff.mpr ⟨sub h,(mem_sdiff.mp h).2⟩
  have loc (X) (hx : X ∈ TwoMarks.extra G U) : X \ T = U ∧ ¬T ⊆ X := by
    obtain ⟨m,o⟩ := mem_sdiff.mp hx
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp ((mem_union.mp m).resolve_left o)
    have e : (B ∪ Y) \ T ∪ Y = U ∪ Y := by
      rw [union_sdiff_distrib,union_assoc,union_eq_right.mpr sdiff_subset]
    have no : (B ∪ Y) \ T ∉ G := fun a => o (e ▸ hc _ a _ hy)
    have ext := eq _ (hc _ gb _ hy) no (sdiff_subset.trans subset_union_left)
    constructor
    · have us : U \ T = U := by ext; simp [U]
      rw [union_sdiff_distrib,us]
      exact (union_sdiff_distrib ..).symm.trans ext
    intro all
    have bs : B ⊆ U ∪ Y := by
      intro x h
      by_cases xt : x ∈ T
      · exact all xt
      exact mem_union_left _ (mem_sdiff.mpr ⟨h,xt⟩)
    have same : B ∪ Y = U ∪ Y := Subset.antisymm (union_subset bs subset_union_right)
      (union_subset (sdiff_subset.trans subset_union_left) subset_union_right)
    exact o (same ▸ hc _ gb _ hy)
  refine ⟨U,u,d,loc,fun X hx incl => ?_⟩
  by_cases f : X \ T ∈ G
  · exact TwoMarks.sub G U f
  have e : X \ T = U := by
    by_cases h : X ∈ G
    · exact eq _ h f incl
    exact (loc _ (mem_sdiff.mpr ⟨hx,h⟩)).1
  rw [e]
  exact (mem_sdiff.mp u).1

/-- Add a trace S over a maximal occupied exterior base V missing it,
    with U contained in V. All new rows have bare part V. -/
theorem later (hc : Joined H) (ep : ∅ ∈ H)
    (upper : ∀ X ∈ H, U ⊆ X → X \ T ∈ H)
    (u : U ∈ H) (d : Disjoint U T)
    (s : W ⊆ T) (no : W ∪ U ∉ H) :
    ∃ V ∈ H, U ⊆ V ∧ Disjoint V T ∧
      W ∪ V ∈ TwoMarks.extra H (W ∪ V) ∧
        ∀ X ∈ TwoMarks.extra H (W ∪ V), X \ T = V ∧ W ⊆ X := by
  let P := H.filter (fun X => U ⊆ X ∧ W ∪ (X \ T) ∉ H)
  have ud : U \ T = U := sdiff_eq_self_of_disjoint d
  have pu : U ∈ P := mem_filter.mpr ⟨u,Subset.refl _,by rwa [ud]⟩
  obtain ⟨Y,hy,big⟩ := exists_max_image P (fun X => #(X \ T)) ⟨U,pu⟩
  obtain ⟨fy,uy,miss⟩ := mem_filter.mp hy
  let V := Y \ T
  have dv : Disjoint V T := disjoint_sdiff_self_left
  have uv : U ⊆ V := fun x h => mem_sdiff.mpr ⟨uy h,fun t => disjoint_left.mp d h t⟩
  have v : V ∈ H := upper _ fy uy
  refine ⟨V,v,uv,dv,mem_sdiff.mpr ⟨mem_union_right _
    (mem_image.mpr ⟨∅,ep,union_empty _⟩),miss⟩,fun X hx => ?_⟩
  obtain ⟨m,o⟩ := mem_sdiff.mp hx
  obtain ⟨Z,hz,rfl⟩ := mem_image.mp ((mem_union.mp m).resolve_left o)
  have f := hc _ v _ hz
  have miss' : W ∪ ((V ∪ Z) \ T) ∉ H := by
    intro h
    have e : (W ∪ ((V ∪ Z) \ T)) ∪ (V ∪ Z) = W ∪ V ∪ Z := by
      rw [union_assoc,union_eq_right.mpr sdiff_subset,union_assoc]
    exact o (e ▸ hc _ h _ f)
  have ge : V ⊆ (V ∪ Z) \ T :=
    fun _ h => mem_sdiff.mpr ⟨mem_union_left _ h, (mem_sdiff.mp h).2⟩
  have eq : V = (V ∪ Z) \ T := eq_of_subset_of_card_le ge
    (big _ (mem_filter.mpr ⟨f,uv.trans subset_union_left,miss'⟩))
  refine ⟨?_,subset_union_left.trans subset_union_left⟩
  rw [union_assoc,union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr s,empty_union,← eq]


/-- Once ac and abc are present over U, only c and bc can be new.
    If bc is already present, only c can be new. -/
lemma restricted (hc : Joined H) (ep : ∅ ∈ H)
    (upper : ∀ X ∈ H, U ⊆ X → X \ {a,b,c} ∈ H)
    (u : U ∈ H) (d : Disjoint U ({a,b,c} : Finset α))
    (no : insert c U ∉ H)
    (ac : insert a (insert c U) ∈ H) (abc : insert a (insert b (insert c U)) ∈ H)
    (bc : b ≠ c) :
    ∃ S, (let E := TwoMarks.extra H S
          1 ≤ #E ∧ #E ≤ 2 ∧ (insert b (insert c U) ∈ H → #E = 1) ∧
          degree E a = 0 ∧ degree E b + 1 ≤ #E ∧ degree E c = #E) := by
  obtain ⟨V,v,uv,dv,s,m⟩ := later hc ep upper u d
    (show ({c} : Finset α) ⊆ {a,b,c} from singleton_subset_iff.mpr (by simp))
    (by rwa [singleton_union])
  rw [singleton_union] at s m
  let S := insert c V
  let E := TwoMarks.extra H S
  have source : S ∈ E := s
  have low : 1 ≤ #E := card_pos.mpr ⟨S,source⟩
  have miss : S ∈ E ∧ b ∉ S := ⟨source,by
    have bv : b ∉ V := fun h => disjoint_left.mp dv h (by simp)
    simp [S,bc,bv]⟩
  have c_all (X) (hx : X ∈ E) : c ∈ X :=
    singleton_subset_iff.mp (m _ hx).2
  have up (X) (hx : X ∈ E) : U ⊆ X :=
    uv.trans (by rw [←(m _ hx).1]; exact sdiff_subset)
  have parts (X) (hx : X ∈ E) :
      V ⊆ X ∧ ∀ x ∈ X, x ∈ V ∨ x = a ∨ x = b ∨ x = c := by
    have e := (m _ hx).1
    constructor
    · rw [← e]; exact sdiff_subset
    intro x t
    by_cases k : x ∈ ({a,b,c} : Finset α)
    · exact .inr (by simpa only [mem_insert,mem_singleton] using k)
    exact .inl (e ▸ mem_sdiff.mpr ⟨t,k⟩)
  have na (X) (hx : X ∈ E) : a ∉ X := by
    intro w
    obtain ⟨l,f⟩ := parts X hx
    have p := up X hx
    have r := c_all X hx
    have o := (mem_sdiff.mp hx).2
    by_cases z : b ∈ X
    · apply o
      have eq : insert a (insert b (insert c U)) ∪ V = X := by
        ext y
        have t := f y
        have n : y ∈ U → y ∈ X := fun e => p e
        have w' : y ∈ V → y ∈ X := fun e => l e
        simp only [mem_union,mem_insert]
        grind only
      exact eq ▸ hc _ abc _ v
    apply o
    have eq : insert a (insert c U) ∪ V = X := by
      ext y
      have t := f y
      have n : y ∈ U → y ∈ X := fun e => p e
      have w' : y ∈ V → y ∈ X := fun e => l e
      simp only [mem_union,mem_insert]
      grind only
    exact eq ▸ hc _ ac _ v
  have pair (X) (hx : X ∈ E) : X = S ∨ X = insert b S := by
    obtain ⟨l,f⟩ := parts X hx
    have r := c_all X hx
    have o := na X hx
    have p := up X hx
    by_cases z : b ∈ X
    · right
      ext y
      have t := f y
      have n : y ∈ U → y ∈ X := fun e => p e
      have w' : y ∈ V → y ∈ X := fun e => l e
      simp only [S,mem_insert]
      grind only
    left
    ext y
    have t := f y
    have w' : y ∈ V → y ∈ X := fun e => l e
    simp only [S,mem_insert]
    grind
  have e1 : E ⊆ {S,insert b S} := by
    intro X hx
    simpa only [mem_insert,mem_singleton] using pair X hx
  have e2 : #E ≤ 2 := (card_le_card e1).trans (by
    rw [card_insert_of_notMem (by
      simp only [mem_singleton]
      exact fun h => miss.2 (by rw [h]; exact mem_insert_self ..)),card_singleton])
  refine ⟨S,low,e2,fun old => ?_,?_,?_,?_⟩
  · have g : insert b S ∈ H := by
      have e : insert b (insert c U) ∪ V = insert b S := by
        simp only [insert_union,union_eq_right.mpr uv,S]
      exact e ▸ hc _ old _ v
    have sub : E ⊆ {S} := by
      intro X hx
      refine mem_singleton.mpr ((pair X hx).resolve_right (fun e => ?_))
      exact (mem_sdiff.mp hx).2 (e.symm ▸ g)
    have bnd := card_le_card sub
    rw [card_singleton] at bnd
    change #E = 1
    omega
  · apply Nat.eq_zero_of_not_pos
    intro t
    obtain ⟨X,hx⟩ := card_pos.mp t
    exact na X (mem_filter.mp hx).1 (mem_filter.mp hx).2
  · have p : #{X ∈ E | b ∈ X} + #(without E b) = #E :=
      card_filter_add_card_filter_not (s := E) (fun X => b ∈ X)
    have l := card_pos.mpr ⟨S,missing.mpr miss⟩
    change #{X ∈ E | b ∈ X} + 1 ≤ #E
    omega
  · exact congrArg card (filter_true_of_mem c_all)


/-- The two large masks are completed within seven additions, including
    a possible final addition for one remaining mark. -/
theorem second {n : ℕ} (hc : Joined H) (ep : ∅ ∈ H)
    (upper : ∀ X ∈ H, U ⊆ X → X \ {a,b,c} ∈ H)
    (u : U ∈ H) (d : Disjoint U ({a,b,c} : Finset α))
    (no : insert c U ∉ H)
    (ac : insert a (insert c U) ∈ H) (abc : insert a (insert b (insert c U)) ∈ H)
    (ne : b ≠ c) (large : n = 6 → insert b (insert c U) ∈ H)
    (size : 10 ≤ #G) (cnt : #H = #G + n) (range : n = 5 ∨ n = 6)
    (ha : (n : ℤ) - 6 ≤ gap H a) (hb : 6 - (n : ℤ) ≤ gap H b)
    (hz : 8 - (n : ℤ) ≤ gap H c)
    (out : ∀ x, x ≠ a → x ≠ b → x ≠ c → 8 - (n : ℤ) ≤ gap H x) :
    Result G 7 := by
  obtain ⟨S,l,h,one,da,db,_⟩ := restricted hc ep upper u d no ac abc ne
  let E := TwoMarks.extra H S
  let J := fill H S
  have m : n + #E ≤ 7 := by
    change #E ≤ 2 at h
    rcases range with r|r
    · omega
    have p : #E = 1 := one (large r)
    omega
  have e : #E + #H = #J := (gain H S).1
  have x : (n : ℤ) - 6 + #E ≤ gap J a := by
    change degree E a = 0 at da
    have t : gap J a = gap H a + gap E a := filled H S a
    have k : gap E a = #E := by simp only [gap,da,Nat.cast_zero,mul_zero,sub_zero]
    omega
  have y : 8 - (n : ℤ) - #E ≤ gap J b := by
    change degree E b + 1 ≤ #E at db
    have t : gap J b = gap H b + gap E b := filled H S b
    have k : 2 - (#E : ℤ) ≤ gap E b := by unfold gap; omega
    omega
  have z : 8 - (n : ℤ) - #E ≤ gap J c := by
    have p : gap H c - #E ≤ gap J c := loss H S c
    omega
  refine finish (TwoMarks.closed hc S) (TwoMarks.sub H S ep)
    (show 5 ≤ #J by omega) x y z (r := 7-(n : ℤ)-#E) ?_ ?_ ?_
  · intro w wa wb wc
    have p : gap H w - #E ≤ gap J w := loss H S w
    have := out _ wa wb wc
    change 7 - (n : ℤ) - #E + 1 ≤ gap J w
    omega
  · change (#J : ℤ) + _ ≤ ((_ : ℕ) : ℤ)
    omega
  change 1 ≤ #E at l
  unfold Ready
  omega

end Frankl.LaterTrace
