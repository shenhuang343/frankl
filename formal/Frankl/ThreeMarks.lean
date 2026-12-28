module

public import Frankl.PairCuts
public import Frankl.BareThree

/-!
# A degree gap of four for completion with three marks
-/
@[expose] public section
namespace Frankl.ThreeMarks
open Finset LocalWeights WeakBias BasePattern JointRow TwoMarks EdgeSignature TraceReduction LaterTrace TraceAccounting PairCuts

variable {α : Type*} [DecidableEq α] {F G H K : Finset (Finset α)}
  {X Y U V T W : Finset α} {a b c i j k x : α}


lemma change_order {u v w p q r : ℤ} (d : Chart G U i j k u v w p q r)
    (hc : Joined G) (ep : ∅ ∈ G) (size : 10 ≤ #G) (cap : ∀ t, 0 ≤ gap G t)
    (out : ∀ t, t ∉ T → 8 ≤ gap G t)
    (e : ({i,j,k} : Finset α) = T) (m : exception u v w p q) :
    Result G 7 :=
  big d hc ep size cap (by rwa [e]) m.1 m.2.1 m.2.2.1 m.2.2.2.1 m.2.2.2.2

theorem missing_case {u v w p q r : ℤ} (d : Chart G U a b c u v w p q r)
    (hc : Joined G) (ep : ∅ ∈ G) (size : 10 ≤ #G) (cap : ∀ t, 0 ≤ gap G t)
    (out : ∀ t, t ∉ ({a,b,c} : Finset α) → 8 ≤ gap G t) :
    Result G 7 := by
  have d₂ := swap_first d
  have d₃ := swap_last d
  have d₄ := swap_first d₃
  have d₅ := swap_last d₂
  have d₆ := swap_first d₅
  rcases classify (ranges d) with h|⟨x,y,z⟩|h|h|h|h|h|h
  · exact normal d hc ep size cap out h
  · exact triangle hc ep size cap out ((allowed d hc).2 x)
      ((allowed d₃ hc).2 y) ((allowed d₅ hc).2 z)
  · exact change_order d hc ep size cap out rfl h
  · exact change_order d₂ hc ep size cap out (by ext; simp; tauto) h
  · exact change_order d₃ hc ep size cap out (by ext; simp; tauto) h
  · exact change_order d₄ hc ep size cap out (by ext; simp; tauto) h
  · exact change_order d₅ hc ep size cap out (by ext; simp; tauto) h
  exact change_order d₆ hc ep size cap out (by ext; simp; tauto) h

/-- The arbitrary-row form. All three marked deficits may be zero.
    The bound refers to size increase, allowing smaller families as well. -/
theorem complete (hc : Joined G) (ep : ∅ ∈ G) (size : 10 ≤ #G)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : 2*degree G a ≤ #G) (hb : 2*degree G b ≤ #G) (hz : 2*degree G c ≤ #G)
    (ext : ∀ t, t ≠ a → t ≠ b → t ≠ c → 2*degree G t + 8 ≤ #G) :
    ∃ K : Finset (Finset α), Failure K ∧ #K ≤ #G + 7 := by
  have out (t) (xa : t ≠ a) (xb : t ≠ b) (xc : t ≠ c) : 8 ≤ gap G t := by
    have := ext t xa xb xc
    unfold gap
    omega
  have cap (t) : 0 ≤ gap G t := by
    by_cases xa : t = a
    · subst t; unfold gap; omega
    by_cases xb : t = b
    · subst t; unfold gap; omega
    by_cases xc : t = c
    · subst t; unfold gap; omega
    have := out t xa xb xc
    omega
  by_cases all : BareThree.Bare G {a,b,c}
  · exact BareThree.bare_case hc ep size (by simp [ab,ac,bc]) all cap out
  unfold BareThree.Bare at all
  push Not at all
  obtain ⟨W,gw,absent⟩ := all
  obtain ⟨U,u⟩ := start hc ep gw absent
  refine missing_case ⟨ab,ac,bc,u,rfl,rfl,rfl,rfl,rfl,rfl⟩ hc ep size cap ?_
  intro t ht
  simp only [mem_insert,mem_singleton,not_or] at ht
  exact out _ ht.1 ht.2.1 ht.2.2

theorem fourth {m d : ℕ}
    (hc : Joined G) (ep : ∅ ∈ G) (size : 10 ≤ #G)
    (sz : #G = 2*d) (room : #G + 7 ≤ m)
    (min : ∀ K : Finset (Finset α), Failure K → m < #K)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : degree G a ≤ d) (hb : degree G b ≤ d) (hz : degree G c ≤ d) :
    ∃ t, t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ d ≤ degree G t + 3 := by
  by_contra! h
  obtain ⟨K,f,n⟩ := complete hc ep size ab ac bc (by omega) (by omega) (by omega)
    (fun t xa xb xc => by have := h t xa xb xc; omega)
  have := min K f
  omega


open MinimumProjection SixEdges

lemma up_degree {β : Type*} [DecidableEq β] (K : Finset (Finset β)) (e : β ↪ α) (x : β) :
    degree (K.image (map e)) (e x) = degree K x := by
  unfold degree
  rw [filter_image,card_image_of_injective _ (map_injective e)]
  congr 1
  ext R
  simp only [mem_filter,mem_map' e]

/-- Families on a ground obtained by actually removing i cannot be failures
    even in the tie in cardinality. -/
theorem fewer {D : ℕ} (g : Global F D) (i : α)
    (K : Finset (Finset {x : α // x ≠ i})) (bad : Failure K) : #F < #K := by
  let e := Function.Embedding.subtype fun x => x ≠ i
  let H := K.image (map e)
  have sz : #H = #K := card_image_of_injective _ (map_injective e)
  have j : Joined H := by
    intro A ha B hb
    obtain ⟨X,kx,rfl⟩ := mem_image.mp ha
    obtain ⟨Y,ky,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨X ∪ Y,bad.1 _ kx _ ky,map_union ..⟩
  have z : degree H i = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨X,hx⟩ := card_pos.mp h
    obtain ⟨m,t⟩ := mem_filter.mp hx
    obtain ⟨Y,_,rfl⟩ := mem_image.mp m
    obtain ⟨y,_,ey⟩ := mem_map.mp t
    exact y.2 ey
  have n := bad.2.1
  by_contra! small
  have abundant : ∃ x, #H ≤ 2*degree H x := by
    rcases lt_or_eq_of_le (show #H ≤ #F by omega) with l|l
    · exact g.small _ j (by omega) l
    exact g.same _ j l ⟨i,z⟩
  obtain ⟨x,hx⟩ := abundant
  by_cases t : x = i
  · subst x; omega
  let v : {x : α // x ≠ i} := ⟨x,t⟩
  have deg : degree H x = degree K v := up_degree K e v
  have := bad.2.2 v
  omega

theorem restrict (hc : Joined G) (ep : ∅ ∈ G) (no : ∀ X ∈ G, i ∉ X) :
    ∃ H : Finset (Finset {x : α // x ≠ i}), Joined H ∧ ∅ ∈ H ∧ #H = #G ∧
      ∀ x : {x : α // x ≠ i}, degree H x = degree G x.val := by
  let s := fun X : Finset α => X.subtype (fun x => x ≠ i)
  let H := G.image s
  let e := Function.Embedding.subtype fun x => x ≠ i
  have right (X) (hx : X ∈ G) : (s X).map e = X := by
    rw [show (s X).map e = X.filter (· ≠ i) from subtype_map _]
    exact filter_true_of_mem (fun _ hy h => no X hx (h ▸ hy))
  have eq : H.image (map e) = G := by
    refine Subset.antisymm ?_ (fun X hx =>
      mem_image.mpr ⟨s X,mem_image.mpr ⟨X,hx,rfl⟩,right _ hx⟩)
    intro X hx
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp hy
    rwa [right _ hz]
  refine ⟨H,?_,mem_image.mpr ⟨∅,ep,?_⟩,?_,?_⟩
  · intro A ha B hb
    obtain ⟨X,gx,rfl⟩ := mem_image.mp ha
    obtain ⟨Y,gy,rfl⟩ := mem_image.mp hb
    refine mem_image.mpr ⟨X ∪ Y,hc _ gx _ gy,?_⟩
    ext x
    simp only [s,mem_subtype,mem_union]
  · ext x; simp [s]
  · exact (card_image_of_injective H (map_injective e)).symm.trans (congrArg card eq)
  intro x
  rw [← up_degree H e x,eq]
  rfl

/-- The projected family or any union-closed family on the remaining
    coordinates of suitable size, with the cost-seven equality included. -/
theorem on_smaller_ground {D d : ℕ} (g : Global F D)
    (hc : Joined G) (ep : ∅ ∈ G) (no : ∀ X ∈ G, i ∉ X)
    (size : 10 ≤ #G) (sz : #G = 2*d) (room : #G + 7 ≤ #F)
    (ai : a ≠ i) (bi : b ≠ i) (ci : c ≠ i) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : degree G a ≤ d) (hb : degree G b ≤ d) (hz : degree G c ≤ d) :
    ∃ t, t ≠ i ∧ t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ d ≤ degree G t + 3 := by
  obtain ⟨H,h,e,n,l⟩ := restrict hc ep no
  let A : {x : α // x ≠ i} := ⟨a,ai⟩
  let B : {x : α // x ≠ i} := ⟨b,bi⟩
  let C : {x : α // x ≠ i} := ⟨c,ci⟩
  obtain ⟨t,x,y,z,q⟩ := fourth (d := d) (a := A) (b := B) (c := C)
    h e (by omega) (by omega) (by omega : #H + 7 ≤ #F) (fewer g i)
    (fun r => ab (congrArg Subtype.val r)) (fun r => ac (congrArg Subtype.val r))
    (fun r => bc (congrArg Subtype.val r))
    ((l A).le.trans ha) ((l B).le.trans hb) ((l C).le.trans hz)
  rw [l t] at q
  exact ⟨t.val,t.2,fun r => x (Subtype.ext r),fun r => y (Subtype.ext r),
    fun r => z (Subtype.ext r),q⟩


theorem projected {D d : ℕ} (g : Global F D) (ep : ∅ ∈ F) (n : 9 ≤ D)
    (loss : 7 ≤ #(bases F i)) (sz : #(dropCol F i) = 2*d)
    (ai : a ≠ i) (bi : b ≠ i) (ci : c ≠ i) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : degree (dropCol F i) a ≤ d) (hb : degree (dropCol F i) b ≤ d)
    (hz : degree (dropCol F i) c ≤ d) :
    ∃ t, t ≠ i ∧ t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ d ≤ degree (dropCol F i) t + 3 := by
  have eq := SixEdges.count F i
  have size := g.size
  obtain ⟨q,m⟩ := pick_peak g.hc g.size (by omega) g.cap g.small (positive g i)
  have bound := edge_le m
  have em : ∅ ∈ dropCol F i := SixEdges.projected (missing.mpr ⟨ep,notMem_empty _⟩)
  refine on_smaller_ground g (SixEdges.closed g.hc i) em ?_ (by omega) sz (by omega)
    ai bi ci ab ac bc ha hb hz
  intro X hx
  obtain ⟨Y,_,rfl⟩ := mem_image.mp hx
  exact notMem_erase _ _

end Frankl.ThreeMarks
