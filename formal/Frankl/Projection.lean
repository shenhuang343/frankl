module

public import Frankl.Harris
public import Frankl.Prefix

/-!
# Projecting generator classes between two sections

A lives on I. The later section B uses a subset of I \ V, where V is the
set of intervening coordinates. The missing coordinate of B is excluded
from its rows. All that is needed of the two sections together is that
intersecting rows in A with the extended rows of B stays in A.
-/

@[expose] public section
namespace Frankl
open Finset

variable {α : Type*} [DecidableEq α]
variable {A B H G : CubeFamily α} {I V X Z y w : Finset α} {k : ℕ}

def Cuts (A B : CubeFamily α) (V : Finset α) : Prop :=
  ∀ X ∈ A, ∀ Z ∈ B, X ∩ (V ∪ Z) ∈ A

def shadowPoints (A : CubeFamily α) :=
  A.biUnion Finset.powerset

theorem mem_shadowPoints : y ∈ shadowPoints A ↔ ∃ X ∈ A, y ⊆ X := by
  simp [shadowPoints]

theorem shadowPoints_ideal (box : ∀ X ∈ A, X ⊆ I) : IsIdeal I (shadowPoints A) := by
  intro x hx
  obtain ⟨t,ht,h⟩ := mem_shadowPoints.mp hx
  exact ⟨h.trans (box t ht),
    fun _ p => mem_shadowPoints.mpr ⟨t,ht,p.trans h⟩⟩

/-- The row generated below cannot project past the row generated above. -/
theorem Cuts.below (cut : Cuts A B V) (hx : X ∈ A) (hz : Z ∈ B)
    (h : y ∈ gens A X) (p : y \ V ⊆ Z) : X \ V ⊆ Z := by
  obtain ⟨sub,least⟩ := mem_gens.mp h
  have cov : y ⊆ V ∪ Z := by
    intro a ha
    by_cases av : a ∈ V
    · exact mem_union_left _ av
    exact mem_union_right _ (p (mem_sdiff.mpr ⟨ha,av⟩))
  have inc := least _ (cut X hx Z hz) (subset_inter sub cov)
  intro a ha
  obtain ⟨ax,av⟩ := mem_sdiff.mp ha
  exact (mem_union.mp (mem_inter.mp (inc ax)).2).resolve_left av

theorem Cuts.project (cut : Cuts A B V) (hx : X ∈ A) (hz : Z ∈ B)
    (h : y ∈ gens A X) (g : y \ V ∈ gens B Z) (hw : w ∈ gens A X) :
    w \ V ∈ gens B Z := by
  obtain ⟨inc,least⟩ := mem_gens.mp g
  have lower (u : Finset α) (mem : u ∈ gens A X) : u \ V ⊆ X \ V :=
    fun _ ha => mem_sdiff.mpr ⟨(mem_gens.mp mem).1 (mem_sdiff.mp ha).1,
      (mem_sdiff.mp ha).2⟩
  exact mem_gens.mpr ⟨(lower w hw).trans (cut.below hx hz h inc), fun W hW sub =>
    least _ hW ((lower y h).trans (cut.below hx hW hw sub))⟩

theorem Cuts.size (cut : Cuts A B V) (hx : X ∈ A) (hz : Z ∈ B)
    (h : y ∈ gens A X) (g : y \ V ∈ gens B Z) :
    #(gens A X) ≤ 2^#V * #(gens B Z) := by
  rw [← card_powerset, ← card_product]
  apply card_le_card_of_injOn (fun u => (u ∩ V, u \ V))
  · intro u hu
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,cut.project hx hz h g hu⟩
  · intro u _ v _ e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    exact (sdiff_union_inter u V).symm.trans
      ((congrArg₂ (· ∪ ·) b a).trans (sdiff_union_inter v V))

/-- Lift a family while freeing V. Coordinates outside both V and
the support of H must be zero. -/
def extendBy (I V : Finset α) (H : CubeFamily α) :=
  I.powerset.filter fun u => u \ V ∈ H

theorem mem_extendBy : y ∈ extendBy I V H ↔ y ⊆ I ∧ y \ V ∈ H := by
  simp only [extendBy,mem_filter,mem_powerset]

theorem extendBy_ideal (h : IsIdeal (I \ V) H) : IsIdeal I (extendBy I V H) := by
  intro u hu
  obtain ⟨ui,e⟩ := mem_extendBy.mp hu
  refine ⟨ui,fun v vu => mem_extendBy.mpr ⟨vu.trans ui,(h _ e).2 _ ?_⟩⟩
  exact fun _ a => mem_sdiff.mpr ⟨vu (mem_sdiff.mp a).1,(mem_sdiff.mp a).2⟩

theorem extendBy_size (hv : V ⊆ I) (h : IsIdeal (I \ V) H) :
    #(extendBy I V H) = 2^#V * #H := by
  rw [← card_powerset, ← card_product]
  symm
  have undo (p : Finset α × Finset α) (hp : p ∈ V.powerset ×ˢ H) :
      (p.1 ∪ p.2) ∩ V = p.1 ∧ (p.1 ∪ p.2) \ V = p.2 := by
    obtain ⟨u,v⟩ := mem_product.mp hp
    have a := mem_powerset.mp u
    have b := (h _ v).1
    constructor <;> ext i <;> simp only [mem_inter,mem_union,mem_sdiff]
    all_goals
      have : i ∈ p.1 → i ∈ V := fun t => a t
      have : i ∈ p.2 → i ∉ V := fun t => (mem_sdiff.mp (b t)).2
      tauto
  apply card_bij (fun p _ => p.1 ∪ p.2)
  · intro p hp
    obtain ⟨u,v⟩ := mem_product.mp hp
    exact mem_extendBy.mpr ⟨union_subset ((mem_powerset.mp u).trans hv)
      ((h _ v).1.trans sdiff_subset), (undo p hp).2.symm ▸ v⟩
  · intro p hp q hq e
    have a := undo p hp
    rw [e] at a
    exact Prod.ext (a.1.symm.trans (undo q hq).1) (a.2.symm.trans (undo q hq).2)
  · intro y hy
    obtain ⟨_,hy'⟩ := mem_extendBy.mp hy
    exact ⟨(y ∩ V,y \ V),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,hy'⟩,
      (union_comm _ _).trans (sdiff_union_inter _ _)⟩

theorem ideal_corr (h : IsIdeal I H) (g : IsIdeal I G) :
    #H * #G ≤ 2^#I * #(H ∩ G) := by
  have a : IsLowerSet (H : Set (Finset α)) :=
    fun _ _ sub hy => (h _ hy).2 _ sub
  have b : IsLowerSet (G : Set (Finset α)) :=
    fun _ _ sub hy => (g _ hy).2 _ sub
  exact a.le_card_inter_finset' b (s:=I) (fun X hx => (h X hx).1) (fun X hx => (g X hx).1)

theorem projected_mass (ha : Closed A) (hb : Closed B)
    (a : ∀ X ∈ A, X ⊆ I) (b : ∀ Z ∈ B, Z ⊆ I \ V) (v : V ⊆ I)
    (cut : Cuts A B V) (k : ℕ) :
    #(shadowPoints A) * (2^#V * #(level B k)) ≤ 2^#I * #(level A (2^#V * k)) := by
  have h := level_ideal hb b k
  rw [← extendBy_size v h]
  refine (ideal_corr (shadowPoints_ideal a) (extendBy_ideal h)).trans
    (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro u hu
  obtain ⟨f,g⟩ := mem_inter.mp hu
  obtain ⟨x,hx,hux⟩ := ha.gen_exists (mem_shadowPoints.mp f)
  obtain ⟨z,hz,sz,huz⟩ := mem_level.mp (mem_extendBy.mp g).2
  exact mem_level.mpr ⟨x,hx,(cut.size hx hz hux huz).trans (Nat.mul_le_mul_left _ sz),hux⟩



/-- Each downset L i consists of queries covered, after ignoring i,
by a row missing i. Only the implication below is used. -/
def Protects (A : CubeFamily α) (V : Finset α) (L : α → CubeFamily α) : Prop :=
  ∀ i ∈ V, ∀ u ∈ L i, ∀ X ∈ A, ∀ w ∈ gens A X, w ⊆ u → i ∉ w → i ∉ X

theorem protects_of_intersection (L : α → CubeFamily α)
    (h : ∀ i ∈ V, ∀ u ∈ L i, ∀ X ∈ A, ∃ W ∈ A, i ∉ W ∧ X ∩ u.erase i ⊆ W) :
    Protects A V L := by
  intro i hi u hu X hx w hw sub miss
  obtain ⟨W,hW,n,c⟩ := h _ hi _ hu _ hx
  have p : w ⊆ u.erase i := by
    intro j hj
    exact mem_erase.mpr ⟨fun e => miss (e ▸ hj),sub hj⟩
  obtain ⟨s,least⟩ := mem_gens.mp hw
  exact fun ix => n (least _ hW ((subset_inter s p).trans c) ix)

variable {L : α → CubeFamily α}

theorem fixed_generators (cut : Cuts A B V) (protect : Protects A V L)
    (hx : X ∈ A) (hz : Z ∈ B) (h : y ∈ gens A X) (g : y \ V ∈ gens B Z)
    (one : #(gens B Z) ≤ 1) (safe : ∀ i ∈ V, y ∈ L i) :
    #(gens A X) ≤ 1 := by
  have xx : X ∈ gens A X := mem_gens.mpr ⟨Subset.rfl,fun _ _ p => p⟩
  have e := card_le_one.mp one _ (cut.project hx hz h g xx) _ g
  have xy : X ⊆ y := by
    intro i ix
    by_cases iv : i ∈ V
    · by_contra n
      exact protect i iv _ (safe _ iv) _ hx y h Subset.rfl n ix
    have t : i ∈ X \ V := mem_sdiff.mpr ⟨ix,iv⟩
    rw [e] at t
    exact (mem_sdiff.mp t).1
  have un (w) (hw : w ∈ gens A X) : w = X := by
    apply Subset.antisymm (mem_gens.mp hw).1
    intro i ix
    by_cases iv : i ∈ V
    · by_contra n
      exact protect i iv _ (safe _ iv) _ hx w hw ((mem_gens.mp hw).1.trans xy) n ix
    have eq := card_le_one.mp one _ (cut.project hx hz h g xx) _ (cut.project hx hz h g hw)
    have t : i ∈ X \ V := mem_sdiff.mpr ⟨ix,iv⟩
    rw [eq] at t
    exact (mem_sdiff.mp t).1
  exact card_le_one.mpr fun u hu v hv => (un u hu).trans (un v hv).symm

def withinAll (H : CubeFamily α) (L : α → CubeFamily α) (V : Finset α) :=
  H.filter fun u => ∀ i ∈ V, u ∈ L i

theorem withinAll_ideal (h : IsIdeal I H) (l : ∀ i ∈ V, IsIdeal I (L i)) :
    IsIdeal I (withinAll H L V) := by
  intro u hu
  obtain ⟨a,f⟩ := mem_filter.mp hu
  exact ⟨(h _ a).1,fun v sub => mem_filter.mpr ⟨(h _ a).2 _ sub,
    fun i hi => (l i hi _ (f i hi)).2 _ sub⟩⟩

theorem withinAll_size (h : IsIdeal I H) (l : ∀ i ∈ V, IsIdeal I (L i))
    (m : ∀ i ∈ V, k ≤ #(L i)) :
    #H * k^#V ≤ (2^#I)^#V * #(withinAll H L V) := by
  induction V using Finset.induction_on with
  | empty => simp [withinAll]
  | @insert i V ni ih =>
    have prev : ∀ j ∈ V, IsIdeal I (L j) := fun j hj => l j (mem_insert_of_mem hj)
    have ind := ih prev (fun j hj => m j (mem_insert_of_mem hj))
    have a := ideal_corr (withinAll_ideal h prev) (l i (mem_insert_self ..))
    have e : withinAll H L (insert i V) = withinAll H L V ∩ L i := by
      ext u
      simp only [withinAll,mem_filter,mem_inter,forall_mem_insert]
      tauto
    rw [card_insert_of_notMem ni,pow_succ,pow_succ,e,← mul_assoc,mul_assoc ((2^#I)^#V)]
    refine (Nat.mul_le_mul ind (m i (mem_insert_self ..))).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ a

theorem projected_singletons (ha : Closed A) (hb : Closed B)
    (a : ∀ X ∈ A, X ⊆ I) (b : ∀ Z ∈ B, Z ⊆ I \ V) (v : V ⊆ I)
    (cut : Cuts A B V) (protect : Protects A V L)
    (l : ∀ i ∈ V, IsIdeal I (L i)) (m : ∀ i ∈ V, k ≤ #(L i)) :
    #(shadowPoints A) * (2^#V * #(level B 1)) * k^#V ≤
      2^#I * ((2^#I)^#V * #(level A 1)) := by
  have ideal := level_ideal hb b 1
  have f := shadowPoints_ideal a
  have g := extendBy_ideal ideal
  have j : IsIdeal I (shadowPoints A ∩ extendBy I V (level B 1)) := by
    intro u hu
    obtain ⟨fu,gu⟩ := mem_inter.mp hu
    exact ⟨(f _ fu).1,fun w sub => mem_inter.mpr ⟨(f _ fu).2 _ sub,(g _ gu).2 _ sub⟩⟩
  rw [← extendBy_size v ideal]
  refine (Nat.mul_le_mul_right _ (ideal_corr f g)).trans ?_
  rw [mul_assoc]
  refine Nat.mul_le_mul_left _ ((withinAll_size j l m).trans
    (Nat.mul_le_mul_left _ (card_le_card ?_)))
  intro u hu
  obtain ⟨h,safe⟩ := mem_filter.mp hu
  obtain ⟨u1,u2⟩ := mem_inter.mp h
  obtain ⟨x,hx,ux⟩ := ha.gen_exists (mem_shadowPoints.mp u1)
  obtain ⟨z,hz,sz,uz⟩ := mem_level.mp (mem_extendBy.mp u2).2
  exact mem_level.mpr ⟨x,hx,fixed_generators cut protect hx hz ux uz sz safe,ux⟩

end Frankl
