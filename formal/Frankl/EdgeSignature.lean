module

public import Frankl.SidePair

/-!
# Signatures of edge bases in a direction without a joint generator

For a maximal column y and a direction i, every row through y
contains a y-row missing i if no generator contains both marks.
Every i-base omitting y is then determined by the upper y-bases
containing it, even after removing the common top from this list.
-/
@[expose] public section
namespace Frankl.EdgeSignature
open Finset LocalWeights WeakBias BasePattern SixEdges JointRow

variable {α : Type*} [DecidableEq α] {F G P K : Finset (Finset α)}
  {A B C M X : Finset α} {i y z x : α} {D : ℕ}

def Generator (F : Finset (Finset α)) (X : Finset α) :=
  X ∈ F ∧ X.Nonempty ∧ ∀ A ∈ F, ∀ B ∈ F, A ∪ B = X → A = X ∨ B = X

def Apart (F : Finset (Finset α)) (i y : α) :=
  ∀ X, Generator F X → i ∈ X → y ∉ X

def MaximalCol (F : Finset (Finset α)) (y : α) :=
  ∀ x, x ≠ y → ∃ X ∈ F, y ∈ X ∧ x ∉ X

def Marked (P : Finset (Finset α)) (y : α) := P.filter (fun X => y ∈ X)
def proper (P : Finset (Finset α)) (y : α) (M : Finset α) := (Marked P y).erase M

def sig (K : Finset (Finset α)) (A : Finset α) := K.filter (fun B => A ⊆ B)

lemma remove (hc : Joined F) (gen : Generator F X) : Joined (F.erase X) := by
  intro A ha B hb
  obtain ⟨na,fa⟩ := mem_erase.mp ha
  obtain ⟨nb,fb⟩ := mem_erase.mp hb
  exact mem_erase.mpr ⟨fun eq => (gen.2.2 _ fa _ fb eq).elim na nb,hc _ fa _ fb⟩

lemma witness (fx : X ∈ F) (yx : y ∈ X) :
    ∃ W, Generator F W ∧ y ∈ W ∧ W ⊆ X := by
  let H := F.filter fun W => y ∈ W ∧ W ⊆ X
  obtain ⟨W,hw,least⟩ := exists_min_image H card
    ⟨X,mem_filter.mpr ⟨fx,yx,Subset.refl _⟩⟩
  obtain ⟨fw,yw,wx⟩ := mem_filter.mp hw
  have eq (A) (fa : A ∈ F) (aw : A ⊆ W) (ya : y ∈ A) : A = W :=
    eq_of_subset_of_card_le aw (least _ (mem_filter.mpr ⟨fa,ya,aw.trans wx⟩))
  refine ⟨W,⟨fw,⟨y,yw⟩,fun A fa B fb e => ?_⟩,yw,wx⟩
  exact (mem_union.mp (e.symm ▸ yw : y ∈ A ∪ B)).imp
    (eq A fa (e ▸ subset_union_left)) (eq B fb (e ▸ subset_union_right))

lemma below (a : Apart F i y) (gx : X ∈ dropCol F i) (yx : y ∈ X) :
    ∃ W ∈ without F i, y ∈ W ∧ W ⊆ X := by
  obtain ⟨Z,fz,rfl⟩ := mem_image.mp gx
  obtain ⟨W,gen,yw,wz⟩ := witness fz (mem_erase.mp yx).2
  have iw : i ∉ W := fun p => a _ gen p yw
  exact ⟨W,missing.mpr ⟨gen.1,iw⟩,yw,fun _ t => mem_erase.mpr
    ⟨fun e => iw (e ▸ t),wz t⟩⟩

lemma avoid (a : Apart F i y) (m : MaximalCol F y) (ne : x ≠ y) :
    ∃ W ∈ without F i, y ∈ W ∧ x ∉ W := by
  obtain ⟨X,fx,yx,xx⟩ := m x ne
  obtain ⟨W,gen,yw,wx⟩ := witness fx yx
  exact ⟨W,missing.mpr ⟨gen.1,fun p => a _ gen p yw⟩,yw,fun p => xx (wx p)⟩

lemma maximal_of_tight (bound : ∀ x, degree F x ≤ D) (dy : degree F y = D)
    (sep : ∀ x, x ≠ y → Marked F x ≠ Marked F y) : MaximalCol F y := by
  intro x ne
  by_contra! no
  have sub : Marked F y ⊆ Marked F x := fun _ h => mem_filter.mpr
    ⟨(mem_filter.mp h).1,no _ (mem_filter.mp h).1 (mem_filter.mp h).2⟩
  exact sep x ne (eq_of_subset_of_card_le sub (show degree F x ≤ degree F y from
    (bound x).trans dy.ge)).symm

lemma distinguish (hc : Joined F) (a : Apart F i y) (m : MaximalCol F y)
    (top : ∀ X ∈ bases F i, X ⊆ M)
    (ha : A ∈ without (bases F i) y) (hb : B ∈ without (bases F i) y)
    (diff : x ∈ A) (no : x ∉ B) :
    ∃ C ∈ proper (bases F i) y M, B ⊆ C ∧ ¬A ⊆ C := by
  obtain ⟨pa,ya⟩ := missing.mp ha
  have pb := (missing.mp hb).1
  obtain ⟨W,qw,yw,xw⟩ := avoid a m (show x ≠ y from fun e => ya (e ▸ diff))
  have pc := (mem_filter.mp (BasePattern.join hc pb qw)).1
  have miss : x ∉ W ∪ B := fun h => (mem_union.mp h).elim xw no
  have ne : W ∪ B ≠ M := fun e => miss (e.symm ▸ top _ pa diff)
  exact ⟨W ∪ B,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨pc,mem_union_left _ yw⟩⟩,
    subset_union_right,fun s => miss (s diff)⟩

theorem injective (hc : Joined F) (a : Apart F i y) (m : MaximalCol F y)
    (top : ∀ X ∈ bases F i, X ⊆ M) :
    Set.InjOn (sig (proper (bases F i) y M)) ↑(without (bases F i) y) := by
  have rev (A B) (ha : A ∈ without (bases F i) y) (hb : B ∈ without (bases F i) y)
      (sub : sig (proper (bases F i) y M) B ⊆ sig (proper (bases F i) y M) A) : A ⊆ B := by
    intro x ax
    by_contra bx
    obtain ⟨C,hc',bc,ac⟩ := distinguish hc a m top ha hb ax bx
    exact ac (mem_filter.mp (sub (mem_filter.mpr ⟨hc',bc⟩))).2
  exact fun A ha B hb e => Subset.antisymm (rev A B ha hb e.ge) (rev B A hb ha e.le)

theorem capacity (hc : Joined F) (a : Apart F i y) (m : MaximalCol F y)
    (top : ∀ X ∈ bases F i, X ⊆ M) (pm : M ∈ bases F i) (ym : y ∈ M) :
    #(bases F i) ≤ degree (bases F i) y + 2^(degree (bases F i) y-1) := by
  let P := bases F i
  let K := proper P y M
  have maps : Set.MapsTo (sig K) ↑(without P y) ↑K.powerset :=
    fun _ _ => mem_powerset.mpr (filter_subset _ _)
  have b := card_le_card_of_injOn _ maps (injective hc a m top)
  have eq : #K = degree P y - 1 := card_erase_of_mem
    (show M ∈ Marked P y from mem_filter.mpr ⟨pm,ym⟩)
  rw [card_powerset,eq] at b
  have h : degree P y + #(without P y) = #P :=
    card_filter_add_card_filter_not (s := P) (fun X => y ∈ X)
  change #P ≤ degree P y + 2^(degree P y-1)
  omega

lemma choose_top (hc : Joined F) (pos : (bases F i).Nonempty) :
    ∃ M ∈ bases F i, ∀ X ∈ without F i, X ⊆ M := by
  obtain ⟨M,pm,big⟩ := exists_max_image (bases F i) card pos
  refine ⟨M,pm,fun X hx => ?_⟩
  have b := big _ (mem_filter.mp (BasePattern.join hc pm hx)).1
  have e : M = X ∪ M := eq_of_subset_of_card_le subset_union_right b
  exact union_eq_right.mp e.symm

lemma three_bases (hc : Joined F) (a : Apart F i y) (m : MaximalCol F y)
    (ne : i ≠ y) (five : 5 ≤ #(bases F i)) : 3 ≤ degree (bases F i) y := by
  obtain ⟨M,pm,top⟩ := choose_top hc (card_pos.mp (show 0 < #(bases F i) by omega))
  obtain ⟨W,qw,yw,_⟩ := avoid a m ne
  have ub := capacity hc a m (fun _ t => top _ (mem_filter.mp t).1) pm (top _ qw yw)
  by_contra! fail
  have lim := Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : degree (bases F i) y - 1 ≤ 1)
  norm_num at lim
  omega

theorem joint (hc : Joined F) (m : MaximalCol F y) (ne : i ≠ y)
    (five : 5 ≤ #(bases F i)) (low : degree (bases F i) y ≤ 2) :
    ∃ X, Generator F X ∧ i ∈ X ∧ y ∈ X := by
  by_contra! bad
  have a : Apart F i y := bad
  have := three_bases hc a m ne five
  omega

theorem missed_tight (hc : Joined F) (size : #F = 2*D + 1) (big : 2 ≤ D)
    (cap : ∀ z, degree F z ≤ D) (minF : Smaller F)
    (a : Generator F A) (b : Generator F B) (diff : B ≠ A) :
    ∃ z, degree F z = D ∧ z ∉ A ∧ z ∉ B := by
  let G := (F.erase A).erase B
  have mem : B ∈ F.erase A := mem_erase.mpr ⟨diff,b.1⟩
  have cg : Joined G := by
    intro X hx Y hy
    obtain ⟨nx,ax⟩ := mem_erase.mp hx
    obtain ⟨ny,ay⟩ := mem_erase.mp hy
    exact mem_erase.mpr ⟨fun e => (b.2.2 X (mem_erase.mp ax).2 Y (mem_erase.mp ay).2 e).elim
      nx ny,remove hc a X ax Y ay⟩
  have cnt : #G + 2 = #F := by
    unfold G
    rw [card_erase_of_mem mem,card_erase_of_mem a.1]
    omega
  obtain ⟨z,hz⟩ := minF _ cg (by omega) (by omega)
  have ub := cap z
  have drop : degree G z + (if z ∈ B then 1 else 0) +
      (if z ∈ A then 1 else 0) = degree F z := by
    unfold G
    rw [SidePair.delete_degree mem,SidePair.delete_degree a.1]
  refine ⟨z,?_,?_,?_⟩ <;> split_ifs at drop <;> first | assumption | omega

theorem apart_three (hc : Joined F) (size : #F = 2*D+1) (big : 2 ≤ D)
    (cap : ∀ z, degree F z ≤ D) (minF : Smaller F)
    (all : ∀ w, degree F w = D → w = i ∨ w = y ∨ w = z)
    (dz : degree F z = D) : Apart F i y := by
  intro A ga ia ya
  obtain ⟨W,hw⟩ := card_pos.mp (show 0 < degree F z by omega)
  obtain ⟨fw,zw⟩ := mem_filter.mp hw
  obtain ⟨B,gb,zb,_⟩ := witness fw zw
  by_cases ba : B = A
  · have za : z ∈ A := ba ▸ zb
    have n : #(F.erase A) + 1 = #F := by rw [card_erase_of_mem ga.1]; omega
    obtain ⟨v,hv⟩ := minF _ (remove hc ga) (by omega) (by omega)
    have mark : degree F v = D := by
      have := cap v
      have := TwoMarks.deg_mono (erase_subset A F) v
      omega
    have va : v ∈ A := by
      rcases all _ mark with rfl|rfl|rfl <;> assumption
    have := TwoMarks.drop_one ga.1 va
    omega
  obtain ⟨v,mark,n,m⟩ := missed_tight hc size big cap minF ga gb ba
  rcases all v mark with rfl|rfl|rfl
  · exact n ia
  · exact n ya
  · exact m zb

/-- The only numerical input on the projection is that an abundant point
on five or six edges was tight and lost exactly two occurrences. -/
theorem seven (hc : Joined F) (size : #F = 2*D+1) (big : 2 ≤ D)
    (cap : ∀ z, degree F z ≤ D) (minF : Smaller F)
    (all : ∀ w, degree F w = D → w = i ∨ w = y ∨ w = z)
    (dy : degree F y = D) (dz : degree F z = D)
    (sep : ∀ x w, x ≠ w → Marked F x ≠ Marked F w)
    (five : 5 ≤ #(bases F i))
    (low : #(bases F i) ≤ 6 → ∃ w, w ≠ i ∧ degree F w = D ∧ degree (bases F i) w ≤ 2) :
    7 ≤ #(bases F i) := by
  by_contra! bad
  obtain ⟨w,wi,dw,s⟩ := low (by omega)
  have m := maximal_of_tight cap dw (fun x ne => sep x w ne)
  obtain ⟨A,ga,ia,wa⟩ := joint hc m wi.symm five s
  rcases all _ dw with e|e|e
  · exact wi e
  · exact apart_three hc size big cap minF all dz _ ga ia (e ▸ wa)
  · have flip : ∀ v, degree F v = D → v = i ∨ v = z ∨ v = y := by
      intro v h
      have := all v h
      tauto
    exact apart_three hc size big cap minF flip dy _ ga ia (e ▸ wa)

end Frankl.EdgeSignature
