module

public import Frankl.TraceAccounting

/-!
# Budgeting three possible pair deletions
-/
@[expose] public section
namespace Frankl.PairCuts
open Finset LocalWeights WeakBias BasePattern JointRow TwoMarks EdgeSignature TraceReduction TraceAccounting

variable {α : Type*} [DecidableEq α] {F G H K : Finset (Finset α)}
  {X Y U V T W : Finset α} {a b c i j k x : α}


def Permit (G : Finset (Finset α)) (a b c : α) (t : ℤ) :=
  t = 0 ∨ (t = 1 ∧ Pair G a b c)

lemma flip_ok {t : ℤ} (p : Permit G a b c t) : Permit G b a c t :=
  Or.imp_right (fun h => ⟨h.1,flip h.2⟩) p

lemma action {t : ℤ} (hc : Joined G) (ep : ∅ ∈ G) (p : Permit G a b c t) :
    ∃ H, Joined H ∧ ∅ ∈ H ∧ (#H : ℤ) + t = #G ∧
      gap H a = gap G a + t ∧ gap H b = gap G b + t ∧ gap H c = gap G c - t ∧
      (∀ x, gap G x - t ≤ gap H x) ∧
      (∀ i j k, c = i ∨ c = j → Pair G i j k → Pair H i j k) := by
  rcases p with rfl|⟨rfl,X,g,ax,bx,cx⟩
  · exact ⟨G,hc,ep,by omega,by omega,by omega,by omega,fun _ => by omega,fun _ _ _ _ h => h⟩
  have m := card_erase_of_mem g.1
  have := card_pos.mpr ⟨_,g.1⟩
  refine ⟨G.erase X,EdgeSignature.remove hc g,ep_erase ep g,by omega,
    by rw [erased g.1,ite_eq_left ax],by rw [erased g.1,ite_eq_left bx],
    by rw [erased g.1,ite_eq_right cx];omega,fun x => ?_,fun i j k e h => ?_⟩
  · rw [erased g.1]
    split <;> omega
  obtain ⟨Y,p,q,r,s⟩ := h
  have cy : c ∈ Y := e.elim (fun t => t.symm ▸ q) (fun t => t.symm ▸ r)
  exact ⟨Y,survives X p (fun o => cx (o ▸ cy)),q,r,s⟩

variable {u v w p q r i₁ i₂ i₃ n : ℤ}

theorem cut (hc : Joined H) (ep : ∅ ∈ H)
    (ab : Permit H a b c i₁) (ac : Permit H a c b i₂) (bc : Permit H b c a i₃) :
    ∃ K, Joined K ∧ ∅ ∈ K ∧ (#K : ℤ) + i₁ + i₂ + i₃ = #H ∧
      gap K a = gap H a + i₁ + i₂ - i₃ ∧
      gap K b = gap H b + i₁ - i₂ + i₃ ∧
      gap K c = gap H c - i₁ + i₂ + i₃ ∧
      (∀ x, gap H x - i₁ - i₂ - i₃ ≤ gap K x) := by
  obtain ⟨F,f,e,hf,af,bf,cf,f₁,f₂⟩ := action hc ep ab
  have ma : Permit F a c b i₂ := Or.imp_right
    (fun t => ⟨t.1,f₂ a c b (.inr rfl) t.2⟩) ac
  obtain ⟨G,g,o,hg,ag,cg,bg,g₁,g₂⟩ := action f e ma
  have mb : Permit G b c a i₃ := Or.imp_right
    (fun t => ⟨t.1,g₂ b c a (.inl rfl) (f₂ b c a (.inr rfl) t.2)⟩) bc
  obtain ⟨K,k,y,hk,bk,ck,ak,k₁,_⟩ := action g o mb
  refine ⟨K,k,y,by omega,by omega,by omega,by omega,fun x => ?_⟩
  have := f₁ x
  have := g₁ x
  have := k₁ x
  omega

theorem package (hc : Joined H) (ep : ∅ ∈ H)
    (ab : Permit H a b c i₁) (ac : Permit H a c b i₂) (bc : Permit H b c a i₃)
    (g : 10 ≤ #G) (growth : (#H : ℤ) = #G + n) (nn : 0 ≤ n)
    (ha : u ≤ gap H a) (hb : v ≤ gap H b) (hz : w ≤ gap H c)
    (out : ∀ x, x ∉ ({a,b,c} : Finset α) → 8 - n ≤ gap H x)
    (ok : Ready (u+i₁+i₂-i₃) (v+i₁-i₂+i₃) (w-i₁+i₂+i₃) (7-n-i₁-i₂-i₃)) :
    Result G 7 := by
  have bound (a b c : α) (t : ℤ) (h : Permit H a b c t) : 0 ≤ t ∧ t ≤ 1 := by
    rcases h with m|⟨m,_⟩ <;> omega
  have := bound _ _ _ _ ab
  have := bound _ _ _ _ ac
  have := bound _ _ _ _ bc
  obtain ⟨K,k,l,e,x,y,z,other⟩ := cut hc ep ab ac bc
  refine finish k l (by omega) (a := a) (b := b) (c := c) ?_ ?_ ?_ ?_ ?_ ok
  · omega
  · omega
  · omega
  · intro i ia ib ic
    have := out i (by simp [ia,ib,ic])
    have := other i
    omega
  omega

/-- Deleting generators of all three pair types is sufficient on its own. -/
theorem triangle (hc : Joined G) (ep : ∅ ∈ G) (size : 10 ≤ #G)
    (cap : ∀ t, 0 ≤ gap G t) (out : ∀ t, t ∉ ({a,b,c} : Finset α) → 8 ≤ gap G t)
    (ab : Pair G a b c) (ac : Pair G a c b) (bc : Pair G b c a) :
    Result G 7 := by
  exact package hc ep (Or.inr ⟨rfl,ab⟩ : Permit G a b c 1)
    (Or.inr ⟨rfl,ac⟩ : Permit G a c b 1) (Or.inr ⟨rfl,bc⟩ : Permit G b c a 1)
    size (n := 0) (by omega) (by decide) (cap a) (cap b) (cap c)
    (fun t ht => by have := out t ht;omega) (.inl (by norm_num))


def request (u v p : ℤ) : ℤ := if p = 1 ∧ (u = 0 ∨ v = 0) then 1 else 0

def exception (u v w p q : ℤ) : Prop :=
  u = 1 ∧ v = 1 ∧ w = 0 ∧ p = 1 ∧ q = 1

def ordinary (u v w p q r : ℤ) : Prop :=
  let i₁ := request u v p
  let i₂ := request u w q
  let i₃ := request v w r
  let n := 1 + u + v + w + p + q + r
  Ready (n-2*(u+p+q)+i₁+i₂-i₃) (n-2*(v+p+r)+i₁-i₂+i₃)
    (n-2*(w+q+r)-i₁+i₂+i₃) (7-n-i₁-i₂-i₃)

/-- Six binary entries determine the table. No hypothesis on realizability
    of a particular mask is needed. -/
theorem classify (h : (0 ≤ u ∧ u ≤ 1) ∧ (0 ≤ v ∧ v ≤ 1) ∧ (0 ≤ w ∧ w ≤ 1) ∧
    (0 ≤ p ∧ p ≤ 1) ∧ (0 ≤ q ∧ q ≤ 1) ∧ (0 ≤ r ∧ r ≤ 1)) :
    ordinary u v w p q r ∨
    (request u v p = 1 ∧ request u w q = 1 ∧ request v w r = 1) ∨
    exception u v w p q ∨ exception v u w p r ∨
    exception u w v q p ∨ exception w u v q r ∨
    exception v w u r p ∨ exception w v u r q := by
  have bit (x : ℤ) (p : 0 ≤ x ∧ x ≤ 1) : x = 0 ∨ x = 1 := by omega
  obtain ⟨a,b,c,d,e,f⟩ := h
  rcases bit _ a with rfl|rfl <;> rcases bit _ b with rfl|rfl <;>
    rcases bit _ c with rfl|rfl <;> rcases bit _ d with rfl|rfl <;>
    rcases bit _ e with rfl|rfl <;> rcases bit _ f with rfl|rfl <;>
    unfold ordinary exception Ready <;> decide

variable (d : Chart G U a b c u v w p q r)
include d

theorem allowed (hc : Joined G) :
    Permit (fill G U) a b c (request u v p) ∧ (request u v p = 1 → Pair G a b c) := by
  unfold request
  split
  next h =>
    obtain ⟨g,f⟩ := pair_if d hc h.1 h.2
    exact ⟨Or.inr ⟨rfl,f⟩,fun _ => g⟩
  exact ⟨Or.inl rfl,fun z => by omega⟩

theorem normal (hc : Joined G) (ep : ∅ ∈ G) (size : 10 ≤ #G)
    (cap : ∀ t, 0 ≤ gap G t) (out : ∀ t, t ∉ ({a,b,c} : Finset α) → 8 ≤ gap G t)
    (ok : ordinary u v w p q r) : Result G 7 := by
  have pab := (allowed d hc).1
  have pac := (allowed (swap_last d) hc).1
  have pbc := (allowed (swap_last (swap_first d)) hc).1
  let n := 1 + u + v + w + p + q + r
  let E := TwoMarks.extra G U
  obtain ⟨count,ca,cb,cc⟩ := counts d
  have eq : (#E : ℤ) = n := count
  have growth := (gain G U).1
  change #E + #G = _ at growth
  refine package (TwoMarks.closed hc U) (TwoMarks.sub _ _ ep) pab pac pbc
    size (n := n) (by omega) (by omega)
    (u := n-2*(u+p+q)) (v := n-2*(v+p+r)) (w := n-2*(w+q+r)) ?_ ?_ ?_ ?_ ok
  · rw [filled]
    have := cap a
    dsimp [E,gap] at *
    omega
  · rw [filled]
    have := cap b
    dsimp [E,gap] at *
    omega
  · rw [filled]
    have := cap c
    dsimp [E,gap] at *
    omega
  intro t ht
  rw [← eq]
  exact (sub_le_sub_right (out t ht) _).trans (loss ..)


end Frankl.PairCuts
