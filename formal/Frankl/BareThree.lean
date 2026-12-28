module

public import Frankl.TraceReduction

/-!
# Deleting pairs of generators when all exterior rows are present
-/
@[expose] public section
namespace Frankl.BareThree
open Finset LocalWeights WeakBias BasePattern JointRow TwoMarks EdgeSignature TraceReduction

variable {α : Type*} [DecidableEq α] {F G H K : Finset (Finset α)}
  {X Y U V T W : Finset α} {a b c i j k x : α}


def Bare (G : Finset (Finset α)) (T : Finset α) :=
  ∀ X ∈ G, X \ T ∈ G

def Clean (G : Finset (Finset α)) (T : Finset α) :=
  ∀ i ∈ T, gap G i = 0 → {i} ∉ G

lemma retain (b : Bare G T) (h : i ∈ T) (m : i ∈ X) : Bare (G.erase X) T := by
  intro Y hy
  refine mem_erase.mpr ⟨?_,b _ (mem_erase.mp hy).2⟩
  intro e
  exact (mem_sdiff.mp (e.symm ▸ m : i ∈ Y \ T)).2 h

/-- A nonerasable occurrence needs another mark whose supplying generators
    in the row all carry the first mark. -/
theorem joint (hc : Joined G) (ep : ∅ ∈ G) (bare : Bare G T)
    (clean : Clean G T) (it : i ∈ T) (ti : gap G i = 0) :
    ∃ X, Generator G X ∧ i ∈ X ∧ ∃ j ∈ T, j ≠ i ∧ j ∈ X := by
  have n := clean i it ti
  unfold gap at ti
  obtain ⟨W,hw,_,miss⟩ := missing_erase ep n (by omega)
  let R := {X ∈ G | X ⊆ W.erase i}
  have bw : W \ T ⊆ W.erase i := by
    intro y hy
    obtain ⟨yw,yt⟩ := mem_sdiff.mp hy
    exact mem_erase.mpr ⟨fun e => yt (e ▸ it),yw⟩
  have q : W \ T ∈ R := mem_filter.mpr ⟨bare _ hw,bw⟩
  obtain ⟨Y,hy,maxY⟩ := exists_max_image R card ⟨_,q⟩
  obtain ⟨gy,yw⟩ := mem_filter.mp hy
  have top (X) (hx : X ∈ R) : X ⊆ Y := by
    obtain ⟨gx,xw⟩ := mem_filter.mp hx
    have u : Y ∪ X ∈ R := mem_filter.mpr ⟨hc _ gy _ gx,union_subset yw xw⟩
    have e := eq_of_subset_of_card_le (show Y ⊆ Y ∪ X from subset_union_left) (maxY _ u)
    exact union_eq_left.mp e.symm
  have notsub : ¬W.erase i ⊆ Y := fun h => miss (Subset.antisymm yw h ▸ gy)
  obtain ⟨j,hj,jy⟩ := not_subset.mp notsub
  obtain ⟨ne,jw⟩ := mem_erase.mp hj
  have jt : j ∈ T := by_contra fun o => jy (top _ q (mem_sdiff.mpr ⟨jw,o⟩))
  obtain ⟨X,g,jx,xw⟩ := witness hw jw
  refine ⟨X,g,?_,j,jt,ne,jx⟩
  by_contra no
  exact jy (top X (mem_filter.mpr ⟨g.1,fun k h =>
    mem_erase.mpr ⟨fun e => no (e ▸ h),xw h⟩⟩) jx)

lemma cut_one (hc : Joined G) (size : 3 ≤ #G) (cap : ∀ x, 0 ≤ gap G x)
    (zero : gap G i = 0) (gen : Generator G X) (all : ∀ x, gap G x = 0 → x ∈ X) :
    Result G 0 := by
  have cnt := card_erase_of_mem gen.1
  apply back (strict (EdgeSignature.remove hc gen) (by omega) ?_) (by omega : #(G.erase X)+0 ≤ #G+0)
  intro x
  rw [erased gen.1]
  have := cap x
  split
  · omega
  next no =>
    have pos : 0 < gap G x := by
      by_contra! bad
      exact no (all x (by omega))
    have := parity zero x pos
    omega

lemma two_sets (xi : i ∈ X) (xj : j ∈ X) (iy : i ∈ T) (jy : j ∈ T)
    (kt : k ∈ T) (kx : k ∉ X) (ky : k ∈ Y)
    (lk : x ≠ k) (xt : x ∈ T) (xy : x ∈ Y) (ij : j ≠ i)
    (size : #T = 3) :
    (∀ z ∈ T, z ∈ X ∨ z ∈ Y) ∧ ∃ z ∈ T, z ∈ X ∧ z ∈ Y := by
  have ki : k ≠ i := fun e => kx (e ▸ xi)
  have kj : k ≠ j := fun e => kx (e ▸ xj)
  have eq : ({k,j,i} : Finset α) = T :=
    eq_of_subset_of_card_le (insert_subset kt (insert_subset jy (singleton_subset_iff.mpr iy))) (by simp [ki,kj,ij,size])
  have p (z) (h : z ∈ T) : z = k ∨ z = j ∨ z = i := by simpa [← eq] using h
  refine ⟨fun z hz => ?_,x,xt,?_,xy⟩
  · rcases p z hz with e|e|e <;> subst z <;> first | exact .inr ky | exact .inl xj | exact .inl xi
  rcases (p x xt).resolve_left lk with e|e <;> subst x <;> assumption


structure Stage (G : Finset (Finset α)) (T : Finset α) (r : ℤ) : Prop where
  hc : Joined G
  ep : ∅ ∈ G
  bare : Bare G T
  clean : Clean G T
  cap : ∀ x, 0 ≤ gap G x
  out : ∀ x, x ∉ T → r ≤ gap G x

/-- Each pair of deletions leaves the marked gaps nondecreasing and
    adds two units at some mark. -/
theorem step {r : ℤ} (g : Stage G T r) (sz : 3 ≤ #G) (lim : 1 ≤ r)
    (three : #T = 3) :
    Result G 0 ∨
    ∃ H, Stage H T (r-2) ∧ #H + 2 = #G ∧
      (∀ x ∈ T, gap G x ≤ gap H x) ∧ ∃ x ∈ T, gap G x + 2 ≤ gap H x := by
  by_cases no : ∀ x, 1 ≤ gap G x
  · exact .inl (strict g.hc (by omega) no)
  push Not at no
  obtain ⟨i,hi⟩ := no
  have zero : gap G i = 0 := by have := g.cap i; omega
  have inside (z : α) (e : gap G z = 0) : z ∈ T :=
    by_contra fun n => by have := g.out z n; omega
  have it := inside _ zero
  obtain ⟨X,gx,ix,j,jt,ij,jx⟩ := joint g.hc g.ep g.bare g.clean it zero
  by_cases all : ∀ z, gap G z = 0 → z ∈ X
  · exact .inl (cut_one g.hc sz g.cap zero gx all)
  push Not at all
  obtain ⟨k,hk,kx⟩ := all
  have kt := inside _ hk
  obtain ⟨Y,gy,ky,l,lt,lk,ly⟩ := joint g.hc g.ep g.bare g.clean kt hk
  obtain ⟨cov,t,tt,tx,ty⟩ := two_sets ix jx it jt kt kx ky lk lt ly ij three
  have gy' := survives X gy (fun e => kx (e ▸ ky))
  let H := (G.erase X).erase Y
  have s : #H + 2 = #G := by
    unfold H
    rw [card_erase_of_mem gy'.1,card_erase_of_mem gx.1]
    omega
  have eq (z) : gap H z = gap G z + (if z ∈ X then 1 else -1) +
      (if z ∈ Y then 1 else -1) := by
    unfold H
    rw [erased gy'.1,erased gx.1]
  have mono (z) (zt : z ∈ T) : gap G z ≤ gap H z := by
    rw [eq]
    rcases cov z zt with u|u <;> split_ifs <;> omega
  refine .inr ⟨H,⟨EdgeSignature.remove (EdgeSignature.remove g.hc gx) gy',
    ep_erase (ep_erase g.ep gx) gy',retain (retain g.bare it ix) kt ky,?_,?_,?_⟩,
    s,mono,t,tt,by rw [eq,ite_eq_left tx,ite_eq_left ty];omega⟩
  · intro z zt zero' h
    have := mono z zt
    have := g.cap z
    exact g.clean z zt (by omega) (mem_erase.mp (mem_erase.mp h).2).2
  · intro z
    by_cases zt : z ∈ T
    · exact (g.cap z).trans (mono z zt)
    have := g.out z zt
    have p := parity zero z (by omega)
    rw [eq]
    split_ifs <;> omega
  intro z zt
  have := g.out z zt
  rw [eq]
  split_ifs <;> omega

lemma total (all : ∀ x ∈ ({a,b,c} : Finset α), gap G x ≤ gap H x)
    (plus : ∃ x ∈ ({a,b,c} : Finset α), gap G x + 2 ≤ gap H x) :
    gap G a + gap G b + gap G c + 2 ≤ gap H a + gap H b + gap H c := by
  have := all a (by simp)
  have := all b (by simp)
  have := all c (by simp)
  obtain ⟨x,hx,e⟩ := plus
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with h|h|h <;> subst x <;> omega

lemma four_ready (cap : ∀ x, 0 ≤ gap G x)
    (total : 4 ≤ gap G a + gap G b + gap G c) :
    Ready (gap G a) (gap G b) (gap G c) 3 := by
  have := cap a
  have := cap b
  have := cap c
  unfold Ready gap at *
  omega


theorem full (g : Stage G {a,b,c} 8) (n : 10 ≤ #G)
    (three : #({a,b,c} : Finset α) = 3) : Result G 7 := by
  rcases step g (by omega) (by decide) three with m|⟨H,h,nh,mono,up⟩
  · exact back m (by omega)
  have plus := total mono up
  rcases step h (by omega) (by decide) three with m|⟨K,k,nk,mono',up'⟩
  · exact back m (by omega)
  have plus' := total mono' up'
  have := g.cap a
  have := g.cap b
  have := g.cap c
  have ok := four_ready (a := a) (b := b) (c := c) k.cap (by omega)
  refine finish k.hc k.ep (by omega) le_rfl le_rfl le_rfl ?_ ?_ ok
  · intro x xa xb xc
    have := k.out x (by simp [xa,xb,xc])
    omega
  omega

theorem bare_case (hc : Joined G) (ep : ∅ ∈ G) (n : 10 ≤ #G)
    (three : #({a,b,c} : Finset α) = 3) (bare : Bare G {a,b,c})
    (cap : ∀ x, 0 ≤ gap G x)
    (out : ∀ x, x ≠ a → x ≠ b → x ≠ c → 8 ≤ gap G x) :
    Result G 7 := by
  by_cases clean : Clean G {a,b,c}
  · refine full ⟨hc,ep,bare,clean,cap,fun x hx => ?_⟩ n three
    simp only [mem_insert,mem_singleton,not_or] at hx
    exact out x hx.1 hx.2.1 hx.2.2
  unfold Clean at clean
  push Not at clean
  obtain ⟨i,hi,z,s⟩ := clean
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with e|e|e <;> subst i
  · exact strip_three hc ep n z (cap b) (cap c) out s
  · exact strip_three hc ep n z (cap a) (cap c) (fun x y u v => out x u y v) s
  exact strip_three hc ep n z (cap a) (cap b) (fun x y u v => out x u v y) s

end Frankl.BareThree
