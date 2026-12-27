module

public import Frankl.Envelope

/-!
# Explicit rational section bounds
All are proved from intersection closure, a shadow bound, and in some
cases an upper bound on the number of one-generator rows.
-/

@[expose] public section
noncomputable section
namespace Frankl
open Finset

/-- The three constraints used below, after casting to the reals. -/
private theorem real_lines (x y e : ℕ) (h : EdgeLines x y e) :
    (3*(x:ℝ) ≤ (x:ℝ)+y → 2*(x:ℝ) ≤ (e:ℝ)) ∧
    (4*(x:ℝ) ≥ (x:ℝ)+y → 10*(x:ℝ) ≤ 3*((x:ℝ)+y) →
        16*(x:ℝ) ≤ 6*(e:ℝ) + ((x:ℝ)+y)) ∧
    (4*(x:ℝ) ≥ (x:ℝ)+y → 100*(x:ℝ) ≤ 27*((x:ℝ)+y) →
        8*(x:ℝ) ≤ 2*(e:ℝ) + ((x:ℝ)+y)) := by
  obtain ⟨low,_,_,_,_,_,_,_,_,mid,high⟩ := h
  exact ⟨by exact_mod_cast low,by exact_mod_cast mid,by exact_mod_cast high⟩

private theorem cap_rule {α : Type*} [DecidableEq α] {A : CubeFamily α}
    {I : Finset α} {a h b m v r : ℝ}
    (closed : Closed A) (box : ∀ X ∈ A, X ⊆ I)
    (small : (#(shadowPoints A):ℝ) ≤ h*2^#I)
    (few : (#(level A 1):ℝ) ≤ b*2^#I)
    (test : LineBound a h m) (first : LineBound (a-1) b v)
    (total : (h + m + v)/2 = r) :
    ∑ X ∈ A, rankScore #I a X ≤ r * 2^#I := by
  rw [← total]
  exact score_envelope closed box test first small few

private theorem first_le {α : Type*} [DecidableEq α] {A : CubeFamily α} :
    (#(level A 1):ℝ) ≤ (#(shadowPoints A):ℝ) := by
  exact_mod_cast card_le_card (gen_subset_shadow (A:=A)
    (filter_subset (fun X => #(gens A X) ≤ 1) A))

variable {α : Type*} [DecidableEq α] {A : CubeFamily α} {I : Finset α}

private theorem ideal_27_3_10 : LineBound (27/8) (3/10) (91/240) := by
  refine ⟨by norm_num,?_⟩
  intro x y e he hx
  obtain ⟨low,mid,high⟩ := real_lines x y e he
  have nn : (0:ℝ) ≤ (x:ℝ) := by positivity
  have base := low (by linarith)
  rcases le_total (4*(x:ℝ)) ((x:ℝ)+y) with a|a
  · linarith
  · have cut := mid a (by linarith)
    linarith

private theorem ideal_19_3_10 : LineBound (19/8) (3/10) (3/32) := by
  refine ⟨by norm_num,?_⟩
  intro x y e he hx
  obtain ⟨low,mid,high⟩ := real_lines x y e he
  have nn : (0:ℝ) ≤ (x:ℝ) := by positivity
  have base := low (by linarith)
  rcases le_total (4*(x:ℝ)) ((x:ℝ)+y) with a|a
  · linarith
  · have cut := mid a (by linarith)
    linarith

private theorem ideal_35_27_100 : LineBound (35/8) (27/100) (481/800) := by
  refine ⟨by norm_num,?_⟩
  intro x y e he hx
  obtain ⟨low,mid,high⟩ := real_lines x y e he
  have nn : (0:ℝ) ≤ (x:ℝ) := by positivity
  have base := low (by linarith)
  rcases le_total (4*(x:ℝ)) ((x:ℝ)+y) with a|a
  · linarith
  · have cut := high a (by linarith)
    linarith

private theorem ideal_27_27_100 : LineBound (27/8) (27/100) (11/32) := by
  refine ⟨by norm_num,?_⟩
  intro x y e he hx
  obtain ⟨low,mid,high⟩ := real_lines x y e he
  have nn : (0:ℝ) ≤ (x:ℝ) := by positivity
  have base := low (by linarith)
  rcases le_total (4*(x:ℝ)) ((x:ℝ)+y) with a|a
  · linarith
  · have cut := high a (by linarith)
    linarith

private theorem ideal_35_3_10 : LineBound (35/8) (3/10) (163/240) := by
  refine ⟨by norm_num,?_⟩
  intro x y e he hx
  obtain ⟨low,mid,high⟩ := real_lines x y e he
  have nn : (0:ℝ) ≤ (x:ℝ) := by positivity
  have base := low (by linarith)
  rcases le_total (4*(x:ℝ)) ((x:ℝ)+y) with a|a
  · linarith
  · have cut := mid a (by linarith)
    linarith

private theorem ideal_43_27_100 : LineBound (43/8) (27/100) (697/800) := by
  refine ⟨by norm_num,?_⟩
  intro x y e he hx
  obtain ⟨low,mid,high⟩ := real_lines x y e he
  have nn : (0:ℝ) ≤ (x:ℝ) := by positivity
  have base := low (by linarith)
  rcases le_total (4*(x:ℝ)) ((x:ℝ)+y) with a|a
  · linarith
  · have cut := high a (by linarith)
    linarith

private theorem ideal_43_3_10 : LineBound (43/8) (3/10) (47/48) := by
  refine ⟨by norm_num,?_⟩
  intro x y e he hx
  obtain ⟨low,mid,high⟩ := real_lines x y e he
  have nn : (0:ℝ) ≤ (x:ℝ) := by positivity
  have base := low (by linarith)
  rcases le_total (4*(x:ℝ)) ((x:ℝ)+y) with a|a
  · linarith
  · have cut := mid a (by linarith)
    linarith

private theorem ideal_27_1_3 : LineBound (27/8) (1/3) (11/24) := by
  refine ⟨by norm_num,?_⟩
  intro x y e he hx
  obtain ⟨low,mid,high⟩ := real_lines x y e he
  have nn : (0:ℝ) ≤ (x:ℝ) := by positivity
  have base := low (by linarith)
  linarith

private theorem ideal_35_1_3 : LineBound (35/8) (1/3) (19/24) := by
  refine ⟨by norm_num,?_⟩
  intro x y e he hx
  obtain ⟨low,mid,high⟩ := real_lines x y e he
  have nn : (0:ℝ) ≤ (x:ℝ) := by positivity
  have base := low (by linarith)
  linarith

private theorem ideal_27_1_4 : LineBound (27/8) (1/4) (11/32) := by
  refine ⟨by norm_num,?_⟩
  intro x y e he hx
  obtain ⟨low,mid,high⟩ := real_lines x y e he
  have nn : (0:ℝ) ≤ (x:ℝ) := by positivity
  have base := low (by linarith)
  linarith

theorem section_D63 (closed : Closed A) (box : ∀ X ∈ A, X ⊆ I)
    (small : (#(shadowPoints A):ℝ) ≤ (3/10)*2^#I) :
    ∑ X ∈ A, rankScore #I (27/8) X ≤ (371/960) * 2^#I := by
  have first : LineBound (27/8-1) (3/10) (3/32) := by
    convert ideal_19_3_10 using 1
    norm_num
  exact cap_rule closed box small (first_le.trans small) ideal_27_3_10 first (by norm_num)

theorem section_D72 (closed : Closed A) (box : ∀ X ∈ A, X ⊆ I)
    (small : (#(shadowPoints A):ℝ) ≤ (27/100)*2^#I) :
    ∑ X ∈ A, rankScore #I (35/8) X ≤ (243/400) * 2^#I := by
  have first : LineBound (35/8-1) (27/100) (11/32) := by
    convert ideal_27_27_100 using 1
    norm_num
  exact cap_rule closed box small (first_le.trans small) ideal_35_27_100 first (by norm_num)

theorem section_D73 (closed : Closed A) (box : ∀ X ∈ A, X ⊆ I)
    (small : (#(shadowPoints A):ℝ) ≤ (3/10)*2^#I) :
    ∑ X ∈ A, rankScore #I (35/8) X ≤ (163/240) * 2^#I := by
  have first : LineBound (35/8-1) (3/10) (91/240) := by
    convert ideal_27_3_10 using 1
    norm_num
  exact cap_rule closed box small (first_le.trans small) ideal_35_3_10 first (by norm_num)

theorem section_D82 (closed : Closed A) (box : ∀ X ∈ A, X ⊆ I)
    (small : (#(shadowPoints A):ℝ) ≤ (27/100)*2^#I) :
    ∑ X ∈ A, rankScore #I (43/8) X ≤ (697/800) * 2^#I := by
  have first : LineBound (43/8-1) (27/100) (481/800) := by
    convert ideal_35_27_100 using 1
    norm_num
  exact cap_rule closed box small (first_le.trans small) ideal_43_27_100 first (by norm_num)

theorem section_D83 (closed : Closed A) (box : ∀ X ∈ A, X ⊆ I)
    (small : (#(shadowPoints A):ℝ) ≤ (3/10)*2^#I) :
    ∑ X ∈ A, rankScore #I (43/8) X ≤ (47/48) * 2^#I := by
  have first : LineBound (43/8-1) (3/10) (163/240) := by
    convert ideal_35_3_10 using 1
    norm_num
  exact cap_rule closed box small (first_le.trans small) ideal_43_3_10 first (by norm_num)

theorem section_D6B (closed : Closed A) (box : ∀ X ∈ A, X ⊆ I)
    (small : (#(shadowPoints A):ℝ) ≤ (1/3)*2^#I)
    (few : (#(level A 1):ℝ) ≤ (3/10)*2^#I) :
    ∑ X ∈ A, rankScore #I (27/8) X ≤ (85/192) * 2^#I := by
  have first : LineBound (27/8-1) (3/10) (3/32) := by
    convert ideal_19_3_10 using 1
    norm_num
  exact cap_rule closed box small few ideal_27_1_3 first (by norm_num)

theorem section_D7B (closed : Closed A) (box : ∀ X ∈ A, X ⊆ I)
    (small : (#(shadowPoints A):ℝ) ≤ (1/3)*2^#I)
    (few : (#(level A 1):ℝ) ≤ (1/4)*2^#I) :
    ∑ X ∈ A, rankScore #I (35/8) X ≤ (47/64) * 2^#I := by
  have first : LineBound (35/8-1) (1/4) (11/32) := by
    convert ideal_27_1_4 using 1
    norm_num
  exact cap_rule closed box small few ideal_35_1_3 first (by norm_num)

theorem section_D7C (closed : Closed A) (box : ∀ X ∈ A, X ⊆ I)
    (small : (#(shadowPoints A):ℝ) ≤ (3/10)*2^#I)
    (few : (#(level A 1):ℝ) ≤ (1/4)*2^#I) :
    ∑ X ∈ A, rankScore #I (35/8) X ≤ (127/192) * 2^#I := by
  have first : LineBound (35/8-1) (1/4) (11/32) := by
    convert ideal_27_1_4 using 1
    norm_num
  exact cap_rule closed box small few ideal_35_3_10 first (by norm_num)

theorem section_D7D (closed : Closed A) (box : ∀ X ∈ A, X ⊆ I)
    (small : (#(shadowPoints A):ℝ) ≤ (1/3)*2^#I)
    (few : (#(level A 1):ℝ) ≤ (3/10)*2^#I) :
    ∑ X ∈ A, rankScore #I (35/8) X ≤ (361/480) * 2^#I := by
  have first : LineBound (35/8-1) (3/10) (91/240) := by
    convert ideal_27_3_10 using 1
    norm_num
  exact cap_rule closed box small few ideal_35_1_3 first (by norm_num)

end Frankl
