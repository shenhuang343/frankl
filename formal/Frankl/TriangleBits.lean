module

public import Frankl.TriangleSigned
public import Frankl.TriangleSupport

/-!
# Weighted comparison for binary columns on a finite probability space
-/

@[expose] public section
noncomputable section
namespace Frankl.Triangle
open SignalMean Distances

variable {I J : Type*} [Fintype I] [Fintype J]
    {u : J → ℝ} {X : J → I → ℝ} {p : ℝ}

theorem weighted_bits (P : Price) (h : Columns u X p)
    (hV : p*(1-p) ≤ P.V) (hp : p < 2*P.m)
    {w : I → ℝ} (hw : Law w)
    {R₁ B B' Γ a : ℝ} (hB : 0 < B) (hb : 0 < B') (hΓ : 0 ≤ Γ+a)
    (hprice : B'*(2+P.t*R₁) ≤ B*(2+P.t*P.r))
    (hmu : P.m ≤ pair w (dist u X)) (hu : pair w (dist u X) ≤ R₁) (hr : P.r ≤ R₁)
    (tested : P.Tested (dist u X) ((Γ+a)/B)) :
    B' * pair w (fun i j => (dist u X i j)^2) - Γ ≤ B'*P.C*pair w (dist u X) + a := by
  let F : Frame (Option J) (dist u X) P.V :=
    ofBits (u := u) ⟨h.nn,h.prob⟩ (fun i j => X j i)
      (fun i j => h.bit j i) h.freq hV
  obtain ⟨_,hd,hl⟩ := Diameter.valid h
  have ht (i j k : I) : dist u X i j ≤ dist u X j k + dist u X k i := by
    rw [dist_symm h k i,add_comm]
    exact dist_triangle h _ _ _
  exact P.extended F hw hB hb hΓ hprice hd (fun i j => (hl i j).trans_lt hp)
    ht hmu hu hr tested

end Frankl.Triangle
