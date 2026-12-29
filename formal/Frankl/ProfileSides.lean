module

public import Frankl.ProfileTargets

/-!
# The two sections in a direction with maximum boundary
-/

@[expose] public section
namespace Frankl.FinerFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {h d s a b : ℝ}

theorem broad (l : 7/20 ≤ h) (u : h ≤ 1/2)
    (t : 1/6 ≤ d) (w : 11/20 ≤ h+d) (v : 1/12 ≤ h-d)
    (f : Admissible (h-d) a) (g : Admissible (h+d) b)
    (p : s = d+(a+b)/2) : Basic h s := by
  obtain ⟨x,y⟩ := f.after v (by linarith only [u,t])
  rcases le_total (2/3) (h+d) with big|small
  · have q := g.reflect.small (by linarith only [big])
    exact (first_right u).mono u (by linarith only [p,x,q,v])
  rcases le_total (9/16) (h+d) with hi|lo
  · have q := g.center_right hi (by linarith only [small])
    exact (first_mid l u).mono u (by linarith only [p,y,q])
  have q := g.right w lo
  exact (first_left l (by linarith only [t,lo])).mono u (by linarith only [p,y,q])

lemma outside_floor (d : ℝ) (l : 3/8 ≤ h)
    (v : h-d ≤ 1/12) (m : d ≤ h) (g : Admissible (h+d) b) :
    1/2 ≤ b ∨ 3-6*h ≤ b := by
  rcases le_total (h+d) (5/6) with a|a
  · exact Or.inl (g.plate (by linarith only [v,l]) a)
  exact Or.inr (by linarith only [m,g.reflect.tiny (by linarith only [a])])

lemma outer (l : 9/20 ≤ h) (u : h ≤ 1/2) (v : h-d ≤ 1/12) (m : d ≤ h)
    (g : Admissible (h+d) b) : 13/4*(1-2*h) ≤ b := by
  rcases g.reflect.shoulder (by linarith only [l,v]) with t|t
  · linarith only [m,u,t]
  linarith only [m,l,t]

theorem narrow (l : 7/20 ≤ h) (u : h ≤ 1/2) (v : h-d ≤ 1/12) (m : d ≤ h)
    (f : Admissible (h-d) a) (g : Admissible (h+d) b)
    (p : s = d+(a+b)/2) : Extra h s d := by
  have e := f.before v
  rcases le_total h (3/8) with t|t
  · refine Extra.of_line u (second_a t) ?_ m
    rcases le_total (h+d) (17/24) with x|x
    · have z := g.center_right (by linarith only [v,l]) x
      linarith only [p,e,z,l]
    have z := g.reflect.small (by linarith only [x])
    linarith only [p,e,z,t,m]
  have y := outside_floor d t v m g
  rcases le_total h (17/40) with z|z
  · refine Extra.of_line u (second_b t z) ?_ m
    rcases y with y|y <;> linarith only [t,z,p,e,y]
  rcases le_total h (9/20) with k|k
  · refine Extra.of_line u (second_c z k) ?_ m
    rcases y with y|y <;> linarith only [p,e,y,z]
  exact Extra.of_line u (second_d k u) (by linarith only [e,p,outer k u v m g]) m

theorem alternatives (l : 17/60 ≤ h) (u : h ≤ 1/2)
    (v : 0 ≤ d) (m : d ≤ h) (e : Admissible h s)
    (z : 2*h*(1-h) ≤ (d+1/2)*s)
    (f : Admissible (h-d) a) (g : Admissible (h+d) b)
    (p : s = d+(a+b)/2) : Basic h s ∨ Extra h s d := by
  rcases le_total h (7/20) with k|k
  · exact Or.inl (low e l k)
  by_cases r : Basic h s
  · exact Or.inl r
  obtain ⟨t,w⟩ := direction k u v z r
  rcases le_total (1/12) (h-d) with y|y
  · exact Or.inl (broad k u t w y f g p)
  exact Or.inr (narrow k u y m f g p)

end Frankl.FinerFC
