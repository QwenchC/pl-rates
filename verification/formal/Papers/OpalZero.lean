import Papers.OpalCrossing
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

structure Switch (f : ℝ → ℝ) (a b u : ℝ) : Prop where
  at_zero : f u=0
  inside : u∈Icc a b
  left : ∀ x∈Icc a b,x<u → f x<0
  right : ∀ x∈Icc a b,u<x → 0<f x
  slope : 0<deriv f u

variable {f : ℝ → ℝ}
lemma Switch.unique (H : Switch f a b u) (hx : x∈Icc a b) (he : f x=0) : x=u := by
  rcases lt_trichotomy x u with h|h|h
  · exact ((H.left _ hx h).ne he).elim
  · exact h
  exact ((H.right _ hx h).ne' he).elim
lemma Switch.before (H : Switch f a b u) (hx : x∈Icc a b) (he : x≤u) : f x≤0 := by
  rcases he.eq_or_lt with rfl|h
  · exact H.at_zero.le
  exact (H.left _ hx h).le
lemma Switch.after (H : Switch f a b u) (hx : x∈Icc a b) (he : u≤x) : 0≤f x := by
  rcases he.eq_or_lt with rfl|h
  · exact H.at_zero.ge
  exact (H.right _ hx h).le

lemma Rising.switch (H : Rising f a b) (hx : x∈Icc a b) (he : f x=0) :
    Switch f a b x := by
  refine ⟨he,hx,?_,?_,H.slope _ hx he⟩
  · intro t ht hl
    by_contra! hp
    rcases hp.eq_or_lt with h|h
    · obtain ⟨r,hr,h₁⟩ := H.right ht h.symm hl
      exact (H.propagate ⟨ht.1.trans hr.1.le,hr.2.le.trans hx.2⟩ hx hr.2.le h₁).ne' he
    exact (H.propagate ht hx hl.le h).ne' he
  intro t ht hl
  obtain ⟨r,hr,h₁⟩ := H.right hx he hl
  exact H.propagate ⟨hx.1.trans hr.1.le,hr.2.le.trans ht.2⟩ ht hr.2.le h₁

lemma Rising.locate (H : Rising f a b) (hx : x∈Icc a b) (hy : y∈Icc a b)
    (hl : x<y) (h₀ : f x<0) (h₁ : 0<f y) :
    ∃ u∈Ioo x y,Switch f a b u := by
  have hs : Icc x y⊆Icc a b := Icc_subset_Icc hx.1 hy.2
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hl.le (H.cont.mono hs)
    (show (0:ℝ)∈Icc (f x) (f y) from ⟨h₀.le,h₁.le⟩)
  exact ⟨u,⟨hu.1.lt_of_ne (by rintro rfl;exact h₀.ne he),
    hu.2.lt_of_ne (by rintro rfl;exact h₁.ne' he)⟩,H.switch (hs hu) he⟩

lemma rises (h : ∀ x∈Icc a b,AnalyticAt ℝ f x)
    (hd : ∀ x∈Icc a b, 0<f x ∨ f x<0 ∨ 0<deriv f x) : Rising f a b :=
  ⟨fun x hx => (h x hx).continuousAt.continuousWithinAt,fun x hx h₀ =>
    ((hd x hx).resolve_left (not_lt.mpr h₀.le)).resolve_left (not_lt.mpr h₀.ge)⟩
lemma falls (h : ∀ x∈Icc a b,AnalyticAt ℝ f x)
    (hd : ∀ x∈Icc a b, 0<f x ∨ f x<0 ∨ deriv f x<0) : Rising (-f) a b := by
  refine ⟨fun x hx => (h x hx).continuousAt.neg.continuousWithinAt,?_⟩
  intro x hx h₀
  rw [Pi.neg_apply,neg_eq_zero] at h₀
  rw [deriv.neg,neg_pos]
  exact ((hd x hx).resolve_left (not_lt.mpr h₀.le)).resolve_left (not_lt.mpr h₀.ge)

end PL01.Family.TwoQuery.Slate
