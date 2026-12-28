import Papers.TrailArcFinance
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc
open Seeds
variable {q : Data} {s u y i j b x k : ℝ}
variable {Z : Set E}

lemma guard {F : Smooth E} {L : Set (E × ℝ)} (h : Solution (cone δ A Z L) F)
    {J : ℝ} (hc : (C,-J+⟪C,C⟫/2) ∈ L) (Y : E) :
    1-δ^2*J-δ*⟪C,Y⟫ ≤ F.f Y := by
  have hw : ∀ w ∈ cone δ A Z L, 1+δ^2*(-J+⟪C,C⟫/2)-⟪δ • C,w.1⟫ ≤ w.2 := by
    rintro _ ⟨u,χ,t,hχ,ht,rfl⟩
    rw [real_inner_smul_left,real_inner_smul_right]
    linarith only [hχ.cut _ ht _ _ hc]
  have hu := h.guard _ _ hw Y
  rw [real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_self_eq_norm_sq] at hu
  linarith only [hu]

namespace Frame
variable (f : Frame Z q)

theorem run (h : Fund q δ) : ∃ F : Smooth E, Model (δ^2) F ∧
    (∀ z ∈ Z, F.g z=z-δ • f.A ∧ F.f z=1+‖z‖^2/2) ∧
    (∀ l : ℝ, ∃ r ∈ Icc (0:ℝ) q.R, ∃ i j e : ℝ,
      ∀ z ∈ Z, Reads δ F (l • f.A) z (i • f.A+j • f.T r) e) ∧
    ∀ s u y, q.Root s u y → ∀ Y, 1-δ^2*q.cost-δ*⟪f.grad s u y,Y⟫ ≤ F.f Y := by
  obtain ⟨F,hF,hs⟩ := fits.realize (f.launch h) h.hd
  have ho : origin f.A ∈ f.planes := Or.inl rfl
  refine ⟨F,hF,fun z hz => hs.start hz (f.launch h) ho,?_,?_⟩
  · intro l
    rcases le_total l 0 with hl|hl
    · refine ⟨0,left_mem_Icc.mpr f.h.R.le,1-l,0,EA f.A,fun z hz => ?_⟩
      rw [zero_smul,add_zero]
      exact hs.before hz (f.launch h) ho hl
    obtain ⟨i,r,hc⟩ := f.contact l
    refine ⟨r,hc.where_r,i,1-i,f.revenue l i r,fun z hz => ?_⟩
    have hm : f.node i r ∈ f.planes := Or.inr (Or.inl ⟨i,hc.unit,r,hc.where_r,rfl⟩)
    exact hs.read hz (hc.feasible h hl) rfl (b:=(f.node i r).2) hm
      (by change (f.node i r).2=(f.node i r).2-⟪f.mix i r,f.atY l i r⟫+⟪f.mix i r,f.atY l i r⟫
          ring)
  intro s u y hs'
  exact guard hs (Or.inr (Or.inr ⟨s,u,y,hs',rfl⟩))

include f in
theorem resistant (h : Fund q δ) (hz : (0:E) ∈ Z) :
    ∃ F : Smooth E, Model (δ^2) F ∧ F.f 0=1 ∧
      ∀ l i j : ℝ, 1-δ^2*q.cost ≤ F.f ((-i) • F.g 0+(-j) • F.g ((-l) • F.g 0)) := by
  obtain ⟨F,hF,h0,hs,hg⟩ := f.run h
  have ha : F.g 0= -(δ • f.A) := by simpa only [zero_sub] using (h0 0 hz).1
  refine ⟨F,hF,by simpa using (h0 0 hz).2,?_⟩
  intro l i j
  obtain ⟨r,hr,I,J,e,hv⟩ := hs l
  have hu := (hv 0 hz).1
  rw [zero_add,zero_sub] at hu
  obtain ⟨u,y,hy⟩ := f.h.root hr
  rw [ha,show (-l) • -(δ • f.A)=δ • l • f.A by module,hu]
  have ht := hg r u y hy ((-i) • -(δ • f.A)+(-j) • -(δ • (I • f.A+J • f.T r)))
  simpa only [inner_add_right,real_inner_smul_right,inner_neg_right,f.normal hy,f.GA,mul_zero,
    neg_zero,add_zero,sub_zero] using ht
end Frame

end Arc

end Coin.Trails
end PL01.Family
