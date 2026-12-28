import Papers.PalmShape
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

namespace Arc.Shield
open Seeds
variable {q : Data} {s u y i j b x k c ε ω L R p ξ : ℝ} {Z : Set E}
variable {η : ℝ} {F : Smooth E} {P U₀ : E}
namespace Haven
variable (f : Haven E q ε ξ ω R)

lemma vary (h : f.Active (f.base X c i r) i r) (h' : f.Active (f.base X t j s) j s)
    (hc : 0 ≤ c) :
    dist (f.base X c i r) (f.base X t j s) ≤ (‖X‖+7)*dist c t := by
  let Y := f.base X c i r-f.base X t j s
  let W := (c-t) • (X+f.mix j s-f.A)
  have he : Y=c • (f.mix i r-f.mix j s)+W := by
    unfold Y W base tip
    module
  have hm : ‖Y‖^2 ≤ ‖W‖*‖Y‖ := by
    rw [←real_inner_self_eq_norm_sq]
    conv_lhs => lhs;rw [he]
    rw [inner_add_left,real_inner_smul_left]
    exact (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hc
      (h.mono h'))).trans ((abs_le.mp (abs_real_inner_le_norm W Y)).2)
  have hn : ‖Y‖ ≤ ‖W‖ := by nlinarith only [hm,norm_nonneg W]
  rw [dist_eq_norm,Real.dist_eq,mul_comm]
  refine hn.trans ?_
  rw [show W=(c-t) • (X+f.mix j s-f.A) from rfl,norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  linarith only [norm_sub_le (X+f.mix j s) f.A,norm_add_le X (f.mix j s),
    f.mix4 h'.unit h'.range,f.A3]

lemma curve_cont {I J : ℝ → ℝ}
    (h : ∀ c ∈ Icc (0:ℝ) t, f.Active (f.base X c (I c) (J c)) (I c) (J c)) :
    ContinuousOn (fun c => ‖f.base X c (I c) (J c)-f.A‖) (Icc 0 t) := by
  have hv : LipschitzOnWith ⟨‖X‖+7,by positivity⟩
      (fun c => f.base X c (I c) (J c)) (Icc 0 t) :=
    LipschitzOnWith.of_dist_le_mul fun _ hc _ hd => f.vary (h _ hc) (h _ hd) hc.1
  exact (hv.continuousOn.sub (continuousOn_const (c:=f.A))).norm

lemma closed_ball (l : ℝ) (ht : t ∈ Ioc (0:ℝ) 1)
    (hs : ∀ c ∈ Icc (0:ℝ) t, f.Small (c • V)) (he : t < 1 → R+100 ≤ t*‖V‖)
    (ho : ⟪f.A,V⟫=0) :
    ∃ c ∈ Ioc (0:ℝ) t, ∃ i r,
      f.Active (f.base (l • f.A+V) c i r) i r ∧
      ‖f.base (l • f.A+V) c i r-f.A‖ ≤ R ∧
      (c < 1 → ‖f.base (l • f.A+V) c i r-f.A‖=R) := by
  let X := l • f.A+V
  have ha : ∀ c ∈ Icc (0:ℝ) t, ∃ i r, f.Active (f.base X c i r) i r := by
    intro c hc
    rcases hc.1.eq_or_lt with h|h
    · refine ⟨1,0,?_⟩
      rw [←h]
      simpa [base,tip] using f.root_active f.small0
    exact f.contact l ⟨h,hc.2.trans ht.2⟩ (hs _ hc)
  choose! I J h using ha
  let g := fun c => ‖f.base X c (I c) (J c)-f.A‖
  have hg : g 0=0 := by simp [g,base,tip]
  have hb := h t (right_mem_Icc.mpr ht.1.le)
  rcases lt_or_ge (g t) R with hv|hv
  · refine ⟨_,right_mem_Ioc.mpr ht.1,_,_,hb,hv.le,fun hd => ?_⟩
    have hx : ‖V‖ ≤ ‖X‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [show X=l • f.A+V from rfl,norm_add_sq_real,real_inner_smul_left,ho]
      linarith only [sq_nonneg ‖l • f.A‖]
    have hy : t*‖X+f.mix (I t) (J t)-f.A‖ < R := by
      simpa only [g,base,tip,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1] using hv
    have hu : ‖X‖ ≤ ‖X+f.mix (I t) (J t)-f.A‖+7 := by
      have hm := norm_sub_le (X+f.mix (I t) (J t)-f.A) (f.mix (I t) (J t)-f.A)
      rw [show X+f.mix (I t) (J t)-f.A-(f.mix (I t) (J t)-f.A)=X by abel] at hm
      linarith only [hm,norm_sub_le (f.mix (I t) (J t)) f.A,f.A3,f.mix4 hb.unit hb.range]
    exfalso
    linarith only [mul_le_mul_of_nonneg_left (hx.trans hu) ht.1.le,he hd,hy,ht.2]
  obtain ⟨c,hc,hu⟩ := intermediate_value_Icc ht.1.le (f.curve_cont h)
    (show R ∈ Icc (g 0) (g t) from ⟨hg.le.trans f.room.pos.le,hv⟩)
  have hp : 0 < c := hc.1.lt_of_ne (by
    intro h'
    rw [←h'] at hu
    exact f.room.pos.ne (hg.symm.trans hu))
  exact ⟨_,⟨hp,hc.2⟩,_,_,h _ hc,hu.le,fun _ => hu⟩

end Haven

end Arc.Shield

end Coin.Trails
end PL01.Family
