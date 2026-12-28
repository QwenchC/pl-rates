import Papers.ProfilePolynomial
open Real Set Filter Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Profile
variable {p z v t c q x y r : ℝ} {Q Z : ℝ → ℝ}

lemma close_root (ht : t∈Ioc (0:ℝ) (1/2)) (x : ℝ) :
    |zed t-x|≤2*|x-t*(c₀+error x)| := by
  have h := (fixed ht).1
  unfold error at *
  rcases le_total x (zed t) with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)]
    linarith only [h,mul_le_mul_of_nonneg_left (arctan_strictMono.monotone e) ht.1.le,
      mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr e),neg_le_abs (x-t*(c₀+(x-arctan x)))]
  rw [abs_of_nonpos (sub_nonpos.mpr e)]
  linarith only [h,mul_le_mul_of_nonneg_left (arctan_strictMono.monotone e) ht.1.le,
    mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr e),le_abs_self (x-t*(c₀+(x-arctan x)))]

lemma small : ∀ᶠ t in right, t∈Ioc (0:ℝ) (1/2) ∧ 0≤approx t ∧ approx t≤2*t := by
  let g (t : ℝ) := c₀+c₀^3*t^3/3-c₀^5*t^5/5+c₀^5*t^6/3
  have h : Continuous g := by unfold g;fun_prop
  have H : ∀ᶠ t in 𝓝 (0:ℝ),g t∈Ioo (0:ℝ) 2 :=
    h.continuousAt (x:=0) (isOpen_Ioo.mem_nhds (by
      rw [show g 0=c₀ by simp [g]]
      exact ⟨cp,by linarith only [cu]⟩))
  filter_upwards [H.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT (show (0:ℝ)<1/2 by norm_num)] with t hg ht
  rw [show approx t=g t*t by unfold approx g;ring]
  exact ⟨Ioo_subset_Ioc_self ht,mul_nonneg hg.1.le ht.1.le,mul_le_mul_of_nonneg_right hg.2.le ht.1.le⟩

lemma root_series : (fun t => zed t-approx t) =O[right] (fun t : ℝ => t^8) := by
  obtain ⟨d,hd⟩ := isBigO_iff.mp residual
  apply IsBigO.of_bound (2*(d+128/7))
  filter_upwards [hd,small] with t he ht
  have hp := ht.1.1
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤ t^8)] at he ⊢
  have ha := atan_remainder ht.2.1
  have hh := pow_le_pow_left₀ ht.2.1 ht.2.2 7
  apply (close_root ht.1 (approx t)).trans
  rw [abs_le] at he ha
  apply le_trans (b:=2*((d+128/7)*t^8)) _ (by exact le_of_eq (by ring))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [abs_le]
  constructor <;> linarith only [he.1,he.2,mul_le_mul_of_nonneg_left ha.1 hp.le,
    mul_le_mul_of_nonneg_left ha.2 hp.le,mul_le_mul_of_nonneg_left hh hp.le]

lemma power_series : (fun t => zed t^4-approx t^4) =O[right] (fun t : ℝ => t^11) := by
  obtain ⟨d,hd⟩ := isBigO_iff.mp root_series
  apply IsBigO.of_bound (32*d)
  filter_upwards [hd,small] with t he ht
  have hp := ht.1.1
  obtain ⟨_,hz,hu⟩ := fixed ht.1
  have h0 := (mul_pos cp hp).le.trans hz
  have h1 := ht.2.1
  have h2 := ht.2.2
  have hs : zed t+approx t ≤ 4*t := by linarith only [h2,hu]
  have hh : zed t^2+approx t^2≤8*t^2 := by
    linarith only [pow_le_pow_left₀ h0 hu 2,pow_le_pow_left₀ h1 h2 2]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤ t^8)] at he
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤ t^11),
    show zed t^4-approx t^4=(zed t-approx t)*(zed t+approx t)*(zed t^2+approx t^2) by ring,
    abs_mul,abs_mul,abs_of_nonneg (add_nonneg h0 h1),
    abs_of_nonneg (add_nonneg (sq_nonneg (zed t)) (sq_nonneg (approx t)))]
  have hn := (abs_nonneg _).trans he
  apply (mul_le_mul (mul_le_mul he hs (by positivity) hn) hh (by positivity)
    (mul_nonneg hn (by positivity))).trans
  exact le_of_eq (by ring)

end PL01.Family.TwoQuery.Profile
