import Family.IPBasis
/-! Necessity via a contractive inverse map and global upper quadratics. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

variable {a m : ℝ} {S : Set (Site E)} {K : Set (E × ℝ)} {F : Smooth E}

def sample (F : Smooth E) (x : E) : Site E := ⟨x,F.f x,F.g x⟩

/-- The inverse upper envelope as a set of shifted pairs. -/
def above (F : Smooth E) (m : ℝ) : Set (E × ℝ) :=
  {u | TopQuad F u.1 (2*energy m u)}

lemma seed (F : Smooth E) (m : ℝ) (x : E) :
    (sample F x).lift m ∈ above F m := by
  change TopQuad F (x-F.g x) (2*energy m _)
  rw [Site.energy_lift]
  convert upper_quad F x using 2
  simp only [Site.rest,sample]
  ring

lemma tangent (hm : m ≤ 1/2) (hl : Strong F (-m/(1-m))) (x : E) :
    Support (above F m) m ((sample F x).lift m) (F.g x) := by
  rw [support_iff]
  intro u hu
  have hp : 0 < 1-m := by linarith
  have hi : -m/(1-m) < 1 := by rw [div_lt_iff₀ hp]; linarith
  have h := hl.major hi (show TopQuad F u.1 (2*energy m u) from hu) x
  let v := u.1-(x-F.g x)
  rw [show F.g x-(x-u.1) = v by unfold v;abel,
    show x-u.1 = F.g x-v by unfold v;abel, norm_sub_sq_real (F.g x) v,
    show 1- -m/(1-m)=(1-m)⁻¹ by field_simp;ring,div_inv_eq_mul] at h
  rw [Site.energy_lift]
  change F.f x-‖F.g x‖^2/2+⟪F.g x,v⟫-m/2*‖v‖^2 ≤ _
  linarith only [h]

lemma above_iff (hm : m ≤ 1/2) (hl : Strong F (-m/(1-m))) (u : E × ℝ) :
    u ∈ above F m ↔ ∀ x : E, ((sample F x).lift m).2+
      ⟪F.g x+m • (x-F.g x),u.1-(x-F.g x)⟫ ≤ u.2 := by
  refine ⟨fun hu x => tangent hm hl x u hu, ?_⟩
  intro h x
  have s : Support {u} m ((sample F x).lift m) (F.g x) := by
    rintro _ rfl
    exact h x
  have hi := s.weak (mem_singleton u)
  rw [Site.energy_lift] at hi
  let v := u.1-(x-F.g x)
  change F.f x-‖F.g x‖^2/2+⟪F.g x,v⟫-m/2*‖v‖^2 ≤ _ at hi
  rw [show x-u.1 = F.g x-v by unfold v;abel,norm_sub_sq_real]
  linarith only [hi, mul_nonneg (by linarith : 0≤1-m) (sq_nonneg ‖v‖)]

lemma descent_calc {D H R t : ℝ} (ha : 0 < a) (hm : m ≤ 1/2)
    (ht : 0 < t) (ht' : t < 1)
    (he : D + t*R - m/2*t^2*R ≤ H) (hp : 2*a*D ≤ R) :
    D + t*R/2 ≤ factor a m t * H := by
  rw [factor,div_mul_eq_mul_div,le_div_iff₀ (den_pos ha hm ht ht')]
  have hh : 0 ≤ t-m*t^2 := by
    rw [show t-m*t^2=t*(1-m*t) by ring]
    exact mul_nonneg ht.le (by nlinarith)
  unfold denominator
  linarith only [mul_le_mul_of_nonneg_left hp hh,
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+a*t)]

lemma force (ha : 0 < a) (hm : m ≤ 1/2)
    (hl : Strong F (-m/(1-m))) (hp : PL F (a/(1+a)))
    {u : E × ℝ} (hu : u ∈ above F m) (n : ℕ) :
    ∃ v ∈ above F m, Next a m (time n) u v := by
  let t := time n
  have ht : 0 < t := time_pos n
  have ht' : t < 1 := time_lt n
  obtain ⟨J⟩ := Inverse.exists_inv F (sub_pos.mpr ht') (sub_lt_self 1 ht)
  let x := J.P u.1
  have he : u.1-(x-F.g x) = t • F.g x := by
    have h : x-u.1=(1-t) • F.g x := J.center _
    rw [sub_smul,one_smul] at h
    rw [show u.1-(x-F.g x)=F.g x-(x-u.1) by abel,h]
    abel
  refine ⟨_,seed F m x,?_⟩
  let v := (sample F x).lift m
  have e : u.1-v.1=t • F.g x := he
  have h := (tangent hm hl x).weak hu
  change energy m v + ⟪F.g x,u.1-v.1⟫ - m/2*‖u.1-v.1‖^2 ≤ _ at h
  rw [e,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
    abs_of_pos ht,mul_pow] at h
  change energy m v + ‖v.1-u.1‖^2/(2*t) ≤ factor a m t * energy m u
  rw [norm_sub_rev,e,norm_smul,Real.norm_eq_abs,abs_of_pos ht,
    show (t*‖F.g x‖)^2/(2*t)=t*‖F.g x‖^2/2 by field_simp]
  refine descent_calc ha hm ht ht' ?_ ?_
  · linarith only [h]
  · have hpl := hp x
    field_simp at hpl
    rw [show v=(sample F x).lift m from rfl,Site.energy_lift]
    simp only [Site.rest,sample]
    linarith only [hpl]

lemma necessary (ha : 0 < a) (hm : m ≤ 1/2)
    (hf : Realizes F (a/(1+a)) (-m/(1-m)) S) :
    Rules a m S (above F m) := by
  obtain ⟨hl,hp,hn,h⟩ := hf
  have he (s : Site E) (hs : s ∈ S) : s = sample F s.x := by
    rw [sample,(h s hs).1,(h s hs).2]
  refine ⟨fun s hs => ?_,fun u hu => ?_,fun s hs => ?_,?_,fun _ hu n =>
    force ha hm hl hp hu n⟩
  · rw [he s hs]
    exact seed _ _ _
  · have hv := hu u.1
    rw [sub_self,norm_zero] at hv
    linarith only [hv,show 0 ≤ F.f u.1 from hn.1 (mem_range_self _)]
  · rw [he s hs]
    exact tangent hm hl _
  · intro u hu v hv
    rw [above_iff hm hl]
    intro x
    have h₁ := (above_iff hm hl u).mp hu x
    have h₂ := (above_iff hm hl v).mp hv x
    simp only [half,Prod.fst_add,Prod.smul_fst,Prod.snd_add,Prod.smul_snd,smul_eq_mul,
      inner_sub_right,inner_add_right,real_inner_smul_right] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
