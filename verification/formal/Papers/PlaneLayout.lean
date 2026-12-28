import Papers.PlaneAxes
import Papers.StableHull
/-! A small offset from the straight reference. All choices here precede the choice of grid. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.PlaneTest
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c p T K h ε δ r d x y : ℝ} {i j k n : ℕ}

open CurveHull (Stable)

structure Layout (a m : ℝ) where
  ha : 0<a
  hm : m≤1/2
  pos : 0<a+m
  u : ℝ
  c : ℝ
  b : ℝ
  d : ℝ
  d0 : ℝ
  δ : ℝ
  hu : 0<u
  hc : 0<c
  hb : 0<b
  hd : 4*c<d
  low : d0/2<d
  tilt : 0 < a+m*u-m*c
  eq : 2*a*u + m*(u^2+c^2) = a
  slope : 2*a*b*c=(a+m)*u
  length : d=1-u-c
  mid : 0<d0 ∧ d0<1
  close : |d-d0|+2*c < δ

def root (a m r : ℝ) := 1/(1+√((a+m*(1+r^2))/a))

lemma root_pos (a m r : ℝ) : 0 < root a m r := by unfold root;positivity
lemma root_lt (ha : 0<a) (hp : 0<a+m) : root a m 0 < 1 := by
  unfold root
  have h : 0<a+m*(1+(0:ℝ)^2) := by simpa using hp
  have hs := sqrt_pos.mpr (div_pos h ha)
  exact (div_lt_one (by positivity)).mpr (by linarith)

lemma balance (ha : 0<a) (hp : 0<a+m*(1+r^2)) :
    2*a*root a m r + m*((root a m r)^2+(r*root a m r)^2) = a := by
  have he := sq_sqrt (div_pos hp ha).le
  have he' := (eq_div_iff ha.ne').mp he
  unfold root
  field_simp
  linear_combination -he'

theorem layout [FiniteDimensional ℝ E] (B : Axes E) (ha : 0<a) (hm : m≤1/2) (hp : 0<a+m) :
    ∃ L : Layout a m, Stable a m L.d0 B.e L.δ := by
  let U := root a m
  let C := fun r => r*U r
  let D := fun r => 1-U r-C r
  have hu := root_pos a m 0
  have hl := root_lt ha hp
  have e : C 0=0 := by simp [C]
  have he : D 0=1-U 0 := by unfold D;rw [e,sub_zero]
  have h0 : 0<D 0 ∧ D 0<1 := by rw [he];unfold U;constructor <;> linarith
  have hb := balance (r:=0) ha (by simpa using hp)
  have hg : m*(1-D 0)^2 < a := by
    rw [he,sub_sub_cancel]
    unfold U
    simp only [zero_mul,zero_pow (by decide : 2≠0),add_zero] at hb
    nlinarith
  obtain ⟨δ,hδ,hS⟩ := CurveHull.stable ha h0.1 h0.2 B.l hg
  have ht : 0<a+m*U 0-m*C 0 := by
    rw [e,mul_zero,sub_zero]
    unfold U
    linarith only [mul_pos hp hu,mul_pos ha (sub_pos.mpr hl)]
  have cu : Continuous U := by unfold U root;fun_prop (disch:=intro;positivity)
  have cc : Continuous C := continuous_id.mul cu
  have cd : Continuous D := by unfold D;fun_prop
  have hf : ∀ᶠ r in 𝓝 (0:ℝ),
      0<a+m*(1+r^2) ∧ 4*C r<D r ∧ D 0/2<D r ∧ 0<a+m*U r-m*C r ∧
      |D r-D 0|+2*C r<δ := by
    have h₀ : Continuous (fun r : ℝ => a+m*(1+r^2)) := by fun_prop
    have h₁ : Continuous (fun r => a+m*U r-m*C r) := by fun_prop
    have h₂ : Continuous (fun r => |D r-D 0|+2*C r) := by fun_prop
    exact ((h₀.tendsto _).eventually (lt_mem_nhds (by simpa using hp))).and
      ((((cc.tendsto _).const_mul 4).eventually_lt (cd.tendsto _) (by simpa [e] using h0.1)).and
        (((cd.tendsto _).eventually (lt_mem_nhds (show D 0/2<D 0 by linarith [h0.1]))).and
          (((h₁.tendsto _).eventually (lt_mem_nhds ht)).and
            ((h₂.tendsto _).eventually (gt_mem_nhds (by simpa [e] using hδ))))))
  obtain ⟨r,hr,h1,h2,h3,h4,h5⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0<r from self_mem_nhdsWithin).and
    (hf.filter_mono nhdsWithin_le_nhds)).exists
  have hu' : 0<U r := root_pos a m r
  have hc : 0<C r := mul_pos hr hu'
  let b := (a+m)*U r/(2*a*C r)
  have hb' : 0<b := div_pos (mul_pos hp hu') (by positivity)
  exact ⟨⟨ha,hm,hp,U r,C r,b,D r,D 0,δ,hu',hc,hb',h2,h3,h4,balance ha h1,
    by unfold b;field_simp,rfl,h0,h5⟩,hS⟩

end PL01.Family.Interp.PlaneTest
