import Family.RFrame
/-! Scalar responses covering every possible projection of the second query. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Coin

open Interp Oracle


variable {a δ h : ℝ}

lemma Small.speed (t : Small a δ) :
    (1+(1-7*δ/4)^2)/width a δ+1^2/mid a δ ≤ 1/2 := by
  have hw : 0 < 4+4*a := by linarith only [t.lo]
  have hm : 0 < 2+4*a := by linarith only [t.lo]
  have hf : 0 < 1-δ := by linarith only [t.tiny]
  have ha : 0 < 1+a := by linarith only [t.lo]
  have ht : 2/(4+4*a)+1/(2+4*a)=1/2 := by
    field_simp
    linarith only [t.root]
  have he : (1+(1-7*δ/4)^2)/(4+4*a) ≤ 2/(4+4*a)-δ/2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left t.hi t.pos.le,
      mul_le_mul_of_nonneg_left t.tiny t.pos.le,t.pos]
  rw [width,mid,←div_div,←div_div,←add_div,div_le_iff₀ hf,one_pow]
  linarith only [he,ht]

def Small.high (t : Small a δ) (hh : 2.16 ≤ h) : Sheet a δ h where
  D := mid a δ
  i := h
  j := 1
  c := 1-7*δ/4
  b := 1
  r := mid a δ
  dim := by linarith only [t.sizes.2.2.1]
  height := ⟨by linarith only [t.sizes.2.2.1],le_rfl⟩
  rate := le_rfl
  speed := t.speed
  forward := by linarith
  backward := by linarith
  active := by linarith
  base := Or.inr (by
    have hw : 0 < width a δ := by linarith only [t.sizes.1]
    linarith only [mul_le_mul_of_nonneg_right hh hw.le,t.sizes.1,t.sizes.2.2.2])
  tail := by linarith only [t.sizes.2.2.1,t.sizes.2.1]

lemma Small.slow (t : Small a δ) : (1+1^2)/width a δ+(9/10)^2/3.94 ≤ 1/2 := by
  have hw : 0 < width a δ := by linarith only [t.sizes.1]
  field_simp
  linarith only [t.sizes.1]

def Small.zero (t : Small a δ) (hh : h ≤ 0) : Sheet a δ h where
  D := 3.94
  i := 1
  j := 0
  c := 1
  b := 9/10
  r := 0
  dim := by norm_num
  height := ⟨le_rfl,by linarith only [t.sizes.2.2.1]⟩
  rate := by linarith only [t.pos]
  speed := t.slow
  forward := by linarith
  backward := by linarith
  active := by linarith
  base := Or.inl ⟨le_rfl,by linarith⟩
  tail := by
    have hw : 0 < width a δ := by linarith only [t.sizes.1]
    linarith only [mul_nonpos_of_nonpos_of_nonneg hh hw.le,t.sizes.1,t.sizes.2.2.2]

def Small.low (t : Small a δ) {j : ℝ} (hj : j ∈ Icc (0:ℝ) 1)
    (he : (9/10)*h*width a δ=j*((81/100)*width a δ+3.94)) : Sheet a δ h where
  D := 3.94
  i := h+1-(9/10)*j
  j := j
  c := 1
  b := 9/10
  r := j*3.94/(9/10)
  dim := by norm_num
  height := ⟨by linarith only [hj.1],by linarith only [hj.2,t.sizes.2.2.1]⟩
  rate := by linarith only [t.pos]
  speed := t.slow
  forward := by linarith
  backward := by linarith
  active := by linarith only [he,congrArg (fun u => j*u) he]
  base := Or.inl ⟨le_rfl,by linarith only [he]⟩
  tail := by
    have hw : 0 < width a δ := by linarith only [t.sizes.1]
    have hk := mul_nonneg hj.1 (sub_nonneg.mpr hj.2)
    have hg := mul_le_mul_of_nonneg_right hj.2 hw.le
    have hi := mul_le_mul_of_nonneg_left t.sizes.2.1 hj.1
    linarith only [he,congrArg (fun u => j*u) he,hi,hj.1,hj.2,t.sizes.1,t.sizes.2.2.2,hk,hg]

def Small.last (t : Small a δ) (hh : h ≤ 2.16)
    (he : (81/100)*width a δ+3.94 ≤ (9/10)*h*width a δ) : Sheet a δ h where
  D := 3.94
  i := h+1/10
  j := 1
  c := 1
  b := 9/10
  r := (h-9/10)*width a δ/10+3.94
  dim := by norm_num
  height := by
    have hw : 0 < width a δ := by linarith only [t.sizes.1]
    exact ⟨by linarith only [he],by linarith only [mul_le_mul_of_nonneg_right hh hw.le,
      t.sizes.2.1,t.sizes.2.2.1]⟩
  rate := by linarith only [t.pos]
  speed := t.slow
  forward := by linarith
  backward := by linarith
  active := by linarith
  base := Or.inl ⟨le_rfl,by linarith only [he]⟩
  tail := by linarith only [t.sizes.2.1,t.sizes.2.2.2]

def Small.plan (t : Small a δ) (h : ℝ) : Sheet a δ h :=
  if hh : 2.16 ≤ h then t.high hh
  else if hn : h ≤ 0 then t.zero hn
  else if he : (81/100)*width a δ+3.94 ≤ (9/10)*h*width a δ then t.last (le_of_not_ge hh) he
  else
    have hw : 0 < width a δ := by linarith only [t.sizes.1]
    have hp : 0 < h := lt_of_not_ge hn
    have hr : 0 < (81/100)*width a δ+3.94 := by positivity
    t.low (j:=(9/10)*h*width a δ/((81/100)*width a δ+3.94))
      ⟨by positivity,(div_le_one hr).mpr (le_of_not_ge he)⟩ (div_mul_cancel₀ _ hr.ne').symm
