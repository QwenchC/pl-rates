import Family.ILower
/-! Converting a family of affine bounds into an objective bound. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle

namespace Ill
open Module Submodule
variable {ε κ H s t z : ℝ} {Y e x v : E} {S : Set (E × ℝ)} {u : E × ℝ}
variable {p r w d ρ C b B : ℝ} {F : Smooth E} {S' : E}

/-- A global PL inequality controls the Moreau envelope at every scale. -/
lemma proximal (hp : 0 < p) (hl : 0 < r) (H : PL F p) (x : E) :
    ∃ z : E, (p+r)*(F.f z+r/2*‖z-x‖^2) ≤ r*F.f x := by
  by_cases h : F.f x ≤ 0
  · refine ⟨x,?_⟩
    simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      mul_zero,add_zero]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hp.le h]
  push Not at h
  let w := √(2*p*F.f x)
  have hw : 0 < w := by unfold w;positivity
  have e : w^2 = 2*p*F.f x := Real.sq_sqrt (by positivity)
  let T := w/(p+r)
  have ht : 0 < T := by unfold T;positivity
  have eq : (p+r)*T=w := mul_div_cancel₀ _ (by positivity)
  have hs : p*T < w := by linarith only [eq,mul_pos hl ht]
  have level (t : ℝ) (_ : t ∈ Icc 0 T) (u : E)
      (hh : F.f x-w*t+p/2*t^2 < F.f u) : w-p*t < ‖F.g u‖ := by
    by_contra! hn
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) hn 2
    linarith only [e,h₁,H u,mul_lt_mul_of_pos_left hh hp]
  obtain ⟨Y,V,h₀,hD,hc⟩ := clipped_descent (L:=1) x F.grad zero_le_one
    (by simpa using F.lip) hp ht hs level
  have hi := right_mem_Icc.mpr ht.le
  have hY : ‖Y T‖ ≤ T := by
    have hh := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t h => (hD t h).1) (fun t h => (hD t h).2) (left_mem_Icc.mpr ht.le) hi
    simpa [h₀,Real.norm_eq_abs,abs_of_pos ht] using hh
  refine ⟨x+Y T,?_⟩
  rw [add_sub_cancel_left]
  have hc' : F.f (x+Y T)+r/2*‖Y T‖^2 ≤ F.f x-w*T/2 := by
    linarith only [hc T hi,congrArg (fun s => s*T) eq,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hY 2) hl.le]
  linarith only [mul_le_mul_of_nonneg_left hc' (add_pos hp hl).le,
    congrArg (fun s => s*w) eq,e]

def price (p d ρ C : ℝ) := 1/(2*p*d*C^2)+1/(ρ*C)

lemma price_pos (hp : 0 < p) (hd : 0 < d) (hr : 0 < ρ) (hc : 0 < C) :
    0 < price p d ρ C := by unfold price;positivity

lemma price_mono (hp : 0 < p) (hd : 0 < d) (hr : 0 < ρ) (hw : 0 < w) (hc : w ≤ C) :
    price p d ρ C ≤ price p d ρ w := by
  have := hw.trans_le hc
  exact add_le_add (one_div_le_one_div_of_le (by positivity) (by gcongr))
    (one_div_le_one_div_of_le (by positivity) (by gcongr))

def Fence (F : Smooth E) (x U : E) (d ρ C b : ℝ) :=
  ∀ z, F.f x+ρ*C*(F.f x-F.f z)+ρ*⟪U,z-x⟫+d*‖U‖^2 ≤ b

omit [CompleteSpace E] in
lemma square_cost (hd : 0 < d) (ρ : ℝ) (X U : E) :
    -(ρ^2/(4*d))*‖X‖^2 ≤ ρ*⟪U,X⟫+d*‖U‖^2 := by
  have h := sq_nonneg ‖(2*d) • U+ρ • X‖
  rw [norm_add_sq_real,real_inner_smul_right,real_inner_smul_left,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow _ ‖U‖,mul_pow _ ‖X‖,sq_abs,sq_abs] at h
  field_simp
  linarith only [h]

theorem Fence.cap (H : Fence F x S' d ρ C b) (hp : 0 < p) (hd : 0 < d) (hr : 0 < ρ)
    (hc : 0 < C) (hpl : PL F p) : F.f x ≤ price p d ρ C*(b-F.f x) := by
  let r := ρ/(2*d*C)
  have h : 0 < r := by unfold r;positivity
  obtain ⟨z,hz⟩ := proximal hp h hpl x
  have hx : ρ*C*(F.f x-(F.f z+r/2*‖z-x‖^2)) ≤ b-F.f x := by
    have e : ρ*C*r=ρ^2/(2*d) := by unfold r;field_simp
    have e' : ρ*C*r/2*‖z-x‖^2=ρ^2/(4*d)*‖z-x‖^2 := by rw [e];ring
    linarith only [H z,e',square_cost hd ρ (z-x) S']
  have E' : price p d ρ C=((p+r)/(ρ*C*p)) := by
    unfold price r
    field_simp
    ring
  rw [E',div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hx (add_pos hp h).le,
    mul_le_mul_of_nonneg_left hz (mul_pos hr hc).le]
