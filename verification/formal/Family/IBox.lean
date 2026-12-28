import Family.OMinimax
/-! Homothetic sections and a resisting oracle for ill-conditioned convex PL functions. -/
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

/-- At height h, a centered convex section scales with the square root of h.
The bound H truncates the epigraph for compactness. -/
structure Cell (ε H : ℝ) (Y : E) (S : Set (E × ℝ)) : Prop where
  pos : 0 ≤ ε
  compact : IsCompact S
  convex : Convex ℝ S
  tip : (Y,0) ∈ S
  height : ∀ u ∈ S, 0 ≤ u.2 ∧ u.2 ≤ H
  raise : ∀ u ∈ S, ∀ d, u.2 ≤ d → d ≤ H → (u.1,d) ∈ S
  shrink : ∀ u ∈ S, ∀ b : ℝ, 0 ≤ b → b ≤ 1 → (Y+b • (u.1-Y),b^2*u.2) ∈ S
  size : ∀ u ∈ S, ‖u.1-Y‖^2 ≤ 2*ε*u.2

omit [CompleteSpace E]
namespace Cell
variable (B : Cell ε H Y S)
include B
lemma support (hu : u ∈ S) (h : Touch S u v) : 2*u.2 ≤ ⟪v,u.1-Y⟫ := by
  have hh : ∀ b : ℝ, 0 ≤ b → b < 1 → (1+b)*u.2 ≤ ⟪v,u.1-Y⟫ := by
    intro b hb hl
    have h1 := h _ (B.shrink _ hu b hb hl.le)
    simp only [price,inner_add_right,real_inner_smul_right,inner_sub_right] at h1
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
    rw [inner_sub_right]
    linarith only [h1]
  have ht : Tendsto (fun b : ℝ => (1+b)*u.2) (𝓝[<] (1:ℝ)) (𝓝 ((1+1)*u.2)) :=
    (show Continuous (fun b : ℝ => (1+b)*u.2) by fun_prop).continuousWithinAt
  have h2 := le_of_tendsto ht (b:=⟪v,u.1-Y⟫) (by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with b hb
    exact hh b hb.1.le hb.2)
  norm_num at h2
  exact h2

theorem bundle (he : 0 < ε) : Bundle ε 0 Y S := by
  refine ⟨he,le_rfl,B.compact,B.convex,by simpa [ht] using B.tip,?_,?_⟩
  · intro u hu
    simp only [wall,ht,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_div,
      zero_mul,zero_add]
    rw [div_le_iff₀ (by positivity)]
    linarith only [B.size _ hu]
  intro u hu v h _
  have hn := (B.height _ hu).1
  have h1 := (B.support hu h).trans (real_inner_le_norm _ _)
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow ‖v‖] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left (B.size _ hu) (sq_nonneg _))
  rcases hn.eq_or_lt with h0|h0
  · rw [←h0,mul_zero];positivity
  apply le_of_mul_le_mul_left _ h0
  linarith only [h3]

end Cell

def empty (E : Type*) [Zero E] (H : ℝ) : Set (E × ℝ) := {(0:E)} ×ˢ Icc 0 H

theorem base (hh : 0 ≤ H) : Cell 0 H (0:E) (empty E H) where
  pos := le_rfl
  compact := isCompact_singleton.prod isCompact_Icc
  convex := by
    intro x hx y hy a b ha hb hh
    exact ⟨convex_singleton (𝕜:=ℝ) (0:E) hx.1 hy.1 ha hb hh,convex_Icc (𝕜:=ℝ) 0 H hx.2 hy.2 ha hb hh⟩
  tip := ⟨rfl,le_rfl,hh⟩
  height _ h := h.2
  raise _ h _ hl hu := ⟨h.1,h.2.1.trans hl,hu⟩
  shrink _ h b hb hl := by
    have he : _ = (0:E) := h.1
    refine ⟨?_,mul_nonneg (sq_nonneg _) h.2.1,?_⟩
    · simp [he]
    exact (mul_le_of_le_one_left h.2.1 (pow_le_one₀ hb hl)).trans h.2.2
  size _ h := by
    have he : _ = (0:E) := h.1
    simp [he]

def addAxis (S : Set (E × ℝ)) (e : E) (κ s : ℝ) : Set (E × ℝ) :=
  {w | ∃ u ∈ S, ∃ z : ℝ, (s-z)^2 ≤ 2*κ*u.2 ∧ (u.1+z • e,u.2)=w}

variable (B : Cell ε H Y S)
include B
lemma add_compact (e : E) (hk : 0 < κ) (s : ℝ) : IsCompact (addAxis S e κ s) := by
  let r := √(2*κ*H)
  let K : Set ((E × ℝ) × ℝ) := (S ×ˢ Icc (s-r) (s+r)) ∩
    {v | (s-v.2)^2 ≤ 2*κ*v.1.2}
  let f (v : (E × ℝ) × ℝ) := (v.1.1+v.2 • e,v.1.2)
  have he : addAxis S e κ s=f '' K := by
    ext w
    constructor
    · rintro ⟨u,hu,z,hz,rfl⟩
      have h1 : |s-z| ≤ r := by
        unfold r
        rw [←Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (hz.trans
          (mul_le_mul_of_nonneg_left (B.height _ hu).2 (by positivity)))
      rw [abs_le] at h1
      exact ⟨(u,z),⟨⟨hu,by change s-r ≤ z ∧ z ≤ s+r;constructor <;> linarith⟩,hz⟩,rfl⟩
    rintro ⟨⟨u,z⟩,h,rfl⟩
    exact ⟨u,h.1.1,z,h.2,rfl⟩
  rw [he]
  exact ((B.compact.prod isCompact_Icc).inter_right (isClosed_le (by fun_prop)
    (by fun_prop))).image (show Continuous f by unfold f;fun_prop)

lemma added (he : ‖e‖=1) (hk : 0 < κ) (s : ℝ)
    (ho : ∀ u ∈ S, ⟪e,u.1⟫=0) :
    Cell (ε+κ) H (Y+s • e) (addAxis S e κ s) := by
  have he' := B.pos
  refine ⟨by positivity,add_compact B e hk s,?_,⟨(Y,0),B.tip,s,by simp,rfl⟩,?_,?_,?_,?_⟩
  · rintro _ ⟨u,hu,z,hz,rfl⟩ _ ⟨u',hu',z',hz',rfl⟩ a b ha hb hab
    refine ⟨_,B.convex hu hu' ha hb hab,a*z+b*z',?_,?_⟩
    · have h1 := mul_le_mul_of_nonneg_left hz ha
      have h2 := mul_le_mul_of_nonneg_left hz' hb
      have h3 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (z-z'))
      simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
      rw [show s-(a*z+b*z')=a*(s-z)+b*(s-z') by linear_combination -s*hab]
      have h4 : (a*(s-z)+b*(s-z'))^2+a*b*(z-z')^2=a*(s-z)^2+b*(s-z')^2 :=
        by linear_combination (a*(s-z)^2+b*(s-z')^2)*hab
      linarith only [h1,h2,h3,h4]
    simp only [Prod.fst_add,Prod.smul_fst,Prod.snd_add,Prod.smul_snd,
      Prod.mk_add_mk,Prod.smul_mk,mul_smul,smul_add,add_smul]
    congr 1
    abel
  · rintro _ ⟨u,hu,z,_,rfl⟩
    exact B.height u hu
  · rintro _ ⟨u,hu,z,hz,rfl⟩ d hl hd
    refine ⟨_,B.raise _ hu d hl hd,z,hz.trans (mul_le_mul_of_nonneg_left hl (by positivity)),rfl⟩
  · rintro _ ⟨u,hu,z,hz,rfl⟩ b hb hb'
    refine ⟨_,B.shrink _ hu b hb hb',s+b*(z-s),?_,?_⟩
    · dsimp
      linarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg b)]
    dsimp
    congr 1
    module
  rintro _ ⟨u,hu,z,hz,rfl⟩
  have hy : ⟪e,Y⟫=0 := ho _ B.tip
  dsimp
  rw [show u.1+z • e-(Y+s • e)=u.1-Y+(z-s) • e by module,norm_add_sq_real,
    real_inner_smul_right,real_inner_comm,inner_sub_right,ho _ hu,hy,norm_smul,
    Real.norm_eq_abs,he,mul_one,sq_abs]
  linarith only [hz,B.size _ hu]
