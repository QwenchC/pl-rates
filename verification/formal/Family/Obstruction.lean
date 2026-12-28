import Family.FullLine
import Family.Forced
/-! A strict obstruction to realizing the multistep line-search supremum. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {g : E} {w τ c b₀ S ε d r η : ℝ}
variable [CompleteSpace E] {F : Smooth E} {x y : E}

namespace Tight
variable {z : E}

theorem projected (H : Tight κ F x y) (J : Tight κ F y z) :
    2*(F.f (step F (1+κ.d+κ.Q) x)-F.f y) ≤
      (κ.n*κ.d^2-κ.m*κ.Q)*‖F.g y‖^2 := by
  have hh := upper_quad F z (step F (1+κ.d+κ.Q) x)
  have he : step F (1+κ.d+κ.Q) x-(z-F.g z) = (1+κ.d) • F.g y := by
    rw [H.rigidity J,J.move,H.move,step,step,step];module
  rw [he,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hh
  have h1 := J.active.2
  rw [slack,excess,show y-(z-F.g z)=(1+κ.d) • F.g y+F.g z by rw [J.move,step];module,
    show F.g y-((1+κ.d) • F.g y+F.g z)= -(κ.d • F.g y+F.g z) by module,
    norm_neg,norm_add_sq_real,norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_left,J.orthogonal] at h1
  rw [J.hit,J.active.1] at hh
  rw [J.active.1] at h1
  unfold Param.n at h1 ⊢
  linarith only [hh,h1]

theorem distinct (H : Tight κ F x y) :
    step F (1+κ.d+κ.Q) x ≠ y := by
  intro he
  have hh : κ.Q • F.g x = (0:E) := by
    rw [H.move,step,step] at he
    calc
      _ = (x-(1+κ.d) • F.g x)-(x-(1+κ.d+κ.Q) • F.g x) := by module
      _ = _ := sub_eq_zero.mpr he.symm
  exact (smul_ne_zero κ.Qpos.ne' (norm_pos_iff.mp H.pos_grad)) hh

end Tight

def Blocks (κ : Param) : Prop := κ.n*κ.d^2 ≤ κ.m*κ.Q

lemma Param.general_blocks (hm : κ.m=1/2) : Blocks κ := by
  have h1 : κ.d^2 < κ.Q := (sq_lt_sq₀ κ.dpos.le (rho_pos _ _).le).mpr
    (crit_gap_high κ (star_spec κ).1.le)
  unfold Blocks Param.n
  rw [hm]
  linarith

def UniqueAt (F : Smooth E) (x y : E) := ∀ h : ℝ, 0 < h →
  F.f (step F h x) ≤ F.f y → step F h x=y

lemma strict_two (hb : Blocks κ) (hp : PL F κ.p) (hl : Strong F κ.lower)
    (hn : ∀ u,0 ≤ F.f u) (hx : 0 < F.f x) (hy : UniqueAt F x y)
    (h0 : F.f y ≤ κ.Q*F.f x) :
    F.f (step F (1+κ.d) y) < κ.Q^2*F.f x := by
  have h1 := κ.star_bound hp hl hn y
  have h2 := mul_le_mul_of_nonneg_left h0 κ.Qpos.le
  by_contra! h
  rw [pow_two,mul_assoc] at h
  have hh : F.f y=κ.Q*F.f x := le_antisymm h0 (le_of_mul_le_mul_left (h.trans h1) κ.Qpos)
  have H : Tight κ F x y :=
    ⟨hp,hl,hn,hx,(hy _ (add_pos zero_lt_one κ.dpos) ((κ.star_bound hp hl hn x).trans_eq hh.symm)).symm,hh⟩
  have J : Tight κ F y (step F (1+κ.d) y) := ⟨hp,hl,hn,H.pos_y,rfl,le_antisymm h1 (h2.trans h)⟩
  exact H.distinct (hy _ (add_pos (add_pos zero_lt_one κ.dpos) κ.Qpos)
    (by
      have h3 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) (sq_nonneg ‖F.g y‖)
      linarith only [H.projected J,h3]))

lemma strict_chain (hb : Blocks κ) (hp : PL F κ.p) (hl : Strong F κ.lower)
    (hn : ∀ u,0 ≤ F.f u) (X : ℕ → E) (hx : 0 < F.f (X 0))
    (hy : UniqueAt F (X 0) (X 1)) (N : ℕ) (hN : 2 ≤ N)
    (hu : ∀ i < N, F.f (X (i+1)) ≤ F.f (step F (1+κ.d) (X i))) :
    F.f (X N) < κ.Q^N*F.f (X 0) := by
  induction N,hN using Nat.le_induction with
  | base =>
    exact (hu 1 (by decide)).trans_lt (strict_two hb hp hl hn hx hy
      ((hu 0 (by decide)).trans (κ.star_bound hp hl hn _)))
  | succ N hn' ih =>
    rw [pow_succ',mul_assoc]
    exact ((hu N (Nat.lt_succ_self N)).trans (κ.star_bound hp hl hn _)).trans_lt
      (mul_lt_mul_of_pos_left (ih (fun i hi => hu i (Nat.lt_succ_of_lt hi))) κ.Qpos)

variable {L μ ν f₀ : ℝ} {f : E → ℝ} {g' : E → E} {I : Set ℝ}

lemma translate_first (H : Range L μ ν) (B : Objective f g' L μ f₀) (hI : Ioi 0 ⊆ I)
    (h : ∀ z, LineMove f g' I x z ↔ z=y) :
    UniqueAt (B.normalize H.pos) x y := by
  intro t ht ht'
  have he : step (B.normalize H.pos) t = gd (t/L) g' := by
    rw [← B.step_eq H.pos,div_mul_cancel₀ _ H.pos.ne']
  rw [he] at ht' ⊢
  change L⁻¹*(f (gd (t/L) g' x)-f₀) ≤ L⁻¹*(f y-f₀) at ht'
  obtain ⟨_,_,_,hm⟩ := (h y).2 rfl
  exact (h _).1 ⟨_,hI (div_pos ht H.pos),rfl,fun s hs =>
    (sub_le_sub_iff_right f₀ |>.mp (le_of_mul_le_mul_left ht' (inv_pos.mpr H.pos))).trans (hm s hs)⟩

theorem strict_line (H : Range L μ ν) (B : Objective f g' L μ f₀)
    (hl : Lower f g' ν) (hI : Ioi 0 ⊆ I)
    (hi : Interior (μ/L) (ν/L)) (hb : Blocks (param hi)) (X : ℕ → E) (hx : f₀ < f (X 0))
    (hy : ∀ z, LineMove f g' I (X 0) z ↔ z=X 1) (N : ℕ) (hN : 2 ≤ N)
    (hu : ∀ i < N, LineMove f g' I (X i) (X (i+1))) :
    f (X N)-f₀ < lineRate L μ ν^N*(f (X 0)-f₀) := by
  have hp := B.normalized_pl H.pos
  have hh := normalize_lower B H.pos hl
  rw [← param_p hi] at hp
  rw [← param_lower hi] at hh
  have h0 : 0 < (B.normalize H.pos).f (X 0) := mul_pos (inv_pos.mpr H.pos) (sub_pos.mpr hx)
  have h1 (i : ℕ) (hu' : i < N) : (B.normalize H.pos).f (X (i+1)) ≤
      (B.normalize H.pos).f (step (B.normalize H.pos) (1+(param hi).d) (X i)) := by
    let t := 1+(param hi).d
    have ht : 0 < t := add_pos zero_lt_one (param hi).dpos
    have he : step (B.normalize H.pos) t = gd (t/L) g' := by
      rw [← B.step_eq H.pos,div_mul_cancel₀ _ H.pos.ne']
    obtain ⟨_,_,_,hm⟩ := hu i hu'
    rw [he]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hm _ (hI (div_pos ht H.pos))) f₀)
      (inv_pos.mpr H.pos).le
  have h := strict_chain hb hp hh (B.normalized_nn H.pos) X h0 (translate_first H B hI hy) N hN h1
  rw [lineRate,optimum_interior hi]
  change L⁻¹*(f (X N)-f₀) < (param hi).Q^N*(L⁻¹*(f (X 0)-f₀)) at h
  rw [mul_left_comm _ L⁻¹] at h
  exact lt_of_mul_lt_mul_left h (inv_pos.mpr H.pos).le

theorem line_not_attained (H : Range L μ ν) (hi : Interior (μ/L) (ν/L))
    (hb : Blocks (param hi)) (hI : Ioi 0 ⊆ I) {N : ℕ} (hN : 2 ≤ N) :
    lineRate L μ ν^N ∉ uniqueLineResults L μ ν I N := by
  rintro ⟨E,a,b,c,f,g,f₀,X,B,hl,_,hx,hu,he⟩
  have h := strict_line H B hl hI hi hb X hx (hu 0) N hN (fun i _ => (hu i _).2 rfl)
  exact ((div_lt_iff₀ (sub_pos.mpr hx)).mpr h).ne he.symm

theorem general_line_supremum {N : ℕ} (hμ : 0 < μ) (hL : μ < L) (hI : Ioi 0 ⊆ I)
    (hN : 2 ≤ N) :
    IsLUB (uniqueLineResults L μ (-L) I N) (lineRate L μ (-L)^N) ∧
    lineRate L μ (-L)^N ∉ uniqueLineResults L μ (-L) I N := by
  have hp := hμ.trans hL
  have H : Range L μ (-L) := ⟨hμ,hL.le,le_rfl,by linarith⟩
  have hi : Interior (μ/L) (-L/L) :=
    ⟨H.valid.hp,(div_lt_one hp).mpr hL,H.valid.hl,
      (div_neg_of_neg_of_pos (neg_neg_of_pos hp) hp).trans H.valid.hp⟩
  have hm : (param hi).m=1/2 := by
    change -(-L/L)/(1-(-L/L))=_
    rw [show -L/L= -1 by rw [neg_div,div_self hp.ne']]
    norm_num
  exact ⟨(exact_line H hI N).2,line_not_attained H hi (Param.general_blocks hm) hI hN⟩

#print axioms strict_line
#print axioms general_line_supremum
end PL01.Family
