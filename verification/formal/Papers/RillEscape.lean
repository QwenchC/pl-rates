import Papers.RillFinite
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Failure
variable (F : Failure)
lemma rp (i : ℕ) : 0<F.rad i := (F.inputs i).trans_le (F.range i)
lemma rp' : 0<F.R := ofSeq_lt_ofSeq.mpr (Eventually.of_forall F.rp)

lemma radius : F.R^2=F.t₀^2+F.nu := by
  apply lift_eq (u:=fun i => F.rad i^2) (v:=fun i => F.η i^2+F.ε i)
  intro i
  have := F.epos i
  rw [rad,(F.Wd i).live.mag,sq_sqrt (by positivity)]

lemma collapse : Near F.R 0 := by
  have h := F.small.pow 2 |>.add F.tiny
  rw [add_zero] at h
  exact Near.of_sq (by rw [F.radius];exact h) F.rp'.le le_rfl

lemma thin (h : ¬Lim F.ratio) : Near (F.t₀/F.R) 0 := by
  have hx := F.tp
  have hr := F.rp'
  rw [Near,Hyperreal.tendsto_iff_forall]
  refine ⟨fun x hx' => (Hyperreal.coe_le_coe.mpr hx'.le).trans (div_pos hx hr).le,fun x hx' => ?_⟩
  by_contra! h₀
  have hy := (lt_div_iff₀ hr).mp h₀
  have hs := Hyperreal.coe_pos.mpr hx'
  have hz := pow_le_pow_left₀ (mul_pos hs hr).le hy.le 2
  rw [mul_pow,F.radius] at hz
  apply h
  apply (const (1/x^2)).lim.of_nn F.ratio_nn
  rw [ratio,Hyperreal.coe_div,coe_pow,Hyperreal.coe_one,div_le_div_iff₀
    (sq_pos_of_pos hx) (sq_pos_of_pos hs)]
  linarith only [hz,mul_nonneg (sq_nonneg (x:ℝ*)) (sq_nonneg F.t₀)]

def boost := ofSeq (fun i => (F.Wd i).ref.δ*√(F.rad i))/F.R^2
lemma boost_lim (h : ¬Lim F.ratio) : Near F.boost 0 := by
  have he : F.boost^2=(F.t₀/F.R)^3 := by
    apply lift_eq (u:=fun i => ((F.Wd i).ref.δ*√(F.rad i)/F.rad i^2)^2)
      (v:=fun i => (F.η i/F.rad i)^3)
    intro i
    have hr := F.rp i
    rw [(F.Wd i).live.step,div_pow,mul_pow,mul_pow,sq_sqrt hr.le,sq_sqrt (F.inputs i).le]
    field_simp
  have ht := F.thin h
  refine Near.of_sq (by rw [he];exact (ht.pow 3).reval (by norm_num)) ?_ le_rfl
  exact div_nonneg (lift_le (u:=fun _ => 0) fun i =>
    mul_nonneg (F.Wd i).live.δp.le (sqrt_nonneg _)) (sq_nonneg _)

lemma level (h : ¬Lim F.ratio) : Near (F.nu/F.R^2) 1 := by
  apply (one.minus (((F.thin h).pow 2).reval (by norm_num))).also
  rw [div_pow]
  have := F.rp'
  field_simp
  rw [F.radius]
  ring

lemma infinite_contradiction (h : ¬Lim F.ratio) : False := by
  let D : Batch := ⟨F.η,F.ε,F.rad,F.Wd,F.rp,(fun _ => le_rfl),F.collapse,1,0,
    (F.thin h).lim,F.level h,F.boost_lim h⟩
  have he : F.nu*Noise.slope≤F.t₀^2*F.hypot := by
    have hn : 0<Noise.C := by have := lp;have := rpos; unfold Noise.C; positivity
    apply lift_le (u:=fun n => F.ε n*Noise.slope)
      (v:=fun n => F.η n^2*H (F.ε n/F.η n^2))
    intro n
    have hf := lower (div_nonneg (F.epos n) (sq_nonneg (F.η n)))
    have hy := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left hn.le).trans hf)
      (sq_nonneg (F.η n))
    rwa [←mul_assoc,mul_div_cancel₀ _ (sq_pos_of_pos (F.inputs n)).ne'] at hy
  have hh : F.nu/F.R^2*Noise.slope+F.tol≤D.price := by
    change _≤((K:ℝ*)-F.mark)/F.R^2
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos F.rp'),add_mul,
      div_mul_cancel₀ _ (sq_pos_of_pos F.rp').ne',F.radius]
    exact (add_le_add he le_rfl).trans F.rep
  have h₂ := ((((F.level h).mul (const Noise.slope)).add (const F.tol)).le D.payoff hh).trans
    (D.large_noise rfl)
  exact (lt_add_of_pos_right _ F.pos).not_ge h₂
end Failure

theorem uniform_upper (hq : 0<q) :
    ∃ b>0,∀ η∈Ioc (0:ℝ) b,∀ ε∈Icc (0:ℝ) b,
      K-game η ε≤ test η ε+q*(η^2+ε) := by
  by_contra! h
  obtain ⟨F⟩ := failure hq h
  exact F.infinite_contradiction F.finite_contradiction

end PL01.Family.Coin.Noise.OracleGame.Micro
