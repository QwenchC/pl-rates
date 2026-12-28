import Papers.SailAnalytic
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}
variable {Q : E → Grid ι} {P : E → Vec ι} {I : Finset ι}
variable {A : E → Jet ι} {D X T : E → ℝ}

lemma fly_cda (hq : ContDiffAt ℝ ω Q x₀) (ha : Varies A x₀)
    (hd : ContDiffAt ℝ ω D x₀) (hx : ContDiffAt ℝ ω X x₀)
    (h : Axis (Q x₀) I (A x₀).t) (nz : dilation (Q x₀) (D x₀) I (A x₀).t (X x₀)≠0) :
    Varies (fun e => fly (Q e) (D e) I (A e) (X e)) x₀ := by
  have hf := freq_cda hq ha.t h
  have hu := aimed_cda hq ha h
  have hv := act_cda hq (P:=fun e => aimed (Q e) I (A e)) hu
  have hr : ContDiffAt ℝ ω (fun e => bend (Q e) I (A e).t) x₀ :=
    (hf.pow 2).neg.mul ha.t
  have hc : ContDiffAt ℝ ω (fun _ : E => (1:ℝ)) x₀ := contDiffAt_const
  constructor
  · exact rot_cda hd hf ha.t hc hx
  · exact fun i => rot_cda hd hf (ha.v i) (hu i) hx
  · exact fun i => shift_cda hd hf (ha.d i) (hc.sub (hv i)) hx
  · exact ha.L.div (rot_cda hd hf hc hr hx) nz
  · exact ha.len.add (mean_cda hd hf hc hr hx)
  · exact fun i => (ha.path i).add (moment_cda hd hf (ha.v i) (hd.mul (hu i)) hc hr hx h.fp.ne')
  · exact fun i => (ha.gap i).add (moment_cda hd hf (ha.d i) (hc.sub (hv i)) hc hr hx h.fp.ne')
  · exact fun i => (ha.first i).add (ha.L.mul (mean_cda hd hf (ha.v i) (hu i) hx))
  · exact fun i j => (ha.second i j).add (ha.L.mul
      (moment_cda hd hf (ha.v i) (hd.mul (hu i)) (ha.v j) (hu j) hx h.fp.ne'))

variable {U : Vec ι}

lemma diag_mass [Nonempty ι] (hu : ∀ i, 0<U i) : 0< mass (diag U) := by
  rw [mass_diag hu,total]
  exact sum_pos (fun i _ => hu i) univ_nonempty

lemma diag_axis (hu : ∀ i, 0<U i) (hi : I.Nonempty) (hs : I≠Finset.univ) :
    Axis (diag U) I (speed (diag U)) := by
  have h : 0<weightI (diag U) I := by
    rw [weight_diag hu]
    exact sum_pos (fun i _ => hu i) hi
  have e := weight_diag_lt hu hs
  have hm := h.trans e
  refine ⟨regular_diag hu _,h,?_⟩
  rw [denom,speed,div_pow,sq_sqrt hm.le,one_pow,←mul_div_assoc,mul_one]
  exact sub_pos.mpr ((div_lt_one hm).mpr e)

end PL01.Family.Coin.Fixed.Core.Saddle
