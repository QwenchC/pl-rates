import Papers.TwinTrack
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}

namespace Couple
variable (K : Couple N k)

def factorD (δ : ℝ) := earn (K.block δ)*((K.row δ).t/Saddle.total (K.row δ).first)
def diagMass (p : Ix N) (δ : ℝ) :=
  1-earn (K.block δ)*δ^2+stick δ (K.block δ) (K.row δ)*behind (K.row δ) p

lemma factor_cont : ContinuousAt K.factorD 0 :=
  (earn_cda K.analytic).continuousAt.mul (K.varies.t.continuousAt.div
    (first_cda K.varies).continuousAt K.data.spent.ne')

lemma factor0 : K.factorD 0=4*weight N^2/widthB N k := by
  rw [factorD,K.initial_eq,earn_ref K.npos,K.first0,K.time0]
  have hb := bpos K.hn k
  have hs : 0<√(2:ℝ) := by positivity
  field_simp
  ring

lemma diagonal_cont (p : Ix N) : ContinuousAt (K.diagMass p) 0 := by
  have h₂ := (earn_cda K.analytic).continuousAt
  have h₃ := K.factor_cont
  change ContinuousAt (fun t => 1-earn (K.block t)*t^2+K.factorD t*t*behind (K.row t) p) 0
  have hb : ContDiffAt ℝ ω (fun t => behind (K.row t) p) 0 := by
    have hs := theta_cda K.varies
    unfold behind
    fun_prop
  have he := hb.continuousAt
  fun_prop

lemma links_cont (p q : Ix N) :
    ContinuousAt (fun t => links (K.mat t) (K.row t) p q) 0 := by
  have h₁ := theta_cda K.varies
  have h₂ := K.mat_cda
  apply ContDiffAt.continuousAt (n:=ω) (𝕜:=ℝ)
  unfold links
  fun_prop

lemma links_zero (h : q<p) : links (K.mat 0) (K.row 0) p q=1 := by
  rw [links,K.matrix0,sum_eq_single_of_mem q (mem_univ _)]
  · rw [ite_eq_left h,K.theta0,seed,Saddle.diag,ite_eq_left rfl,mul_inv_cancel₀ (share_pos K.npos q).ne']
  intro j _ hj
  simp [seed,Saddle.diag,hj]

lemma entry_limit (h : q<p) :
    Tendsto (fun δ : ℝ => δ⁻¹*K.mat δ p q) (𝓝[>] (0:ℝ)) (𝓝 (K.slope p q)) := by
  have h₀ := slope_right (hasDerivAt_pi.mp (hasDerivAt_pi.mp K.mat_d p) q)
  simpa only [smul_eq_mul,K.matrix0,seed,Saddle.diag,ite_eq_right h.ne',sub_zero] using h₀

lemma future (h : q<p) (hp : k<p.val) : K.slope p q=0 := by
  apply tendsto_nhds_unique_of_eventuallyEq (K.entry_limit h) tendsto_const_nhds
  filter_upwards [K.points,K.tight_event.filter_mono nhdsWithin_le_nhds] with δ hs he
  rw [mat,hs.later he hp h,mul_zero]

lemma earlier (h : q<p) (hp : p.val≤k) :
    K.slope p q=4*weight N^2/widthB N k := by
  have e₀ : K.diagMass p 0=1 := by simp [diagMass,stick]
  have ht := ((K.diagonal_cont p).tendsto.mono_left nhdsWithin_le_nhds).mul (K.entry_limit h)
  have hl := (K.factor_cont.mul (K.links_cont p q)).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  rw [e₀,one_mul] at ht
  simp only [Pi.mul_apply,K.factor0,K.links_zero h,mul_one] at hl
  refine tendsto_nhds_unique_of_eventuallyEq ht hl ?_
  filter_upwards [K.points,self_mem_nhdsWithin] with δ H hd
  change K.diagMass p δ*(δ⁻¹*K.mat δ p q)=K.factorD δ*links (K.mat δ) (K.row δ) p q
  rw [mul_left_comm]
  have e : K.diagMass p δ*K.mat δ p q=
      (K.factorD δ*δ)*links (K.mat δ) (K.row δ) p q := H.early K.hk.le h hp
  rw [e]
  have := Set.mem_Ioi.mp hd
  field_simp
end Couple

end PL01.Family.Coin.Fixed.Core.Star
