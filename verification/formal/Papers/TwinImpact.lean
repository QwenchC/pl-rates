import Papers.TwinBalance
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}
variable {R : Couple N p.val} {S : Device N i}

namespace EvenPair
variable (D₀ : EvenPair p i)
include D₀

def tilt (N k : ℕ) :=
  -weight N*(Core.width N k+weight N*(weight N-1))/widthB N k

lemma exact_mix (R : Couple N p.val) :
    Tendsto (fun δ => (Saddle.bound δ (R.row δ) (exchange p) (gap p.val (R.scheme δ) (exchange p))-
       flatFee p R δ)/δ) (𝓝[>] (0:ℝ)) (𝓝 (-Core.width N p.val/(weight N*widthB N p.val))) := by
  apply (D₀.mixed R).congr'
  filter_upwards [R.fits] with t ht
  rw [priced_at,ht,cash_flat]
  rfl

lemma difference_lim (R : Couple N p.val) :
    Tendsto (fun δ => difference p (R.mat δ) (R.scheme δ)/δ)
      (𝓝[>] (0:ℝ)) (𝓝 (tilt N p.val)) := by
  have hd := slope_right (D₀.plain_deriv R)
  simp only [D₀.plain_zero,sub_zero,smul_eq_mul] at hd
  have he := ((earn_cda R.analytic).continuousAt.tendsto.div_const 2).mono_left
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have hb := (debit_cda R.d_cda (contDiffAt_const (c:=exchange p)) p.val).continuousAt.tendsto
  have hc : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have hf := hd.add (he.mul ((hc.mul (hb.mono_left nhdsWithin_le_nhds)).add (D₀.exact_mix R)))
  have hw := R.hw
  have hh := bpos R.hn p.val
  simp only [R.initial_eq,earn_ref R.npos,zero_mul,zero_add] at hf
  have eq : -edgeRate N p.val*widthL p/2+2*weight N^2/2*(-Core.width N p.val/(weight N*widthB N p.val))=
      tilt N p.val := by
    rw [edgeRate,tilt]
    field_simp
    rw [←D₀.count]
    ring
  rw [eq] at hf
  refine hf.congr' ?_
  filter_upwards [R.points,self_mem_nhdsWithin] with δ hs h₀
  rw [D₀.formula R hs]
  have := Set.mem_Ioi.mp h₀
  dsimp only [id_eq]
  field_simp
  ring
end EvenPair

end PL01.Family.Coin.Fixed.Core.Star
