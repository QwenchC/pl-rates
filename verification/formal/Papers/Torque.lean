import Papers.Spinner
/-! The transverse unit vector and the velocity rotate at equal angular speed. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open MeasureTheory
namespace Trace
variable (H : Trace P δ)
variable {A B : E × ℝ}
open Anchor (bar)

def bval (A : E × ℝ) (s : ℝ) := bar P.a P.l (H.D A) (H.τ s)
def phase (A : E × ℝ) (s : ℝ) := spin P.a P.l (H.D A) (H.τ s)
def Mdir (A : E × ℝ) (s : ℝ) := (H.bval A s)⁻¹ • H.aux A s
def ω (A : E × ℝ) (s : ℝ) := (P.a-P.l)/H.bval A s*H.ρ s
def first (A : E × ℝ) (s : ℝ) := one (-(H.phase A s)) (H.Mdir A s) (H.V s)
def second (A : E × ℝ) (s : ℝ) := two (-(H.phase A s)) (H.Mdir A s) (H.V s)

structure Turn (A : E × ℝ) (s : ℝ) : Prop extends H.Jet s where
  bal : H.Balanced
  hw : 0 < H.W s
  ht : Interior P.a P.l (H.D A) (H.τ s)
  gear : H.budget A s*H.σ s=(P.a-P.l)*H.R s*H.ρ s
  on : deriv H.U s=H.σ s • H.n A.1 s

namespace Turn
variable {H : Trace P δ} (J : H.Turn A s)
include J

lemma dV : HasDerivAt H.V (H.ω A s • H.Mdir A s) s := by
  have hr := H.rpos J.hw
  have hb : 0 < H.bval A s := J.ht.bp
  have he := J.gear
  have hs : H.budget A s=(H.bval A s)^2 := J.ht.bs.symm
  rw [hs] at he
  have hu := J.price
  rw [J.on] at hu
  have hh := ((J.toJet.dR J.bal J.hw).inv hr.ne').smul hu
  change HasDerivAt (fun t => (H.R t)⁻¹ • H.U t) _ s
  convert! hh using 1
  rw [Pi.inv_apply,H.vel J.hw,Mdir,aux,ω]
  match_scalars <;> field_simp <;> linarith only [he,congrArg (fun r => P.a*H.τ s*r) he]

lemma dM : HasDerivAt (H.Mdir A) ((-H.ω A s) • H.V s) s := by
  have hb : 0 < H.bval A s := J.ht.bp
  have hd := (J.ht.dbar.comp s J.tau)
  change HasDerivAt (H.bval A) (-(P.a*(P.a-P.l)*H.τ s)/H.bval A s*H.ρ s) s at hd
  have he := (J.toJet.dn J.hw A.1).sub ((J.tau.const_mul P.a).smul J.dV)
  change HasDerivAt (H.aux A) _ s at he
  convert! (hd.inv hb.ne').smul he using 1
  simp only [Pi.inv_apply,ω,Mdir,aux]
  match_scalars <;> field_simp <;> ring

lemma rigid : HasDerivAt (H.first A) 0 s ∧ HasDerivAt (H.second A) 0 s := by
  have hp : HasDerivAt (H.phase A) (H.ω A s) s := J.ht.dspin.comp s J.tau
  exact de_spin hp J.dM J.dV
end Turn

end Trace

end PL01.Family.Interp.Billiard
