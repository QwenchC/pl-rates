import Papers.TwinPositive
import Papers.TwinNormalize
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

variable {ι : Type*} {L : Filter ι} {X : ι → RunSpace N} {h : ι → ℝ}

def offsetPay (K : Couple N p.val) (S : Device N i) (η c ε : ℝ) (x : RunSpace N) :=
  x.1.1*(earn (K.block x.1.1)*surplus K S p η x)+x.1.2^2*(c*units x.2 p+ε)

theorem Approach.positive_cost (I : Approach L X h Z a b) (D : EvenPair p i)
    (K : Couple N p.val) (S : Device N i) (η : ℝ)
    (hz : triangular Z) (he : 0<ε) (hc : edgeRate N p.val^2*widthL p<4*c*leadA N p.val)
    (hab : (a,b)≠(0,0)) : ∀ᶠ j in L,0<offsetPay K S η c ε (X j) := by
  have hu : Tendsto (fun j => units (X j).2 p) L (𝓝 (units Z p)) :=
    (units_cont p).continuousAt.tendsto.comp (continuousAt_snd.tendsto.comp I.point)
  have h₁ := I.first.mul (I.surplus_rate D K S hz η)
  have h₂ := (I.second.pow 2).mul
    (((tendsto_const_nhds (x:=c)).mul hu).add (tendsto_const_nhds (x:=ε)))
  have hp := D.positive Z he hc hab
  filter_upwards [(h₁.add h₂).eventually (lt_mem_nhds hp),I.nz] with j hj hn
  have hh : 0<offsetPay K S η c ε (X j)/h j^2 := by
    rw [offsetPay]
    convert! hj using 1
    ring
  simpa only [zero_mul] using (lt_div_iff₀ (sq_pos_of_ne_zero hn)).mp hh

theorem uniform_offset (D : EvenPair p i) (K : Couple N p.val) (S : Device N i) (η : ℝ)
    (he : 0<ε) (hc : edgeRate N p.val^2*widthL p<4*c*leadA N p.val) :
    ∀ᶠ u : ℝ × ℝ in 𝓝 (0,0),∀ Z∈globe N,0<u.1 → 0<offsetPay K S η c ε (u,Z) := by
  refine unzoom (P:=fun x => 0<offsetPay K S η c ε x) ?_
  have hs : IsCompact (directions N) :=
    (isCompact_sphere _ _).prod (compact_globe _)
  apply uniform hs
  rintro ⟨u,Z⟩ ⟨hu,hZ⟩
  have hn : (u.1,u.2)≠(0,0) := by
    intro e
    have hu' : u=(0,0) := e
    rw [hu'] at hu
    change ((0:ℝ × ℝ))∈sphere 0 1 at hu
    simp at hu
  exact eventually_nhdsWithin_iff.mp ((zoom u Z).positive_cost D K S η hZ.1 he hc hn)

end PL01.Family.Coin.Fixed.Core.Star
