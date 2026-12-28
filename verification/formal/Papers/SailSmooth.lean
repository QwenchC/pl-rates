import Papers.SailPrimitive
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}

@[fun_prop] lemma cc_cda {F X : E → ℝ} {r : ℕ∞ω}
    (hF : ContDiffAt ℝ r F x₀) (hX : ContDiffAt ℝ r X x₀) :
    ContDiffAt ℝ r (fun x => cc (F x) (X x)) x₀ := by
  unfold cc
  fun_prop

@[fun_prop] lemma cs_cda {F X : E → ℝ} {r : ℕ∞ω}
    (hF : ContDiffAt ℝ r F x₀) (hX : ContDiffAt ℝ r X x₀) :
    ContDiffAt ℝ r (fun x => cs (F x) (X x)) x₀ := by
  unfold cs
  fun_prop

@[fun_prop] lemma ss_cda {D F X : E → ℝ} {r : ℕ∞ω}
    (hD : ContDiffAt ℝ r D x₀) (hF : ContDiffAt ℝ r F x₀) (hX : ContDiffAt ℝ r X x₀)
    (hf : F x₀≠0) :
    ContDiffAt ℝ r (fun x => ss (D x) (F x) (X x)) x₀ := by
  unfold ss
  fun_prop

@[fun_prop] lemma rot_cda {D F U V X : E → ℝ} {r : ℕ∞ω}
    (hD : ContDiffAt ℝ r D x₀) (hF : ContDiffAt ℝ r F x₀) (hU : ContDiffAt ℝ r U x₀) (hV : ContDiffAt ℝ r V x₀) (hX : ContDiffAt ℝ r X x₀) :
    ContDiffAt ℝ r (fun x => rot (D x) (F x) (U x) (V x) (X x)) x₀ := by
  unfold rot
  fun_prop

@[fun_prop] lemma shift_cda {D F U V X : E → ℝ} {r : ℕ∞ω}
    (hD : ContDiffAt ℝ r D x₀) (hF : ContDiffAt ℝ r F x₀) (hU : ContDiffAt ℝ r U x₀) (hV : ContDiffAt ℝ r V x₀) (hX : ContDiffAt ℝ r X x₀) :
    ContDiffAt ℝ r (fun x => shift (D x) (F x) (U x) (V x) (X x)) x₀ := by
  unfold shift
  fun_prop

@[fun_prop] lemma mean_cda {D F U V X : E → ℝ} {r : ℕ∞ω}
    (hD : ContDiffAt ℝ r D x₀) (hF : ContDiffAt ℝ r F x₀) (hU : ContDiffAt ℝ r U x₀) (hV : ContDiffAt ℝ r V x₀) (hX : ContDiffAt ℝ r X x₀) :
    ContDiffAt ℝ r (fun x => mean (D x) (F x) (U x) (V x) (X x)) x₀ := by
  unfold mean
  fun_prop

@[fun_prop] lemma moment_cda {D F U V W T X : E → ℝ} {r : ℕ∞ω}
    (hD : ContDiffAt ℝ r D x₀) (hF : ContDiffAt ℝ r F x₀) (hU : ContDiffAt ℝ r U x₀) (hV : ContDiffAt ℝ r V x₀) (hW : ContDiffAt ℝ r W x₀) (hT : ContDiffAt ℝ r T x₀) (hX : ContDiffAt ℝ r X x₀)
    (hf : F x₀≠0) :
    ContDiffAt ℝ r (fun x => moment (D x) (F x) (U x) (V x) (W x) (T x) (X x)) x₀ := by
  unfold moment
  fun_prop

end PL01.Family.Coin.Fixed.Core.Saddle
