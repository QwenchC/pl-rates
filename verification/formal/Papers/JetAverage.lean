import Papers.JetWall
/-! Averaging the simultaneous wall equations. -/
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

def weight (s : ℝ) (i : ι) := H.wt s i/H.σ s
def center (s : ℝ) : E × ℝ :=
  (∑ i,H.weight s i • P.c i, ∑ i,H.weight s i*P.d i)
def base (s : ℝ) := H.n (H.center s).1 s
def valid (A : E × ℝ) := ∀ t ∈ H.I, H.gap A t ≤ 0

lemma weight_sum (hp : 0 < H.σ s) : ∑ i,H.weight s i=1 := by
  unfold weight;rw [← Finset.sum_div];exact div_self hp.ne'

lemma center_eq (hp : 0 < H.σ s) (t : ℝ) :
    H.gap (H.center s) t=∑ i,H.weight s i * H.G i t := by
  unfold gap G Arena.slack
  simp only [center,sum_inner,real_inner_smul_left,mul_sub,mul_add,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.sum_mul,H.weight_sum hp,one_mul]

lemma base_eq (hp : 0 < H.σ s) : H.base s=∑ i,H.weight s i • H.N i s := by
  simp only [base,n,center,N,Arena.normal,smul_add,Finset.sum_add_distrib,← Finset.sum_smul,
    H.weight_sum hp,one_smul]

namespace Jet
variable {H : Trace P δ} (J : H.Jet s)
include J

lemma active (hp : 0 < H.σ s) : H.gap (H.center s) s=0 := by
  rw [H.center_eq hp]
  apply Finset.sum_eq_zero;intro i _
  rcases (J.nn i).eq_or_lt with h|h
  · simp [weight,← h]
  rw [J.support h,mul_zero]

lemma clears (hp : 0 < H.σ s) : H.valid (H.center s) := by
  intro t ht
  rw [H.center_eq hp]
  exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (J.nn i) hp.le) (H.pin ht i)

lemma priced (hp : 0 < H.σ s) : deriv H.U s=H.σ s • H.base s := by
  rw [H.base_eq hp,Finset.smul_sum,J.force]
  apply Finset.sum_congr rfl
  intro i _;rw [smul_smul,weight,mul_div_cancel₀ _ hp.ne']

lemma weighted {f : ι → ℝ} (hp : 0 < H.σ s) (he : ∀ i, 0 < H.wt s i → f i=p) :
    ∑ i,H.weight s i*f i=p := by
  suffices ∑ i,H.weight s i*f i=(∑ i,H.weight s i)*p by simpa only [H.weight_sum hp,one_mul] using this
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl;intro i _
  rcases (J.nn i).eq_or_lt with h|h
  · simp [weight,← h]
  rw [he _ h]

lemma aligned (h : H.Balanced) (hw : 0 < H.W s) (hp : 0 < H.σ s) :
    ⟪H.base s,H.V s⟫=P.a*H.τ s := by
  rw [H.base_eq hp,sum_inner]
  simp only [real_inner_smul_left]
  exact J.weighted hp fun i hi => H.contact h J.h hw i (J.support hi)

lemma common (h : H.Balanced) (hw : 0 < H.W s) (hp : 0 < H.σ s) :
    H.σ s*‖H.base s‖^2=H.Q s := by
  calc
    _ = ⟪H.base s,deriv H.U s⟫ := by
      rw [J.priced hp,real_inner_smul_right,real_inner_self_eq_norm_sq]
    _ = _ := by
      rw [H.base_eq hp,sum_inner]
      simp only [real_inner_smul_left]
      exact J.weighted hp fun i hi => J.forced h hw hi

end Jet

end Trace

end PL01.Family.Interp.Billiard
