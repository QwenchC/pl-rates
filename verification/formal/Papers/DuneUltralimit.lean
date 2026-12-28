import Papers.DuneDesk
open Real Set Filter Asymptotics MeasureTheory
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {i j l n k d : ℕ} {p a₁ b c t x y z w r s u v h η θ ε δ γ α β₀ τ : ℝ}
open Ultra UniformSpace
variable {A : ℕ → Ultra.Model.{0} p 0}

def vary (u : Vec A) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 t)) : Vec A := by
  refine ⟨fun n => f n • u n,?_⟩
  obtain ⟨C,hC⟩ := u.bnd
  obtain ⟨D,hD⟩ := hf.norm.bddAbove_range
  refine ⟨D*C,fun n => ?_⟩
  have h := hD (mem_range_self n)
  rw [norm_smul]
  exact mul_le_mul h (hC n) (norm_nonneg _) ((norm_nonneg _).trans h)

lemma vary_coe (u : Vec A) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 t)) :
    (vary u hf : Ultra.Space A)=t • (u : Ultra.Space A) := by
  rw [←Completion.coe_smul,←sub_eq_zero,←Completion.coe_sub,←norm_eq_zero,Completion.norm_coe]
  apply tendsto_nhds_unique (tnorm (vary u hf-t • u))
  have h₁ := (((hf.mono_left along_le).sub (tendsto_const_nhds (x:=t))).norm.mul (tnorm u))
  rw [sub_self,norm_zero,zero_mul] at h₁
  refine h₁.congr' (Eventually.of_forall fun n => ?_)
  change ‖f n-t‖*‖u n‖=‖f n • u n-t • u n‖
  rw [←sub_smul,norm_smul]

lemma error_limit (x v : Vec A)
    (h : ∀ i,‖v i-negGrad (A i).F (x i)‖≤ε*‖negGrad (A i).F (x i)‖) :
    ‖(v : Ultra.Space A) - -Ultra.g (x : Ultra.Space A)‖≤ε*‖-Ultra.g (x : Ultra.Space A)‖ := by
  rw [gcoe,←Completion.coe_neg,←Completion.coe_sub,Completion.norm_coe,Completion.norm_coe]
  exact le_of_tendsto_of_tendsto (tnorm _) ((tnorm _).const_mul ε) (Eventually.of_forall h)

lemma floor_limit (v : Vec A) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 t))
    (h : ∀ i,r i≤(A i).F.f (v i)) : t≤(Ultra.limit A).F.f (v : Ultra.Space A) := by
  change t≤Ultra.f (v : Ultra.Space A)
  rw [fcoe]
  exact le_of_tendsto_of_tendsto (hr.mono_left along_le) (tfunc v) (Eventually.of_forall h)

end PL01.Family.Coin.Noise.OracleGame
