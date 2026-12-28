import Papers.DuneGrid
import Papers.DuneUltralimit
open Real Set Filter Asymptotics MeasureTheory
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {i j l n k d : ℕ} {p a₁ b c t x y z w r s u v h η θ ε δ γ α β₀ τ : ℝ}
open Ultra UniformSpace
variable {A : ℕ → Ultra.Model.{0} p 0}

def answers (x : Vec A) (y : ∀ i,(A i).V) (he : 0≤ε)
    (h : ∀ i,‖y i‖≤(1+ε)*‖negGrad (A i).F (x i)‖) : Vec A := by
  refine ⟨y,?_⟩
  obtain ⟨C,hC⟩ := (Ultra.grad x).bnd
  refine ⟨(1+ε)*C,fun i => (h i).trans ?_⟩
  rw [negGrad,norm_neg]
  exact mul_le_mul_of_nonneg_left (hC i) (by positivity)

theorem resistance (hd : 0<δ) (hε : 0≤ε) (hp : 0<V (δ/(1+δ)) ε) :
    ∃ A : Desk (δ/(1+δ)) ε,∀ q,V (δ/(1+δ)) ε≤A.loss q := by
  obtain ⟨g⟩ := grids
  let m := V (δ/(1+δ)) ε
  change 0< m at hp
  let r := fun n : ℕ => max 0 (m-1/(n+1:ℝ))
  have hr : Tendsto r atTop (𝓝 m) := by
    have ht := (tendsto_const_nhds (x:=m)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [sub_zero,max_eq_right hp.le] using (tendsto_const_nhds (x:=(0:ℝ))).max ht
  choose B hB using (fun n => tests hd hε (le_max_left _ _ : 0≤r n)
    (max_lt hp (sub_lt_self m (by positivity))) g n)
  let H := fun n => (B n).space
  let X := answers (0:Vec H) (fun n => (B n).first) hε (fun n => (B n).bounded)
  let Y := fun t => answers (vary X (g.tend t)) (fun n => (B n).next (g.f n t)) hε
    (fun n => (B n).bounded_next _)
  have hx := error_limit (0:Vec H) X (ε:=ε) (fun n => (B n).a)
  rw [Completion.coe_zero] at hx
  have hy (t : ℝ) := error_limit (vary X (g.tend t)) (Y t) (ε:=ε) (fun n => (B n).b _)
  simp only [vary_coe] at hy
  refine ⟨⟨Ultra.limit H,(X : Ultra.Space H),fun t => (Y t : Ultra.Space H),hx,hy⟩,?_⟩
  rintro ⟨t,x,y⟩
  have hf := floor_limit (vary X (g.tend x)+vary (Y t) (g.tend y)) hr
    (fun n => (hB n t x y).le)
  rw [Completion.coe_add,vary_coe,vary_coe] at hf
  exact hf

end PL01.Family.Coin.Noise.OracleGame
