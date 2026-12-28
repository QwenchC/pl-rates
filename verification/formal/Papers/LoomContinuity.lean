import Papers.LoomSmooth
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}
variable {M D V O Z : E → Mat N} {P : E → Slot N} {X Y : E → ℝ} {A : E → Jet (Ix N)}

lemma row_var (K : Germ N k) (hd : ContDiffAt ℝ ω Y x₀) (he : Y x₀=0) :
    Varies (fun x => K.row (Y x)) x₀ := by
  have hv := K.varies
  rw [←he] at hv
  exact ⟨hv.t.comp (f:=Y) x₀ hd,fun i => (hv.v i).comp (f:=Y) x₀ hd,
    fun i => (hv.d i).comp (f:=Y) x₀ hd,hv.L.comp (f:=Y) x₀ hd,hv.len.comp (f:=Y) x₀ hd,
    fun i => (hv.path i).comp (f:=Y) x₀ hd,fun i => (hv.gap i).comp (f:=Y) x₀ hd,
    fun i => (hv.first i).comp (f:=Y) x₀ hd,fun i j => (hv.second i j).comp (f:=Y) x₀ hd⟩

lemma block_cont (K : Germ N k) (hd : ContDiffAt ℝ ω Y x₀) (he : Y x₀=0) :
    ContDiffAt ℝ ω (fun x => K.block (Y x)) x₀ ∧ Local (K.block (Y x₀)) := by
  have h := K.analytic
  rw [←he] at h
  exact ⟨h.comp x₀ hd,by rw [he,K.initial_eq];exact K.data.near⟩

lemma column_cda (hp : ContDiffAt ℝ ω P x₀) (ha : Varies A x₀)
    (hd : ContDiffAt ℝ ω Y x₀) (hm : ContDiffAt ℝ ω M x₀)
    (he : 0<Saddle.total (A x₀).first) (k : ℕ) :
    ContDiffAt ℝ ω (fun e => column k (Y e) (P e) (A e) (M e)) x₀ := by
  have ht := table_cda hp
  have hu := total_cda hp.fst
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  have h := (tariff_cda ha hm (ht.add (contDiffAt_const (c:=bump i j))) hd hu he k).sub
    (tariff_cda ha hm ht hd hu he k)
  exact (contDiffAt_pi.mp (contDiffAt_pi.mp hm i) j).sub ((mult_cda hp).mul h)

lemma curve_cda (hm : ContDiffAt ℝ ω M x₀) :
    ContDiffAt ℝ ω (fun x => curve (M x)) x₀ := by unfold curve act;fun_prop

lemma prod_cda (hv : ContDiffAt ℝ ω V x₀) (hm : ContDiffAt ℝ ω M x₀) :
    ContDiffAt ℝ ω (fun x => lowerProd (V x) (M x)) x₀ := by unfold lowerProd;fun_prop

lemma debt_cont (K : Germ N k) (hv : ContDiffAt ℝ ω V x₀) (ho : ContDiffAt ℝ ω O x₀)
    (ht : ContDiffAt ℝ ω X x₀) (hd : ContDiffAt ℝ ω Y x₀) (he : Y x₀=0)
    {ε : E → ℝ} (hε : ContinuousAt ε x₀) :
    ContinuousAt (fun e => debtQ k (Y e) (K.block (Y e)) (K.row (Y e)) (V e) (O e) (X e) (ε e)) x₀ := by
  obtain ⟨hp,hl⟩ := block_cont K hd he
  have hs := strain_cda hp hv ho ht hl
  have ha := row_var K hd he
  have hc := column_cda hp ha hd hs (by simp only [he];exact K.data.spent) k
  have hr := hs.prodMk (change_cda hp hv ho ht hl k)
  exact (prod_cda hv hc).continuousAt.add ((earn_cda hp).continuousAt.mul
    ((continuousAt_const.mul (curve_cda hs).continuousAt).add (hε.mul (hr.continuousAt.norm.pow 2))))

end PL01.Family.Coin.Fixed.Core.Star
