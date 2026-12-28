import Papers.CoveFirst
import Papers.LoomUniform
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}

def data (R : Germ N k) (i : ℕ) (p : Ix N) (η : ℝ) (x : RunSpace N) : Laboratory N :=
  (x.1.1,reply i (R.block x.1.1) (adjust p η x.2) (wind p η x.2) x.1.2)
def energyAt (R : Germ N k) (i : ℕ) (δ : ℝ) :=
  1-δ^2*debitAt i (table (R.block δ)) (matrix (R.block δ))

lemma data_limit (R : Germ N k) (i : ℕ) (p : Ix N) (η : ℝ) (Z : Mat N) :
    Tendsto (data R i p η) (𝓝 ((0,0),Z)) (𝓝 (atZero N i)) := by
  have hd : ContDiffAt ℝ ω (fun x : RunSpace N => x.1.1) ((0,0),Z) := by fun_prop
  obtain ⟨h,l⟩ := block_cont R hd rfl
  have e := reply_cda h (adjust_cda p η contDiffAt_snd) (wind_cda p η contDiffAt_snd)
      (X:=fun x => x.1.2) (by fun_prop) l i
  have t : ContinuousAt (data R i p η) ((0,0),Z) := (hd.prodMk e).continuousAt
  have hz : data R i p η ((0,0),Z)=atZero N i := by
    simp [data,reply,R.initial_eq,atZero,typical,origin,panel]
  simpa only [hz] using t.tendsto

lemma data_clean (R : Germ N k) (i : ℕ) (p : Ix N) (η : ℝ) (x : RunSpace N) :
    Clean i (data R i p η x).2 := reply_clean _ _ _ _ _

lemma data_near (R : Germ N k) (p : Ix N) (η : ℝ) (S : Device N i) :
    ∀ᶠ b : ℝ × ℝ in 𝓝 (0,0), ∀ Z∈globe N, 0<b.1 →
       Usable S b.1 (data R i p η (b,Z)).2 := by
  apply uniform (compact_globe _)
  intro Z _
  filter_upwards [(data_limit R i p η Z).eventually (small R.hn S)] with x h hd
  exact h hd (data_clean _ _ _ _ _)

lemma bill_cont (R : Germ N k) (i : ℕ) :
    ContDiffAt ℝ ω (fun δ => debitAt i (table (R.block δ)) (matrix (R.block δ))) 0 := by
  have he : Local (R.block 0) := by rw [R.initial_eq];exact R.data.near
  exact debit_cda (table_cda R.analytic) (matrix_cda R.analytic he.pos) _

lemma energy_near (R : Germ N k) (i : ℕ) :
    ∀ᶠ δ in 𝓝 (0:ℝ),0<energyAt R i δ := by
  have ht := (bill_cont R i).continuousAt
  have hc : ContinuousAt (energyAt R i) 0 := by unfold energyAt;fun_prop
  exact hc.eventually (lt_mem_nhds (by simp [energyAt]))

end PL01.Family.Coin.Fixed.Core.Star
