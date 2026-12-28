import Papers.DefSupport
import Papers.RecoverTurn
/-! Necessity of the arithmetic condition from the rate graph, for every positive power. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q H : α → Prop} {x y : ℝ}
namespace Rates
variable {κ : Param} {d e c b t w a z r m : ℝ} {n : ℕ}

variable {F : ℝ → ℝ}

lemma good_sample (h : Map L F) (κ : Param) :
    Good L plane (fun z => sample κ F z.1.2 z.2) := by
  unfold sample
  apply Good.ex
  apply Good.ex
  have hd := (Scalar.snd L plane).fst
  have hc := Scalar.snd L (grow plane)
  have hx := (Scalar.snd L plain).fst.fst.fst
  have hy := (Scalar.snd L line).fst.fst
  refine (support_good h κ _ _ hd hc).both (Good.both (hx.eq ?_) (hy.eq ?_))
  · exact (Scalar.one.add ((Scalar.cst _).mul hd)).mul
      ((Scalar.one.sub (hc.pow 2)).sqrt) |>.div (.cst _)
  by_cases hm : κ.m=0
  · simp only [seen,hm,ite_true]
    exact (hx.div (Scalar.one.sub (hx.pow 2)).sqrt).mul (Scalar.one.sub ((Scalar.cst _).mul hd))
  simp only [seen,hm,ite_false];exact hc

lemma fragment (h : Short κ F) : Fragment (sample κ F) (targetY κ) := by
  have hs : Tendsto (fun w : ℝ => κ.K*tan w) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_tan.mpr (by simp : cos 0≠0)).tendsto.const_mul κ.K
  filter_upwards [Ioo_mem_nhdsGT (half_pos pi_pos),
    (hs.eventually (gt_mem_nhds (root_pos κ (le_refl 0)))).filter_mono nhdsWithin_le_nhds]
    with t ht hu
  have hp := κ.Kpos
  have h1 : κ.K*tan t∈Ioo 0 (root κ 0) := ⟨mul_pos hp (tan_pos_of_pos_of_lt_pi_div_two ht.1 ht.2),hu⟩
  have he := read h h1
  rw [mul_div_cancel_left₀ _ hp.ne',arctan_tan (by linarith [ht.1,pi_pos]) ht.2] at he
  exact ⟨he,fun _ e => trace h ht e⟩

def Accept (K : ℝ) := ¬Irrational K ∧ K≠1

lemma necessary (h : Short κ F) (g : Map poly F) : Accept κ.K := by
  have H := fragment h
  have D := good_sample g κ
  by_cases hm : κ.m=0
  · have he : targetY κ=id := by ext;simp [targetY,hm]
    rw [he] at H;exact (no_id H D).elim
  have he : targetY κ=(fun t => cos (κ.K*t)) := by ext;simp [targetY,hm]
  rw [he] at H
  refine ⟨fun e => no_cos e H D,?_⟩
  intro e
  have hw := κ.Krel
  rw [e,Param.A] at hw
  exact hm (by linarith)

theorem obstruction {p l : ℝ} (H : Interior p l) (hn : 0<n)
    (h : Map poly (fun t => rate p l t^n)) : Accept (param H).K := by
  have he : ∀ x, 0≤rate p l x := fun _ => (sq_nonneg _).trans (Bend.base_sq H.valid _)
  have hh : Map poly (rate p l) := (powers (L:=poly) hn he).mp h
  apply necessary (amp_low H)
  intro α R _ f hf
  exact (hh (Scalar.one.add hf)).sqrt

end Rates

end PL01.Family.RealSigns
