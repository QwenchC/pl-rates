import Papers.ShoalQuote
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {F : Finset (Ix N)} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

def duration0 (U : Row N) (F : Finset (Ix N)) (H : Row N) :=
  √(2*dotV U (pin F H)/Saddle.total U)

lemma duration0_cda (C : Center U F H) (hf : F.Nonempty) :
    ContDiffAt ℝ ω (duration0 U F) H := by
  obtain ⟨i,hi⟩ := hf
  have hp : 0<dotV U (pin F H) := by
    refine sum_pos' (fun j _ => mul_nonneg (C.wt _).le (pin_nn C.bright _)) ?_
    exact ⟨i,mem_univ _,mul_pos (C.wt i) (by rw [pin,ite_eq_left hi];exact C.bright _ hi)⟩
  have ht : 0<Saddle.total U := sum_pos (fun i _ => C.wt _) univ_nonempty
  have h : ContDiffAt ℝ ω (fun Y => dotV U (pin F Y)) H := by
    unfold dotV
    apply ContDiffAt.sum
    intro i _
    unfold pin
    split <;> fun_prop
  unfold duration0
  exact ((contDiffAt_const.mul h).div_const _).sqrt
    (div_pos (mul_pos (by norm_num) hp) ht).ne'

lemma symmetric_diag (U : Row N) : Saddle.symm (Saddle.diag U) := by
  rw [←rebuild_zero]
  exact matrix_symm _ _

lemma anchor_len (C : Center U F H) (hf : F.Nonempty) :
    (matched U F (refPt U H)).len=duration0 U F H := by
  have h := C.near_route.self_of_nhds
  change Route (Saddle.diag U) 0 (Finset.univ \ F) (matched U F (refPt U H)) at h
  have he : (matched U F (refPt U H)).gap=pin F H := Saddle.reference C.wt C.proper C.bright
  have hv := h.length_sq (symmetric_diag U)
  rw [he,mass_diag C.wt,coef_diag C.wt] at hv
  simp only [Finset.mem_univ,ite_true] at hv
  rw [duration0,←hv,sqrt_sq]
  exact (patch_cold C hf (sorted F H)).2.2.le

lemma len_strict (R : Solver U F H) (hf : F.Nonempty) :
    Strict (fun x => (R.row x).len) (refPt U H) := by
  let φ : Inp N → Jet (Ix N) → ℝ := fun x A => A.len-duration0 U F x.2
  have hy : ∀ᶠ Y in 𝓝 H,φ (refPt U Y) (matched U F (refPt U Y))=0 := by
    filter_upwards [bright_near R.center.bright] with Y h
    exact sub_eq_zero.mpr (anchor_len ⟨R.center.wt,R.center.proper,h⟩ hf)
  have he := duration0_cda R.center hf
  have hg : ContDiffAt ℝ ω (fun x : Inp N => duration0 U F x.2) (refPt U H) :=
    he.comp (f:=Prod.snd) (refPt U H) contDiffAt_snd
  have ha := through R φ 0 hy (fun w => ((R.center.patch_cda w).len).sub hg)
  have hb : Strict (fun x => duration0 U F (R.ask x).2) (refPt U H) := by
    have hv : Strict (fun x : Inp N => duration0 U F x.2) (R.ask (refPt U H)) := by
      rw [R.start]
      exact Strict.of_smooth hg
    exact hv.comp (ask_strict R)
  obtain ⟨D,hD⟩ := ha
  obtain ⟨B,hB⟩ := hb
  refine ⟨D+B,?_⟩
  convert! hD.add hB using 1
  funext x
  simp [φ]

end PL01.Family.Coin.Fixed.Core.Star
