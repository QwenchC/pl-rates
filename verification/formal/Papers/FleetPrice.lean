import Papers.FleetRange
import Papers.FleetEnergy
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}
variable {K : Couple N (N/2)}

def priceRow (B : Slot N) (δ η : ℝ) (Z : Mat N) (i : ℕ) :=
  ∃ A, Priced (build B η Z) δ (gap i (trial B η Z) (build B η Z)) A ∧ heightAt B δ i≤A.t^2/2

lemma usable_of_works {S : Device N i} (h : Works K.toGerm S (mid N) η) :
    ∀ᶠ x : ℝ × Mat N in 𝓝 (0,0),triangular x.2 → 0<x.1 →
      priceRow (K.block x.1) x.1 η x.2 i := by
  apply normalize_event (P:=fun δ Z => priceRow (K.block δ) δ η Z i) K.hn
  filter_upwards [h,data_near K.toGerm (mid N) η S] with x hs hu W hw hd
  have g := (hu W hw hd).1
  have hp := hs W hw hd
  rw [priceRow,trial_scale,build_scale]
  exact ⟨_,g,hp⟩

lemma price_event (K : Couple N (N/2)) (hr : Rate K η) :
    ∀ᶠ x : ℝ × Mat N in 𝓝 (0,0),triangular x.2 → 0<x.1 →
      ∀ i<N,priceRow (K.block x.1) x.1 η x.2 i := by
  obtain ⟨_,_,_,_,_,rows⟩ := hr
  have h : ∀ᶠ x : ℝ × Mat N in 𝓝 (0,0),∀ i : Fin N, triangular x.2 → 0<x.1 →
      priceRow (K.block x.1) x.1 η x.2 i.val := by
    rw [eventually_all]
    intro i
    obtain ⟨S,hs⟩ := rows i.val i.isLt
    exact usable_of_works hs
  filter_upwards [h] with x he ht hd i hi
  exact he ⟨i,hi⟩ ht hd

lemma build_near (K : Couple N (N/2)) (η : ℝ) :
    Tendsto (fun x : ℝ × Mat N => build (K.block x.1) η x.2) (𝓝 (0,0)) (𝓝 (seed N)) := by
  have hb := block_cont K.toGerm (x₀:=((0,0) : ℝ × Mat N)) (Y:=Prod.fst) contDiffAt_fst rfl
  have hc : ContDiffAt ℝ ω (fun x : ℝ × Mat N => build (K.block x.1) η x.2) (0,0) :=
    answer_cda hb.1 (adjust_cda _ _ contDiffAt_snd) (wind_cda _ _ contDiffAt_snd)
      contDiffAt_const hb.2
  have h := hc.continuousAt.tendsto
  rw [K.initial_eq,show build (initial N) η 0=seed N by
    have e := build_scale (initial N) η 0 0
    rw [zero_smul,answer_zero,matrix_initial] at e;exact e] at h
  exact h

end PL01.Family.Coin.Fixed.Core.Star
