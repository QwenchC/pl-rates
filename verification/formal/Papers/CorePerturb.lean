import Papers.CoreScore
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Fixed
open Oracle
variable {F : Smooth E} {a b c β u δ τ ε t r q e α L : ℝ}
variable {X P V R W U C Y Z A B D₀ x y z : E} {n i j k l : ℕ}

namespace Core
open Finset
variable {N m : ℕ} {G H T : ℕ → E} {M D' : Table} {w h : ℕ → ℝ} {σ s v : ℝ}

/-- Local solution of y=t g(t,y) at zero. -/
lemma perturb {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
    {g : ℝ × L → L} (hg : ContDiffAt ℝ 1 g 0) :
    ∃ y : ℝ → L, y 0=0 ∧ DifferentiableAt ℝ y 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), y t=t • g (t,y t) := by
  let f : ℝ × L → ℝ × L := fun x => (x.1,x.2-x.1 • (g x-g 0))
  let e := ContinuousLinearEquiv.refl ℝ (ℝ × L)
  have h0 : f 0=0 := by simp [f]
  have hd : HasStrictFDerivAt f (e : (ℝ × L) →L[ℝ] (ℝ × L)) 0 := by
    have h := hasStrictFDerivAt_id (𝕜:=ℝ) (0 : ℝ × L)
    have h' := hg.hasStrictFDerivAt (by norm_num)
    have hc := hasStrictFDerivAt_const (𝕜:=ℝ) (g 0) (0 : ℝ × L)
    have ht := h.fst.prodMk (h.snd.sub (h.fst.smul (h'.sub hc)))
    convert! ht using 1
    ext x <;> simp [e]
  let k := hd.localInverse f e 0
  have hk : k 0=0 := by simpa only [h0] using hd.localInverse_apply_image
  let q : ℝ → ℝ × L := fun t => (t,t • g 0)
  have hq : q 0=0 := by simp [q]
  have hc : DifferentiableAt ℝ q 0 := by unfold q;fun_prop
  have hk' : DifferentiableAt ℝ k (q 0) := by
    rw [hq,←h0]
    exact hd.to_localInverse.differentiableAt
  refine ⟨fun t => (k (q t)).2,by simp only [hq,hk,Prod.snd_zero],(hk'.comp _ hc).snd,?_⟩
  have hq' : Tendsto q (𝓝 0) (𝓝 (f 0)) := by rw [h0,←hq];exact hc.continuousAt
  filter_upwards [hq'.eventually hd.eventually_right_inverse] with t h
  have h1 : (k (q t)).1=t := congrArg Prod.fst h
  have h2 : (k (q t)).2-(k (q t)).1 • (g (k (q t))-g 0)=t • g 0 := congrArg Prod.snd h
  rw [h1,smul_sub] at h2
  rw [show (t,(k (q t)).2)=k (q t) from Prod.ext h1.symm rfl]
  rw [←sub_eq_zero]
  exact sub_eq_zero.mp ((show (k (q t)).2-t • g (k (q t))-0=(k (q t)).2-(t • g (k (q t))-t • g 0)-t • g 0 by abel).trans (sub_eq_zero.mpr h2))

end Core

end Coin.Fixed
end PL01.Family
