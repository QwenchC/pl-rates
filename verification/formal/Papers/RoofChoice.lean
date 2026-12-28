import Papers.RoofPolicy
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

open Coin.Trails.Arc.Shield Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
open MeasureTheory
open scoped ENNReal
variable {T : Rot E} {G F : Smooth E} {A₀ : Alg E} {N : ℕ}

lemma slack_parameter (h : 0<ε) (hl : r < product (wide ε n) (narrow ε n) n) :
    ∃ α ξ : ℝ, 0<α ∧ α≤1 ∧ 0<ξ ∧ (1+α)^2*ξ=ε ∧
      r < product (wide ξ n) (narrow ξ n) n := by
  let f := fun x : ℝ => ε/(1+x)^2
  have h0 : f 0=ε := by simp [f]
  have cf : ContinuousAt f 0 := by unfold f;fun_prop (disch:=norm_num)
  have ha := (allocations h n).1
  have hb := (allocations h n).2.1
  have hd := mass_pos n
  have cw : ContinuousAt (fun x => wide (f x) n) 0 := by
    unfold wide;fun_prop (disch:=positivity)
  have cn : ContinuousAt (fun x => narrow (f x) n) 0 := by
    unfold narrow;fun_prop (disch:=positivity)
  have hp : ContinuousAt (fun x => product (wide (f x) n) (narrow (f x) n) n) 0 := by
    unfold product share;fun_prop (disch:=rw [h0];positivity)
  have hh : ∀ᶠ x in 𝓝[>] (0:ℝ), r < product (wide (f x) n) (narrow (f x) n) n :=
    hp.continuousWithinAt.tendsto.eventually (lt_mem_nhds (by rwa [h0]))
  obtain ⟨α,hα,hp'⟩ := (hh.and (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num))).exists
  have hp0 := hp'.1
  refine ⟨α,f α,hp0,hp'.2.le,by unfold f;positivity,?_,hα⟩
  unfold f
  rw [mul_div_cancel₀ _ (by positivity)]

theorem universal (h : 0<ε) (hr : 0<r) (hl : r < product (wide ε n) (narrow ε n) n) :
    ∃ ν, 0<ν ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d : ℕ),
      n+1+d+2 ≤ finrank ℝ E → Hard E (n+1) d (1/(1+ε)) r ν := by
  obtain ⟨α,ξ,ha,hb,hc,hd,he⟩ := slack_parameter h hl
  obtain ⟨hw,hn,hh⟩ := allocations hc n
  exact hard hw hn hr he ha hb (by rw [←hh,hd])

end PL01.Family.Oracle.Ill.Roof
