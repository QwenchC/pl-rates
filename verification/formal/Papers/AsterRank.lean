import Papers.AsterLens
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

lemma unscale (M : Submodule ℝ Vec) {u : Vec} (hk : k≠0) (he : k • u∈M) : u∈M := by
  simpa only [inv_smul_smul₀ hk] using M.smul_mem k⁻¹ he

lemma Lens.Ready.independent {I : Lens} (H : I.Ready) (hne : I.lo<I.hi)
    (M : Submodule ℝ Vec)
    (h : ∀ t∈Ioo I.lo I.hi,(fun i => step I.mass I.thick i t)∈M) :
    I.D∈M ∧ I.Z∈M := by
  have hm (t : ℝ) (ht : t∈Ioo I.lo I.hi) : (t/cap I.v t) • I.D+I.Z∈M := by
    have hn := H.arc.cap (show t∈Icc I.lo I.hi from ⟨ht.1.le,ht.2.le⟩)
    apply unscale M hn.ne'
    have he : cap I.v t • ((t/cap I.v t) • I.D+I.Z)=fun i => step I.mass I.thick i t := by
      funext i
      rw [H.divide i ⟨ht.1.le,ht.2.le⟩]
      simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      field_simp
    rw [he]
    exact h t ht
  obtain ⟨u,hu,hu'⟩ := exists_between hne
  obtain ⟨v,hv,hv'⟩ := exists_between hu'
  have h1 := hm u ⟨hu,hu'⟩
  have h2 := hm v ⟨hu.trans hv,hv'⟩
  have he : u/cap I.v u<v/cap I.v v :=
    H.arc.slope ⟨hu.le,hu'.le⟩ ⟨(hu.trans hv).le,hv'.le⟩ hv
  have hd : I.D∈M := by
    apply unscale M (sub_pos.mpr he).ne'
    rw [sub_smul]
    simpa only [add_sub_add_right_eq_sub] using M.sub_mem h2 h1
  exact ⟨hd,by simpa using M.sub_mem h1 (M.smul_mem (u/cap I.v u) hd)⟩

end PL01.Family.TwoQuery.Pattern
