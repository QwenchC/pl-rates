import Papers.GentianInner
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Interp.Table.Example
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {k j : ℕ} {h b : ℝ} {d : Fin 3 → Site E} {Y : Fin 3 → ℕ → E}

namespace Path
def lowerCheck (r : V) (k : ℕ) (S : Data) (m n u v lo den : ℤ) :=
  r.nonneg && decide (0<k ∧ 0<den ∧ 0<(S 0).height r ∧
    lo*(S 0).height r≤den*(S 2).height r) &&
    update (S 0) (S 1) m n && update (S 1) (S 2) u v

/-- A checked polygonal path, with the starting height normalized after
    combining the points. All coordinates before this normalization are
    integer multiples of the square roots of the three metric weights. -/
theorem lower_witness {r : V} {S : Data} {m n u v lo den : ℤ}
    (H : lowerCheck r k S m n u v lo den=true)
    {L : Fin 3 → List V} (hc : ∀ i,valid r k (S i) S (L i)=true) :
    ∃ y∈lowerSet (plan ((m:ℝ)/n) ((u:ℝ)/v)) 1 0 k,(lo:ℝ)/den≤y := by
  simp only [lowerCheck,Bool.and_eq_true,decide_eq_true_eq] at H
  obtain ⟨⟨⟨hr,hk,hd,h₀,he⟩,h₁⟩,h₂⟩ := H
  let d := observe r S
  have hg := inner hr hk hc
  have ha : Matches (plan ((m:ℝ)/n) ((u:ℝ)/v)) d :=
    follows_iff.mpr ⟨exact_update r h₁,exact_update r h₂⟩
  have hs : (0:ℝ)<(S 0).height r := by exact_mod_cast h₀
  rw [Raw.val_eq hr] at hs
  have hh : 0<(d 0).val := by change 0<(Raw.point r (S 0)).val;linarith
  have hp := rescale_start d hh
  let b := (d 0).x
  let c := weight (d 0).val
  refine ⟨(d 2).val/(d 0).val,⟨Axis,inferInstance,inferInstance,inferInstance,
    fun i => ren b c (d i),_,recenter ha b c,hp.1,hp.2,ren_inner hg b c,?_⟩,?_⟩
  · exact (rescale_val hh b (d 2)).symm
  have hw : (lo:ℝ)*(Raw.height r (S 0):ℝ)≤(den:ℝ)*(Raw.height r (S 2):ℝ) :=
    by exact_mod_cast he
  rw [Raw.val_eq hr,Raw.val_eq hr] at hw
  rw [div_le_div_iff₀ (by positivity) hh]
  change (lo:ℝ)*(Raw.point r (S 0)).val ≤ (Raw.point r (S 2)).val*den
  linarith
end Path

theorem lower_true {y : ℝ} (hk : 0<k) (hy : y∈lowerSet (plan h b) 1 0 k) :
    y≤ subopt h b := master.2 (include_lower one_pos le_rfl (by norm_num) hk hy)

end PL01.Family.Interp.Table.Example
