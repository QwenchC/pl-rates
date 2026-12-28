import Papers.TwinApproach
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}
variable {R : Couple N p.val} {S : Device N i}

variable {ι : Type*} {L : Filter ι} {X : ι → RunSpace N} {h : ι → ℝ}

namespace Approach
variable (I : Approach L X h Z a b)
include I

lemma vector (K : Germ N k) (p : Ix N) (η : ℝ) (hi : i≤N) :
    ∃ V, Tendsto (fun j => (h j)⁻¹ • ((data K i p η (X j)).2-typical N i)) L (𝓝 V) := by
  have hl : Local (K.block 0) := by rw [K.initial_eq];exact K.data.near
  have hm := matrix_cda K.analytic hl.pos
  have hd : ContDiffAt ℝ ω (fun t => issue i (K.block t)) 0 :=
    hm.prodMk (gap_cda (table_cda K.analytic) hm i)
  have ht := I.line (hd.differentiableAt (by simp)).hasDerivAt
  have hv := (I.change K p η hi).add ht
  simp only [←smul_add,sub_add_sub_cancel,K.initial_eq,issue,panel,table_initial,matrix_initial] at hv
  exact ⟨_,hv⟩

lemma lifted (K : Germ N k) (p : Ix N) (η : ℝ) (hi : i≤N) (T : Device N i) :
    Tendsto (fun j => (cap T (data K i p η (X j))-cap T ((X j).1.1,typical N i)-
      (cap T (0,(data K i p η (X j)).2)-cap T (atZero N i)))/h j) L (𝓝 0) := by
  obtain ⟨V,hV⟩ := I.vector K p η hi
  obtain ⟨D,hD⟩ := cap_strict K.hn T
  have hy : Tendsto (fun j => ((X j).1.1,typical N i)) L (𝓝 (atZero N i)) :=
    I.small.prodMk_nhds tendsto_const_nhds
  have hy' : Tendsto (fun j => ((0:ℝ),(data K i p η (X j)).2)) L (𝓝 (atZero N i)) :=
    tendsto_const_nhds.prodMk_nhds (I.panel_lim K p η i)
  have he : Tendsto (fun j => (h j)⁻¹ • (data K i p η (X j)-((X j).1.1,typical N i))) L
      (𝓝 ((0:ℝ),V)) := by
    have ht := (tendsto_const_nhds (x:=(0:ℝ))).prodMk_nhds hV
    apply ht.congr'
    filter_upwards with j
    exact Prod.ext (by simp [data]) rfl
  have he' : Tendsto (fun j => (h j)⁻¹ • (((0:ℝ),(data K i p η (X j)).2)-atZero N i)) L
      (𝓝 ((0:ℝ),V)) := by
    apply ((tendsto_const_nhds (x:=(0:ℝ))).prodMk_nhds hV).congr'
    filter_upwards with j
    exact Prod.ext (by simp [atZero]) rfl
  have hg := (motion_limit hD (I.all K p η i) hy I.nz he).sub
    (motion_limit hD hy' tendsto_const_nhds I.nz he')
  simpa only [sub_self,div_eq_inv_mul,smul_eq_mul,mul_sub] using hg
end Approach

end PL01.Family.Coin.Fixed.Core.Star
