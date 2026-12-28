import Papers.RillPressure
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

lemma aW : a*W=1+a := by unfold W;linarith only [Noise.aa]
lemma WM : W+1=a*M := by unfold M W;linarith only [Noise.aa]

namespace Batch
variable (D : Batch)

lemma main_dot : Near ((D.A-D.B) ⬝ D.mid/D.S) (st D.sigma) := by
  have h₁ := (D.last.divdot D.e_lim (sq_nonneg _)).down D.Sn D.Spos
  have h₂ := (D.last.divdot D.f_lim (sq_nonneg _)).down D.Sn D.Spos
  apply ((D.sigma_lim.near.plus ((const a).lim.small h₁)).minus ((const a).lim.small h₂)).also
  rw [sigma,D.z_eq,dot_add,smul_left,sub_dot D.C,D.ca,D.cb,dot_sym D.mid]
  ring

lemma bLaw : Near ((D.A-D.B) ⬝ D.gen) (X^2) := by
  have hf := (D.first.minus_vec D.middle).divdot D.e_lim (sq_nonneg _)
  have e := (hf.down D.Sn D.Spos).lim.erase D.Sn D.Spos
  rw [D.gen_eq,add_dot,dot_sub D.A D.B D.A]
  exact (D.aa.minus D.ab).plus e

lemma first_part (I : Tag) :
    Near ((D.A-D.B) ⬝ D.offset I/D.S) (-(M*I.time)) := by
  have h := ((D.first.minus_vec D.middle).divdot D.e_lim (sq_nonneg _)).down D.Sn D.Spos
  have e := (((const (1+a)).lim.small h).sub (((const I.time).mul (const a)).mul D.bLaw))
  have hm : 0-I.time*a*X^2= -(M*I.time) := by linear_combination -I.time*ca₂
  apply (e.reval hm).also
  rw [dot_sym _ (D.offset I),D.rotate,dot_sym D.gen,dot_sym D.e,Hyperreal.coe_add,Hyperreal.coe_one]
  have := D.Spos
  field_simp

lemma second_part (I : Tag) :
    Near ((D.A-D.B) ⬝ D.pert I/D.S) (W*D.depth I) := by
  have he : (a:ℝ*)*W=1+a := by exact_mod_cast aW
  apply (((const W).mul (D.depth_lim I)).minus ((D.mpLim I).down D.Sn D.Spos)).also
  rw [D.mid_eq,dot_add,smul_left,dot_sub,axis]
  linear_combination (D.A ⬝ D.pert I/D.S)*he

lemma a_scale (I : Tag) :
    Near (D.aFee I/D.S) (I.t*(st D.sigma-M*I.time+W*D.depth I)) := by
  have h := ((D.main_dot.add (D.first_part I)).add (D.second_part I))
  rw [←sub_eq_add_neg] at h
  have e := (((const I.t).mul h).plus ((D.b_lim I).down D.Sn D.Spos)).minus
    (D.l_lim.down D.Sn D.Spos)
  apply e.also
  have hh := D.pair_b I
  rw [D.leg,smul_right,add_dot,add_dot] at hh
  simp only [dot_sub] at hh ⊢
  linear_combination 1/D.S*hh

lemma ordinary (hi : 0<x) :
    D.depth (Micro.plain x)= -(st D.sigma)/W := by
  have hh := (D.a_scale (Micro.plain x)).uniq ((D.a_lim (Micro.plain x) (by rwa [Tag.idx_p hi.le])).down D.Sn D.Spos)
  rw [Tag.time_p,mul_zero,sub_zero] at hh
  have hm := (mul_eq_zero.mp hh).resolve_left (Tag.pos _).ne'
  rw [eq_div_iff wp.ne']
  linarith only [hm]
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
