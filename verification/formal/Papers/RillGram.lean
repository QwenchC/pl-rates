import Papers.RillBend
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

lemma revert_near {U V : ℝ*} (h : Near (U-V) 0) (e : Near V x) : Near U x := by
  simpa only [sub_add_cancel,zero_add] using h.add e
lemma ca₂ : a*X^2=M := by rw [X,sq_sqrt (div_pos mp ap).le,mul_div_cancel₀ _ ap.ne']
lemma y₂ : Y^2=M := sq_sqrt mp.le

namespace Batch
variable (D : Batch)

lemma first_axis : Near (D.z ⬝ D.A) M := revert_near (D.nearA.erase D.Sn D.Spos) (const M)
lemma next_axis : Near (D.z ⬝ D.B) M := revert_near (D.nearB.erase D.Sn D.Spos) (const M)
lemma last_axis : Near (D.z ⬝ D.C) M := revert_near (D.nearC.erase D.Sn D.Spos) (const M)

lemma ab : Near (D.B ⬝ D.A) 0 := by
  have h := (D.finite_tilt.erase D.Sn D.Spos).div (const a) ap.ne'
  rw [zero_div] at h
  exact h.also (mul_div_cancel_left₀ _ (Hyperreal.coe_pos.mpr ap).ne')
lemma ca_zero : Near (D.C ⬝ D.A) 0 := by
  have h := D.last.divdot D.e_lim (sq_nonneg _)
  have he := (h.down D.Sn D.Spos).lim.erase D.Sn D.Spos
  rw [D.ca];simpa only [neg_zero] using he.neg
lemma cb_zero : Near (D.C ⬝ D.B) 0 := by
  have h := D.last.divdot D.f_lim (sq_nonneg _)
  have he := (h.down D.Sn D.Spos).lim.erase D.Sn D.Spos
  rw [D.cb];simpa only [neg_zero] using he.neg

lemma aa : Near (D.A ⬝ D.A) (X^2) := by
  have h := ((D.first_axis.minus D.ab).minus ((const a).lim.small D.ca_zero)).div (const a) ap.ne'
  have hx : M/a=X^2 := by rw [←ca₂,mul_div_cancel_left₀ _ ap.ne']
  apply (h.reval hx).also
  rw [D.z_eq,D.mid_eq,dot_add,dot_add,smul_left,smul_left]
  have := Hyperreal.coe_pos.mpr ap
  field_simp
  ring

lemma bb : Near (D.B ⬝ D.B) (Y^2) := by
  rw [y₂]
  have h := (D.next_axis.minus ((const a).lim.small D.ab)).minus ((const a).lim.small D.cb_zero)
  apply h.also
  rw [D.z_eq,D.mid_eq,dot_add,dot_add,smul_left,smul_left,dot_sym D.A D.B];ring

lemma cc : Near (D.C ⬝ D.C) (X^2) := by
  have h := (D.last_axis.minus ((const a).lim.small D.ca_zero)).minus D.cb_zero
  have hx : M/a=X^2 := by rw [←ca₂,mul_div_cancel_left₀ _ ap.ne']
  apply ((h.div (const a) ap.ne').reval hx).also
  rw [D.z_eq,D.mid_eq,dot_add,dot_add,smul_left,smul_left,dot_sym D.A D.C,dot_sym D.B D.C]
  have := Hyperreal.coe_pos.mpr ap
  field_simp
  ring
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
