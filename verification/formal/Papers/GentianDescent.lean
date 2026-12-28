import Papers.GentianContacts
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

namespace Dual

omit [CompleteSpace E] in
lemma decrease {u v : Site E} (hu : u.test 0 v.y≤v.rest)
    (he : u.x=v.x-h • v.g) (hh : h∈Icc (0:ℝ) 2) : u.val≤v.val := by
  have hs : v.y-u.y=u.g-(1-h) • v.g := by rw [Site.y,Site.y,he];module
  rw [Site.test,zero_div,zero_mul,sub_zero,hs,inner_sub_right,real_inner_self_eq_norm_sq,
    real_inner_smul_right,Site.rest,Site.rest] at hu
  have hn := sq_nonneg ‖u.g-(1-h) • v.g‖
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hn
  linarith only [hu,hn,mul_nonneg (mul_nonneg hh.1 (sub_nonneg.mpr hh.2)) (sq_nonneg ‖v.g‖)]

omit [CompleteSpace E] in
lemma declines (H : Grid 1 0 d k (nodeTime k) Y) (G : Matches (plan h b) d)
    (hh : h∈Icc (0:ℝ) 2) (hb : b∈Icc (0:ℝ) 2) :
    (d 1).val≤(d 0).val ∧ (d 2).val≤(d 1).val := by
  have tip (i j : Fin 3) : (d i).test 0 (d j).y≤(d j).rest := by
    have he := H.test j 0 (Nat.zero_le _) i
    rw [H.tip] at he
    simpa [nodeTime] using he
  exact ⟨decrease (tip 1 0) (follows_iff.mp G).1 hh,decrease (tip 2 1) (follows_iff.mp G).2 hb⟩

/-- An unused row is admissible, for example when the second step is zero. -/
def Report.empty : Report := ⟨V.zero,0,Form.zero⟩
def Report.usable (A : Report) (s : ℤ) (k : ℕ) :=
  A=Report.empty ∨ A.certified s k

omit [CompleteSpace E] in
lemma Report.usable_sound {A : Report} {s : ℤ} (ha : A.usable s k)
    (H : Grid 1 0 d k (nodeTime k) Y) (hk : 0<k) (i : Fin 3) (hs : 0< s) :
    A.supports s k d i := by
  rcases ha with rfl|⟨xs,hx⟩
  · simp [supports,empty,V.pay,V.zero,Form.value,Form.zero]
  exact sound H hk i hs hx
end Dual

end PL01.Family.Interp.Table.Example
