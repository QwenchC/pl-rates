import Papers.FiniteValue
/-! Paper VI. Explicit remainders for the normalized finite-seed minimax values. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Coin.Finite
open Module Oracle Oracle.Ill.Batch Scheme
variable {p a s : ℝ} {d j n : ℕ}

open Asymptotics
open Oracle.Ill

lemma rule_upper (hp : 0<p) (hj : 0<j) (n : ℕ) :
    finiteValue p j (n+1) ≤ Ill.rate p n := by
  have hn : 0 ≤ Ill.rate p n := by
    have h := (load_data hp n).2.2
    have hl := (load_data hp n).1
    rw [Ill.rate,sub_nonneg,div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg (1+load p n)]
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨d,rfl⟩
  apply csInf_le (risks_bdd _)
  let i : Fin j := ⟨0,hj⟩
  refine ⟨hn,fun _ => Ill.scheme (damping p n) n,fun l => if i=l then 1 else 0,
    fun l => by dsimp;split <;> norm_num,by simp,?_⟩
  intro F hF h0
  have h := method hF.1 hF.2.1 hp (by rw [h0];norm_num) n
  simpa [h0] using h

theorem all_orders (hp : 0<p) (ht : p<1) (hj : 0<j) (hi : Ill.first p n ≤ 1) :
    |finiteValue p j (n+1)-(1-Ill.first p n)| ≤ 8*Ill.first p n*√(Ill.first p n) := by
  have he := sub_pos.mpr ht
  have h := div_pos he hp
  have hh : p=1/(1+(1-p)/p) := by field_simp;ring
  have hl := lower_error h hh hi
  have heq : 1-2*(mass n)^2/((1-p)/p) = floorRate p n := by
    unfold floorRate
    field_simp
  rw [heq] at hl
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr ((rule_upper hp hj n).trans (rate_error hp hi)),
    sub_le_comm.mp (hl.trans (fixed_seeds hp ht hj n))⟩

lemma coefficient (h : Range p a s) : 2*(mass 1)^2=6+8*a := by
  have he : √2 = 2*a := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by linarith only [h.ap])).mp
    rw [Real.sq_sqrt (by norm_num)]
    linarith only [h.root]
  simp only [mass,Nat.cast_one,he]
  linarith only [h.root]

lemma sixth (h : Range p a s) : p ≤ s^6 ∧ s^6 ≤ 1.001*p ∧ s^6-p ≤ 2*p^2 := by
  have he := pow_le_pow_left₀ h.lo.le h.hi 6
  have hp := h.pos
  have hx : p*(1+s^6) = s^6 := (eq_div_iff (by positivity : 1+s^6 ≠ 0)).mp h.unit
  have ha : 0 ≤ p*s^6 := by positivity
  have hb : s^6 ≤ 1.001*p := by
    linarith only [hx,mul_le_mul_of_nonneg_left he hp.le,hp]
  exact ⟨by linarith only [hx,ha],hb,by linarith only [hx,mul_le_mul_of_nonneg_left hb hp.le,sq_nonneg p]⟩

lemma tenth (h : Range p a s) : s^10 ≤ 1.003*p^(5/3:ℝ) := by
  have hp := h.pos
  have hs := h.lo
  have he : s^10 = (s^6)^(5/3:ℝ) := by
    rw [← Real.rpow_natCast_mul hs.le]
    norm_num
  rw [he]
  apply le_trans (Real.rpow_le_rpow (pow_nonneg hs.le 6) (sixth h).2.1 (by norm_num : (0:ℝ)≤5/3))
  rw [Real.mul_rpow (by norm_num) hp.le]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hn := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 1.001)
    (by norm_num : (5/3:ℝ) ≤ (2:ℕ))
  norm_num at hn
  linarith

theorem two_error (hp : 0<p) (ht : p≤1/1000001) :
    |finiteValue p 2 2-(1-2*(mass 1)^2*p)| ≤ 83*p^(5/3:ℝ) := by
  obtain ⟨s,h⟩ := get_range hp ht
  have hh : p<1 := by linarith
  have hu := two_upper h
  have hl := fixed_seeds hp hh (by decide : 0<2) 1
  unfold floorRate at hl
  rw [← h.ratio,coefficient h] at hl
  rw [coefficient h,abs_sub_le_iff]
  obtain ⟨hv,_,hw⟩ := sixth h
  have hz : 0 ≤ p^(5/3:ℝ) := by positivity
  have ha : 0 ≤ 6+8*√(1/2) := by positivity
  constructor
  · unfold top strategy at hu
    linarith only [hu,tenth h,hz,mul_le_mul_of_nonneg_left hv ha,
      mul_le_mul_of_nonneg_right h.short.gain.1 (pow_nonneg h.lo.le 6)]
  · have he : p^2 ≤ p^(5/3:ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hp hh.le (by norm_num : (5/3:ℝ) ≤ (2:ℕ))
    have hb : 6+8*√(1/2) ≤ 12 := by linarith only [h.root_hi]
    linarith only [hl,hz,he,mul_le_mul_of_nonneg_left hw ha,mul_le_mul_of_nonneg_right hb (sq_nonneg p)]

theorem two_expansion :
    (fun p => finiteValue p 2 2-(1-2*(mass 1)^2*p)) =O[𝓝[>] (0:ℝ)] (fun p => p^(5/3:ℝ)) := by
  apply IsBigO.of_bound 83
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/1000001)] with p hp
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hp.1.le _)]
  exact two_error hp.1 hp.2.le

end Coin.Finite
end PL01.Family
