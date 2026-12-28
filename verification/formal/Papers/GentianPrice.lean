import Papers.GentianDescent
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
open Linear

def cover (n : ℤ) := max 0 ((1-n)/2)
def settle (A : Linear) :=
  (A.diff (((twice 0).diff (twice 1)).times (cover A.weights.y))).diff
    (((twice 0).diff (twice 2)).times (cover A.weights.z))

omit [CompleteSpace E] in
lemma feasible {A : Linear} (hu : (settle A).valid=true) (hd : ∀ i,0≤(d i).rest)
    (hs : (d 1).val≤(d 0).val ∧ (d 2).val≤(d 1).val) : 0≤A.eval d := by
  have h := Linear.sound hu hd
  have hc (z : ℤ) : (0:ℝ)≤cover z := by exact_mod_cast (show 0≤cover z from le_max_left _ _)
  simp only [settle,eval_diff,eval_times,eval_twice] at h
  linarith only [h,mul_nonneg (hc A.weights.y) (sub_nonneg.mpr hs.1),
    mul_nonneg (hc A.weights.z) (sub_nonneg.mpr (hs.2.trans hs.1))]

structure Invoice where
  a : ℤ
  b : ℤ
  k : ℕ
  s : ℤ
  start : Report
  mid : Report
  finish : Report
  mult : ℤ
  target : Fin 3

namespace Invoice
variable (B : Invoice)
def surplus (p : ℤ) :=
  ((((((twice 0).times p).diff ((twice B.target).times (10^12))).times B.mult).diff
    (contribution B.s B.k B.a B.b B.start 0)).diff
    (contribution B.s B.k B.a B.b B.mid 1)).diff
    (contribution B.s B.k B.a B.b B.finish 2)
def approved (p : ℤ) :=
  decide (0<B.k ∧ 0<B.s ∧ 0<B.mult ∧ 0≤B.a ∧ B.a≤120 ∧ 0≤B.b ∧ B.b≤120) &&
    (settle (B.surplus p)).valid

structure Verified (p : ℤ) : Prop where
  h₀ : B.start.usable B.s B.k
  h₁ : B.mid.usable B.s B.k
  h₂ : B.finish.usable B.s B.k
  result : B.approved p=true

def table := plan ((B.a:ℝ)/60) ((B.b:ℝ)/60)

variable {B : Invoice} {p : ℤ}
omit [CompleteSpace E] in
lemma estimate (h : B.Verified p) (H : Grid 1 0 d B.k (nodeTime B.k) Y)
    (G : Matches B.table d) (h₀ : (d 0).val=1) :
    (d 2).val≤(p:ℝ)/10^12 := by
  have hc := h.result
  simp only [approved,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hk,hs,hm,h₁,h₂,h₃,h₄⟩,hu⟩ := hc
  have range (u : ℤ) (hp : 0≤u) (hq : u≤120) : (u:ℝ)/60∈Icc (0:ℝ) 2 := by
    have hl : (0:ℝ)≤u := by exact_mod_cast hp
    have hr : (u:ℝ)≤120 := by exact_mod_cast hq
    constructor <;> linarith only [hl,hr]
  have hi : (B.a:ℝ)/60∈Icc (0:ℝ) 2 := range _ h₁ h₂
  have hj : (B.b:ℝ)/60∈Icc (0:ℝ) 2 := range _ h₃ h₄
  have hd := declines H G hi hj
  have hl : (d 2).val≤(d B.target).val := by
    generalize B.target=i
    fin_cases i
    · exact hd.2.trans hd.1
    · exact hd.2
    · exact le_rfl
  have ha := sufficient G (Report.usable_sound h.h₀ H hk 0 hs)
  have hb := sufficient G (Report.usable_sound h.h₁ H hk 1 hs)
  have hh := sufficient G (Report.usable_sound h.h₂ H hk 2 hs)
  have he := feasible hu H.nn hd
  rw [surplus,eval_diff,eval_diff,eval_diff,eval_times,eval_diff,eval_times,eval_times,
    eval_twice,eval_twice,h₀] at he
  push_cast at he
  apply hl.trans
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hm : (0:ℝ)<B.mult)
  linarith only [ha,hb,hh,he]

theorem upper (h : B.Verified p) : ∀ y∈upperSet B.table 1 0 B.k, y≤(p:ℝ)/10^12 := by
  rintro _ ⟨_,_,_,_,d,Y,G,_,hv,H,rfl⟩
  exact estimate h H G hv

theorem actual (h : B.Verified p) : optimum B.table 1 0≤(p:ℝ)/10^12 := by
  have ht := h.result
  simp only [approved,Bool.and_eq_true,decide_eq_true_eq] at ht
  exact upper h _ (include_true one_pos le_rfl (by norm_num) ht.1.1
    (maximum one_pos le_rfl (by norm_num) B.table).1)
end Invoice
end Dual

end PL01.Family.Interp.Table.Example
