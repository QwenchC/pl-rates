import Family.IPWeak
/-! Compactness of path constraints in arbitrary real Hilbert spaces. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

variable {a m : ℝ} {S : Set (Site E)} {K : Set (E × ℝ)} {F : Smooth E}
variable {ι : Type*} {d : ι → Site E} {X : ι → ℝ → E}

open Ultra

def slackLength (a t u v : ℝ) := (1+a*t)*(v-u) + √(a*t)+t

lemma slackLength_lim (a u v : ℝ) :
    Tendsto (fun n => slackLength a (time n) u v) along (𝓝 (v-u)) := by
  have h : Continuous (fun t => slackLength a t u v) := by unfold slackLength;fun_prop
  have he := (h.tendsto 0).comp (time_lim.mono_left along_le)
  simpa only [Function.comp_def,slackLength,mul_zero,add_zero,one_mul,sqrt_zero] using he

/-- No regularity is assumed for approximate paths, even at mesh points. -/
structure Rough (a m t : ℝ) (d : ι → Site E) (X : ι → ℝ → E) : Prop where
  nn : ∀ i, 0 ≤ (d i).rest
  tip : ∀ i, X i 1 = (d i).y
  travel : ∀ i, ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
    ‖X i u-X i v‖ ≤ slackLength a t u v * (d i).radius a
  test : ∀ i, ∀ u ∈ Icc (0:ℝ) 1, ∀ j, (d j).test m (X i u) ≤
    a*(u*(d i).radius a+t)^2/2
  common : ∀ i j, -m*‖X i 0-X j 0‖^2 ≤ 4*a*t^2

lemma slackLength_le {u t : ℝ} (ha : 0 < a) (ht : 0 < t) (ht' : t < 1) (hu : u ∈ Icc (0:ℝ) 1) :
    slackLength a t u 1 ≤ 2+a+√a := by
  unfold slackLength
  have h : a*t ≤ a := by nlinarith
  have h2 : (1+a*t)*(1-u) ≤ 1+a := by
    apply le_trans _ (show 1+a*t ≤ 1+a by linarith)
    nlinarith only [mul_nonneg (show 0 ≤ 1+a*t by positivity) hu.1]
  linarith only [h2,sqrt_le_sqrt h,ht']

lemma rough_limit (ha : 0 < a) (hm : m ≤ 0)
    (Y : ℕ → ι → ℝ → E) (H : ∀ n, Rough a m (time n) d (Y n)) :
    ∃ X, Walks a m d X := by
  have choose_val (i : ι) (u : ℝ) : ∃ z : E, u ∈ Icc (0:ℝ) 1 → Weak (fun n => Y n i u) z := by
    by_cases hu : u ∈ Icc (0:ℝ) 1
    · obtain ⟨z,hz⟩ := weak_limit (C:=(2+a+√a)*(d i).radius a+‖(d i).y‖)
          (y:=fun n => Y n i u) (by
            intro n
            have h := (H n).travel i u 1 hu.1 hu.2 le_rfl
            rw [(H n).tip] at h
            have h1 := mul_le_mul_of_nonneg_right
              (slackLength_le ha (time_pos n) (time_lt n) hu) ((d i).radius_nn a)
            exact (norm_le_norm_sub_add _ _).trans (add_le_add (h.trans h1) le_rfl))
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun h => (hu h).elim⟩
  choose X hX using choose_val
  have travel (i : ι) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (h : u ≤ v) :
      ‖X i u-X i v‖ ≤ (v-u)*(d i).radius a :=
    ((hX i u hu).sub (hX i v hv)).limit_le
      ((slackLength_lim a u v).mul_const _) (Eventually.of_forall fun n =>
        (H n).travel i u v hu.1 h hv.2)
  refine ⟨X,(H 0).nn,?_,?_,?_,?_⟩
  · exact fun i => (hX i 1 (right_mem_Icc.mpr zero_le_one)).eq (Weak.const _)
      (Eventually.of_forall fun n => (H n).tip i)
  · intro i u hu v hv
    rcases le_total u v with h | h
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
      exact travel i hu hv h
    · rw [norm_sub_rev,abs_of_nonneg (sub_nonneg.mpr h)]
      exact travel i hv hu h
  · intro i u hu j
    have ht := time_lim.mono_left along_le
    have hlim := ((((ht.const_add (u*(d i).radius a)).pow 2).const_mul a).div_const 2)
    rw [add_zero,mul_pow,show a*(u^2*(d i).radius a^2)/2 =
      u^2*(a*(d i).radius a^2/2) by ring,Site.height ha ((H 0).nn i)] at hlim
    exact (hX i u hu).pass hm (d j) hlim (Eventually.of_forall fun n => (H n).test i u hu j)
  · intro hm' i j
    have hb := ((time_lim.mono_left along_le).pow 2).const_mul (4*a)
    rw [zero_pow (by decide : 2≠0),mul_zero] at hb
    exact (hX i 0 (left_mem_Icc.mpr zero_le_one)).coincide
      (hX j 0 (left_mem_Icc.mpr zero_le_one)) hm' hb
      (Eventually.of_forall fun n => (H n).common i j)
