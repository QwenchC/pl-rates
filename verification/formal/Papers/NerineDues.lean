import Papers.NerineWalls
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Oracle
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n i : ℕ} {q : Plan}
variable [CompleteSpace E] {F : Smooth E} {A B P H C U V X : E}

def part (q : Plan) (F : Smooth E) (A B C P H : E) (s : ℝ) :=
  localD q A B C (P+shift q F A s) (inc q s) (probeFee q F A)
    (finalFees q F A B P H) (extra q F A)
def offset (q : Plan) (a p : ℝ) :=
  q.t*q.sigma*(diam q*a)^2/4+q.t*q.ω*(diam q*a)*p+q.k*q.D*2.5*a^2

lemma avg_mul' (n : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    avg n (fun i => f i*a)=avg n f*a := by
  simpa only [mul_comm a] using avg_mul n a f

lemma part_avg (hn : 0 < n) (he : avg n (shifts q F A n)=H) (g : Ready q) :
    q.rest (part q F A B C P H 0) (avg n (fun i => part q F A B C P H (center n i)))=
      q.dues A B C P H (probeFee q F A) (finalFees q F A B P H) (extra q F A) := by
  have he' : avg n (fun i => shift q F A (center n i))=H := he
  have hz : inc q 0=q.d := by simp [inc]
  simp only [part,shift_zero,hz,add_zero,localD,Plan.dues,g.dm,inner_add_right,inner_sub_right,
    real_inner_smul_right,avg_add,avg_sub,avg_const hn,avg_mul,avg_mul',avg_inner,he',inc_avg hn,Plan.rest]
  ring

namespace Sample
variable (r : Sample q F n A B P H U V X)
include r

lemma local_test (g : Ready q) (m : Model q.D F) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    q.k*q.D*F.f 0-(‖q.Z A B (q.mix U V X) P H‖^2+offset q ‖A‖ ‖P‖) ≤
      q.t*part q F A B (q.mix U V X) P H s := by
  have h := r.walls g m hs
  rw [r.main_at (show point q A s=(1+inc q s) • A from rfl) (r.gradient s)] at h
  have hm := (along m g (g.inc hs) r.a).2
  change _ ≤ credit F (point q A s) at hm
  have hb : ‖point q A s-q.siteT A‖ ≤ diam q*‖A‖ := by
    simpa only [point_zero] using distance g.diam A hs (left_mem_Icc.mpr zero_le_one)
  have hh : fee F (point q A s) (q.siteB A)-extra q F A ≤
      (diam q*‖A‖)^2/4+‖P‖*(diam q*‖A‖) := by
    apply (gap_at_probe m g r.t r.b).trans
    exact add_le_add (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hb 2) (by norm_num))
        (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  have hf := mul_le_mul_of_nonneg_left hh (mul_nonneg g.t.le g.om)
  simp only [part,localD,offset,Plan.ω] at h hf ⊢
  linarith only [h,hf,mul_le_mul_of_nonneg_left hm (mul_nonneg g.k g.hp.le)]

lemma dues (g : Ready q) (m : Model q.D F) :
    q.k*q.D*F.f 0 ≤ q.t*q.dues A B (q.mix U V X) P H (probeFee q F A)
       (finalFees q F A B P H) (extra q F A)+
       ‖q.Z A B (q.mix U V X) P H‖^2+offset q ‖A‖ ‖P‖ := by
  have hh := avg_lower r.pos (f:=fun i => q.t*part q F A B (q.mix U V X) P H (center n i))
      (fun _ hi => r.local_test g m (center_mem hi))
  rw [avg_mul] at hh
  have h := g.rest_le (r.local_test g m (left_mem_Icc.mpr zero_le_one)) hh
  rw [Plan.rest_const] at h
  rw [←part_avg r.pos r.avg g]
  unfold Plan.rest at h ⊢
  linarith only [h]
end Sample

end PL01.Family.Coin.Seeds.Interval
