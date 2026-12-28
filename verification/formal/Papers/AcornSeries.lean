import Papers.AcornDivide
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Expansion
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
variable {P Q R : Seven ℝ} {f g h : ℝ → ℝ} {x t : ℝ}

def partialSum (x : ℝ) (q : ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 1/(↑(2*q+1:ℕ):ℝ)-x*partialSum x (q+1) n

def Seven.partialSum (P : Seven ℝ) (q : ℕ) : ℕ → Seven ℝ
  | 0 => Seven.scalar 0
  | n+1 => (Seven.scalar (1/(↑(2*q+1:ℕ):ℝ))).minus (P.times (P.partialSum (q+1) n))

lemma coe_partial (x : ℝ) (q n : ℕ) : (partialSum x q n:ℂ)=Slate.series x q n := by
  induction n generalizing q with
  | zero => simp [partialSum,Slate.series]
  | succ n h => simp [partialSum,Slate.series,h]
lemma phi_error_real (q n : ℕ) (h : |x|≤1/2) :
    ‖realPhi q x-partialSum x q n‖≤2*‖x‖^n := by
  have hs := Slate.phi_error q n (show ‖(x:ℂ)‖≤1/2 by simpa using h)
  rw [phi_real,← coe_partial,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real] at hs
  exact hs

namespace Along
lemma partial_series (H : Along f P) (q n : ℕ) :
    Along (fun t => partialSum (f t) q n) (P.partialSum q n) := by
  induction n generalizing q with
  | zero => exact scalar 0
  | succ n h => exact (scalar _).sub (H.mul (h _))

lemma small (H : Along f P) (hp : P.a0=0) :
    f =O[𝓝 (0:ℝ)] (fun t => t) := by
  have hd : DifferentiableAt ℝ P.eval 0 := by unfold Seven.eval;fun_prop
  have hs := hd.isBigO_sub
  have ht : DifferentiableAt ℝ (fun t : ℝ => t^7) 0 := by fun_prop
  have hh : (fun t : ℝ => t^7) =O[𝓝 (0:ℝ)] (fun t => t) := by simpa using ht.isBigO_sub
  simpa only [Seven.at_zero,hp,sub_zero] using! ((H.2.trans hh).add
    (show P.eval =O[𝓝 (0:ℝ)] (fun t => t) by simpa [hp] using hs)).congr
    (show ∀ x,f x-P.eval x+P.eval x=f x from fun x => sub_add_cancel ..) (fun _ => rfl)

lemma phi (H : Along f P) (hp : P.a0=0) :
    Along (fun t => realPhi 1 (f t)) (P.partialSum 1 7) := by
  apply (H.partial_series 1 7).transport
  refine IsBigO.trans (g:=fun t => (f t)^7) ?_ ((H.small hp).pow 7)
  apply IsBigO.of_bound 2
  have he : |f 0|<1/2 := by simp [H.1,hp]
  filter_upwards [H.continuous.abs.eventually_lt continuousAt_const he] with t ht
  rw [norm_pow]
  exact phi_error_real _ _ ht.le

def arcPoly (P : Seven ℝ) :=
  P.minus (((P.times P).times P).times ((P.times P).partialSum 1 7))
lemma arc (H : Along f P) (hp : P.a0=0) :
    Along (fun t => arctan (f t)) (arcPoly P) := by
  have hz : (P.times P).a0=0 := by change P.a0*P.a0=_;rw [hp,zero_mul]
  apply (H.sub (((H.mul H).mul H).mul ((H.mul H).phi hz))).transport
  have he : |f 0|<1 := by simp [H.1,hp]
  apply IsBigO.of_bound 0
  filter_upwards [H.continuous.abs.eventually_lt continuousAt_const he] with t ht
  rw [arc_small ht,show f t*f t*f t=f t^3 by ring,← sq,sub_self,norm_zero,zero_mul]
end Along

end PL01.Family.TwoQuery.Slate.Expansion
