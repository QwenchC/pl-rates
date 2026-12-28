import Papers.GentianVectors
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

def every (f : Fin 3 → Bool) : Bool := f 0 && f 1 && f 2

lemma each {f : Fin 3 → Bool} (h : every f=true) (i : Fin 3) : f i=true := by
  simp only [every,Bool.and_eq_true] at h
  fin_cases i
  · exact h.1.1
  · exact h.1.2
  · exact h.2

def slack (r : V) (k : ℕ) (e : ℤ) (s : Raw) (j : ℕ) (v : V) : ℤ :=
  ((k:ℤ)^2-(j:ℤ)^2)^2*e-(k:ℤ)^4*s.gate r v
def span (j : ℕ) := 2*(j:ℤ)+1

variable {r : V} {s t : Raw} {v w : V}

lemma slack_eq (hr : r.nonneg=true) (hk : 0<k) (s t : Raw) (j : ℕ) (v : V) :
    (slack r k s.e t j v:ℝ)=(k:ℝ)^4*
      (nodeTime k j^2*(s.point r).rest-(t.point r).test 0 (V.geom r v)) := by
  unfold slack
  push_cast
  rw [← mesh_sq hk,t.gate_eq hr,s.rest_eq]
  ring

lemma span_eq (hk : 0<k) (j : ℕ) :
    (span j:ℝ)=(k:ℝ)^2*(nodeTime k j-nodeTime k (j+1)) := by
  rw [mesh_step hk,span];push_cast;rfl

lemma valid_wall (hr : r.nonneg=true) (hk : 0<k) (h : 0≤ slack r k s.e t j v) :
    (t.point r).test 0 (V.geom r v)≤ nodeTime k j^2*(s.point r).rest := by
  have he : 0≤(slack r k s.e t j v:ℝ) := by exact_mod_cast h
  rw [slack_eq hr hk] at he
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he (by positivity : 0<(k:ℝ)^4))

lemma valid_mid (hr : r.nonneg=true) (hk : 0<k)
    (h : span j^2*s.e≤ slack r k s.e t j v+slack r k s.e t (j+1) w) :
    Middle 0 (s.point r).rest (t.point r) (nodeTime k j) (nodeTime k (j+1))
      (V.geom r v) (V.geom r w) := by
  have he : (span j:ℝ)^2*(s.e:ℝ)≤(slack r k s.e t j v:ℝ)+(slack r k s.e t (j+1) w:ℝ) :=
    by exact_mod_cast h
  rw [slack_eq hr hk,slack_eq hr hk,span_eq hk,← s.rest_eq r] at he
  unfold Middle
  apply le_of_mul_le_mul_left _ (by positivity : 0<(k:ℝ)^4)
  linarith only [he]

lemma valid_speed (hr : r.nonneg=true) (hk : 0<k) (hj : j<k) (he : 0≤ s.e)
    (h : (k:ℤ)^4*r.prod (w.minus v) (w.minus v)≤(span j)^2*(2*s.e)) :
    ‖V.geom r w-V.geom r v‖≤(nodeTime k j-nodeTime k (j+1))*(s.point r).radius 1 := by
  have hu : (k:ℝ)^4*(r.prod (w.minus v) (w.minus v):ℝ)≤(span j:ℝ)^2*(2*(s.e:ℝ)) :=
    by exact_mod_cast h
  rw [V.norm_sq hr,V.geom_minus,span_eq hk] at hu
  apply le_of_sq_le_sq _ (mul_nonneg ((mesh hk).delta j hj).1 (Site.radius_nn _ _))
  have hn := Site.height (s:=s.point r) zero_lt_one (by rw [s.rest_eq];exact_mod_cast he)
  rw [s.rest_eq] at hn
  rw [mul_pow,show (s.point r).radius 1^2=2*(s.e:ℝ) by linarith only [hn]]
  apply le_of_mul_le_mul_left _ (by positivity : 0<(k:ℝ)^4)
  linarith only [hu]

end PL01.Family.Interp.Table.Example
