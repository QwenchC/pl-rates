import Papers.GentianBase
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

abbrev Axis := EuclideanSpace ℝ (Fin 3)

namespace V
variable {r : V}
def geom (r : V) (v : V) : Axis := !₂[√(r.x:ℝ)*v.x,√(r.y:ℝ)*v.y,√(r.z:ℝ)*v.z]
def prod (r v w : V) := r.x*v.x*w.x+r.y*v.y*w.y+r.z*v.z*w.z

lemma coeffs (hr : r.nonneg=true) :
    0≤(r.x:ℝ) ∧ 0≤(r.y:ℝ) ∧ 0≤(r.z:ℝ) := by
  unfold nonneg at hr
  exact_mod_cast of_decide_eq_true hr

lemma geom_zero (r : V) : geom r zero=0 := by ext i;fin_cases i <;> simp [geom,zero]
lemma geom_scale (r : V) (c : ℤ) (v : V) :
    geom r (scale c v)= (c:ℝ) • geom r v := by
  ext i
  fin_cases i <;> simp [geom,scale] <;> ring

lemma geom_minus (r v w : V) :
    geom r (v.minus w)=geom r v-geom r w := by
  ext i
  fin_cases i <;> simp [geom,minus] <;> ring

lemma prod_eq (hr : r.nonneg=true) (v w : V) :
    (r.prod v w:ℝ)=⟪geom r v,geom r w⟫ := by
  obtain ⟨hx,hy,hz⟩ := coeffs hr
  simp [prod,geom,PiLp.inner_apply,Fin.sum_univ_succ,RCLike.inner_apply]
  ring_nf
  rw [Real.sq_sqrt hx,Real.sq_sqrt hy,Real.sq_sqrt hz]
  ring

lemma norm_sq (hr : r.nonneg=true) (v : V) :
    (r.prod v v:ℝ)=‖geom r v‖^2 := (prod_eq hr v v).trans (real_inner_self_eq_norm_sq _)
end V

structure Raw where
  p : V
  g : V
  e : ℤ

namespace Raw
variable {r : V}
def start (s : Raw) := s.p.minus s.g
def point (r : V) (s : Raw) : Site Axis :=
  ⟨V.geom r s.p,(s.e:ℝ)+‖V.geom r s.g‖^2/2,V.geom r s.g⟩
def height (r : V) (s : Raw) := 2*s.e+r.prod s.g s.g
def gate (r w : V) (s : Raw) := s.e+r.prod s.g (w.minus s.start)

lemma rest_eq (r : V) (s : Raw) : (s.point r).rest=(s.e:ℝ) := by
  simp [point,Site.rest]
lemma val_eq (hr : r.nonneg=true) (s : Raw) : (s.height r:ℝ)=2*(s.point r).val := by
  simp only [height,point,Int.cast_add,Int.cast_mul,Int.cast_ofNat,V.norm_sq hr]
  ring
lemma tip (r : V) (s : Raw) : V.geom r s.start=(s.point r).y := V.geom_minus ..
lemma gate_eq (hr : r.nonneg=true) (s : Raw) (w : V) :
    (s.gate r w:ℝ)=(s.point r).test 0 (V.geom r w) := by
  rw [Site.test,rest_eq,gate,Int.cast_add,V.prod_eq hr,V.geom_minus,tip]
  simp [point]
end Raw

end PL01.Family.Interp.Table.Example
