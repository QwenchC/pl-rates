import Papers.FrameRisk
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {μ : Measure A} {n d k : ℕ} {p ℓ e r h : ℝ}

open Submodule Sphere
variable {u v x y b w g : E} {F : Smooth E} {τ z c q : ℝ}

variable {K H J : Submodule ℝ E} {T S : Rot E}

open scoped Classical
variable {a s l : E} {t : ℝ}

variable {one : Bool} {Z : Memory E}


lemma after_query (P : Tree E (A × ℝ × E) n) (q : A → E) (hq : Measurable q) (a : A)
    (hx : act T (q a)=x) (hj : x ∈ Jᗮ) (H : Sound g J (update one e Z x))
    (hv : ‖(update one e Z x).2.1‖≤e*‖x+g‖) (L : free J) :
    frameRisk one e g (.query q hq P) a Z (L*T) =
    frameRisk one e g P (a,‖x+g‖^2/2,(act T).symm (x+g-(update one e Z x).2.1))
      (update one e Z x) (L*T) := by
  let W := update one e Z x
  let v := x+g-W.2.1
  have h1 : act ((L:Rot E)*T) (q a)=x := by rw [act_mul,hx,free_fixed L hj]
  have h2 : v ∈ Jᗮ := by
    unfold v W
    rw [add_sub_assoc]
    exact Jᗮ.add_mem hj H.known
  have h3 : (act ((L:Rot E)*T)).symm v=(act T).symm v := by
    apply (act ((L:Rot E)*T)).symm_apply_eq.mpr
    rw [act_mul,LinearIsometryEquiv.apply_symm_apply,free_fixed L h2]
  have h4 : reveal one e g Z x=v := by
    unfold reveal
    dsimp only
    rw [ite_eq_left hv]
  have h5 : (world g ((L:Rot E)*T)).f (q a)=‖x+g‖^2/2 := by rw [world_f,h1]
  simp only [frameRisk,risk,play,h5,strategy,h1,h4,h3]
  rfl

def need (one : Bool) (n d : ℕ) : Prop := if one=true then n<d else 2*n≤d

lemma need_succ (hn : need one (n+1) d) :
    2 ≤ d ∧ need one n (nextRank one d) := by
  unfold need nextRank at *
  cases one <;> simp at * <;> (try split_ifs) <;> omega

def credit (one : Bool) (e : ℝ) : ℕ → ℕ → ℝ
  | 0,_ => 1
  | n+1,d => L d e*credit one e n (nextRank one d)

lemma credit_nn (one : Bool) (e : ℝ) (n d : ℕ) : 0≤credit one e n d := by
  induction n generalizing d with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (L_nonneg _ _) (ih _)

omit [MeasurableSpace E] [BorelSpace E] in
lemma rot_query (T : Rot E) (R : free K) (x : E) (V : hold K (act T x)) :
    act ((R:Rot E)*(V:Rot E)*T) x=act (R:Rot E) (act T x) := by
  rw [mul_assoc,act_mul,act_mul,holds]

lemma axis_scaled (H : Sound g K Z) (hs : Z.2.1≠0) (hd : finrank ℝ K=k+2)
    (he : 0≤e) (he' : e≤1) (x : E) (hc : 0≤c) :
    ENNReal.ofReal (‖Z.2.1‖^2/2*(L (k+2) e*c)) ≤
      ∫⁻ R : free K, ENNReal.ofReal
        (‖Z.2.1‖^2/2*chargeAt e Z (act (R:Rot E) x)*c) ∂law (free K) := by
  have h (R : free K) :
      ENNReal.ofReal (‖Z.2.1‖^2/2*chargeAt e Z (act (R:Rot E) x)*c)=
      ENNReal.ofReal (‖Z.2.1‖^2/2*c) *
      ENNReal.ofReal (charge k e (‖K.starProjection x‖/‖Z.2.1‖)
        ⟪ray Z.2.1,dir e K.starProjection (ray Z.2.1) (act (R:Rot E) x)⟫) := by
    rw [mul_right_comm,ENNReal.ofReal_mul (by positivity),charge_desc H hd,comm_proj,
      LinearIsometryEquiv.norm_map]
  simp_rw [h]
  rw [← mul_assoc,mul_right_comm,ENNReal.ofReal_mul (by positivity),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (axis_lower (s:=Z.2.1) (ray_mem H.hidden) (ray_unit hs) hd he he' x) _

end PL01.Family.Relative.OneQuery.Haar.Many
