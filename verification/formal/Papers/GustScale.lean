import Papers.GustBack
open Real Set Filter Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Growth
open Fixed
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {V : Submodule ℝ E}
variable {t u v x y w z r s d h e l k b c m₀ q p g θ τ δ η ε χ ρ J N : ℝ}
variable {A B C P Q U Y Z R G f o i j : E}
variable {D : Ref E} {T : Observation E}

lemma Control.mono (H : Control D N) (hk : N≤k) : Control D k := by
  have h := mul_le_mul_of_nonneg_right hk (sq_nonneg D.r)
  exact ⟨H.big.trans hk,H.radius,H.δp,H.τp,H.δτ,H.ratio,H.model,H.minor,H.ca,H.cb,
    H.e.trans h,H.f.trans h,H.normC.trans hk,H.normD.trans hk,H.center.trans hk,H.ct.trans hk,
    H.first.trans h,H.last.trans h,H.value.trans h,H.upper.trans (add_le_add le_rfl h),
    (sub_le_sub_left h 1).trans H.credit0,
    H.slacks.trans (mul_le_mul_of_nonneg_left h H.τp.le)⟩

def boundCost (N : ℝ) :=
  pCost N+qCost N+moment N+aCost N+bCost N+cCost N

structure Estimates (D : Ref E) (P Q : E) (k : ℝ) : Prop where
  rP : ‖P‖≤k*D.r
  rQ : ‖Q‖≤k*D.r
  dp : |⟪D.mid,P⟫|≤k*D.r^2
  cp : |⟪D.C,P⟫|≤k*D.r^2
  aq : |⟪D.A,Q⟫|≤k*D.r^2
  bq : |⟪D.B,Q⟫|≤k*D.r^2
  cq : |⟪D.C,Q⟫|≤k*D.r^2

theorem estimates (H : Control D N) (F : Seen D T N) :
    Estimates D T.P T.Q (boundCost N) := by
  have e₁ := p_pos H.np
  have e₂ := q_pos H.np
  have e₃ := moment_nn H.np
  have e₄ : 0≤aCost N := mul_nonneg H.np.le e₂
  have e₅ := b_pos H.np
  have e₆ := c_nn H.np
  obtain ⟨hd,hc⟩ := moments_P H F
  refine ⟨(p_growth H F).trans (mul_le_mul_of_nonneg_right ?_ H.rn),
    (q_growth H F).trans (mul_le_mul_of_nonneg_right ?_ H.rn),
    hd.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)),
    hc.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)),
    (aq H F).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)),
    (bq H F).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)),
    (qdot H F).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩ <;>
    unfold boundCost <;> linarith only [e₁,e₂,e₃,e₄,e₅,e₆]

def buffer (N : ℝ) := 10*N^2
lemma buffer_ge (hn : 10≤N) : N≤buffer N := by unfold buffer;nlinarith only [hn]

structure Query (D : Ref E) (N t : ℝ) (j f : E) : Prop where
  time : 0< t
  cap : t≤1
  inv : 1≤N*t
  mv : ‖j‖≤N*D.r
  err : ‖f‖≤D.r^2*‖negGrad D.F (t • (D.y+j))‖

def reply (D : Ref E) (t : ℝ) (j f : E) := negGrad D.F (t • (D.y+j))+f
def perturb (D : Ref E) (t : ℝ) (j : E) :=
  t⁻¹ • (negGrad D.F (t • (D.y+j))-(1-t) • D.A)-D.B

def view (D : Ref E) (t : ℝ) (j f R : E) : Observation E where
  t := t
  shift := (1+a) • D.e+j
  b := t⁻¹ • (f-(1-t) • D.e)-D.f
  P := perturb D t j
  Q := R-D.C

lemma site_eq (D : Ref E) (t : ℝ) (j f R : E) :
    D.start (view D t j f R) = t • (D.y+j) := by
  simp only [Ref.start,view,Ref.y,Ref.gen]
  module

lemma point_eq (ht : 0< t) (D : Ref E) (j : E) :
    negGrad D.F (t • (D.y+j))=(1-t) • D.A + t • (D.B+perturb D t j) := by
  rw [perturb,add_sub_cancel,smul_inv_smul₀ ht.ne',add_sub_cancel]

lemma reply_eq (t : ℝ) (D : Ref E) (j f R : E) :
    D.readB+((view D t j f R).P+(view D t j f R).b) =
      t⁻¹ • (reply D t j f-(1-t) • D.gen) := by
  simp only [view,Ref.readB,perturb,reply,Ref.gen]
  module

end PL01.Family.Coin.Noise.Growth
