import Papers.NoiseModel
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}

def combine (s t x y : ℝ) := √(s*x^2+t*y^2)

lemma csq (hs : 0≤ s) (ht : 0≤ t) (x y : ℝ) :
    combine s t x y^2=s*x^2+t*y^2 := sq_sqrt (by positivity)

lemma prod_mix (hs : 0≤ s) (ht : 0≤ t) (x y z w : ℝ) :
    s*x*z+t*y*w ≤ combine s t x y*combine s t z w := by
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  linear_combination s*t*sq_nonneg (x*w-y*z)

def mixR (s t : ℝ) (u v : Row) : Row :=
  ⟨s*u.l+t*v.l,s*u.p+t*v.p,combine s t u.r v.r,s*u.e+t*v.e⟩

def mixT (s t : ℝ) (u v : Turn) : Turn :=
  ⟨s*u.k+t*v.k,s*u.b+t*v.b,combine s t u.r v.r⟩

def mix (s t r : ℝ) (A D : Plan) : Plan :=
  ⟨r,s*A.T+t*D.T,s*A.fee+t*D.fee,s*A.α+t*D.α,s*A.U+t*D.U,s*A.Xc+t*D.Xc,
    fun i => mixR s t (A.row i) (D.row i),fun v => mixT s t (A.turn v) (D.turn v)⟩

lemma mix_far (s t r : ℝ) (A D : Plan) :
    (mix s t r A D).far=mixR s t A.far D.far := by
  simp [Plan.far,mix,mixR,combine]

lemma mix_bend (hs : 0≤ s) (ht : 0≤ t) (r : ℝ) (A D : Plan) (v : ℚ) :
    (mix s t r A D).bend v=mixR s t (A.bend v) (D.bend v) := by
  simp only [Plan.bend,mix,mixT,mixR,csq hs ht,Row.mk.injEq]
  refine ⟨by ring,by ring,trivial,by ring⟩

lemma mix_cross (hs : 0≤ s) (ht : 0≤ t) {u v w z : Row} (e : Cross i j u w) (f : Cross i j v z) :
    Cross i j (mixR s t u v) (mixR s t w z) := by
  unfold Cross at *
  simp only [mixR,csq hs ht]
  linear_combination s*e+t*f+prod_mix hs ht u.r v.r w.r z.r

lemma mix_disk (hs : 0≤ s) (ht : 0≤ t) (hc : 0≤c) (hd : 0≤d)
    (e : x^2+y^2≤c^2) (f : z^2+w^2≤d^2) :
    (s*x+t*z)^2+(s*y+t*w)^2≤(s*c+t*d)^2 := by
  have h : x*z+y*w≤c*d := by
    apply le_of_sq_le_sq _ (mul_nonneg hc hd)
    rw [mul_pow]
    linear_combination (z^2+w^2)*e+c^2*f+sq_nonneg (x*w-y*z)
  linear_combination s^2*e+t^2*f+2*s*t*h

lemma mix_four (hs : 0≤ s) (ht : 0≤ t) (he : s+t=1) (x y : ℝ) :
    (s*x+t*y)^4 ≤ s*x^4+t*y^4 := by
  have sq (u v : ℝ) : (s*u+t*v)^2 ≤ s*u^2+t*v^2 := by
    linear_combination s*t*sq_nonneg (u-v)+(s*u^2+t*v^2)*he
  have h := (pow_le_pow_left₀ (sq_nonneg _) (sq x y) 2).trans (sq (x^2) (y^2))
  simpa only [← pow_mul] using h

end PL01.Family.Coin.Noise
