import Papers.ReturnSharp
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

/-- The off-diagonal coupling in the angular coordinate. -/
def drag (ℓ t : ℝ) := 3*t*(1-ℓ)/n ℓ t

section

variable (B : Seed p ℓ β L) (c b : ℝ)

def mass (t : ℝ) := (B.S t*B.rv (-t)+B.S (-t)*B.rv t)/(c*B.v)
def adjust (t : ℝ) := b-n ℓ t*mass B c t/(1-ℓ)
def base (t : ℝ) := B.S (-t)+adjust B c b t*B.S t
def top (t : ℝ) := B.rv (-t)-adjust B c b t*B.rv t+
  mass B c t*(t*B.S t-B.v-c*t)
def angle (t : ℝ) := top B c b t/base B c b t
end

variable (ht : t∈B.arcSet)
include ht

lemma room (hr : B.S B.z<1) : B.Room (fun _ => B.z) (B.S B.z+1) t := by
  have hh := B.t_bound 1 ht
  change t*B.S t/B.v≤B.S B.z at hh
  have he := (div_le_iff₀ B.vp').mp hh
  refine ⟨ht,B.run.hz.le,ht.2,?_,by linarith only [B.s_pos],
    ?_,?_,differentiableAt_const _⟩
  · exact (mul_le_mul_of_nonneg_right ht.2 B.run.hz.le).trans
      ((mul_le_of_le_one_right B.run.hz.le B.run.ht.le).trans B.run.ht.le)
  · linarith only [B.run.s_max ht]
  · exact he.trans_lt (mul_lt_of_lt_one_left B.vp' hr)

lemma neg_mem : -t∈B.arcSet := ⟨neg_le_neg ht.2,by linarith only [ht.1]⟩

lemma left (hr : B.S B.z<1) :
    HasDerivAt (fun s => B.S (-s)) ((t*B.S (-t)-B.rv (-t))/w t) t := by
  convert! (room (neg_mem ht) hr).ds.comp t (hasDerivAt_id' t).neg using 1
  simp only [w,neg_sq];ring

lemma right (hr : B.S B.z<1) : HasDerivAt (fun s => B.rv (-s))
    ((-p*rwgt ℓ t*B.S (-t)+(t-drag ℓ t)*B.rv (-t))/w t) t := by
  convert! (room (neg_mem ht) hr).dv.comp t (hasDerivAt_id' t).neg using 1
  simp only [drag,rwgt,w,n,neg_sq];ring

end PL01.Family.PG.Transfer.Seed.Mirror
