import Papers.ContactSeed
/-! Contact records in (x,k u) coordinates. -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L D t z k s : ℝ}
variable {f g X Y S F : ℝ → ℝ}

@[ext]
structure Node where
  a : ℝ
  w : ℝ
  x : ℝ
  y : ℝ

namespace Node
variable (N : Node)

def time (p ℓ : ℝ) := (N.w-ℓ*N.y)/(p-ℓ)
def r (ℓ : ℝ) := V ℓ N.a
def proj := N.y-N.a*N.x
def Z := N.a*N.w-N.x
def U (ℓ : ℝ) := N.y-Fan.theta N.a (N.r ℓ)*N.w
def W (ℓ : ℝ) := N.w*N.r ℓ
def fee (p ℓ k : ℝ) :=
  (N.x^2+ℓ*(N.y/k)^2)/2 + (N.Z*N.x+(N.w-ℓ*N.y)/k*(N.y/k)) -
    ((N.a*N.w)^2+(N.w/k)^2)/(2*p)

def scale (c σ : ℝ) : Node := ⟨σ*N.a,c*N.w,σ*c*N.x,c*N.y⟩
def rev : Node := ⟨-N.a,-N.w,N.x,-N.y⟩
def origin : Node := ⟨0,0,0,0⟩

lemma height (he : ℓ<p) (hl : ℓ<1) (ha : |N.a|<1) :
    ℓ*N.U ℓ=N.W ℓ-(p-ℓ)*N.time p ℓ := by
  have h0 : ℓ*Fan.theta N.a (N.r ℓ)=1-N.r ℓ :=
    Fan.theta_cancel (vp hl ha) (vs hl ha)
  rw [U,W,time,mul_div_cancel₀ _ (sub_pos.mpr he).ne']
  linear_combination -N.w*h0

lemma shift (p ℓ c σ : ℝ) : (N.scale c σ).time p ℓ=c*N.time p ℓ := by
  simp only [time,scale];ring
lemma reflect (p ℓ : ℝ) : N.rev.time p ℓ= -N.time p ℓ := by
  simp only [time,rev];ring
lemma rad (ℓ c : ℝ) {σ : ℝ} (hs : σ^2=1) : (N.scale c σ).r ℓ=N.r ℓ := by
  simp only [r,V,n,scale,mul_pow,hs,one_mul]
lemma neg_rad (ℓ : ℝ) : N.rev.r ℓ=N.r ℓ := v_even ℓ _
lemma mul (c d i j : ℝ) : (N.scale c i).scale d j=N.scale (d*c) (j*i) := by
  ext <;> simp only [scale] <;> ring
lemma at_one : N.scale 1 1=N := by ext <;> simp [scale]
lemma switch (c σ : ℝ) : (N.scale c σ).rev=N.rev.scale c σ := by
  ext <;> simp only [scale,rev] <;> ring
end Node
end PL01.Family.PG.Transfer
