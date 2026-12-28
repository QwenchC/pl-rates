import Papers.PalmPermit
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield.Check
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Seeds
variable {q : Data} {ε ξ ω p c x y : ℝ}

def dot (q : Data) (ξ : ℝ) := Hmin q ξ/q.x-q.b/q.m
def charge (q : Data) (ξ : ℝ) := (Hmin q ξ)^2/q.x+q.b^2/q.m
def dur (q : Data) (ε ξ : ℝ) := √(2*ε*dot q ξ)
def excess (q : Data) := 2/q.x+1/q.m-1/2
def spend (q : Data) (ε ξ : ℝ) :=
  excess q+ε*(dot q ξ+charge q ξ/(2*firstLevel q ε ξ*dot q ξ))

structure Pass (q : Data) (ε ξ : ℝ) : Prop where
  h : 0 < Hmin q ξ
  level : 1/2 < firstLevel q ε ξ
  d : 0 < dot q ξ
  time : dur q ε ξ < 1
  side : dur q ε ξ*Hmin q ξ < 2*firstLevel q ε ξ*dot q ξ
  speed : spend q ε ξ < dur q ε ξ

structure Checked (q : Data) (ε : ℝ) : Prop where
  ep : 0 < ε
  es : ε ≤ 1/1000
  m : q.m ∈ Icc 4.7 5
  x : q.x ∈ Icc 6 7
  g : q.g ≤ 1
  r : q.R ≤ 0.14
  W : W q.a ≤ 3
  α : q.α ≤ 1
  κ : q.κ ∈ Icc (1/10) 1
  cap : q.cap ≤ 1
  good : q.Good
  excess : 0 ≤ excess q
  pass : Pass q ε 0

lemma Pass.permit (r : Pass q ε ξ) (h : Checked q ε) (hx : ξ ∈ Ioc (0:ℝ) (1/1000)) :
    ∃ ω, Permit q ε ξ ω := by
  let w := dur q ε ξ-spend q ε ξ
  have hw : 0 < w := sub_pos.mpr r.speed
  have he := h.ep
  have hd := r.d
  have hp : 0 < dur q ε ξ := by unfold dur; positivity
  have ht : 0 < firstLevel q ε ξ := lt_trans (by norm_num) r.level
  refine ⟨√w,he,h.es,hx.1,hx.2,⟨by linarith only [h.m.1],h.m.2⟩,h.m.1,h.x,
    h.g,h.r,h.W,h.α,h.κ,h.cap,r.level.le,h.good,Real.sqrt_pos.mpr hw,r.h,
    dur q ε ξ,excess q+w,⟨he,⟨hp,r.time.le⟩,ht,add_nonneg h.excess hw.le,r.d,?_,?_,r.side.le,?_⟩,?_⟩
  · have h₁ := h.good.x
    have h₂ := h.good.m
    positivity
  · exact Real.sq_sqrt (show 0 ≤ 2*ε*dot q ξ by positivity)
  · change excess q+w+ε*(dot q ξ+charge q ξ/(2*firstLevel q ε ξ*dot q ξ)) ≤ _
    unfold w spend
    linarith only
  rw [Real.sq_sqrt hw.le,excess]
  linarith only

end PL01.Family.Coin.Trails.Arc.Shield.Check
