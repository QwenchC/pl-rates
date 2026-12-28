import Papers.ReedEval
import Papers.ReedCoeff
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
open BoxProof Plot

structure Line (q l p x h : ℝ) : Prop where
  LLA : 0≤ LL q l x (flat q x h) (1-x) q 0
  LRA : 0≤ LR q l x (flat q x h) (1-x) q 0
  RRA : 0≤ RR q l x (flat q x h) (1-x) q 0
  LLB : 0≤ 4*LL q l x (flat q x h) (1-x) (1/2*(q+1)) 0-LL q l x (flat q x h) (1-x) 1 0-LL q l x (flat q x h) (1-x) q 0
  LRB : 0≤ 4*LR q l x (flat q x h) (1-x) (1/2*(q+1)) 0-LR q l x (flat q x h) (1-x) 1 0-LR q l x (flat q x h) (1-x) q 0
  RRB : 0≤ 4*RR q l x (flat q x h) (1-x) (1/2*(q+1)) 0-RR q l x (flat q x h) (1-x) 1 0-RR q l x (flat q x h) (1-x) q 0
  LLC : 0≤ LL q l x (flat q x h) (1-x) 1 0
  LRC : 0≤ LR q l x (flat q x h) (1-x) 1 0
  RRC : 0≤ RR q l x (flat q x h) (1-x) 1 0
  num : 0≤ (1-x)
  init : 0≤ start q (flat q (0) h) (1-(0))
  ode : 0≤ energy q l p x (flat q x h) (df q x h) (1-x) (-1)
  disc : 0≤ guard q l x h

structure Bend (q l p x a ax b bx a0 b0 : ℝ) : Prop where
  LLA : 0≤ LL q l x a b 1 0
  LRA : 0≤ LR q l x a b 1 0
  RRA : 0≤ RR q l x a b 1 0
  tipA : 0≤ tip q l x a b 0
  odeA : 0≤ flow q l p x a ax b bx 0
  LLB : 0≤ 4*LL q l x a b 1 (1/2*limit q p)-LL q l x a b 1 (limit q p)-LL q l x a b 1 0
  LRB : 0≤ 4*LR q l x a b 1 (1/2*limit q p)-LR q l x a b 1 (limit q p)-LR q l x a b 1 0
  RRB : 0≤ 4*RR q l x a b 1 (1/2*limit q p)-RR q l x a b 1 (limit q p)-RR q l x a b 1 0
  tipB : 0≤ 4*tip q l x a b (1/2*limit q p)-tip q l x a b (limit q p)-tip q l x a b 0
  odeB : 0≤ 4*flow q l p x a ax b bx (1/2*limit q p)-flow q l p x a ax b bx (limit q p)-flow q l p x a ax b bx 0
  LLC : 0≤ LL q l x a b 1 (limit q p)
  LRC : 0≤ LR q l x a b 1 (limit q p)
  RRC : 0≤ RR q l x a b 1 (limit q p)
  tipC : 0≤ tip q l x a b (limit q p)
  odeC : 0≤ flow q l p x a ax b bx (limit q p)
  num : 0≤ b
  init : 0≤ start q a0 b0

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
