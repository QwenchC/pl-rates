import Papers.YarrowChannels
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
open PL01.Family.TwoQuery.Pattern
namespace Boundary
variable {v h k b z c l r x y s t u : ℝ}

namespace DA
lemma step : DA (fun p => (K p).step p.2) :=
  (S.sub abcissa).add (divBy (o.mul ((τ.mul base1).sub base0)) a a_pos)
lemma offer : DA (fun p => (K p).offer p.2) := (divBy r2 (differentiableAt_const (2:ℝ)) two_pos).sub endJ
lemma mass : DA (fun p => (K p).mass p.2) := (o.pow 2).add ((abcissa.mul o).mul endI)
lemma yy : DA (fun p => (K p).yy p.2) := by
  have ha := divBy ordinate (basis.pow 2) (sq_pos_of_pos b_pos)
  have hb := divBy abcissa.neg basis b_pos
  exact (abcissa.mul o).mul ((((ha.pow 2).mul base2).add
    (((ha.const_mul 2).mul hb).mul base1)).add ((hb.pow 2).mul base0))
lemma zz : DA (fun p => (K p).zz p.2) :=
  divBy ((abcissa.mul o).mul endZ) (level.pow 2) (sq_pos_of_pos z_pos)
lemma ry : DA (fun p => (K p).ry p.2) :=
  ((divBy ordinate (basis.pow 2) (sq_pos_of_pos b_pos)).mul base1).sub
    ((divBy abcissa basis b_pos).mul base0)
lemma system (i : Fin Gamma.cfg.n) : DA (fun p => (K p).system p.2 i) := by
  change Fin 6 at i
  fin_cases i
  · exact (S.sub (step.mul abcissa)).sub (basis.pow 2)
  · exact differentiableAt_const (0:ℝ)
  · exact ((a.add R2).mul (abcissa.const_sub 1)).sub
      (((offer.const_mul 2).sub (a.mul (level.pow 2))).mul mass)
  · exact yy.sub ((a.const_mul 2).mul (ordinate.pow 2))
  · exact zz.sub ((a.mul (level.pow 2)).mul mass)
  exact ((divBy (abcissa.mul yy) (ordinate.pow 2) (sq_pos_of_pos y_pos)).add
    (divBy (abcissa.mul ry) ordinate y_pos)).sub (a.mul (step.add abcissa))
end DA

end PL01.Family.TwoQuery.Slate.Boundary
