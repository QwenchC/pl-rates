import Papers.MapleEntry
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {P : Node} {F : ℝ → Node}
namespace Along
variable (H : X.Root) (N : Along X F)
include H N

lemma y_line : 2*X.y*rate F Node.y=rate F Node.B-2*X.x*rate F Node.x := by
  have h := (N.dB.sub (N.dx.pow 2)).unique (show HasDerivAt
      (fun t => (F t).B-(F t).x^2)
      (2*X.y*rate F Node.y) 0 from by
        have hs : HasDerivAt (fun t => (F t).y^2) (2*X.y*rate F Node.y) 0 := by
          simpa [N.root,Seed.y H] using! (N.dy H).pow 2
        apply hs.congr_of_eventuallyEq
        filter_upwards [N.near H] with u hu using hu.y2.symm)
  simpa [N.root,Seed.x] using h.symm
lemma k_line : rate F Node.x+rate F Node.y*X.k+X.y*rate F Node.k=0 := by
  have h := N.dx.add ((N.dy H).mul (N.dk H))
  have he := h.unique (show HasDerivAt
      (fun t => (F t).x+(F t).y*(F t).k) 0 0 from by
    apply (hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [N.near H] with u hu using hu.centre)
  simp only [N.root,Seed.y H,Seed.k H] at he
  linarith

lemma l_line : X.l*rate F (fun P => P.l X.z)=X.t*rate F Node.t := by
  have h := (N.dl H).pow 2
  have ht := (N.dt.pow 2).add_const (1/X.z^2)
  have he := ht.unique (h.congr_of_eventuallyEq (show
      (fun t => (F t).t^2+1/X.z^2) =ᶠ[𝓝 0] (fun t => ((F t).l X.z)^2) from
    Eventually.of_forall fun u => (lengthT_sq _ _).symm))
  norm_num [N.root,Seed.l H,Seed.t] at he
  linarith

lemma swing_eq : swing F*X.B^2= -rate F Node.B := by
  have hd := (N.dInv H).unique ((hasDerivAt_const (0:ℝ) (1:ℝ)).div N.dB (N.good H).pos.ne')
  simp only [N.root,Seed.B,zero_mul,one_mul,zero_sub] at hd
  exact (eq_div_iff (sq_pos_of_pos H.Bpos).ne').mp hd
end Along

end PL01.Family.TwoQuery.Slate.Motion
