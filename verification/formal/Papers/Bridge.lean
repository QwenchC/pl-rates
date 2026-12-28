import Papers.Prelude
import Papers.ThreePaths
/-! Paper III. What remains for the primal lower bound is a connected deformation of
two planar paths between two endpoint configurations. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.TwoQuery.Planar
open Interp
variable {a b p z x y h R r w v t u q k : ℝ} {X Y : ℝ → Space}

variable {V : ℝ} {κ : ℝ → ℝ}


def initial (a R : ℝ) := cost a R+1/2
def terminal (a w z : ℝ) := cost a w+z^2/2

structure Bridge (a R z w : ℝ) : Prop where
  radius : 0 ≤ w
  endsize : w ≤ z
  link : ∃ r V y κ X Y,
    Front a R V X κ ∧
    Base a R r (rise a R r (κ r) y) (1-κ r*y) y z w X Y ∧
    r ≤ R ∧ 0<y ∧ (∀ t ∈ Icc 0 r,Y t 2=X t 2-X r 2) ∧
    ∃ U h b D Z, Base a R U h 0 b z w D Z ∧
    ∃ S : Set ℝ, IsPreconnected S ∧ rise a R r (κ r) y ∈ S ∧ h ∈ S ∧
      ∀ t ∈ S, covered a R z w t

theorem Bridge.all (B : Bridge a R z w) (u : ℝ) : covered a R z w u := by
  obtain ⟨r,V,y,κ,X,Y,L,D,hr,hy,hs,U,h,b,A,Z,C,S,hc,hl,hh,hg⟩ := B.link
  rcases le_total u (rise a R r (κ r) y) with h1|h1
  · exact L.prelude D hr hy (B.radius.trans B.endsize) hs u h1
  rcases le_total h u with h2|h2
  · exact C.increase h2
  exact hg u (isPreconnected_iff_ordConnected.mp hc |>.out hl hh <| ⟨h1,h2⟩)

theorem Bridge.certificates (B : Bridge (p/(1-p)) R z w) (hp : 0<p) (hp' : p<1)
    (hq : q*initial (p/(1-p)) R ≤ terminal (p/(1-p)) w z) :
    Certificates p (initial (p/(1-p)) R) 1 q := by
  intro t
  obtain ⟨r,x,y,X,Y,H⟩ := B.all (-t)
  obtain ⟨u,v,hp₀⟩ := H.complete (div_pos hp (sub_pos.mpr hp')) B.radius B.endsize
  refine ⟨_,_,x,y,z,hp₀,rfl,?_,?_,?_,rfl,rfl,rfl,?_⟩
  · change cost _ _+‖ax 0‖^2/2=_
    rw [axis_norm,one_pow]
    rfl
  · exact (one_smul ℝ (ax 0)).symm
  · change (- -t) • ax 0=_
    rw [neg_neg]
  · change _ ≤ cost _ _ + ‖z • ax 2‖^2/2
    rw [norm_smul,Real.norm_eq_abs,axis_norm,mul_one,sq_abs]
    exact hq

end PL01.Family.TwoQuery.Planar
