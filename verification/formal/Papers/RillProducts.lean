import Papers.RillOrthogonal
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}
namespace Batch
variable (D : Batch) (I J : Tag)

def transverse := st (D.perp I ⬝ D.perp J)
lemma transverse_lim : Near (D.perp I ⬝ D.perp J) (D.transverse I J) :=
  ((D.perp_lim I).dot (D.perp_lim J)).near

lemma transverse_le : D.transverse I J≤D.radius I*D.radius J :=
  (D.transverse_lim I J).le ((D.radius_lim I).mul (D.radius_lim J))
    ((le_abs_self _).trans (dot_le _ _))

lemma transverse_self : D.transverse I I=D.radius I ^2 := by
  apply (D.transverse_lim I I).uniq
  rw [dot_sq]
  exact (D.radius_lim I).pow 2

lemma products : Near (D.pert I ⬝ D.pert J/D.S^2)
    (D.transverse I J+D.depth I*D.depth J/2) := by
  have h := (((D.transverse_lim I J).plus ((const (D.depth I)).lim.small (D.orthogonal J))).plus
    ((const (D.depth J)).lim.small (D.orthogonal I))).add
      (((const (D.depth I)).mul (const (D.depth J))).mul D.dir_unit)
  apply (h.reval (show _=D.transverse I J+D.depth I*D.depth J/2 by ring)).also
  simp only [perp,dot_sub,sub_dot,smul_left,smul_right,vecP,vec_dot,dot_vec,
    dot_sym (D.pert I) D.dir]
  ring

lemma len_split : D.lenP I ^2=D.radius I ^2+D.depth I ^2/2 := by
  have h := D.products I I
  rw [D.transverse_self,dot_sq,←div_pow,←sq] at h
  exact ((D.length_lim I).pow 2).uniq h

lemma sep_split :
    (D.radius I-D.radius J)^2+(D.depth I-D.depth J)^2/2≤D.sep I J ^2 := by
  have h₁ := D.products I J
  have h₂ := D.length_lim I
  have h₃ := D.length_lim J
  have e := ((h₂.pow 2).add (h₃.pow 2)).sub (two.mul h₁)
  have h : D.sep I J ^2 = _ :=
    ((D.sep_lim I J).pow 2).uniq (e.also (by rw [div_pow,div_pow,div_pow,norm_sub];ring))
  rw [h,D.len_split I,D.len_split J]
  linarith only [D.transverse_le I J]

lemma gap_radius (r t : ℝ) :
    D.pressure t+(r-t)*D.depth (bend t)+(D.radius (bend r)-D.radius (bend t))^2/2+
      (D.depth (bend r)-D.depth (bend t))^2/4≤D.pressure r := by
  linarith only [D.close t r,D.sep_split (bend r) (bend t)]
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
