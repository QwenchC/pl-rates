import Papers.RoofOrbit
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

open Coin.Trails.Arc.Shield Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
open MeasureTheory
open scoped ENNReal
variable {T : Rot E} {G F : Smooth E} {A₀ : Alg E} {N : ℕ}

def rotate (F : Smooth E) (T : Rot E) := Relative.View.model F 0 one_pos (act T)
def issued (F : Smooth E) (A₀ : Alg E) (i : ℕ) (T : Rot E) := act T (query (rotate F T) A₀ i)

lemma record (F : Smooth E) (T : Rot E) (x : E) :
    response (rotate F T) x=seen F x T := by
  simp [response,rotate,Relative.View.model,Relative.View.point,seen]

lemma issue_agree (h : ∀ i < n, response G (issued F A₀ i T)=response F (issued F A₀ i T)) :
    issued G A₀ n T=issued F A₀ n T := by
  unfold issued
  apply congrArg
  apply Oracle.agree
  intro i hi
  rw [record,record]
  exact congrArg (fun a : ℝ × E => (a.1,(act T).symm a.2)) (h i hi)

lemma Chamber.orbit (C : Chamber E ξ R) (A₀ : Alg E) (i : ℕ) (L : free C.Pᗮ) (T : Rot E) :
    issued C.fn A₀ i ((L:Rot E)*T)=act (L:Rot E) (issued C.fn A₀ i T) := by
  rw [issued,issued,act_mul]
  congr 2
  apply Oracle.agree
  intro j _
  rw [record,record,seen,seen,act_mul,(C.equiv L _).1,(C.equiv L _).2]
  congr 1
  apply (act ((L:Rot E)*T)).symm_apply_eq.mpr
  rw [act_mul,LinearIsometryEquiv.apply_symm_apply]

lemma history (F : Smooth E) (A₀ : Alg E) (i : ℕ) :
    query F A₀ i = A₀ (List.ofFn (fun j : Fin i => response F (query F A₀ j))) := by
  unfold query
  apply congrArg
  apply List.ext_getElem (by rw [Coin.Fixed.length_play,List.length_ofFn])
  intro j hj hj'
  have h := Coin.Fixed.read_play F A₀ (i:=i) (j:=j) (by rw [←Coin.Fixed.length_play F A₀ i];exact hj)
  rw [List.getElem?_eq_getElem hj] at h
  rw [List.getElem_ofFn]
  exact Option.some.inj h

end PL01.Family.Oracle.Ill.Roof
