import Papers.AsterLens
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

def realize (x y z : ℝ) (D : Vec) : Space :=
  Planar.point (D 0+x*D 1) (y*D 1) (z*D 2)
lemma realize_lin (x y z u t : ℝ) (D Z : Vec) :
    realize x y z (fun i => u*D i+t*Z i)=u • realize x y z D+t • realize x y z Z := by
  ext i
  fin_cases i <;> simp [realize,Planar.point] <;> ring
lemma realize_mass (x y z v c t : ℝ) (D Z : Vec) (ht : 0<cap v t) :
    realize x y z (stream v c D Z t)=densityV v c t • turn v (realize x y z D) (realize x y z Z) t := by
  have he : stream v c D Z t=(fun i => c/cap v t*t*D i+c/cap v t*cap v t*Z i) := by
    funext i
    rw [stream]
    field_simp
  rw [he,realize_lin,densityV,turn,smul_add,smul_smul,smul_smul]

def image (x y z : ℝ) (I : Lens) (t : ℝ) :=
  turn I.v (realize x y z I.D) (realize x y z I.Z) t
lemma Lens.Ready.mass_eq {I : Lens} (H : I.Ready) (x y z : ℝ) (ht : t∈Icc I.lo I.hi) :
    realize x y z (I.mass t)=I.thick t • image x y z I t :=
  realize_mass _ _ _ _ _ _ _ _ (H.arc.cap ht)
lemma Lens.Ready.step_eq_image {I : Lens} (H : I.Ready) (x y z : ℝ) (ht : t∈Icc I.lo I.hi) :
    realize x y z (fun i => step I.mass I.thick i t)=image x y z I t := by
  have he : (fun i => step I.mass I.thick i t)=(fun i => t*I.D i+cap I.v t*I.Z i) := by
    funext i
    rw [H.divide i ht,mul_comm (I.D i),mul_comm (I.Z i)]
  rw [he,realize_lin]
  rfl

def physical (I : Lens) (x y z : ℝ) (i j : Fin 3) :=
  form I.v I.h I.k I.c (realize x y z I.D) (realize x y z I.Z) i j
lemma physical₁₁ (I : Lens) (x y z : ℝ) :
    physical I x y z 1 1=y^2*I.mat 1 1 := by
  simp only [physical,form,realize,Lens.mat]
  simp [Planar.point]
  ring
lemma physical₀₁ (I : Lens) (x y z : ℝ) :
    physical I x y z 0 1=y*(I.mat 0 1+x*I.mat 1 1) := by
  simp only [physical,form,realize,Lens.mat]
  simp [Planar.point]
  ring
lemma physical₂₂ (I : Lens) (x y z : ℝ) :
    physical I x y z 2 2=z^2*I.mat 2 2 := by
  simp only [physical,form,realize,Lens.mat]
  simp [Planar.point]
  ring

end PL01.Family.TwoQuery.Pattern
