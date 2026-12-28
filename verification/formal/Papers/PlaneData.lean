import Papers.PlaneLayout
import Papers.KnotPrices
/-! A family of transformed sites with a single principal point. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.PlaneTest
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c T K h ε δ r d x y : ℝ} {i j k n : ℕ}
open Ladder (long lat)

def clock (h t : ℝ) := 1+h*t

def site (x : E) (v : ℝ) (g : E) : Site E := ⟨x+g,v+‖g‖^2/2,g⟩
omit [InnerProductSpace ℝ E] in
lemma site_y (x g : E) (v : ℝ) : (site x v g).y=x := add_sub_cancel_right _ _
omit [InnerProductSpace ℝ E] in
lemma site_height (x g : E) (v : ℝ) : (site x v g).rest=v := add_sub_cancel_right _ _

namespace Layout
variable (L : Layout a m) (B : Axes E)

def foot (h s : ℝ) := B.vec (L.u+h*s) (-L.c)
def point (h s x y : ℝ) := B.vec (L.u+h*s+h^3*x) (-L.c+h^2*y)
def goal (n : ℕ) (ε h : ℝ) := L.point B h n (long L.b n+ε) (lat L.b n)

def adjust (i : ℕ) (h : ℝ) := (a+m)*i^2/(2*L.c)+a*h*Ladder.level L.b i/L.c
def rise (i : ℕ) (h : ℝ) := 2*a*L.b*i+h*L.adjust i h
def gx (i : ℕ) (h : ℝ) := a+m*L.u+(a+m)*h*i
def gy (i : ℕ) (h : ℝ) := -m*L.c+h*L.rise i h
def G (i : ℕ) (h : ℝ) := B.vec (L.gx i h) (L.gy i h)
def prime (n : ℕ) (ε K h : ℝ) :=
  site (L.goal B n ε h) (a*(clock h n)^2/2) (K • B.e)
def wall (i : ℕ) (h : ℝ) := site 0 0 (L.G B i h)
def data (n : ℕ) (ε K h : ℝ) : Option (Fin n) → Site E
  | none => L.prime B n ε K h
  | some i => L.wall B i.val h

lemma send_data (H : Host E) (n : ℕ) (ε K h : ℝ) :
    H.post ∘ L.data B n ε K h = L.data (B.send H) n ε K h := by
  have he (x g : E) (r : ℝ) : H.post (site x r g)=site (H.send x) r (H.send g) := by
    simp only [Host.post,site,map_add,LinearIsometry.norm_map]
  funext i;cases i with
  | none =>
    simp only [Function.comp_apply,data,prime,goal,point,he,Axes.sent,map_smul]
    rfl
  | some i =>
    simp only [Function.comp_apply,data,wall,G,he,Axes.sent,map_zero]

lemma price (h : ℝ) (i : ℕ) :
    ⟪L.G B i h,L.foot B h i⟫-m/2*‖L.foot B h i‖^2 =
      a*(clock h i)^2/2-a*h^3*Ladder.level L.b i := by
  rw [G,foot,B.dot,B.square,gx,gy,rise,adjust,clock]
  have h1 : ((a+m)*i^2/(2*L.c))*L.c = (a+m)*i^2/2 := by field_simp [L.hc.ne']
  have h2 := div_mul_cancel₀ (a*h*Ladder.level L.b i) L.hc.ne'
  linear_combination L.eq/2 - h*i*L.slope - h^2*h1 - h^2*h2

lemma normal (h : ℝ) (i : ℕ) :
    L.G B i h-m • L.foot B h i=B.vec (a*clock h i) (h*L.rise i h) := by
  rw [G,foot,B.smul,B.sub,gx,gy,clock]
  congr 1 <;> ring
end Layout

end PL01.Family.Interp.PlaneTest
