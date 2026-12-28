import Papers.ZephyrSharpen
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Profit
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
variable {A : Grid} {D : Patch A} {F : System} {e : Expr}
  {x y t s : ℝ} {z : ℂ} {V : ℝ → Point A} {P : List Rule}

namespace Beta
open PL01.Family.TwoQuery.Slate.Beta
def lowPin : Pin := ⟨229719789884021971,10^18⟩
def highPin : Pin := ⟨229719789884021974,10^18⟩

def values : System :=
  let e0 := Expr.arg 0
  let e1 := Expr.arg 1
  let e2 := Expr.arg 2
  let e3 := Expr.arg 3
  let e4 := Expr.arg 4
  let e5 := Expr.arg 5
  let e6 := Expr.arg 6
  let e7 := Expr.mul e0 e0
  let e8 := Expr.mul e1 e1
  let e9 := Expr.sub e2 e8
  let e10 := Expr.root 0 e9
  let e11 := Expr.root 1 e2
  let e12 := Expr.root 2 e3
  let e13 := Expr.con 1 1
  let e14 := Expr.sub e13 e1
  let e15 := Expr.quot 3 e14 e10
  let e16 := Expr.quot 4 e10 e11
  let e20 := Expr.mul e1 e5
  let e21 := Expr.mul e16 e16
  let e22 := Expr.mul e20 e20
  let e23 := Expr.sub e21 e22
  let e24 := Expr.root 7 e23
  let e25 := Expr.mul e12 e24
  let e26 := Expr.quot 8 e20 e25
  let e27 := Expr.quot 9 e13 e2
  let e32 := Expr.mul e15 e15
  let e36 := Expr.mul e5 e5
  let e37 := Expr.add e27 e36
  let e38 := Expr.quot 15 e13 e37
  let e39 := Expr.con 2 1
  let e40 := Expr.mul e7 e39
  let e41 := Expr.mul e4 e40
  let e42 := Expr.add e38 e41
  let e43 := Expr.quot 16 e13 e42
  let e44 := Expr.sub e43 e13
  let e45 := Expr.root 17 e44
  let e46 := Expr.mul e6 e6
  let e47 := Expr.add e32 e46
  let e48 := Expr.root 18 e47
  let e190 := Expr.quot 46 e10 e15
  let e191 := Expr.mul e1 e16
  let e192 := Expr.quot 47 e191 e26
  let e193 := Expr.mul e6 e190
  let e194 := Expr.quot 48 e193 e12
  let e195 := Expr.quot 49 e192 e3
  let e196 := Expr.add e194 e195
  let e197 := Expr.mul e48 e190
  let e198 := Expr.mul e45 e197
  fun i => match i with
    | 0 => e198
    | 1 => e196
    | _ => Expr.con 0 1


def rootShift (n : ℕ) := Expr.sub (Expr.arg 7) (Expr.con n (10^18))
def levelShift (n : ℕ) := Expr.sub (values 0) (Expr.mul (Expr.con n (10^18)) (values 1))

set_option maxHeartbeats 200000000
set_option maxRecDepth 64000

theorem signL : testPos lowPin patch002 z002 indicator=true := by decide +kernel
theorem signR : testNeg highPin patch002 z002 indicator=true := by decide +kernel
theorem upperRoot : testNeg lowPin patch002 z002 (rootShift 908440243737175862)=true :=
  by decide +kernel
theorem lowerRoot : testPos highPin patch002 z002 (rootShift 908440243737175858)=true :=
  by decide +kernel
theorem upperQ : testNeg lowPin patch002 z002 (levelShift 653277882288194386)=true :=
  by decide +kernel
theorem lowerQ : testPos highPin patch002 z002 (levelShift 653277882288194379)=true :=
  by decide +kernel
end Beta

end PL01.Family.TwoQuery.Slate.Profit
