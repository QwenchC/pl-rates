import Papers.GroveGuide
namespace PL01.Family.TwoQuery.Slate.Plane
set_option maxHeartbeats 500000000
set_option maxRecDepth 64000
def lawELFn : System :=
  let e0 := Expr.arg 0
  let e1 := Expr.arg 1
  let e2 := Expr.arg 2
  let e4 := Expr.arg 4
  let e5 := Expr.arg 5
  let e7 := Expr.arg 7
  let e10 := Expr.con 0 1
  let e11 := Expr.mul e0 e1
  let e12 := Expr.mul e4 e11
  let e13 := Expr.add e2 e12
  let e14 := Expr.con 2 1
  let e15 := Expr.mul e14 e11
  let e16 := Expr.add e4 e15
  let e17 := Expr.mul e11 e11
  let e18 := Expr.sub e2 e17
  let e19 := Expr.root 0 e18
  let e20 := Expr.root 1 e2
  let e21 := Expr.quot 2 e19 e20
  let e22 := Expr.quot 3 e11 e2
  let e23 := Expr.con 1 1
  let e24 := Expr.sub e23 e22
  let e25 := Expr.quot 4 e24 e21
  let e26 := Expr.mul e0 e5
  let e27 := Expr.sub e25 e26
  let e28 := Expr.quot 5 e23 e2
  let e29 := Expr.mul e27 e27
  let e30 := Expr.add e28 e29
  let e33 := Expr.sub e16 e13
  let e34 := Expr.sub e33 e11
  let e35 := Expr.mul e34 e7
  let e36 := Expr.add e11 e35
  let e37 := Expr.mul e14 e36
  let e38 := Expr.sub e37 e16
  let e39 := Expr.mul e38 e36
  let e40 := Expr.add e13 e39
  let e41 := Expr.sub e36 e16
  let e42 := Expr.mul e41 e36
  let e43 := Expr.add e13 e42
  let e56 := Expr.sub e23 e36
  let e57 := Expr.mul e56 e56
  let e58 := Expr.quot 15 e57 e43
  let e59 := Expr.add e23 e58
  let e60 := Expr.sub e59 e30
  let e115 := Expr.mul e35 e35
  let e116 := Expr.con 1 36
  let e117 := Expr.sub e116 e115
  let e118 := Expr.sub e40 e36
  fun i => match i with
    | 0 => e117
    | 1 => e60
    | 2 => e118
    | 3 => e10
    | 4 => e10
    | _ => Expr.con 0 1
def lawEL : Guide := ⟨lawELFn 3,lawELFn 4,false,lawELFn,
  (.either (.neg 1) (.both (.pos 2) (.pos 0)))⟩

end PL01.Family.TwoQuery.Slate.Plane
