import Papers.ZephyrGlobal
namespace PL01.Family.TwoQuery.Slate.Profit.Gamma
open PL01.Family.TwoQuery.Slate.Gamma
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def formula : System :=
  let e0 := Expr.arg 0
  let e1 := Expr.arg 1
  let e2 := Expr.arg 2
  let e3 := Expr.arg 3
  let e4 := Expr.arg 4
  let e5 := Expr.arg 5
  let e7 := Expr.mul e0 e0
  let e8 := Expr.mul e1 e1
  let e9 := Expr.sub e2 e8
  let e10 := Expr.root 0 e9
  let e11 := Expr.root 1 e2
  let e12 := Expr.root 2 e3
  let e13 := Expr.con 1 1
  let e14 := Expr.sub e13 e1
  let e16 := Expr.quot 4 e10 e11
  let e20 := Expr.mul e1 e5
  let e21 := Expr.mul e16 e16
  let e22 := Expr.mul e20 e20
  let e23 := Expr.sub e21 e22
  let e24 := Expr.root 7 e23
  let e25 := Expr.mul e12 e24
  let e26 := Expr.quot 8 e20 e25
  let e27 := Expr.quot 9 e13 e2
  let e36 := Expr.mul e5 e5
  let e37 := Expr.add e27 e36
  let e38 := Expr.quot 15 e13 e37
  let e39 := Expr.con 2 1
  let e40 := Expr.mul e7 e39
  let e41 := Expr.mul e4 e40
  let e42 := Expr.add e38 e41
  let e187 := Expr.mul e1 e16
  let e188 := Expr.quot 44 e187 e26
  let e189 := Expr.quot 45 e188 e3
  let e228 := Expr.add e7 e42
  let e244 := Expr.mul e10 e10
  let e257 := Expr.add e7 e13
  let e305 := Expr.arg 7
  let e306 := Expr.mul e3 e189
  let e307 := Expr.add e14 e306
  let e308 := Expr.mul e39 e244
  let e309 := Expr.add e307 e308
  let e310 := Expr.mul e7 e305
  let e311 := Expr.mul e305 e310
  let e312 := Expr.add e257 e311
  let e313 := Expr.mul e309 e312
  let e314 := Expr.con 4 1
  let e315 := Expr.mul e14 e314
  let e316 := Expr.mul e305 e305
  let e317 := Expr.add e13 e316
  let e318 := Expr.mul e315 e317
  let e319 := Expr.mul e228 e318
  let e320 := Expr.sub e313 e319
  fun i => match i with
    | 0 => e320
    | _ => Expr.con 0 1

def indicator := formula 0
lemma small : (solo cfg).Small := by constructor <;> decide +kernel
end PL01.Family.TwoQuery.Slate.Profit.Gamma
