import Papers.ZephyrGlobal
namespace PL01.Family.TwoQuery.Slate.Profit.Delta
open PL01.Family.TwoQuery.Slate.Delta
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def formula : System :=
  let e0 := Expr.arg 0
  let e1 := Expr.arg 1
  let e2 := Expr.arg 2
  let e3 := Expr.arg 3
  let e4 := Expr.arg 4
  let e5 := Expr.arg 5
  let e6 := Expr.mul e0 e1
  let e7 := Expr.mul e0 e0
  let e8 := Expr.mul e6 e6
  let e9 := Expr.sub e2 e8
  let e10 := Expr.root 0 e9
  let e11 := Expr.root 1 e2
  let e12 := Expr.quot 2 e10 e11
  let e13 := Expr.quot 3 e6 e2
  let e14 := Expr.con 1 1
  let e15 := Expr.sub e14 e13
  let e16 := Expr.quot 4 e15 e12
  let e17 := Expr.mul e0 e5
  let e18 := Expr.sub e16 e17
  let e19 := Expr.quot 5 e14 e2
  let e20 := Expr.quot 6 e14 e3
  let e21 := Expr.add e19 e20
  let e22 := Expr.quot 7 e14 e21
  let e24 := Expr.quot 9 e14 e22
  let e25 := Expr.mul e18 e18
  let e26 := Expr.add e24 e25
  let e27 := Expr.quot 10 e14 e26
  let e65 := Expr.mul e4 e6
  let e66 := Expr.add e2 e65
  let e71 := Expr.sub e14 e6
  let e72 := Expr.con 2 1
  let e115 := Expr.mul e7 e72
  let e116 := Expr.mul e66 e115
  let e117 := Expr.add e27 e116
  let e164 := Expr.mul e6 e12
  let e174 := Expr.add e7 e14
  let e179 := Expr.add e7 e117
  let e180 := Expr.mul e0 e164
  let e181 := Expr.mul e5 e180
  let e182 := Expr.add e71 e181
  let e190 := Expr.mul e3 e182
  let e249 := Expr.arg 7
  let e250 := Expr.add e71 e190
  let e251 := Expr.mul e10 e10
  let e252 := Expr.mul e72 e251
  let e253 := Expr.add e250 e252
  let e254 := Expr.mul e7 e249
  let e255 := Expr.mul e249 e254
  let e256 := Expr.add e174 e255
  let e257 := Expr.mul e253 e256
  let e258 := Expr.con 4 1
  let e259 := Expr.mul e71 e258
  let e260 := Expr.mul e249 e249
  let e261 := Expr.add e14 e260
  let e262 := Expr.mul e259 e261
  let e263 := Expr.mul e179 e262
  let e264 := Expr.sub e257 e263
  fun i => match i with
    | 0 => e264
    | _ => Expr.con 0 1

def indicator := formula 0
lemma small : (solo cfg).Small := by constructor <;> decide +kernel
end PL01.Family.TwoQuery.Slate.Profit.Delta
