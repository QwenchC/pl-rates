import Papers.CloverPolicy
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Decimals
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
def outD : System :=
  let e0 := Expr.arg 0
  let e1 := Expr.arg 1
  let e2 := Expr.arg 2
  let e3 := Expr.arg 3
  let e4 := Expr.arg 4
  let e5 := Expr.arg 5
  let e6 := Expr.mul e0 e1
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
  let e23 := Expr.root 8 e22
  let e24 := Expr.quot 9 e14 e22
  let e25 := Expr.mul e18 e18
  let e26 := Expr.add e24 e25
  let e27 := Expr.quot 10 e14 e26
  let e28 := Expr.mul e16 e16
  let e29 := Expr.add e24 e28
  let e30 := Expr.quot 11 e14 e29
  let e31 := Expr.mul e5 e23
  let e32 := Expr.mul e16 e22
  let e33 := Expr.mul e18 e32
  let e34 := Expr.add e14 e33
  let e35 := Expr.quot 12 e31 e34
  let e36 := Expr.mul e23 e35
  let e37 := Expr.mul e0 e35
  let e38 := Expr.mul e37 e37
  let e39 := Expr.phi 13 e38
  let e40 := Expr.mul e38 e39
  let e41 := Expr.sub e14 e40
  let e42 := Expr.mul e36 e41
  let e43 := Expr.mul e0 e23
  let e44 := Expr.mul e35 e35
  let e45 := Expr.mul e35 e44
  let e46 := Expr.mul e43 e45
  let e47 := Expr.mul e39 e46
  let e48 := Expr.mul e5 e35
  let e49 := Expr.mul e23 e48
  let e50 := Expr.mul e18 e49
  let e51 := Expr.mul e27 e50
  let e52 := Expr.add e47 e51
  let e53 := Expr.con 1 2
  let e54 := Expr.mul e52 e53
  let e55 := Expr.add e16 e18
  let e56 := Expr.mul e5 e55
  let e57 := Expr.mul e27 e56
  let e58 := Expr.mul e30 e57
  let e59 := Expr.mul e53 e58
  let e60 := Expr.mul e16 e59
  let e61 := Expr.mul e0 e54
  let e62 := Expr.sub e60 e61
  let e63 := Expr.sub e42 e62
  let e64 := Expr.mul e22 e63
  let e71 := Expr.sub e14 e6
  let e89 := Expr.mul e1 e12
  let e108 := Expr.mul e10 e11
  let e164 := Expr.mul e6 e12
  let e180 := Expr.mul e0 e164
  let e181 := Expr.mul e5 e180
  let e182 := Expr.add e71 e181
  let e185 := Expr.quot 35 e64 e2
  let e186 := Expr.mul e6 e59
  let e187 := Expr.quot 36 e186 e108
  let e188 := Expr.sub e185 e187
  let e189 := Expr.mul e89 e188
  let e190 := Expr.mul e3 e182
  let e191 := Expr.quot 37 e189 e190
  let e192 := Expr.sub e4 e191
  let e249 := Expr.quot 51 e71 e182
  let e250 := Expr.mul e1 e59
  let e251 := Expr.quot 52 e250 e190
  let e252 := Expr.add e14 e4
  let e253 := Expr.sub e252 e192
  fun i => match i with
    | 0 => e252
    | 1 => e253
    | 2 => e251
    | 3 => e249
    | _ => Expr.con 0 1

lemma evaluationD (V : ℝ → Point Delta.cfg) (t : ℝ) :
    readAt outD t (V t)=delta (Delta.atE V t) := by
  unfold readAt Expr.real
  rw [← numeric_eq]
  rfl

end PL01.Family.TwoQuery.Slate.Decimals
