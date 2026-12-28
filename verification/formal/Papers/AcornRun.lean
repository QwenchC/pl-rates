import Papers.AcornArc
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Expansion
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

structure Result where
  data : Pack
  ok : Bool

abbrev Hints := ℕ → Pack
namespace Result
def plain (P : Pack) : Result := ⟨P,true⟩
def add (X Y : Result) : Result := ⟨X.data.plus Y.data,X.ok && Y.ok⟩
def sub (X Y : Result) : Result := ⟨X.data.minus Y.data,X.ok && Y.ok⟩
def mul (X Y : Result) : Result := ⟨X.data.times Y.data,X.ok && Y.ok⟩
def div (X Y : Result) (P : Pack) : Result :=
  ⟨P,X.ok && Y.ok && Row.positive Y.data.rows.a0 && X.data.same (Y.data.times P)⟩
def root (X : Result) (P : Pack) : Result :=
  ⟨P,X.ok && Row.positive P.rows.a0 && X.data.same (P.times P)⟩
def arc (X : Result) : Result :=
  ⟨X.data.arc,X.ok && Row.same X.data.rows.a0 []⟩
def phi (X : Result) : Result :=
  ⟨X.data.series 1 7,X.ok && Row.same X.data.rows.a0 []⟩
def rational (m n : ℕ) : Result := ⟨Pack.ratio m n,decide (0< n)⟩

def Realizes (X : Result) (f : ℝ → ℝ) : Prop := X.ok=true → Along f X.data.value
end Result

def ops (H : Hints) : Ops Result :=
  ⟨Result.rational,Result.add,Result.sub,Result.mul,fun j x y => x.div y (H j),
    fun j x => x.root (H j),fun _ x => x.arc,fun _ x => x.phi,Result.plain Pack.angle⟩
def run (H : Hints) (V : ℕ → Pack) (e : Expr) :=
  e.eval (ops H) (Result.plain ∘ V)

namespace Result.Realizes
variable {f g : ℝ → ℝ} {X Y : Result}

lemma add (hx : X.Realizes f) (hy : Y.Realizes g) :
    (X.add Y).Realizes (fun t => f t+g t) := by
  simp only [Realizes,Result.add,Pack.add_ok]
  intro h
  rw [Bool.and_eq_true] at h
  exact (hx h.1).add (hy h.2)
lemma sub (hx : X.Realizes f) (hy : Y.Realizes g) :
    (X.sub Y).Realizes (fun t => f t-g t) := by
  simp only [Realizes,Result.sub,Pack.sub_ok]
  intro h
  rw [Bool.and_eq_true] at h
  exact (hx h.1).sub (hy h.2)
lemma mul (hx : X.Realizes f) (hy : Y.Realizes g) :
    (X.mul Y).Realizes (fun t => f t*g t) := by
  simp only [Realizes,Result.mul,Pack.mul_ok]
  intro h
  rw [Bool.and_eq_true] at h
  exact (hx h.1).mul (hy h.2)
lemma div (hx : X.Realizes f) (hy : Y.Realizes g) (P : Pack) :
    (X.div Y P).Realizes (fun t => f t/g t) := by
  simp only [Realizes,Result.div,Bool.and_eq_true]
  rintro ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩
  exact (hx h₁).div (hy h₂) (Pack.start_pos h₃).ne' ((Pack.equal h₄).trans (Pack.mul_ok _ _))
lemma root (hx : X.Realizes f) (P : Pack) :
    (X.root P).Realizes (fun t => √(f t)) := by
  simp only [Realizes,Result.root,Bool.and_eq_true]
  rintro ⟨⟨h₁,h₂⟩,h₃⟩
  exact (hx h₁).root (Pack.start_pos h₂) ((Pack.equal h₃).trans (Pack.mul_ok _ _))
lemma arc (hx : X.Realizes f) : X.arc.Realizes (fun t => arctan (f t)) := by
  simp only [Realizes,Result.arc,Bool.and_eq_true,Pack.arc_ok]
  exact fun h => (hx h.1).arc (Pack.start_zero h.2)
lemma phi (hx : X.Realizes f) : X.phi.Realizes (fun t => realPhi 1 (f t)) := by
  simp only [Realizes,Result.phi,Bool.and_eq_true,Pack.series_ok]
  exact fun h => (hx h.1).phi (Pack.start_zero h.2)
end Result.Realizes

end PL01.Family.TwoQuery.Slate.Expansion
