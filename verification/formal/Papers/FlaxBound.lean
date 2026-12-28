import Papers.FlaxChild
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {s : ℝ} {V : ℝ → Point Delta.cfg} {Y : Delta.Data}

variable {A : Grid} {F : System} {P : List Rule} {v : ℝ → Point A} {t : ℝ} {E : Expr}

def Expr.argPhi (V : ℕ → ℝ) : Expr → ℝ
  | .phi _ e => eval numeric V e
  | _ => 0
lemma Patch.Tested.argPhi (D : Patch A) (H : D.Tested F) (h : (D.obs E).ok=true)
    (x : ℝ) (hx : D.interior x) : |E.argPhi (args x (D.branch F x))|≤1/2 := by
  cases E <;> try simp [Expr.argPhi]
  case phi i e =>
    change (A.phi (D.obs e) 1 (D.hints i).len).ok=true at h
    simp only [Grid.phi,Jet.enlarge,Bool.and_eq_true,decide_eq_true_eq] at h
    have hp : |D.coord x|≤1 := le_of_lt hx
    let V := inst H.size (real_norm hp) ((H.near hp).trans (by norm_num : (1:ℝ)/8≤1))
      (D.coord x) (D.cReal F (D.coord x))
    have he := H.observe e hp h.2.1
    have hu := he.1.small V.atPoint.dom h.2.2
    rw [he.2.2 ⟨rfl,rfl⟩,Complex.norm_real,Real.norm_eq_abs] at hu
    change |e.real (args (D.time (D.coord x)) (D.branch F x))|≤1/2 at hu
    rw [H.time_coord] at hu
    rw [numeric_eq];simpa [Expr.real] using hu

lemma Follows.phi_eq (H : Follows A F P v t) (i : Fin A.n) (p : List Bool) :
    |((F i.val).down p).argPhi (args t (v t))|≤1/2 := by
  obtain ⟨D,h,hx,hv⟩ := H
  rw [hv.self_of_nhds]
  exact h.toTested.argPhi _ (Expr.down_ok (e:=F i.val) (h.eq_ok i) p) _ hx.nh
lemma Follows.phi_obs (H : Follows A F P v t) {k : Test}
    (h : (⟨E,k⟩ : Rule)∈P) (p : List Bool) :
    |(E.down p).argPhi (args t (v t))|≤1/2 := by
  obtain ⟨D,hD,hx,hv⟩ := H
  rw [hv.self_of_nhds]
  exact hD.toTested.argPhi _ (Expr.down_ok (e:=E) (Test.valid (hD.rule _ h)) p) _ hx.nh

lemma small_of_square {x : ℝ} (h : |x*x|≤1/2) : |x|<1 := by
  rw [abs_lt]
  constructor <;> nlinarith [abs_le.mp h]

end PL01.Family.TwoQuery.Slate
