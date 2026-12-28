import Papers.SpruceEnvelope
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}
variable {A : Grid} {K : System} {P : List Rule} {v : ℝ → Point A}

def projection (v : ℝ → Point A) (E : Expr) (p : List Bool) (t : ℝ) :=
  Expr.eval numeric (args t (v t)) (E.down p)

lemma Follows.inside (H : Follows A K P v s) {E : Expr}
    (hk : ∀ D : Patch A,Verified D K P → (D.obs E).ok=true) (p : List Bool) :
    AnalyticAt ℝ (projection v E p) s := by
  obtain ⟨D,hD,hx,hv⟩ := H
  have hc := Expr.down_ok (e:=E) (hk D hD) p
  have hy := hD.analytic_val hc hx.nh
  apply (hy.comp (D.coord_an s)).congr
  filter_upwards [hv] with t ht
  rw [projection,numeric_eq,Function.comp_apply,Patch.val,hD.time_coord,ht]
  rfl
lemma Follows.inside_entry (H : Follows A K P v s) (i : Fin A.n) (p : List Bool) :
    AnalyticAt ℝ (projection v (K i.val) p) s :=
  H.inside (fun _ h => h.eq_ok i) p
lemma Follows.inside_test (H : Follows A K P v s) {E : Expr} {k : Test}
    (h : (⟨E,k⟩ : Rule)∈P) (p : List Bool) :
    AnalyticAt ℝ (projection v E p) s :=
  H.inside (fun _ hD => Test.valid (hD.rule _ h)) p

end PL01.Family.TwoQuery.Slate
