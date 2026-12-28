import Papers.OpalNear
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

def intervalOK (D : Patch A) (p q : Pin) : Bool :=
  p.inner D && q.inner D && decide (p.q=q.q ∧ p.p≤q.p ∧
    (q.p-p.p)*A.unit*10^11≤p.q*D.width)

lemma interval_ok (H : D.Tested F) {p q : Pin} (hi : intervalOK D p q=true)
    (hx : x∈Icc p.val q.val) :
    D.interior x ∧ |D.coord x-D.coord p.val|≤1/10^11 := by
  simp only [intervalOK,Bool.and_eq_true,decide_eq_true_eq] at hi
  obtain ⟨⟨hp,hq⟩,hen,hp',hs⟩ := hi
  have hl : |D.coord p.val|<1 := Pin.inside H hp
  have hr : |D.coord q.val|<1 := Pin.inside H hq
  have hm : Monotone D.coord :=
    fun x y h => div_le_div_of_nonneg_right (sub_le_sub_right h _) H.span_pos.le
  have hd : 0<p.q := (of_decide_eq_true hp).1
  have h0 := hm hx.1
  have h1 := hm hx.2
  refine ⟨abs_lt.mpr ⟨(abs_lt.mp hl).1.trans_le h0,h1.trans_lt (abs_lt.mp hr).2⟩,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr h0)]
  apply (sub_le_sub_right h1 (D.coord p.val)).trans
  have hu := A.up_real
  have hw := H.positive.2
  have he : ((q.p:ℝ)-p.p)*A.unit*10^11≤(p.q:ℝ)*D.width := by
    rw [← Nat.cast_sub hp'];exact_mod_cast hs
  unfold Patch.coord Patch.span Grid.real Pin.val
  rw [← hen]
  field_simp
  linarith

def mapOK (D : Patch A) (D' : Supply) (G : System) (p : Pin) (target : ℕ → ℕ) (n : ℕ) :=
  (List.range n).all (fun i => p.close D ((G i).check A D' D.input) (target i))

lemma map_ok (H : D.Tested F) {p q : Pin} (hi : intervalOK D p q=true)
    (hx : x∈Icc p.val q.val) {D' : Supply} {G : System} {target : ℕ → ℕ}
    (hm : mapOK D D' G p target n=true) (i : ℕ) (hu : i< n) :
    |(G i).real (args x (D.branch F x))-A.real (target i)|<2/10^8 := by
  have he := List.all_eq_true.mp hm _ (List.mem_range.mpr hu)
  have ok := he
  simp only [Pin.close,Bool.and_eq_true] at ok
  obtain ⟨hl,hs⟩ := interval_ok H hi hx
  have hr : |D.coord x|≤1 := le_of_lt hl
  let V := inst H.size (real_norm hr) ((H.near hr).trans (by norm_num : (1:ℝ)/8≤1))
    (D.coord x) (D.cReal F (D.coord x))
  have ht := (G i).link D' (V.input D) ok.1.1.2
  have hw := ht.1
  rw [ht.2.2 ⟨rfl,rfl⟩] at hw
  have hv := Pin.close_at H he (x:=x) hw V.atPoint.dom hs
  change |(G i).real (args (D.time (D.coord x)) (D.branch F x))-A.real (target i)|<_ at hv
  rwa [H.time_coord] at hv

end PL01.Family.TwoQuery.Slate
