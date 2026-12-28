import Papers.HazelSweep
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
set_option maxRecDepth 8000
set_option maxHeartbeats 2200000
variable {A : Grid} {D E B C : Patch A} {F : System} {P : List Rule} {x y t s : ℝ}
  {v : ℝ → Point A} {Q : ℝ → Point A → Prop}
def fine : Grid := ⟨6,11,128⟩

def majorFlags (A : Grid) (T : ℕ → Box) : Bool :=
  let d := slopeBox A (T 8)
  ((List.range 8).all (fun i => gt A (T i))) &&
    gt A (sub A d (rat A 1 432)) && gt A (sub A (rat A 1 360) d) && upward A (T 9)

def major (D : Patch A) (J : System) (G : Supply) :=
  majorFlags fine (fun i => check fine G
    (plug (halfInput fine D) (axis fine) (rat fine 0 1) (rat fine 0 1)) (J i))

structure Peak (u : ℕ → ℝ → ℝ) : Prop where
  pos : ∀ i<8, ∀ t, |t|≤1 → 0<u i t
  lo : 1/432<deriv (u 8) 0
  hi : deriv (u 8) 0<1/360
  diff : DifferentiableAt ℝ (u 8) 0
  incline : ∀ t, |t|≤1 → 0≤u 9 t-u 9 0-t*deriv (u 9) 0

lemma majorFlags.sound {z : ℂ} (S : Zone A z) {T : ℕ → Box} {u : ℕ → ℝ → ℝ}
    (H : ∀ i,Holds A z (T i) (u i)) (hp : majorFlags A T=true) : Peak u := by
  simp only [majorFlags,Bool.and_eq_true] at hp
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := hp
  have hs := Holds.derivative S (H 8)
  have hlo := (Holds.sub S hs (Holds.rat S 1 432)).gt hb (by simp : |(0:ℝ)|≤1)
  have hhi := (Holds.sub S (Holds.rat S 1 360) hs).gt hc (by simp : |(0:ℝ)|≤1)
  norm_num only [Nat.cast_ofNat,Nat.cast_one,sub_pos] at hlo hhi
  have hu : (T 8).ok=true := by
    simp only [gt,Plane.sub,slopeBox,Bool.and_eq_true] at hb
    exact hb.1.1.1
  have hv : (T 9).ok=true := by simp only [upward,Bool.and_eq_true] at hd;exact hd.1
  obtain ⟨_,h₈⟩ := (H 8).disk hu
  obtain ⟨_,h₉⟩ := (H 9).disk hv
  exact ⟨fun i hi t ht => (H i).gt (List.all_eq_true.mp ha i (List.mem_range.mpr hi)) ht,
    hlo,hhi,h₈.at_zero.differentiableAt,fun _ ht => h₉.convex_bound hd ht⟩

def runs (J : System) (W : ℕ → ℝ) (i : ℕ) (t : ℝ) :=
  Expr.eval numeric (plug W t 0 0) (J i)

lemma major.sound {n : ℕ} {D : Patch ⟨13,n,128⟩} {J : System} {G : Supply}
    (H : Verified D F P) (hs : |s|≤1/2) (hp : major D J G=true) :
    Peak (runs J (args (D.time s) (D.root F s))) := by
  have h : Adapt fine ⟨13,n,128⟩ := ⟨by constructor <;> decide +kernel,rfl,by change 6≤2*13;decide⟩
  have S := h.zone (by decide +kernel) (by decide +kernel) hs
  have hv : Flat fine ((2:ℂ)*s) (halfInput fine D) (args (D.time s) (D.root F s)) :=
    h.half_input (by decide +kernel) (by decide +kernel) H.toTested hs
  apply majorFlags.sound S _ hp
  intro i
  have hz := Holds.rat S 0 1
  simp only [Nat.cast_zero,Nat.cast_one,div_one] at hz
  unfold runs
  rw [numeric_eq]
  exact checked S (J i) G (W:=fun t => plug (args (D.time s) (D.root F s)) t 0 0)
    (hv.plug_in S.axis hz hz)

end PL01.Family.TwoQuery.Slate.Plane
