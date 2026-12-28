import Family.OPlay
/-! Answer one more query while moving all future coordinates out of sight. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle

open Module Submodule
variable {ε b r T : ℝ} {Y : E} {A C : Axis E ε} {S : Set (E × ℝ)} {W : Submodule ℝ E}
variable {n k : ℕ} {M : Alg E} [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [InnerProductSpace ℝ E] in
lemma margin_zero (A : Axis E ε) (hb : b ≤ 1) : |(0:ℝ)| ≤ margin A.G (b*A.G) := by
  rw [abs_zero]
  exact div_nonneg (sub_nonneg.mpr (mul_le_of_le_one_left A.level.gt.le hb)) (by norm_num)

lemma grow (R : Rate ε b r) (H : Track M n k b r A Y S W)
    (hd : 2*(n+1)+k+1 ≤ finrank ℝ E) :
    ∃ C : Axis E ε, ∃ Y' S' W', Track M (n+1) k b r C Y' S' W' := by
  let q := query H.fn M
  obtain ⟨V,hV,hq,hdV⟩ := enlarge W (q (n+1))
  obtain ⟨e,he,ho⟩ := fresh V (by have := H.rank;omega)
  let C : Axis E ε := ⟨e,r*A.G,he.le,⟨R.pos,mul_pos R.gt A.level.gt⟩⟩
  obtain ⟨L,hL,hE,hdL⟩ := enlarge V e
  have hor : ∀ u ∈ S, ⟪C.e,u.1⟫=0 := fun _ hu => ho _ (hV (H.sites _ hu))
  have hY : ⟪C.e,Y⟫=0 := hor _ H.tip
  have F : Frame A C := ⟨H.norm,he,(real_inner_comm _ _).trans (ho _ (hV H.contains))⟩
  let T := b*A.G
  let Z := advance A C Y T
  have hT : 0 < T := mul_pos R.start A.level.gt
  have htc : b*C.G=r*T := show b*(r*A.G)=r*(b*A.G) by ring
  have P : Patch A C (b*C.G) T Z := by rw [htc];exact R.patch F hY rfl rfl
  have ht : ⟪C.e,Z (b*C.G)⟫=C.G := by rw [htc];exact R.finish F hY rfl rfl
  have B : Ready A T (Z T) S := by rw [show Z T=Y from adv_top A C Y hT];exact H.toReady
  have D := P.ready B hor ht
  have hm := margin_zero A R.end_le
  have keep (x : E) (h : ⟪A.e,x⟫=0) (h' : ⟪C.e,x⟫=0) :
      response D.fn x=response H.fn x :=
    P.identical B hor (by rwa [h]) (by rwa [h'])
  have first : D.fn.f 0=H.fn.f 0 := congrArg Prod.fst (keep 0 (inner_zero_right _) (inner_zero_right _))
  have hc : C.G=r^(n+1) := by rw [pow_succ',←H.level]
  refine ⟨C,Z (b*C.G),_,L,D,by rw [first,H.value],hc,he,hE,?_,by have := H.rank;omega,?_⟩
  · exact fun _ hu => within L (fun u h => hL (hV (H.sites u h)))
      (hL (hV H.contains)) hE (hL (hV (H.sites _ H.tip))) hu
  intro i hi
  rw [agree (f:=H.fn) (fun j hj => keep _ (H.asks j (by omega)).2
    (ho _ (hV (H.asks j (by omega)).1)))]
  have hv : q i ∈ V := by
    rcases hi.eq_or_lt with e'|hlt
    · rw [e'];exact hq
    exact hV (H.asks _ (by omega)).1
  exact ⟨hL hv,ho _ hv⟩

theorem track (R : Rate ε b r) (hk : finrank ℝ (ℝ ∙ M []) ≤ k)
    (hd : 2*n+k+1 ≤ finrank ℝ E) :
    ∃ A : Axis E ε, ∃ Y S W, Track M n k b r A Y S W := by
  induction n with
  | zero => exact begin_track R hk (by omega)
  | succ n ih =>
    obtain ⟨A,Y,S,W,H⟩ := ih (by omega)
    exact grow R H hd

/-- A completed instance for a prescribed adaptive algorithm. The final gradient
at the output is not returned to the algorithm. -/
structure Hard (M : Alg E) (n : ℕ) (ε b r : ℝ) (f : Smooth E) : Prop where
  convex : Strong f 0
  global : PL f (1/(1+ε))
  nonneg : ∀ x, 0 ≤ f.f x
  unique : ∃! x, f.f x=0
  initial : 2*f.f 0=1+ε*b^2
  bound : (ε*b^2+2*b-b^2)*r^(2*n) ≤ 2*f.f (query f M n)

theorem instance_for (R : Rate ε b r) (H : Track M n k b r A Y S W) :
    ∃ f : Smooth E, Hard M n ε b r f := by
  let T := b*A.G
  let Z := final A Y T
  let C := dummy E A.level.pos
  have hT : 0 < T := mul_pos R.start A.level.gt
  have P : Patch A C 0 T Z := final_patch R.cap A Y hT
    (mul_le_of_le_one_left A.level.gt.le R.end_le)
  have B : Ready A T (Z T) S := by rw [show Z T=Y from final_top A Y T];exact H.toReady
  have hor : ∀ u ∈ S, ⟪C.e,u.1⟫=0 := fun _ _ => inner_zero_left _
  have D := P.toSegment.extend B.toBundle C hor
  have hm := margin_zero A R.end_le
  have keep (x : E) (h : ⟪A.e,x⟫=0) : response D.fn x=response H.fn x :=
    P.identical B hor (by rwa [h]) (by rw [show C.e=(0:E) from rfl,inner_zero_left];exact hm)
  have first : D.fn.f 0=H.fn.f 0 := congrArg Prod.fst (keep 0 (inner_zero_right _))
  refine ⟨D.fn,D.strong,D.global_pl rfl,fun x => (D.min_is x).1,
    ⟨Z 0,D.zero_at rfl,fun x => (D.min_is x).2⟩,by rw [first,H.value],?_⟩
  have hfinal := (H.asks n le_rfl).2
  have ht := H.last A.e A.size H.end_pt hfinal
  have last : D.fn.f (query H.fn M n)=H.fn.f (query H.fn M n) :=
    congrArg Prod.fst (keep _ hfinal)
  rw [agree (f:=H.fn) (fun i hi => keep _ (H.asks _ hi.le).2),last]
  refine le_trans (le_of_eq ?_) ht
  rw [H.level,mul_comm 2 n,pow_mul]
  ring

theorem lower (R : Rate ε b r) (M : Alg E) (hk : finrank ℝ (ℝ ∙ M []) ≤ k)
    (hd : 2*n+k+1 ≤ finrank ℝ E) :
    ∃ f : Smooth E, Hard M n ε b r f := by
  obtain ⟨_,_,_,_,H⟩ := track R hk hd
  exact instance_for R H
