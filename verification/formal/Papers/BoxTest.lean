import Papers.BoxPlot
namespace PL01.Family.BoxProof

noncomputable section
namespace Plot
abbrev OK (a : Plot) (g : Radix) :=
  Clear g (a.compute g).d (a.compute g).lo (a.compute g).hi
abbrev Hit (a : Plot) (g : Radix) (f : Idx) :=
  Marked g (a.compute g).d (a.compute g).lo (a.compute g).hi f

def out (x : ℝ) := x/(1-x)
def lift (p : Point) : Point := (out p.1,out p.2.1,out p.2.2)

variable {p : Point} {x : ℝ} {g : Radix} {a : Plot} {f : Idx}
lemma out_id (h : x<1) : pull (out x)=x := by
  have h1 := sub_pos.mpr h
  rw [pull,out,show 1+x/(1-x)=1/(1-x) by field_simp;ring]
  field_simp
lemma lift_valid (hp : 0≤p) (hx : p.1<1) (hy : p.2.1<1) (hz : p.2.2<1) :
    0≤lift p ∧ pulls (lift p)=p :=
  ⟨⟨div_nonneg hp.1 (sub_nonneg.mpr hx.le),div_nonneg hp.2.1 (sub_nonneg.mpr hy.le),
    div_nonneg hp.2.2 (sub_nonneg.mpr hz.le)⟩,by simp [pulls,lift,out_id hx,out_id hy,out_id hz]⟩

theorem check (hp : 0≤p) (hx : p.1<1) (hy : p.2.1<1) (hz : p.2.2<1)
    (H : a.OK g) : 0≤a.val p ∧ ∀ i, a.Hit g i → 0 < mon (lift p) i → 0<a.val p := by
  obtain ⟨hl,he⟩ := lift_valid hp hx hy hz
  have h := a.valid g (lift p) hl
  rw [he] at h
  obtain ⟨hq,l,r,L,R,hr⟩ := h
  have hq' := mul_pos (Nat.cast_pos.mpr hq : 0<((a.compute g).q:ℝ)) (den_pos hl (a.compute g).d)
  have hv := load_order L R hl H
  exact ⟨nonneg_of_mul_nonneg_right (hr ▸ sub_nonneg.mpr hv.1) hq',
    fun i hi hm => pos_of_mul_pos_right (hr ▸ sub_pos.mpr (hv.2 i hi hm)) hq'.le⟩

theorem pos {u v w : ℝ} (hu : 0≤u) (hu' : u<1) (hv : 0≤v) (hv' : v<1)
    (hw : 0≤w) (hw' : w<1) (H : a.Hit g f) (hm : 0 < mon (lift (u,v,w)) f) :
    0<a.val (u,v,w) := (check (p:=(u,v,w)) ⟨hu,hv,hw⟩ hu' hv' hw' H.1).2 f H hm
end Plot
end

end PL01.Family.BoxProof
