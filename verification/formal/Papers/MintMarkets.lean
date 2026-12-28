import Papers.MintGame
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Price
variable {i j h : ℚ} {x y u v w z t b s c : ℝ} {A : Plan} {R : Ray}

lemma trail_eq (R : Row) (j : ℚ) (hv : 0<v) (x : ℝ) :
    trail j v x R=R.p+R.r^2+(1+(j:ℝ))*R.l+(1+(j:ℝ))*(j:ℝ)*R.e-
      x/(2*v)*R.r^2 := by
  unfold trail term β
  field_simp
  ring

lemma far_edge {R : Row} (e : Cross 0 j ⟨s,0,0,0⟩ R) (hv : 0<v) (hx : 0≤x) :
    trail j v x R≤(1+(j:ℝ))*s := by
  rw [trail_eq _ _ hv]
  simp only [Cross,sub_zero,zero_mul] at e
  linarith only [e,mul_nonneg (div_nonneg hx (by positivity : 0≤2*v)) (sq_nonneg R.r)]

def marketR (F : Short R) : Market where
  row := R.row
  U := M*R.x
  V := 1
  fee := R.fee
  σ := 0
  nn := zero_le_one
  pos i hi := ⟨(F.pos i hi).1,(F.pos i hi).2.2⟩
  floor i hi := as_term (F.goal i hi)
  cross := F.cross
  far := by
    intro j hj v hv h hh
    rw [addOn,zero_mul,add_zero]
    exact far_edge (F.far _ hj) hv (by exact_mod_cast hh.1)

lemma young (hv : 0<v) :
    x*y≤v/2*y^2+x^2/(2*v) := by
  rw [←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (x-v*y)]

lemma source_edge (F : Best c A) (hc : 0≤c) (hj : 0<j) (hv : 0<v) (hh : h∈Icc (0:ℚ) (1/2)) :
    trail j v h (A.row j) ≤ addOn ((1-a)*S) S j h v := by
  have hf := (F.parameters hc).2.2.1
  rcases eq_or_lt_of_le hh.1 with he|hp
  · subst h
    have e := F.far j hj
    rw [Plan.far,hf] at e
    simpa [addOn,expense] using (far_edge e hv (x:=0) le_rfl)
  have hh' : (h:ℝ)<v₀ := by
    have t : (h:ℝ)≤1/2 := by
      simpa using (show (h:ℝ)≤((1/2:ℚ):ℝ) from Rat.cast_le.mpr hh.2)
    rw [v₀]
    nlinarith only [aa,t,sq_nonneg (a-3/4),ap]
  have h₀ := F.source h ⟨hp,by exact_mod_cast hh'.trans v_lt⟩ j hj
  simp only [Cross,Plan.bend,sub_zero,F.on_curve hc hp hh',F.forced_radius hc hp hh',hf,bowl,
    mul_pow,sq_sqrt spos.le] at h₀
  have hy := mul_le_mul_of_nonneg_left (young (x:=(A.row j).r) (y:=√S) hv)
    (show 0≤(h:ℝ) by exact_mod_cast hp.le)
  rw [sq_sqrt spos.le] at hy
  rw [trail_eq _ _ hv,addOn,expense]
  unfold β at *
  linear_combination h₀+hy

def marketI (G : Best c A) (hc : 0≤c) : Market where
  row := A.row
  U := M*(c*x₀)
  V := c
  fee := (1-a)*S
  σ := S
  nn := hc
  pos i hi := ⟨(G.pos i hi.1).1,(G.pos i hi.1).2.2⟩
  floor i hi := by
    have h := G.goal i hi.1
    rw [(G.parameters hc).2.2.2.1,(G.disk_exact hc).2] at h
    exact as_term h
  cross _ hi _ hj := G.cross _ hi.1 _ hj.1
  far _ hj _ hv _ hh := source_edge G hc hj.1 hv hh

end PL01.Family.Coin.Noise.Price
