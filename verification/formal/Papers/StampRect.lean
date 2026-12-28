import Papers.StampHorner
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Stamp
open Curve BoxProof
variable {c d t u x y z w r s b h : ℝ} {i j v : ℚ}

def Box (f : ℝ → ℝ → ℝ) (i b j d : ℕ) :=
  ∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,0≤f ((i+x)/b) ((j+y)/d)

def point (i b : ℕ) (x : Plot) := Plot.frac 1 b*((OfNat.ofNat i:Plot)+x)

structure Fit (f : ℝ → ℝ → ℝ) (P : Plot → Plot → Plot) : Prop where
  cont : Continuous (fun p : ℝ × ℝ => f p.1 p.2)
  sound : ∀ A B : Plot,∀ p : Point,0≤(P A B).val p → 0≤f (A.val p) (B.val p)

variable {i₁ i₂ m n : ℕ} {f : ℝ → ℝ → ℝ} {P : Plot → Plot → Plot} {g : Radix}

lemma Fit.cert (F : Fit f P) (hb : 0< m) (hd : 0< n)
    (h : (P (point i₁ m Plot.X) (point i₂ n Plot.Y)).OK g) :
    Box f i₁ m i₂ n := by
  intro x hx y hy
  have hc : Continuous (fun t : ℝ => f ((i₁+t*x)/m) ((i₂+t*y)/n)) :=
    F.cont.comp (show Continuous (fun t : ℝ => (((i₁:ℝ)+t*x)/m,((i₂:ℝ)+t*y)/n)) by fun_prop)
  have ht := (hc.continuousAt (x:=1)).continuousWithinAt (s:=Iio 1) |>.tendsto
  simp only [one_mul] at ht
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  have hn (x : ℝ) (hx : x∈Icc (0:ℝ) 1) := lt_of_le_of_lt (mul_le_of_le_one_right ht.1.le hx.2) ht.2
  have hs := (Plot.check (p:=(t*x,t*y,0))
    ⟨mul_nonneg ht.1.le hx.1,mul_nonneg ht.1.le hy.1,le_rfl⟩
      (hn _ hx) (hn _ hy) zero_lt_one h).1
  have he := F.sound _ _ _ hs
  simp only [point,Plot.times,Plot.fraction _ _ hb.ne',Plot.fraction _ _ hd.ne',Plot.plus,
    Plot.xval,Plot.yval,Plot.numeral,Nat.cast_one,one_div,inv_mul_eq_div] at he
  exact he

lemma cutX (l : Box f (i₁*2) (m*2) i₂ n) (r : Box f (i₁*2+1) (m*2) i₂ n) :
    Box f i₁ m i₂ n := by
  intro x hx y hy
  by_cases h : x≤1/2
  · have he := l (2*x) ⟨by linarith [hx.1],by linarith⟩ y hy
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,show ((i₁:ℝ)*2+2*x)/((m:ℝ)*2)=(i₁+x)/m by ring] at he
    exact he
  have he := r (2*x-1) ⟨by linarith,by linarith [hx.2]⟩ y hy
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
    show ((i₁:ℝ)*2+1+(2*x-1))/((m:ℝ)*2)=(i₁+x)/m by ring] at he
  exact he

lemma cutY (l : Box f i₁ m (i₂*2) (n*2)) (r : Box f i₁ m (i₂*2+1) (n*2)) :
    Box f i₁ m i₂ n := by
  intro x hx y hy
  by_cases h : y≤1/2
  · have he := l x hx (2*y) ⟨by linarith [hy.1],by linarith⟩
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,show ((i₂:ℝ)*2+2*y)/((n:ℝ)*2)=(i₂+y)/n by ring] at he
    exact he
  have he := r x hx (2*y-1) ⟨by linarith,by linarith [hy.2]⟩
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
    show ((i₂:ℝ)*2+1+(2*y-1))/((n:ℝ)*2)=(i₂+y)/n by ring] at he
  exact he

lemma rectangle (h : Box f 0 1 0 1) :
    ∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,0≤f x y := by simpa [Box] using h

end PL01.Family.Coin.Noise.Stamp
