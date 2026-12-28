import Papers.AcornSeven
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Expansion
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

/-- The common denominator of all seven rows is (den+1)*c^shift.
All rows may be empty. Both signs are checked by their integer coefficients. -/
structure Pack where
  den : ℕ
  shift : ℕ
  rows : Seven Row
namespace Pack
def c := arctan 1
lemma pos : 0<c := by rw [c,arctan_one];positivity

def bot (P : Pack) : ℝ := (P.den+1:ℕ)*c^P.shift
def scale (P : Pack) (r : Row) := Row.read c r/P.bot
def value (P : Pack) := P.rows.map P.scale
def common (P Q : Pack) := (P.den+1)*(Q.den+1)-1
def height (P Q : Pack) := max P.shift Q.shift
def promote (P Q : Pack) (p : Row) :=
  Row.shift (height P Q-P.shift) (Row.scale (Q.den+1:ℕ) p)
def top (P Q : Pack) := P.rows.map (promote P Q)
def same (P Q : Pack) := (P.top Q).same (Q.top P)
def plus (P Q : Pack) : Pack :=
  ⟨common P Q,height P Q,Seven.zip Row.plus (P.top Q) (Q.top P)⟩
def opposite (P : Pack) : Pack := ⟨P.den,P.shift,P.rows.map (Row.scale (-1))⟩
def minus (P Q : Pack) := plus P Q.opposite
def times (P Q : Pack) : Pack :=
  ⟨common P Q,P.shift+Q.shift,Seven.product Row.plus Row.times P.rows Q.rows⟩
def ratio (m n : ℕ) : Pack :=
  ⟨n-1,0,⟨[↑m],[],[],[],[],[],[]⟩⟩
def nil := ratio 0 1
def point : Pack := ⟨0,0,⟨[],[1],[],[],[],[],[]⟩⟩
def angle : Pack := ⟨0,0,⟨[0,1],[],[],[],[],[],[]⟩⟩

lemma bot_pos (P : Pack) : 0<P.bot := by
  have := pos
  unfold bot;positivity
lemma prod (P Q : Pack) (k : ℕ) (r : Seven Row) :
    (Pack.mk (common P Q) k r).bot=((P.den+1:ℕ):ℝ)*(Q.den+1:ℕ)*c^k := by
  simp only [bot,common,Nat.sub_add_cancel (show 1≤(P.den+1)*(Q.den+1) by
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)),Nat.cast_mul]

lemma move (P Q : Pack) (r : Row) :
    Row.read c (P.promote Q r)=
      (((P.den+1:ℕ):ℝ)*(Q.den+1:ℕ)*c^(P.height Q))*P.scale r := by
  have hb := pos
  simp only [promote,Row.read_shift,Row.read_scale,Int.cast_natCast,scale,bot]
  rw [pow_sub₀ _ hb.ne' (show P.shift≤P.height Q from le_max_left _ _)]
  field_simp

lemma start_pos {P : Pack} (h : Row.positive P.rows.a0=true) : 0<P.value.a0 :=
  div_pos (Row.pos pos h) P.bot_pos
lemma start_zero {P : Pack} (h : Row.same P.rows.a0 []=true) : P.value.a0=0 := by
  rw [value,Seven.map];change Row.read c _/P.bot=0
  rw [Row.equal h,Row.read,zero_div]
end Pack

end PL01.Family.TwoQuery.Slate.Expansion
