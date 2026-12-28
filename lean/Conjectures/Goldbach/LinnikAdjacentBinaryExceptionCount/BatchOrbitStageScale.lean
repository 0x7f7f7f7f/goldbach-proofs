import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitRow
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitChorus
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.WalkDualInput

section FileOrbitStageScale

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


namespace Stage

open Long

variable {t : Stage} {X A ρ Z : ℝ} {k : ℕ} {q : Duo}

lemma Valid.pp (h : t.Valid X A ρ Z k) : 0 < t.P := zero_lt_one.trans_le h.P.1
lemma Valid.vp (h : t.Valid X A ρ Z k) : 0 < t.V := zero_lt_one.trans_le h.V.1
lemma Valid.jp (h : t.Valid X A ρ Z k) : 0 < t.J := zero_lt_one.trans_le h.J.1
lemma Valid.mp (h : t.Valid X A ρ Z k) : 0 < t.M := zero_lt_one.trans_le h.M.1
lemma Valid.dp (h : t.Valid X A ρ Z k) : 0 < (t.d:ℝ) := by exact_mod_cast h.d.1
lemma Valid.ep (h : t.Valid X A ρ Z k) : 0 < (t.e:ℝ) := by exact_mod_cast h.e.1

lemma Valid.Ep (h : t.Valid X A ρ Z k) : 0 < t.E := Nat.pos_of_dvd_of_pos h.E h.e.1

lemma Valid.left_pos (h : t.Valid X A ρ Z k) : 0 < (t.E₁:ℝ) := by
  exact_mod_cast Nat.pos_of_dvd_of_pos (dvd_mul_right t.E₁ t.E₂) h.Ep

lemma Valid.right_pos (h : t.Valid X A ρ Z k) : 0 < (t.E₂:ℝ) := by
  exact_mod_cast Nat.pos_of_dvd_of_pos (dvd_mul_left t.E₂ t.E₁) h.Ep

lemma Valid.d₀pos (h : t.Valid X A ρ Z k) : 0 < t.d₀ :=
  Nat.mul_pos h.d.1 (Nat.div_pos (Nat.le_of_dvd h.e.1 h.E) h.Ep)

lemma Valid.factor (h : t.Valid X A ρ Z k) : (t.d₀:ℝ)*t.E₁*t.E₂ = t.d*t.e := by
  rw [mul_assoc,← Nat.cast_mul,← Nat.cast_mul]
  have he : t.d₀*(t.E₁*t.E₂) = t.d*t.e := by rw [d₀,mul_assoc, ← Stage.E.eq_def, Nat.div_mul_cancel h.E]
  rw [he,Nat.cast_mul]

lemma Valid.bp (h : t.Valid X A ρ Z k) : 0 < t.B := by linarith [h.B]
lemma Valid.up (h : t.Valid X A ρ Z k) : 0 < t.U := div_pos h.mp h.ep
lemma Valid.hp (h : t.Valid X A ρ Z k) : 0 < t.H := div_pos h.vp h.jp
lemma Valid.qp (h : t.Valid X A ρ Z k) : 0 < t.Q :=
  div_pos (pow_pos h.vp _) (by exact_mod_cast h.Ep)

lemma Valid.cp (h : t.Valid X A ρ Z k) : 0 < t.C :=
  div_pos (mul_pos h.pp (pow_pos h.vp _)) (mul_pos h.dp h.ep)

lemma Valid.sp (h : t.Valid X A ρ Z k) : 0 < t.s :=
  Real.sqrt_pos.mpr (mul_pos h.up h.bp)

lemma Valid.rp (h : t.Valid X A ρ Z k) : 0 < t.r := div_pos h.cp h.sp
lemma Valid.yp (h : t.Valid X A ρ Z k) : 0 < t.Y := pow_pos h.rp _
lemma Valid.np (h : t.Valid X A ρ Z k) : 0 < t.N := div_pos (mul_pos h.up h.bp) h.hp

lemma Valid.scale (h : t.Valid X A ρ Z k) : t.s^2 = t.U*t.B :=
  Real.sq_sqrt (mul_pos h.up h.bp).le

lemma Valid.balance (h : t.Valid X A ρ Z k) : t.r*t.s = t.C := div_mul_cancel₀ _ h.sp.ne'

lemma Valid.length (h : t.Valid X A ρ Z k) : 1/2 ≤ t.U :=
  (le_div_iff₀ h.ep).mpr (by linarith [h.e.2])

lemma Valid.height (h : t.Valid X A ρ Z k) : 8 ≤ t.H := (le_div_iff₀ h.jp).mpr h.J.2

lemma Valid.ratio (h : t.Valid X A ρ Z k) : t.B*t.d₀*t.E₁*t.E₂ = t.J*t.V := by
  rw [mul_assoc, mul_assoc,← mul_assoc (t.d₀:ℝ),h.factor,Stage.B,
    div_mul_cancel₀ _ (mul_pos h.dp h.ep).ne']

lemma GoodPair.left_pos (h : t.GoodPair ρ Z q) (hv : 0 < t.V) : 0 < q.1 := by
  by_contra! hn
  have := h.left.1
  simp only [show q.1 = 0 by omega,Nat.cast_zero,zero_mul] at this
  exact hv.not_ge this

lemma GoodPair.right_pos (h : t.GoodPair ρ Z q) (hv : 0 < t.V) : 0 < q.2 := by
  by_contra! hn
  have := h.right.1
  simp only [show q.2 = 0 by omega,Nat.cast_zero,zero_mul] at this
  exact hv.not_ge this

lemma GoodPair.coprime (h : t.GoodPair ρ Z q) : q.1.Coprime q.2 :=
  (Nat.squarefree_mul_iff.mp h.square).1

lemma GoodPair.unit₁ (h : t.GoodPair ρ Z q) : t.d₀.Coprime q.1 :=
  h.unit.of_dvd_right (dvd_mul_right _ _)

lemma GoodPair.unit₂ (h : t.GoodPair ρ Z q) : t.d₀.Coprime q.2 :=
  h.unit.of_dvd_right (dvd_mul_left _ _)

lemma GoodPair.scale (h : t.GoodPair ρ Z q) (ht : t.Valid X A ρ Z k) :
    t.Q ≤ (q.1:ℝ)*q.2 ∧ (q.1:ℝ)*q.2 ≤ 4*t.Q := by
  have hv := ht.vp
  have hb : 0 < (t.E:ℝ) := by exact_mod_cast ht.Ep
  rw [Q,← mul_div_assoc,div_le_iff₀ hb,le_div_iff₀ hb,E,Nat.cast_mul]
  have he : (q.1:ℝ)*q.2*(t.E₁*t.E₂) = ((q.1:ℝ)*t.E₁)*(q.2*t.E₂) := by ring
  rw [he]
  exact ⟨(sq t.V).le.trans (mul_le_mul h.left.1 h.right.1 hv.le (by positivity)),
    (mul_le_mul h.left.2 h.right.2 (by positivity) (by positivity)).trans_eq (by ring)⟩

lemma Valid.pair_count (h : t.Valid X A ρ Z k) : (t.pairs.card:ℝ) ≤ 4*t.Q := by
  let L₁ := 2*t.V/t.E₁
  let L₂ := 2*t.V/t.E₂
  have hv := h.vp
  have h₁ := h.left_pos
  have h₂ := h.right_pos
  have hd : t.pairs ⊆ Icc 1 ⌊L₁⌋₊ ×ˢ Icc 1 ⌊L₂⌋₊ := by
    intro q hq
    have hh := h.pair _ hq
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hh.left_pos hv,
      Nat.le_floor ((le_div_iff₀ h₁).mpr hh.left.2)⟩,
      mem_Icc.mpr ⟨hh.right_pos hv,Nat.le_floor ((le_div_iff₀ h₂).mpr hh.right.2)⟩⟩
  apply (Nat.cast_le.mpr (card_le_card hd)).trans
  simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul]
  unfold L₁ L₂
  apply (mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
    (by positivity) (by positivity)).trans
  simp only [Q,Stage.E,Nat.cast_mul]
  exact le_of_eq (by ring)


lemma Valid.ue (h : t.Valid X A ρ Z k) : t.U ≤ X :=
  (div_le_self h.mp.le (by exact_mod_cast h.e.1 : 1 ≤ (t.e:ℝ))).trans h.M.2.1

lemma Valid.je (h : t.Valid X A ρ Z k) : t.J ≤ X := by linarith [h.J.2,h.V.2,h.jp]
lemma Valid.he (h : t.Valid X A ρ Z k) : t.H ≤ X :=
  (div_le_self h.vp.le h.J.1).trans h.V.2

lemma Valid.be (h : t.Valid X A ρ Z k) : t.B ≤ X^2 := by
  have hv := h.vp
  have hj := h.jp
  exact (div_le_self (mul_pos hj hv).le (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast h.d.1 : 1 ≤ (t.d:ℝ)) (by exact_mod_cast h.e.1 : 1 ≤ (t.e:ℝ)))).trans
    ((mul_le_mul h.je h.V.2 hv.le (hj.le.trans h.je)).trans_eq (sq X).symm)

lemma Valid.se (h : t.Valid X A ρ Z k) : 1/4 ≤ t.s ∧ t.s ≤ X^2 := by
  have hh := h.scale
  have hu := h.up
  have hb := h.bp
  have hx := h.J.1.trans h.je
  have he := (mul_le_mul h.ue h.be hb.le (hu.le.trans h.ue))
  have hh' := mul_le_mul h.length h.B (by norm_num) (hu.le)
  constructor
  · nlinarith [h.sp]
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [hh]
  exact he.trans (by rw [← pow_succ',← pow_mul];gcongr;norm_num)

lemma Valid.ve (h : t.Valid X A ρ Z k) : 1 ≤ (t.E₁:ℝ) ∧ 1 ≤ (t.E₂:ℝ) := by
  have h₁ : (0:ℕ) < t.E₁ := by exact_mod_cast h.left_pos
  have h₂ : (0:ℕ) < t.E₂ := by exact_mod_cast h.right_pos
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

lemma GoodPair.qmax (h : t.GoodPair ρ Z q) (ht : t.Valid X A ρ Z k) :
    (q.1:ℝ) ≤ 2*X ∧ (q.2:ℝ) ≤ 2*X := by
  exact ⟨(le_mul_of_one_le_right (by positivity) ht.ve.1).trans
    (h.left.2.trans (by linarith [ht.V.2])),
    (le_mul_of_one_le_right (by positivity) ht.ve.2).trans
    (h.right.2.trans (by linarith [ht.V.2]))⟩

def τ (t : Stage) (q : Duo) := (q.2:ℝ)*t.E₂/(q.1*t.E₁)
def ν (t : Stage) (q : Duo) := t.V/(q.1*t.E₁)

lemma GoodPair.box (h : t.GoodPair ρ Z q) (ht : t.Valid X A ρ Z k)
    (he : (t.E₁:ℝ) ≤ 2*t.J) : RowBox t.T₁ (t.τ q) (t.ν q) := by
  have hh : (0:ℝ) < q.1 * t.E₁ := ht.vp.trans_le h.left.1
  refine ⟨(le_div_iff₀ ht.left_pos).mpr (by linarith),?_,
    (le_div_iff₀ hh).mpr (by linarith [h.left.2]),(div_le_one hh).mpr h.left.1⟩
  rw [τ,abs_of_nonneg (by positivity),div_le_iff₀ hh]
  linarith [h.right.2,h.left.1]

lemma GoodPair.freq (h : t.GoodPair ρ Z q) (ht : t.Valid X A ρ Z k) :
    t.H ≤ q.1/t.T₁ ∧ q.1/t.T₁ ≤ 2*t.H := by
  have he := ht.left_pos
  have hj := ht.jp
  rw [T₁,H,div_div_eq_mul_div,← mul_div_assoc,div_le_div_iff_of_pos_right hj,
    div_le_div_iff_of_pos_right hj]
  exact h.left


lemma GoodPair.primitive (h : t.GoodPair ρ Z q) (ht : t.Valid X A ρ Z k)
    {W : ℝ} (hw : 0 ≤ W) (hz : 2*W ≤ Z) {n : ℤ}
    (hn : n ∈ retain q.1 t.T₁ W) (hne : n ≠ 0) :
    n.natAbs.Coprime q.1 := by
  apply Nat.coprime_of_dvd
  intro p hp hd hp'
  have h₁ := (h.rough p hp (dvd_mul_of_dvd_left hp' _)).2
  have h₂ : (p:ℝ) ≤ |(n:ℝ)| := by
    have he := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd
    exact_mod_cast (show (p:ℤ) ≤ |n| by rw [← Int.natCast_natAbs];exact_mod_cast he)
  have h₃ := mul_le_mul_of_nonneg_right (h.freq ht).2 hw
  have h₄ := mul_le_mul_of_nonneg_right hz ht.hp.le
  exact (not_lt_of_ge (by linarith [(mem_filter.mp hn).2] : (p:ℝ) ≤ Z*t.H)) h₁

lemma GoodPair.large (h : t.GoodPair ρ Z q) (ht : t.Valid X A ρ Z k)
    {d : ℕ} (hd : d ∣ q.1*q.2) (hn : d ≠ 1) : ρ ≤ d := by
  obtain ⟨p,hp,he⟩ := Nat.exists_prime_and_dvd hn
  exact (h.rough p hp (dvd_trans he hd)).1.trans
    (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd
      (Nat.mul_pos (h.left_pos ht.vp) (h.right_pos ht.vp))) he)

lemma GoodPair.front_size (h : t.GoodPair ρ Z q) (ht : t.Valid X A ρ Z k) :
    1/(2*t.H) ≤ t.T₁/(q.1:ℝ) ∧ t.T₁/(q.1:ℝ) ≤ 1/t.H := by
  have hp : (0:ℝ) < q.1 := by exact_mod_cast h.left_pos ht.vp
  have ht' : 0 < t.T₁ := div_pos ht.jp ht.left_pos
  have hm := ht.hp
  rw [one_div,one_div,← inv_div,inv_le_inv₀ (by positivity) (by positivity),
    inv_le_inv₀ (by positivity) (by positivity)]
  exact ⟨(h.freq ht).2,(h.freq ht).1⟩
end Stage

end
end AdjacentPair.Projective

end FileOrbitStageScale

section FileOrbitRack

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open Long

structure Rack where
  q : ℕ
  d : ℕ
  c : ℕ
  z : ℕ
  B : ℝ
  U : ℝ
  P : ℝ
  J : ℝ
  H : ℝ
  rows : Finset ℕ
  amp : ℕ → ℂ
  tones : Finset ℤ
  arg : ℤ → ℝ

abbrev RackIndex := ℕ × ℕ × ℤ

namespace Rack

variable (v : Rack)

def K := v.U*v.P/v.J^2
def r := Real.sqrt v.K
def s := Real.sqrt (v.U*v.B)
def eta (m : ℕ) := m*v.J/v.U
def ratio (b m : ℕ) := ((b*m:ℕ):ℝ)/v.U

def divis := (Icc 1 ⌊2*v.J⌋₊).filter fun b : ℕ => v.J ≤ b ∧ (b:ℝ) < 2*v.J ∧ b.Coprime v.q
def parts (h : ℕ) := (Icc 1 ⌊2*v.U/v.J⌋₊).filter fun m : ℕ =>
  v.U/(2*v.J) ≤ m ∧ v.c*h ∣ m
def available := v.divis ×ˢ v.parts 1 ×ˢ v.tones

def permitted (D : ℕ) (p : RackIndex) :=
  p.1*p.2.1 ∈ v.rows ∧ (p.2.1/v.c).Coprime D

def active (D : ℕ) := v.available.filter (v.permitted D)

def datum (b m : ℕ) := if b*m ∈ v.rows then v.amp (b*m) else 0

structure Good (v : Rack) (X W : ℝ) : Prop where
  wide : 1 ≤ W ∧ W ≤ X
  big : 100 ≤ X
  qpos : 0 < v.q ∧ (v.q:ℝ) ≤ 2*X
  dunit : v.d.Coprime v.q
  zunit : v.z.Coprime v.q
  cpos : 0 < v.c
  width : 1/8 ≤ v.B ∧ v.B ≤ X^2
  length : 1/2 ≤ v.U ∧ v.U ≤ X
  block : 1 ≤ v.J ∧ v.J ≤ 2*v.U
  height : 1 ≤ v.H ∧ v.H ≤ X
  load : (v.tones.card:ℝ) ≤ 3*v.H*W
  rows : ∀ m ∈ v.rows, v.U ≤ m ∧ (m:ℝ) ≤ 2*v.U ∧ ‖v.amp m‖ ≤ 1
  tones : ∀ k ∈ v.tones, k.natAbs.Coprime v.q ∧ |(k:ℝ)| ≤ v.H*W ∧ |v.arg k| ≤ W

structure Cusp (v : Rack) (S D : ℕ) : Prop where
  level : D ∣ S
  hits : S ∣ D*(v.q*v.c)
  unit : D.Coprime (v.q*v.c)
  positive : 0 < D
  lower : v.P ≤ (v.q:ℝ)^2*D/v.B
  upper : (v.q:ℝ)^2*D/v.B ≤ 2*v.P
  price : 0 < v.P

variable {v} {X W : ℝ} {S D h b m : ℕ} {i : ℤ} {p : RackIndex}

lemma Good.q (g : v.Good X W) : 0 < v.q := g.qpos.1
lemma Good.wp (g : v.Good X W) : 0 < W := zero_lt_one.trans_le g.wide.1
lemma Good.up (g : v.Good X W) : 0 < v.U := by linarith [g.length.1]
lemma Good.jp (g : v.Good X W) : 0 < v.J := by linarith [g.block.1]
lemma Good.bp (g : v.Good X W) : 0 < v.B := by linarith [g.width.1]
lemma Good.hp (g : v.Good X W) : 0 < v.H := zero_lt_one.trans_le g.height.1
lemma Good.sp (g : v.Good X W) : 0 < v.s := Real.sqrt_pos.mpr (mul_pos g.up g.bp)

lemma Good.kp (g : v.Good X W) (hz : 0 < v.P) : 0 < v.K :=
  div_pos (mul_pos g.up hz) (pow_pos g.jp _)

lemma Good.rp (g : v.Good X W) (hz : 0 < v.P) : 0 < v.r :=
  Real.sqrt_pos.mpr (g.kp hz)

lemma Good.rr (g : v.Good X W) (hz : 0 < v.P) : v.r^2 = v.K :=
  Real.sq_sqrt (g.kp hz).le

lemma Good.ss (g : v.Good X W) : v.s^2 = v.U*v.B :=
  Real.sq_sqrt (mul_pos g.up g.bp).le


lemma Good.divis_spec (g : v.Good X W) (hb : b ∈ v.divis) :
    v.J ≤ b ∧ (b:ℝ) ≤ 2*v.J ∧ b.Coprime v.q := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hb
  exact ⟨h₂,(Nat.le_floor_iff (by linarith [g.jp])).mp (mem_Icc.mp h₁).2,h₃.2⟩

lemma Good.parts_spec (g : v.Good X W) (hm : m ∈ v.parts h) :
    v.U/(2*v.J) ≤ m ∧ (m:ℝ) ≤ 2*v.U/v.J ∧ v.c*h ∣ m := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hm
  have hu := g.up
  have hj := g.jp
  exact ⟨h₂,(Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp h₁).2,h₃⟩

lemma pos_parts (hm : m ∈ v.parts h) : 0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1

lemma pos_divis (hb : b ∈ v.divis) : 0 < b := (mem_Icc.mp (mem_filter.mp hb).1).1

lemma mem_active : p ∈ v.active D ↔ p.1 ∈ v.divis ∧ p.2.1 ∈ v.parts 1 ∧
    p.2.2 ∈ v.tones ∧ p.1*p.2.1 ∈ v.rows ∧ (p.2.1/v.c).Coprime D := by
  simp only [active,mem_filter,available,mem_product,permitted,and_assoc]

lemma Good.ratio (g : v.Good X W) (h : b*m ∈ v.rows) :
    1 ≤ v.ratio b m ∧ v.ratio b m ≤ 2 :=
  ⟨(one_le_div g.up).mpr (g.rows _ h).1,(div_le_iff₀ g.up).mpr (g.rows _ h).2.1⟩

lemma Good.eta (g : v.Good X W) (hm : m ∈ v.parts h) :
    1/2 ≤ v.eta m ∧ v.eta m ≤ 2 := by
  obtain ⟨h₁,h₂,_⟩ := g.parts_spec hm
  have hj := g.jp
  rw [Rack.eta,le_div_iff₀ g.up,div_le_iff₀ g.up]
  rw [div_le_iff₀ (by positivity)] at h₁
  exact ⟨by linarith,(le_div_iff₀ hj).mp h₂⟩

lemma Good.datum_bound (g : v.Good X W) (b m : ℕ) : ‖v.datum b m‖ ≤ 1 := by
  rw [datum]
  split
  next h => exact (g.rows _ h).2.2
  simp

lemma parts_one (hm : m ∈ v.parts 1) : v.c ∣ m := by
  simpa only [mul_one] using (mem_filter.mp hm).2.2

lemma parts_dvd (hv : 0 < v.c) :
    m ∈ v.parts h ↔ m ∈ v.parts 1 ∧ h ∣ m/v.c := by
  simp only [parts,mem_filter,mul_one]
  constructor
  · rintro ⟨hu,hm,hd⟩
    have hc : v.c ∣ m := dvd_trans (dvd_mul_right _ _) hd
    refine ⟨⟨hu,hm,hc⟩,?_⟩
    apply (Nat.mul_dvd_mul_iff_left hv).mp
    rwa [Nat.mul_div_cancel' hc]
  rintro ⟨⟨hu,hm,hc⟩,hd⟩
  exact ⟨hu,hm,by simpa only [Nat.mul_div_cancel' hc] using Nat.mul_dvd_mul_left v.c hd⟩

lemma Good.divis_card (g : v.Good X W) : (v.divis.card:ℝ) ≤ 2*v.J := by
  have hj := g.jp
  unfold Rack.divis
  apply (Nat.cast_le.mpr (card_filter_le _ _)).trans
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le (by positivity)

lemma Good.parts_card (g : v.Good X W) (h : ℕ) :
    ((v.parts h).card:ℝ) ≤ 2*v.U/v.J := by
  have hj := g.jp
  have hu := g.up
  unfold Rack.parts
  apply (Nat.cast_le.mpr (card_filter_le _ _)).trans
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le (by positivity)

lemma Good.available_card (g : v.Good X W) :
    (v.available.card:ℝ) ≤ 12*v.U*v.H*W := by
  have hj := g.jp
  have hu := g.up
  have ht := g.hp
  have hw := g.wp
  rw [available,card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  apply (mul_le_mul g.divis_card
    (mul_le_mul (g.parts_card 1) g.load (by positivity) (by positivity))
    (by positivity) (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

lemma Good.active_card (g : v.Good X W) (D : ℕ) :
    ((v.active D).card:ℝ) ≤ 12*v.U*v.H*W := by
  have he : v.active D ⊆ v.available := filter_subset _ _
  exact (Nat.cast_le.mpr (card_le_card he)).trans g.available_card

lemma Cusp.at_part (hz : v.Cusp S D) (hm : m ∈ v.parts 1)
    (h : (m/v.c).Coprime D) : S ∣ D*(v.q*m) ∧ D.Coprime (v.q*m) := by
  have hc := parts_one hm
  refine ⟨dvd_trans hz.hits (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ hc)),?_⟩
  have he := hz.unit.mul_right h.symm
  rwa [mul_assoc,Nat.mul_div_cancel' hc] at he

lemma Cusp.denominator (hz : v.Cusp S D) (g : v.Good X W)
    (hp : p ∈ v.active D) :
    S ∣ D*(v.q*p.2.1) ∧ D.Coprime (v.q*p.2.1) ∧
      lengthAt D (v.q*p.2.1) ≠ 0 := by
  obtain ⟨_,hm,_,_,hc⟩ := mem_active.mp hp
  have hh := hz.at_part hm hc
  exact ⟨hh.1,hh.2,(lengthAt_pos hz.positive.ne' (Nat.mul_pos g.q (pos_parts hm)).ne').ne'⟩

end Rack

end
end AdjacentPair.Projective

end FileOrbitRack

section FileOrbitRackGeometry

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open Long

namespace Rack

variable {v : Rack} {X W : ℝ} {S D h b m : ℕ} {i : ℤ} {p : RackIndex}


def dilation (v : Rack) (D : ℕ) :=
  (lengthAt D v.q * v.U) / (v.J*v.r*v.s)

def span (W : ℝ) := chartRadius W 4

def paper (v : Rack) (D : ℕ) (F : Spread) (W j : ℝ) : Sheet :=
  ⟨F,v.B,W,span W,j,v.dilation D⟩

def plane (v : Rack) (g : Rule) (n : ℕ) (W W' j : ℝ) : Loom :=
  ⟨g,n,v.r,span W,W',j⟩

lemma span_eq (W : ℝ) : span W = 800000*W := by unfold span chartRadius;ring

lemma span_large (hw : 1 ≤ W) : 16 ≤ span W := by rw [span_eq];linarith

lemma Cusp.dilation_sq (hz : v.Cusp S D) (g : v.Good X W) :
    v.dilation D ^ 2 = (v.q:ℝ)^2 * D / v.B / v.P := by
  have h₀ := g.up
  have h₁ := g.jp
  have h₂ := g.bp
  have h₃ := hz.price
  simp only [dilation,lengthAt,div_pow,mul_pow,g.rr hz.price,g.ss,
    Real.sq_sqrt (Nat.cast_nonneg D),K]
  field_simp

lemma Cusp.dilation_range (hz : v.Cusp S D) (g : v.Good X W) :
    1 ≤ v.dilation D ∧ v.dilation D ≤ 2 := by
  have hd : 0 ≤ v.dilation D := by
    have h₁ := g.up
    have h₂ := g.jp
    have h₃ := g.rp hz.price
    have h₄ := g.sp
    unfold dilation lengthAt
    positivity
  have he := hz.dilation_sq g
  have ha := (one_le_div hz.price).mpr hz.lower
  have hb := (div_le_iff₀ hz.price).mpr hz.upper
  constructor <;> nlinarith

lemma Cusp.location (hz : v.Cusp S D) (g : v.Good X W) (m : ℕ) :
    lengthAt D (v.q*m) / (v.r*v.s) = v.dilation D * v.eta m := by
  have h₀ := g.up
  have h₁ := g.jp
  have h₂ := g.rp hz.price
  have h₃ := g.sp
  rw [dilation,eta,lengthAt,lengthAt,Nat.cast_mul]
  field_simp

lemma Cusp.frame (hz : v.Cusp S D) (g : v.Good X W) (hm : m ∈ v.parts 1) :
    FrameSize 4 (v.dilation D*v.eta m) := by
  obtain ⟨h₁,h₂⟩ := hz.dilation_range g
  obtain ⟨h₃,h₄⟩ := g.eta hm
  have he := mul_le_mul h₁ h₃ (by norm_num) (by linarith)
  have he' := mul_le_mul h₂ h₄ (by linarith) (by norm_num)
  have hp : 0 ≤ v.dilation D*v.eta m := by linarith
  exact ⟨by norm_num,by rw [abs_of_nonneg hp];linarith,by rw [abs_of_nonneg hp];linarith⟩

variable {F : Spread} {j W' R A ε L : ℝ} {G : Rule} {n k : ℕ}

lemma Cusp.fits (hz : v.Cusp S D) (g : v.Good X W) (hf : CompactSpread F)
    (hj : |j| = 1) (hp : p ∈ v.active D) (G : Rule) (n : ℕ) (W' : ℝ) :
    (v.plane G n W W' j).Fits (v.paper D F W j)
      (v.arg p.2.2) (v.ratio p.1 p.2.1) (v.eta p.2.1) := by
  obtain ⟨_,hm,_,hb,_⟩ := mem_active.mp hp
  exact ⟨⟨hf,g.bp,g.wide.1,(g.ratio hb).1,hj,4,hz.frame g hm,le_rfl⟩,rfl,rfl⟩

lemma Cusp.sheet_size (hz : v.Cusp S D) (g : v.Good X W)
    (hj : |j| = 1) (hr : span W ≤ R) (F : Spread) :
    SheetSize (v.paper D F W j) R := by
  have hw := span_large g.wide.1
  have hh := hz.dilation_range g
  simp only [paper]
  refine ⟨by linarith,?_,?_,?_⟩
  · rwa [abs_of_pos (by linarith : 0 < span W)]
  · rw [hj];linarith
  · rw [abs_of_pos (by linarith : 0 < v.dilation D)];linarith

lemma Good.room (g : v.Good X W) (hp : p ∈ v.active D) (hr : span W ≤ R) :
    Room3 R (v.arg p.2.2) (v.ratio p.1 p.2.1) (v.eta p.2.1) := by
  obtain ⟨_,hm,hi,hb,_⟩ := mem_active.mp hp
  obtain ⟨hh,hh'⟩ := g.ratio hb
  obtain ⟨ht,ht'⟩ := g.eta hm
  have hw := span_large g.wide.1
  refine ⟨(g.tones _ hi).2.2.trans ?_,?_,?_⟩
  · rw [span_eq] at hr
    linarith [g.wp]
  · rw [abs_of_pos (zero_lt_one.trans_le hh)];linarith
  rw [abs_of_pos (by linarith : 0 < v.eta p.2.1)];linarith

lemma Good.fine (g : v.Good X W) (hz : 0 < v.P)
    (ha : Accurate G R A ε k L) (hr : span W + 1 ≤ R)
    (hw : 1 ≤ W') (hn : 2*(v.K * W') < n) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (j : ℝ) : (v.plane G n W W' j).Fine R A ε k L := by
  have hs := span_large g.wide.1
  refine ⟨ha,g.rp hz,by change 1 ≤ span W;linarith,hr,by linarith,hw,?_,hk,hL⟩
  change 2 * (v.r^2*W') < n
  rwa [g.rr hz]

lemma Good.high (g : v.Good X W) (hz : 0 < v.P) (hw : 1 ≤ W')
    (hi : i ∈ (v.plane G n W W' j).high) :
    i ≠ 0 ∧ |(i:ℝ)| ≤ v.K * W' := by
  obtain ⟨hne,hin⟩ := mem_erase.mp hi
  change i ∈ band (v.r^2*W') at hin
  rw [g.rr hz] at hin
  have hp := g.kp hz
  exact ⟨hne,(mem_band (by positivity)).mp hin⟩

end Rack

end
end AdjacentPair.Projective

end FileOrbitRackGeometry

section FileOrbitRemainder

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory

variable {f g F G : Signal} {r B N M : ℝ}

lemma SupportAt.magnitude (h : SupportAt f r B M) (x : Space) : ‖f x‖ ≤ M := by
  by_cases hx : f x = 0
  · rw [hx,norm_zero];exact h.amp
  exact (h.bound x hx).2.2.2.2.2

lemma SupportAt.factor (h : SupportAt f r B M) (z : ℂ) :
    SupportAt (z • f) r B (‖z‖*M) := by
  refine ⟨h.scale,h.width,mul_nonneg (norm_nonneg _) h.amp,h.meas.const_smul _,?_⟩
  intro x hx
  rw [Pi.smul_apply,smul_eq_mul] at hx ⊢
  obtain ⟨ha,hb,h₁,h₂,h₃,ht⟩ := h.bound x (right_ne_zero_of_mul hx)
  exact ⟨ha,hb,h₁,h₂,h₃,by rw [norm_mul]; exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)⟩

lemma SupportAt.plus (h : SupportAt f r B M) (k : SupportAt g r B N) :
    SupportAt (f+g) r B (M+N) := by
  refine ⟨h.scale,h.width,add_nonneg h.amp k.amp,h.meas.add k.meas,?_⟩
  intro x hx
  have hb := (norm_add_le (f x) (g x)).trans (add_le_add (h.magnitude x) (k.magnitude x))
  by_cases hf : f x = 0
  · rw [Pi.add_apply,hf,zero_add] at hx
    obtain ⟨ha,hd,h₁,h₂,h₃,_⟩ := k.bound x hx
    exact ⟨ha,hd,h₁,h₂,h₃,hb⟩
  obtain ⟨ha,hd,h₁,h₂,h₃,_⟩ := h.bound x hf
  exact ⟨ha,hd,h₁,h₂,h₃,hb⟩

lemma support_zero (hr : 0 < r) (hb : 1 ≤ B) : SupportAt 0 r B 0 :=
  ⟨hr,hb,le_rfl,measurable_const, fun _ h => (h rfl).elim⟩

lemma support_sum {β : Type*} (s : Finset β) {φ : β → Signal} {a : β → ℝ}
    (hr : 0 < r) (hb : 1 ≤ B) (h : ∀ i ∈ s, SupportAt (φ i) r B (a i)) :
    SupportAt (∑ i ∈ s, φ i) r B (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact support_zero hr hb
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).plus (ih (fun j hj => h j (mem_insert_of_mem hj)))

structure ApproxFold (f g : Signal) (r B M : ℝ) : Prop where
  left : Seed f
  right : Seed g
  error : SupportAt (period f - period g) r B M

lemma ApproxFold.up (h : ApproxFold f g r B M) (he : M ≤ N) :
    ApproxFold f g r B N := ⟨h.left,h.right,h.error.raise he⟩

lemma ApproxFold.change (h : ApproxFold f g r B M) (hF : Seed F) (hG : Seed G)
    (he : period F = period f) (he' : period G = period g) :
    ApproxFold F G r B M :=
  ⟨hF,hG,by rw [he,he'];exact h.error⟩

lemma ApproxFold.smul (h : ApproxFold f g r B M) (z : ℂ) :
    ApproxFold (z • f) (z • g) r B (‖z‖ * M) := by
  refine ⟨h.left.smul _,h.right.smul _,?_⟩
  have he : period (z • f) - period (z • g) = z • (period f-period g) := by
    funext x
    simp only [period_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub]
  rw [he]
  exact h.error.factor z

lemma ApproxFold.sum {β : Type*} (s : Finset β) {φ ψ : β → Signal} {a : β → ℝ}
    (hr : 0 < r) (hb : 1 ≤ B) (h : ∀ i ∈ s, ApproxFold (φ i) (ψ i) r B (a i)) :
    ApproxFold (∑ i ∈ s, φ i) (∑ i ∈ s, ψ i) r B (∑ i ∈ s, a i) := by
  have hl := fun i hi => (h i hi).left
  have hh := fun i hi => (h i hi).right
  refine ⟨seed_sum _ hl,seed_sum _ hh,?_⟩
  have he : period (∑ i ∈ s, φ i) - period (∑ i ∈ s, ψ i) =
      ∑ i ∈ s, (period (φ i) - period (ψ i)) := by
    funext x
    rw [Pi.sub_apply,period_finset _ hl,period_finset _ hh,← sum_sub_distrib,Finset.sum_apply]
    rfl
  rw [he]
  exact support_sum s hr hb (fun i hi => (h i hi).error)

lemma ApproxFold.sum_le {β : Type*} (s : Finset β) {φ ψ : β → Signal}
    (hr : 0 < r) (hb : 1 ≤ B) (h : ∀ i ∈ s, ApproxFold (φ i) (ψ i) r B M) :
    ApproxFold (∑ i ∈ s, φ i) (∑ i ∈ s, ψ i) r B (s.card*M) := by
  simpa only [sum_const,nsmul_eq_mul] using
    (ApproxFold.sum s (a := fun _ => M) hr hb h)

theorem ApproxFold.realize (h : ApproxFold f g r B M) :
    ∃ e : Signal, SupportAt e r B M ∧ Narrow e ∧ ∀ S, fold S f = fold S (g+e) := by
  refine ⟨_,h.error.trimmed,trim_narrow _,fun S => ?_⟩
  have he := h.error.trimmed.seed (trim_narrow _)
  apply fold_by_period _ h.left (h.right.add he)
  rw [period_add h.right he,h.error.period (periodic_sub (period_periodic _) (period_periodic _))]
  exact (add_sub_cancel _ _).symm

lemma ApproxFold.compare {S : ℕ} (h : ApproxFold f g r B M) (hF : Seed F)
    (hle : ∀ e : Signal, SupportAt e r B M → Narrow e → |form (tag S) F e| ≤ N) :
    |form (tag S) F f - form (tag S) F g| ≤ N := by
  obtain ⟨e,he,ht,heq⟩ := h.realize
  rw [form_right (heq S),form_add_right h.right (he.seed ht) hF,add_sub_cancel_left]
  exact hle _ he ht

lemma pane_smul (j : ℝ) (z : ℂ) (f : Signal) :
    pane j (z • f) = z • pane j f := by
  funext x
  simp only [pane_apply,Pi.smul_apply,smul_eq_mul]
  split <;> simp [mul_add]

end
end AdjacentPair.Projective

end FileOrbitRemainder

section FileOrbitRackSwitch

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open Long

namespace Rack

variable {v : Rack} {X W : ℝ} {S D h b m : ℕ} {i : ℤ} {p : RackIndex}


variable {F : Spread} {G : Rule} {A R ε L W' j : ℝ} {n k : ℕ} {Y : Node}

def lens (v : Rack) (F : Spread) (W : ℝ) (p : RackIndex) :=
  beam F v.s v.B W (v.arg p.2.2) (v.ratio p.1 p.2.1) 0

def initial (v : Rack) (F : Spread) (W : ℝ) (D : ℕ) (p : RackIndex) :=
  spreadGroup v.q (p.1*p.2.1) p.1 (shiftAt v.q (D*v.z) v.d p.2.2) (v.lens F W p)

def after (v : Rack) (F : Spread) (W : ℝ) (D : ℕ) (p : RackIndex) :=
  swungGroup v.q p.2.1 (p.2.2*v.d) (p.1*(v.z:ℤ)) D (v.lens F W p)

def entrySum (v : Rack) (F : Spread) (W : ℝ) (D : ℕ) :=
  ∑ p ∈ v.active D, v.amp (p.1*p.2.1) • v.initial F W D p

def exitSum (v : Rack) (F : Spread) (W : ℝ) (D : ℕ) :=
  ∑ p ∈ v.active D, v.amp (p.1*p.2.1) • v.after F W D p

lemma Good.lens_seed (g : v.Good X W) (hf : CompactSpread F) (hp : p ∈ v.active D) :
    Seed (v.lens F W p) :=
  hf.beam_seed g.sp g.bp g.wp (g.ratio (mem_active.mp hp).2.2.2.1).1 _ _

lemma Good.initial_seed (g : v.Good X W) (hf : CompactSpread F) (hp : p ∈ v.active D) :
    Seed (v.initial F W D p) :=
  (g.lens_seed hf hp).spread_group _ _ _ _

lemma Good.after_seed (g : v.Good X W) (hf : CompactSpread F) (hp : p ∈ v.active D) :
    Seed (v.after F W D p) :=
  ((g.lens_seed hf hp).pull _).shifted_group _ _ _ _

lemma Good.entry_seed (g : v.Good X W) (hf : CompactSpread F) (D : ℕ) :
    Seed (v.entrySum F W D) :=
  seed_sum _ fun _ hp => (g.initial_seed hf hp).smul _

lemma Good.exit_seed (g : v.Good X W) (hf : CompactSpread F) (D : ℕ) :
    Seed (v.exitSum F W D) :=
  seed_sum _ fun _ hp => (g.after_seed hf hp).smul _

lemma Cusp.rebase (hz : v.Cusp S D) (g : v.Good X W) (hf : CompactSpread F)
    (hw : Pivot D S Y) (hp : p ∈ v.active D) :
    fold S (pull Y (v.initial F W D p)) = fold S (v.after F W D p) := by
  have : NeZero v.q := ⟨g.q.ne'⟩
  obtain ⟨hb,hm,_,_,hc⟩ := mem_active.mp hp
  obtain ⟨hl,hu⟩ := hz.at_part hm hc
  have hv : (D*v.z).Coprime v.q :=
    (hz.unit.of_dvd_right (dvd_mul_right _ _)).mul_left g.zunit
  have he : p.1*p.2.1/p.1 = p.2.1 := Nat.mul_div_cancel_left _ (pos_divis hb)
  have hn : denomin v.q (p.1*p.2.1) p.1 = v.q*p.2.1 := by rw [denomin,he]
  rw [initial,hw.switch (q := v.q) (m := p.1*p.2.1) (b := p.1) (z := v.z)
    hz.level (by rwa [hn]) hz.positive.ne'
      (by rw [hn];exact (Nat.mul_pos g.q (pos_parts hm)).ne') (by rwa [hn])
    hv rfl (g.lens_seed hf hp),he]
  rfl

theorem Cusp.rebase_sum (hz : v.Cusp S D) (g : v.Good X W) (hf : CompactSpread F)
    (hw : Pivot D S Y) :
    fold S (pull Y (v.entrySum F W D)) = fold S (v.exitSum F W D) := by
  rw [entrySum,pull_sum,exitSum]
  have h₁ (p) (hp : p ∈ v.active D) :
      Seed (pull Y (v.amp (p.1*p.2.1) • v.initial F W D p)) :=
    ((g.initial_seed hf hp).smul _).pull _
  have h₂ (p) (hp : p ∈ v.active D) :
      Seed (v.amp (p.1*p.2.1) • v.after F W D p) :=
    (g.after_seed hf hp).smul _
  rw [fold_sum _ _ _ h₁,fold_sum _ _ _ h₂]
  apply sum_congr rfl
  intro p hp
  rw [pull_smul,fold_smul,hz.rebase g hf hw hp,fold_smul]

def phaseVec (v : Rack) (l : Loom) (p : RackIndex) :=
  l.score (v.arg p.2.2) (v.ratio p.1 p.2.1) (v.eta p.2.1)
    v.q p.2.1 (p.2.2*v.d) (p.1*(v.z:ℤ))

def actual (v : Rack) (l : Loom) (D : ℕ) :=
  ∑ p ∈ v.active D, v.amp (p.1*p.2.1) • v.phaseVec l p

lemma Good.den_bound (g : v.Good X W) (hp : p ∈ v.active D) :
    ((v.q*p.2.1:ℕ):ℝ) ≤ 4*X^2 := by
  obtain ⟨_,hm,_⟩ := mem_active.mp hp
  have hx := g.big
  have hu := g.up
  have h₁ := (g.parts_spec hm).2.1.trans (div_le_self (by positivity) g.block.1)
  rw [Nat.cast_mul]
  apply (mul_le_mul g.qpos.2 (h₁.trans (by linarith [g.length.2] : 2*v.U ≤ 2*X))
      (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

lemma Cusp.approx_one (hz : v.Cusp S D) (g : v.Good X W) (hf : CompactSpread F)
    (hj : |j| = 1) (hp : p ∈ v.active D)
    (hl : (v.plane G n W W' j).Fine R A ε k L)
    (ht : FabricJet k (v.paper D F W j).surface (R+1) L) :
    ApproxFold (pane j (v.after F W D p))
      ((v.plane G n W W' j).model (v.paper D F W j) (v.phaseVec (v.plane G n W W' j) p))
      v.r R (4*X^2 * (v.plane G n W W' j).loss k A ε L) := by
  have hc := hz.fits g hf hj hp G n W'
  have hu : span W ≤ R := by
    have hh : span W + 1 ≤ R := hl.range
    linarith
  have he := hl.debris hc g.sp ht (g.room hp hu) (hz.denominator g hp).2.2
    (hz.location g p.2.1) (p.2.2*v.d) (p.1*(v.z:ℤ))
  exact ⟨(g.after_seed hf hp).pane j,hl.seed _ _,
    he.raise (mul_le_mul_of_nonneg_right (g.den_bound hp) hl.loss_nn)⟩

theorem Cusp.approx (hz : v.Cusp S D) (g : v.Good X W) (hf : CompactSpread F)
    (hj : |j| = 1) (hl : (v.plane G n W W' j).Fine R A ε k L)
    (ht : FabricJet k (v.paper D F W j).surface (R+1) L) :
    ApproxFold (pane j (v.exitSum F W D))
      ((v.plane G n W W' j).model (v.paper D F W j) (v.actual (v.plane G n W W' j) D))
      v.r R (12*v.U*v.H*W * (4*X^2 * (v.plane G n W W' j).loss k A ε L)) := by
  let l := v.plane G n W W' j
  let P := v.paper D F W j
  let M := 4*X^2 * l.loss k A ε L
  have hm : 0 ≤ M := mul_nonneg (by positivity) hl.loss_nn
  have he (p) (hp : p ∈ v.active D) :
      ApproxFold (v.amp (p.1*p.2.1) • pane j (v.after F W D p))
        (v.amp (p.1*p.2.1) • l.model P (v.phaseVec l p)) v.r R M := by
    have hn := (g.rows _ (mem_active.mp hp).2.2.2.1).2.2
    exact ((hz.approx_one g hf hj hp hl ht).smul _).up (mul_le_of_le_one_left hm hn)
  have hh := ApproxFold.sum_le _ (g.rp hz.price) hl.accurate.wide he
  simp only [exitSum,pane_sum,pane_smul,actual,Loom.model_sum,Loom.model_smul]
  exact hh.up (mul_le_mul_of_nonneg_right (g.active_card D) hm)

end Rack

end
end AdjacentPair.Projective

end FileOrbitRackSwitch

section FileOrbitMask

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open Long

namespace Rack

variable {v : Rack} {X W : ℝ} {S D h b m : ℕ} {i : ℤ} {p : RackIndex}


open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {l : Loom} {a : ThreadKey} {A R ε L : ℝ} {k : ℕ}

def allFor (v : Rack) (h : ℕ) := v.divis ×ˢ v.parts h ×ˢ v.tones

def common (v : Rack) (l : Loom) (h : ℕ) :=
  ∑ p ∈ v.allFor h, v.datum p.1 p.2.1 • v.phaseVec l p

def samples (v : Rack) (l : Loom) (a : ThreadKey) (b m : ℕ) (i : ℤ) :=
  l.rule.weight3 a.2.1 (v.arg i) (v.ratio b m) (v.eta m)

def scaled (v : Rack) (l : Loom) (A : ℝ) (a : ThreadKey) (b m : ℕ) (i : ℤ) :=
  (v.datum b m * v.samples l a b m i)/(A:ℂ)^3

lemma allFor_eq (hc : 0 < v.c) (h : ℕ) :
    v.allFor h = v.available.filter (fun p => h ∣ p.2.1/v.c) := by
  ext p
  simp only [allFor,available,mem_product,mem_filter,parts_dvd hc (h := h)]
  tauto

theorem actual_common (hc : 0 < v.c) (hd : 0 < D) (l : Loom) :
    v.actual l D = ∑ h ∈ D.divisors, (μ h:ℂ) • v.common l h := by
  have : NeZero D := ⟨hd.ne'⟩
  funext a i
  simp only [actual,active,common,allFor_eq hc,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    sum_filter,mul_sum]
  rw [sum_comm (s := D.divisors)]
  apply sum_congr rfl
  intro p _
  have he := Kl.coprime_sum D (p.2.1/v.c)
  calc
    _ = (if (p.2.1/v.c).Coprime D then (1:ℂ) else 0) *
        (v.datum p.1 p.2.1 * v.phaseVec l p a i) := by
      by_cases hb : p.1*p.2.1 ∈ v.rows <;> by_cases hu : (p.2.1/v.c).Coprime D <;>
        simp [permitted,datum,hb,hu]
    _ = _ := by
      rw [he,sum_mul]
      apply sum_congr rfl
      intro h _
      by_cases hh : h ∣ p.2.1/v.c <;> simp [hh]

lemma common_eq (v : Rack) (l : Loom) (h : ℕ) (a : ThreadKey) (i : ℤ) :
    v.common l h a i =
      ∑ b ∈ v.divis, ∑ m ∈ v.parts h, ∑ k ∈ v.tones,
        (v.datum b m * v.samples l a b m k) * dualSum v.q m (k*v.d) (b*v.z) i := by
  simp only [common,allFor,sum_product,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    phaseVec,Loom.score,samples,mul_assoc]

lemma common_scaled (v : Rack) (l : Loom) (h : ℕ) (a : ThreadKey)
    (ha : 1 ≤ A) (i : ℤ) :
    v.common l h a i = (A:ℂ)^3 *
      dualVector v.q v.d v.z v.divis (v.parts h) v.tones (v.scaled l A a) i := by
  have hA : (A:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le ha).ne'
  rw [common_eq]
  simp only [dualVector,scaled,mul_sum]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro k _
  field_simp

lemma samples_le (hl : l.Fine R A ε k L) (ha : a ∈ l.rule.thread)
    (v : Rack) (b m : ℕ) (i : ℤ) : ‖v.samples l a b m i‖ ≤ A^3 :=
  hl.accurate.bound3 (mem_product.mp (mem_product.mp ha).2).1 _ _ _

lemma Good.scaled_le (g : v.Good X W) (hl : l.Fine R A ε k L)
    (ha : a ∈ l.rule.thread) (b m : ℕ) (i : ℤ) : ‖v.scaled l A a b m i‖ ≤ 1 := by
  have hA := zero_lt_one.trans_le hl.accurate.large
  rw [scaled,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA,
    div_le_one (by positivity),norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (g.datum_bound _ _)).trans (samples_le hl ha _ _ _ _)

lemma Good.zero_one (g : v.Good X W) (hl : l.Fine R A ε k L)
    (ha : a ∈ l.rule.thread) (hp : p ∈ v.active D) :
    ‖v.amp (p.1*p.2.1) * v.phaseVec l p a 0‖ ≤ A^3*(2*v.U/v.J) := by
  obtain ⟨_,hm,hi,hb,_⟩ := mem_active.mp hp
  have hu : (p.2.2*(v.d:ℤ)).natAbs.Coprime v.q := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact (g.tones _ hi).1.mul_left g.dunit
  have h₁ := dual_sum_zero g.q (pos_parts hm) hu (p.1*v.z)
  have hA := hl.accurate.large
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (g.rows _ hb).2.2).trans
  rw [phaseVec,Loom.score,norm_mul]
  exact mul_le_mul (samples_le hl ha v p.1 p.2.1 p.2.2)
    (h₁.trans (g.parts_spec hm).2.1) (norm_nonneg _) (by positivity)

lemma Good.zero (g : v.Good X W) (hl : l.Fine R A ε k L)
    (ha : a ∈ l.rule.thread) (D : ℕ) :
    ‖v.actual l D a 0‖ ≤ 24*A^3*W*v.H*v.U^2/v.J := by
  simp only [actual,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ _ (fun p hp => g.zero_one hl ha hp)).trans
  rw [nsmul_eq_mul]
  have hA := hl.accurate.large
  have hu := g.up
  have hj := g.jp
  apply (mul_le_mul_of_nonneg_right (g.active_card D)
    (by positivity : 0 ≤ A^3*(2*v.U/v.J))).trans
  exact le_of_eq (by ring)

lemma common_energy (v : Rack) (l : Loom) (h : ℕ) {C : ℝ}
    (ha : 1 ≤ A) (he : ∀ a ∈ l.rule.thread, ∑ i ∈ l.high,
      ‖dualVector v.q v.d v.z v.divis (v.parts h) v.tones (v.scaled l A a) i‖^2 ≤ C) :
    l.Energy (v.common l h) (A^6 * C) := by
  have hA := zero_lt_one.trans_le ha
  intro a hh
  simp only [common_scaled v l h a ha,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hA,mul_pow,← pow_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_left (he _ hh) (by positivity)

end Rack

end
end AdjacentPair.Projective

end FileOrbitMask
