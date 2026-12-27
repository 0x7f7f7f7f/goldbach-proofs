import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Base

section
namespace RatIntervalCert

def SCALE : ℤ := 1000000000000000

theorem SCALE_pos : (0 : ℤ) < SCALE := by decide

def divFloor (a q : ℤ) : ℤ := a / q

def divCeil (a q : ℤ) : ℤ := -((-a) / q)

theorem divFloor_mul_le (a : ℤ) {q : ℤ} (hq : 0 < q) : divFloor a q * q ≤ a := by
  unfold divFloor
  have h1 := Int.mul_ediv_add_emod a q
  have h2 := Int.emod_nonneg a (ne_of_gt hq)
  nlinarith

theorem le_divCeil_mul (a : ℤ) {q : ℤ} (hq : 0 < q) : a ≤ divCeil a q * q := by
  unfold divCeil
  have h1 := Int.mul_ediv_add_emod (-a) q
  have h2 := Int.emod_nonneg (-a) (ne_of_gt hq)
  nlinarith

theorem divFloor_nonneg {a q : ℤ} (ha : 0 ≤ a) (hq : 0 < q) : 0 ≤ divFloor a q :=
  Int.ediv_nonneg ha (le_of_lt hq)

theorem divFloor_nonpos {a q : ℤ} (ha : a ≤ 0) (hq : 0 < q) : divFloor a q ≤ 0 := by
  have h := divFloor_mul_le a hq
  nlinarith

theorem divCeil_nonneg {a q : ℤ} (ha : 0 ≤ a) (hq : 0 < q) : 0 ≤ divCeil a q := by
  have h := le_divCeil_mul a hq
  nlinarith

theorem divCeil_nonpos {a q : ℤ} (ha : a ≤ 0) (hq : 0 < q) : divCeil a q ≤ 0 := by
  unfold divCeil
  have h : 0 ≤ (-a) / q := Int.ediv_nonneg (by linarith : 0 ≤ -a) (le_of_lt hq)
  linarith

theorem divFloor_mul_le_real (a : ℤ) {q : ℤ} (hq : 0 < q) :
    ((divFloor a q : ℤ) : ℝ) * (q : ℝ) ≤ (a : ℝ) := by
  exact_mod_cast divFloor_mul_le a hq

theorem le_divCeil_mul_real (a : ℤ) {q : ℤ} (hq : 0 < q) :
    (a : ℝ) ≤ ((divCeil a q : ℤ) : ℝ) * (q : ℝ) := by
  exact_mod_cast le_divCeil_mul a hq

structure QPt where
  num : ℤ
  den : ℤ
  deriving DecidableEq, Repr

noncomputable def QPt.toReal (r : QPt) : ℝ := (r.num : ℝ) / (r.den : ℝ)

def QPt.valid (r : QPt) : Bool := decide (0 < r.den)

def QPt.le (a b : QPt) : Bool := decide (a.num * b.den ≤ b.num * a.den)

def QPt.lt (a b : QPt) : Bool := decide (a.num * b.den < b.num * a.den)

theorem QPt.den_pos {r : QPt} (h : r.valid = true) : 0 < r.den :=
  of_decide_eq_true h

theorem QPt.le_sound {a b : QPt} (ha : 0 < a.den) (hb : 0 < b.den) (h : QPt.le a b = true) :
    a.toReal ≤ b.toReal := by
  have hint : a.num * b.den ≤ b.num * a.den := of_decide_eq_true h
  have hreal : (a.num : ℝ) * (b.den : ℝ) ≤ (b.num : ℝ) * (a.den : ℝ) := by exact_mod_cast hint
  have haR : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast hb
  unfold QPt.toReal
  rw [div_le_div_iff₀ haR hbR]
  exact hreal

theorem QPt.lt_sound {a b : QPt} (ha : 0 < a.den) (hb : 0 < b.den) (h : QPt.lt a b = true) :
    a.toReal < b.toReal := by
  have hint : a.num * b.den < b.num * a.den := of_decide_eq_true h
  have hreal : (a.num : ℝ) * (b.den : ℝ) < (b.num : ℝ) * (a.den : ℝ) := by exact_mod_cast hint
  have haR : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast hb
  unfold QPt.toReal
  rw [div_lt_div_iff₀ haR hbR]
  exact hreal

def checkCoverWAux {α : Type} (prevEnd hi : QPt) (P : QPt → QPt → α → Bool) :
    List (QPt × QPt × α) → Bool
  | [] => QPt.le hi prevEnd
  | (a, b, w) :: rest =>
    a.valid && b.valid && QPt.le a prevEnd && QPt.le a b && P a b w &&
      checkCoverWAux b hi P rest

def checkCoverW {α : Type} (lo hi : QPt) (P : QPt → QPt → α → Bool) :
    List (QPt × QPt × α) → Bool
  | [] => false
  | (a, b, w) :: rest =>
    lo.valid && hi.valid && a.valid && b.valid && QPt.le a lo && QPt.le a b && P a b w &&
      checkCoverWAux b hi P rest

private theorem checkCoverWAux_sound {α : Type} {prevEnd hi : QPt}
    {P : QPt → QPt → α → Bool} {segs : List (QPt × QPt × α)} {PropP : ℝ → Prop}
    (hprev : 0 < prevEnd.den) (hhi : 0 < hi.den)
    (hcheck : checkCoverWAux prevEnd hi P segs = true)
    (hsound : ∀ a b : QPt, ∀ w : α, 0 < a.den → 0 < b.den → a.toReal ≤ b.toReal →
      P a b w = true → ∀ z : ℝ, a.toReal ≤ z → z ≤ b.toReal → PropP z) :
    ∀ z : ℝ, prevEnd.toReal < z → z ≤ hi.toReal → PropP z := by
  induction segs generalizing prevEnd with
  | nil =>
    intro z hlt hle
    simp only [checkCoverWAux] at hcheck
    have hge := QPt.le_sound hhi hprev hcheck
    linarith
  | cons seg rest ih =>
    rcases seg with ⟨a, b, w⟩
    simp only [checkCoverWAux, Bool.and_eq_true] at hcheck
    obtain ⟨⟨⟨⟨⟨ha_v, hb_v⟩, ha_prev⟩, hab⟩, hP⟩, hrest⟩ := hcheck
    have ha := QPt.den_pos ha_v
    have hb := QPt.den_pos hb_v
    have ha_le_prev := QPt.le_sound ha hprev ha_prev
    have ha_le_b := QPt.le_sound ha hb hab
    intro z hlt hle
    rcases le_or_gt z b.toReal with hzb | hbz
    · exact hsound a b w ha hb ha_le_b hP z (le_trans ha_le_prev (le_of_lt hlt)) hzb
    · exact ih hb hrest z hbz hle

theorem checkCoverW_sound {α : Type} {lo hi : QPt}
    {P : QPt → QPt → α → Bool} {segs : List (QPt × QPt × α)} {PropP : ℝ → Prop}
    (hcheck : checkCoverW lo hi P segs = true)
    (hsound : ∀ a b : QPt, ∀ w : α, 0 < a.den → 0 < b.den → a.toReal ≤ b.toReal →
      P a b w = true → ∀ z : ℝ, a.toReal ≤ z → z ≤ b.toReal → PropP z) :
    ∀ z : ℝ, lo.toReal ≤ z → z ≤ hi.toReal → PropP z := by
  cases segs with
  | nil => simp [checkCoverW] at hcheck
  | cons seg rest =>
    rcases seg with ⟨a, b, w⟩
    simp only [checkCoverW, Bool.and_eq_true] at hcheck
    obtain ⟨⟨⟨⟨⟨⟨⟨hlo_v, hhi_v⟩, ha_v⟩, hb_v⟩, ha_lo⟩, hab⟩, hP⟩, hrest⟩ := hcheck
    have hlo := QPt.den_pos hlo_v
    have hhi := QPt.den_pos hhi_v
    have ha := QPt.den_pos ha_v
    have hb := QPt.den_pos hb_v
    have ha_le_lo := QPt.le_sound ha hlo ha_lo
    have ha_le_b := QPt.le_sound ha hb hab
    intro z hloz hzhi
    rcases le_or_gt z b.toReal with hzb | hbz
    · exact hsound a b w ha hb ha_le_b hP z (le_trans ha_le_lo hloz) hzb
    · exact checkCoverWAux_sound hb hhi hrest hsound z hbz hzhi

def checkCoverAux (prevEnd hi : QPt) (P : QPt → QPt → Bool) : List (QPt × QPt) → Bool
  | [] => QPt.le hi prevEnd
  | (a, b) :: rest =>
    a.valid && b.valid && QPt.le a prevEnd && QPt.le a b && P a b &&
      checkCoverAux b hi P rest

def checkCover (lo hi : QPt) (P : QPt → QPt → Bool) : List (QPt × QPt) → Bool
  | [] => false
  | (a, b) :: rest =>
    lo.valid && hi.valid && a.valid && b.valid && QPt.le a lo && QPt.le a b && P a b &&
      checkCoverAux b hi P rest

private theorem checkCoverAux_sound {prevEnd hi : QPt}
    {P : QPt → QPt → Bool} {segs : List (QPt × QPt)} {PropP : ℝ → Prop}
    (hprev : 0 < prevEnd.den) (hhi : 0 < hi.den)
    (hcheck : checkCoverAux prevEnd hi P segs = true)
    (hsound : ∀ a b : QPt, 0 < a.den → 0 < b.den → a.toReal ≤ b.toReal →
      P a b = true → ∀ z : ℝ, a.toReal ≤ z → z ≤ b.toReal → PropP z) :
    ∀ z : ℝ, prevEnd.toReal < z → z ≤ hi.toReal → PropP z := by
  induction segs generalizing prevEnd with
  | nil =>
    intro z hlt hle
    simp only [checkCoverAux] at hcheck
    have hge := QPt.le_sound hhi hprev hcheck
    linarith
  | cons seg rest ih =>
    rcases seg with ⟨a, b⟩
    simp only [checkCoverAux, Bool.and_eq_true] at hcheck
    obtain ⟨⟨⟨⟨⟨ha_v, hb_v⟩, ha_prev⟩, hab⟩, hP⟩, hrest⟩ := hcheck
    have ha := QPt.den_pos ha_v
    have hb := QPt.den_pos hb_v
    have ha_le_prev := QPt.le_sound ha hprev ha_prev
    have ha_le_b := QPt.le_sound ha hb hab
    intro z hlt hle
    rcases le_or_gt z b.toReal with hzb | hbz
    · exact hsound a b ha hb ha_le_b hP z (le_trans ha_le_prev (le_of_lt hlt)) hzb
    · exact ih hb hrest z hbz hle

theorem checkCover_sound {lo hi : QPt}
    {P : QPt → QPt → Bool} {segs : List (QPt × QPt)} {PropP : ℝ → Prop}
    (hcheck : checkCover lo hi P segs = true)
    (hsound : ∀ a b : QPt, 0 < a.den → 0 < b.den → a.toReal ≤ b.toReal →
      P a b = true → ∀ z : ℝ, a.toReal ≤ z → z ≤ b.toReal → PropP z) :
    ∀ z : ℝ, lo.toReal ≤ z → z ≤ hi.toReal → PropP z := by
  cases segs with
  | nil => simp [checkCover] at hcheck
  | cons seg rest =>
    rcases seg with ⟨a, b⟩
    simp only [checkCover, Bool.and_eq_true] at hcheck
    obtain ⟨⟨⟨⟨⟨⟨⟨hlo_v, hhi_v⟩, ha_v⟩, hb_v⟩, ha_lo⟩, hab⟩, hP⟩, hrest⟩ := hcheck
    have hlo := QPt.den_pos hlo_v
    have hhi := QPt.den_pos hhi_v
    have ha := QPt.den_pos ha_v
    have hb := QPt.den_pos hb_v
    have ha_le_lo := QPt.le_sound ha hlo ha_lo
    have ha_le_b := QPt.le_sound ha hb hab
    intro z hloz hzhi
    rcases le_or_gt z b.toReal with hzb | hbz
    · exact hsound a b ha hb ha_le_b hP z (le_trans ha_le_lo hloz) hzb
    · exact checkCoverAux_sound hb hhi hrest hsound z hbz hzhi

def gridToPairs : List QPt → List (QPt × QPt)
  | a :: b :: rest => (a, b) :: gridToPairs (b :: rest)
  | _ => []

inductive BoxTree (α : Type) where
  | leaf (w : α) : BoxTree α
  | splitX (mid : QPt) (left right : BoxTree α) : BoxTree α
  | splitY (mid : QPt) (left right : BoxTree α) : BoxTree α
  deriving Repr

def checkBoxTree {α : Type} (P : QPt → QPt → QPt → QPt → α → Bool)
    (xa xb ya yb : QPt) : BoxTree α → Bool
  | .leaf w => P xa xb ya yb w
  | .splitX mid l r =>
    mid.valid && QPt.le xa mid && QPt.le mid xb &&
      checkBoxTree P xa mid ya yb l && checkBoxTree P mid xb ya yb r
  | .splitY mid l r =>
    mid.valid && QPt.le ya mid && QPt.le mid yb &&
      checkBoxTree P xa xb ya mid l && checkBoxTree P xa xb mid yb r

theorem checkBoxTree_sound {α : Type} {P : QPt → QPt → QPt → QPt → α → Bool}
    {PropP : ℝ → ℝ → Prop}
    {xa xb ya yb : QPt} {tree : BoxTree α}
    (hxa : 0 < xa.den) (hxb : 0 < xb.den) (hya : 0 < ya.den) (hyb : 0 < yb.den)
    (hcheck : checkBoxTree P xa xb ya yb tree = true)
    (hsound : ∀ a1 b1 a2 b2 : QPt, ∀ w : α,
      0 < a1.den → 0 < b1.den → 0 < a2.den → 0 < b2.den →
      P a1 b1 a2 b2 w = true →
      ∀ x y : ℝ, a1.toReal ≤ x → x ≤ b1.toReal → a2.toReal ≤ y → y ≤ b2.toReal → PropP x y) :
    ∀ x y : ℝ, xa.toReal ≤ x → x ≤ xb.toReal → ya.toReal ≤ y → y ≤ yb.toReal → PropP x y := by
  induction tree generalizing xa xb ya yb with
  | leaf w =>
    exact hsound xa xb ya yb w hxa hxb hya hyb hcheck
  | splitX mid l r ihl ihr =>
    simp only [checkBoxTree, Bool.and_eq_true] at hcheck
    obtain ⟨⟨⟨⟨hmid_v, _⟩, _⟩, hl⟩, hr⟩ := hcheck
    have hmid := QPt.den_pos hmid_v
    intro x y hx1 hx2 hy1 hy2
    rcases le_total x mid.toReal with hxm | hmx
    · exact ihl hxa hmid hya hyb hl x y hx1 hxm hy1 hy2
    · exact ihr hmid hxb hya hyb hr x y hmx hx2 hy1 hy2
  | splitY mid l r ihl ihr =>
    simp only [checkBoxTree, Bool.and_eq_true] at hcheck
    obtain ⟨⟨⟨⟨hmid_v, _⟩, _⟩, hl⟩, hr⟩ := hcheck
    have hmid := QPt.den_pos hmid_v
    intro x y hx1 hx2 hy1 hy2
    rcases le_total y mid.toReal with hym | hmy
    · exact ihl hxa hxb hya hmid hl x y hx1 hx2 hy1 hym
    · exact ihr hxa hxb hmid hyb hr x y hx1 hx2 hmy hy2

structure IIV where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

def IIV.mem (S : ℤ) (I : IIV) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ (S : ℝ) * x ∧ (S : ℝ) * x ≤ (I.hi : ℝ)

theorem IIV.lo_le_hi_of_mem {S : ℤ} {I : IIV} {x : ℝ} (h : I.mem S x) : I.lo ≤ I.hi := by
  have hr : (I.lo : ℝ) ≤ (I.hi : ℝ) := le_trans h.1 h.2
  exact_mod_cast hr

theorem IIV.lt_zero_of_hi_lt {S : ℤ} {I : IIV} {x : ℝ} (hS : 0 < S) (hm : I.mem S x)
    (hhi : I.hi < 0) : x < 0 := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hhiR : (I.hi : ℝ) < 0 := by exact_mod_cast hhi
  nlinarith [hm.2]

theorem IIV.le_zero_of_hi_le {S : ℤ} {I : IIV} {x : ℝ} (hS : 0 < S) (hm : I.mem S x)
    (hhi : I.hi ≤ 0) : x ≤ 0 := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hhiR : (I.hi : ℝ) ≤ 0 := by exact_mod_cast hhi
  nlinarith [hm.2]

theorem IIV.pos_of_lo_pos {S : ℤ} {I : IIV} {x : ℝ} (hS : 0 < S) (hm : I.mem S x)
    (hlo : 0 < I.lo) : 0 < x := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hloR : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hlo
  nlinarith [hm.1]

theorem IIV.nonneg_of_lo_nonneg {S : ℤ} {I : IIV} {x : ℝ} (hS : 0 < S) (hm : I.mem S x)
    (hlo : 0 ≤ I.lo) : 0 ≤ x := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hloR : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hlo
  nlinarith [hm.1]

theorem IIV.lt_of_hi_lt_lo {S : ℤ} {I J : IIV} {x y : ℝ} (hS : 0 < S)
    (hx : I.mem S x) (hy : J.mem S y) (hlt : I.hi < J.lo) : x < y := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hltR : (I.hi : ℝ) < (J.lo : ℝ) := by exact_mod_cast hlt
  nlinarith [hx.2, hy.1]

theorem IIV.le_of_hi_le_lo {S : ℤ} {I J : IIV} {x y : ℝ} (hS : 0 < S)
    (hx : I.mem S x) (hy : J.mem S y) (hle : I.hi ≤ J.lo) : x ≤ y := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hleR : (I.hi : ℝ) ≤ (J.lo : ℝ) := by exact_mod_cast hle
  nlinarith [hx.2, hy.1]

theorem IIV.le_div_of_hi_le {S : ℤ} {I : IIV} {x : ℝ} {u : ℤ}
    (hm : I.mem S x) (h : I.hi ≤ u) : (S : ℝ) * x ≤ (u : ℝ) := by
  have hu : (I.hi : ℝ) ≤ (u : ℝ) := by exact_mod_cast h
  exact le_trans hm.2 hu

theorem IIV.lt_of_scaled_lt {S : ℤ} {x y : ℝ} {u l : ℤ} (hS : 0 < S)
    (hx : (S : ℝ) * x ≤ (u : ℝ)) (hy : (l : ℝ) ≤ (S : ℝ) * y) (hlt : u < l) : x < y := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hltR : (u : ℝ) < (l : ℝ) := by exact_mod_cast hlt
  nlinarith

theorem IIV.le_of_scaled_le {S : ℤ} {x y : ℝ} {u l : ℤ} (hS : 0 < S)
    (hx : (S : ℝ) * x ≤ (u : ℝ)) (hy : (l : ℝ) ≤ (S : ℝ) * y) (hle : u ≤ l) : x ≤ y := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hleR : (u : ℝ) ≤ (l : ℝ) := by exact_mod_cast hle
  nlinarith

theorem IIV.lt_zero_of_scaled_lt {S : ℤ} {x : ℝ} {u : ℤ} (hS : 0 < S)
    (hx : (S : ℝ) * x ≤ (u : ℝ)) (hlt : u < 0) : x < 0 := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hltR : (u : ℝ) < 0 := by exact_mod_cast hlt
  nlinarith

def IIV.ofInt (S k : ℤ) : IIV := ⟨k * S, k * S⟩

theorem IIV.mem_ofInt (S k : ℤ) : (IIV.ofInt S k).mem S (k : ℝ) := by
  unfold IIV.mem IIV.ofInt
  push_cast
  constructor <;> linarith

def IIV.point (v : ℤ) : IIV := ⟨v, v⟩

theorem IIV.mem_point {S : ℤ} (hS : 0 < S) (v : ℤ) :
    (IIV.point v).mem S ((v : ℝ) / (S : ℝ)) := by
  have hSne : (S : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hS
  unfold IIV.mem IIV.point
  rw [mul_div_cancel₀ _ hSne]
  exact ⟨le_rfl, le_rfl⟩

def IIV.ofRat (S p q : ℤ) : IIV := ⟨divFloor (p * S) q, divCeil (p * S) q⟩

theorem IIV.mem_ofRat {S p q : ℤ} (hq : 0 < q) :
    (IIV.ofRat S p q).mem S ((p : ℝ) / (q : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqR
  have h1 := divFloor_mul_le_real (p * S) hq
  have h2 := le_divCeil_mul_real (p * S) hq
  unfold IIV.mem IIV.ofRat
  push_cast at h1 h2
  constructor
  · rw [mul_div_assoc', le_div_iff₀ hqR]; linarith
  · rw [mul_div_assoc', div_le_iff₀ hqR]; linarith

def IIV.ofQPt (S : ℤ) (r : QPt) : IIV := IIV.ofRat S r.num r.den

theorem IIV.mem_ofQPt {S : ℤ} {r : QPt} (hr : 0 < r.den) :
    (IIV.ofQPt S r).mem S r.toReal :=
  IIV.mem_ofRat hr

def IIV.ofRatRange (S p0 q0 p1 q1 : ℤ) : IIV :=
  ⟨divFloor (p0 * S) q0, divCeil (p1 * S) q1⟩

theorem IIV.mem_ofRatRange {S p0 q0 p1 q1 : ℤ} {x : ℝ}
    (hS : 0 < S) (hq0 : 0 < q0) (hq1 : 0 < q1)
    (hlo : (p0 : ℝ) / (q0 : ℝ) ≤ x) (hhi : x ≤ (p1 : ℝ) / (q1 : ℝ)) :
    (IIV.ofRatRange S p0 q0 p1 q1).mem S x := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have m0 := IIV.mem_ofRat (S := S) (p := p0) hq0
  have m1 := IIV.mem_ofRat (S := S) (p := p1) hq1
  unfold IIV.mem IIV.ofRatRange
  unfold IIV.mem IIV.ofRat at m0 m1
  exact ⟨le_trans m0.1 (mul_le_mul_of_nonneg_left hlo (le_of_lt hSR)),
         le_trans (mul_le_mul_of_nonneg_left hhi (le_of_lt hSR)) m1.2⟩

def IIV.ofQPtRange (S : ℤ) (a b : QPt) : IIV :=
  IIV.ofRatRange S a.num a.den b.num b.den

theorem IIV.mem_ofQPtRange {S : ℤ} {a b : QPt} {x : ℝ}
    (hS : 0 < S) (ha : 0 < a.den) (hb : 0 < b.den)
    (hlo : a.toReal ≤ x) (hhi : x ≤ b.toReal) :
    (IIV.ofQPtRange S a b).mem S x :=
  IIV.mem_ofRatRange hS ha hb hlo hhi

def IIV.hull (a b : IIV) : IIV := ⟨Min.min a.lo b.lo, Max.max a.hi b.hi⟩

theorem IIV.mem_hull_left {S : ℤ} {a b : IIV} {x : ℝ} (h : a.mem S x) :
    (IIV.hull a b).mem S x := by
  unfold IIV.mem IIV.hull
  refine ⟨le_trans (by exact_mod_cast min_le_left a.lo b.lo) h.1,
          le_trans h.2 (by exact_mod_cast le_max_left a.hi b.hi)⟩

theorem IIV.mem_hull_right {S : ℤ} {a b : IIV} {x : ℝ} (h : b.mem S x) :
    (IIV.hull a b).mem S x := by
  unfold IIV.mem IIV.hull
  refine ⟨le_trans (by exact_mod_cast min_le_right a.lo b.lo) h.1,
          le_trans h.2 (by exact_mod_cast le_max_right a.hi b.hi)⟩

theorem IIV.mem_hull_between {S : ℤ} {a b : IIV} {x y z : ℝ} (hS : 0 < S)
    (hx : a.mem S x) (hy : b.mem S y) (h1 : x ≤ z) (h2 : z ≤ y) :
    (IIV.hull a b).mem S z := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hx' := IIV.mem_hull_left (b := b) hx
  have hy' := IIV.mem_hull_right (a := a) hy
  exact ⟨le_trans hx'.1 (mul_le_mul_of_nonneg_left h1 (le_of_lt hSR)),
         le_trans (mul_le_mul_of_nonneg_left h2 (le_of_lt hSR)) hy'.2⟩

def IIV.add (a b : IIV) : IIV := ⟨a.lo + b.lo, a.hi + b.hi⟩
def IIV.sub (a b : IIV) : IIV := ⟨a.lo - b.hi, a.hi - b.lo⟩
def IIV.neg (a : IIV) : IIV := ⟨-a.hi, -a.lo⟩
def IIV.max (a b : IIV) : IIV := ⟨Max.max a.lo b.lo, Max.max a.hi b.hi⟩
def IIV.min (a b : IIV) : IIV := ⟨Min.min a.lo b.lo, Min.min a.hi b.hi⟩
def IIV.pos (a : IIV) : IIV := ⟨Max.max 0 a.lo, Max.max 0 a.hi⟩

def IIV.abs (a : IIV) : IIV :=
  if 0 ≤ a.lo then a
  else if a.hi ≤ 0 then ⟨-a.hi, -a.lo⟩
  else ⟨0, Max.max (-a.lo) a.hi⟩

def IIV.mulInt (k : ℤ) (a : IIV) : IIV :=
  if 0 ≤ k then ⟨k * a.lo, k * a.hi⟩ else ⟨k * a.hi, k * a.lo⟩

def IIV.mulRat (p q : ℤ) (a : IIV) : IIV :=
  if 0 ≤ p then ⟨divFloor (p * a.lo) q, divCeil (p * a.hi) q⟩
  else ⟨divFloor (p * a.hi) q, divCeil (p * a.lo) q⟩

def IIV.mul (S : ℤ) (a b : IIV) : IIV :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨divFloor (Min.min (Min.min p1 p2) (Min.min p3 p4)) S,
   divCeil  (Max.max (Max.max p1 p2) (Max.max p3 p4)) S⟩

def IIV.sq (S : ℤ) (a : IIV) : IIV :=
  if 0 ≤ a.lo then ⟨divFloor (a.lo * a.lo) S, divCeil (a.hi * a.hi) S⟩
  else if a.hi ≤ 0 then ⟨divFloor (a.hi * a.hi) S, divCeil (a.lo * a.lo) S⟩
  else ⟨0, divCeil (Max.max (a.lo * a.lo) (a.hi * a.hi)) S⟩

def IIV.invPos (S : ℤ) (a : IIV) : IIV :=
  ⟨divFloor (S * S) a.hi, divCeil (S * S) a.lo⟩

def IIV.divPos (S : ℤ) (a b : IIV) : IIV :=
  let lo := if 0 ≤ a.lo then divFloor (a.lo * S) b.hi else divFloor (a.lo * S) b.lo
  let hi := if 0 ≤ a.hi then divCeil  (a.hi * S) b.lo else divCeil  (a.hi * S) b.hi
  ⟨lo, hi⟩

def IIV.divNeg (S : ℤ) (a b : IIV) : IIV :=
  IIV.divPos S (IIV.neg a) (IIV.neg b)

theorem IIV.mem_add {S : ℤ} {a b : IIV} {x y : ℝ} (hx : a.mem S x) (hy : b.mem S y) :
    (IIV.add a b).mem S (x + y) := by
  unfold IIV.mem IIV.add; push_cast
  exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

theorem IIV.mem_sub {S : ℤ} {a b : IIV} {x y : ℝ} (hx : a.mem S x) (hy : b.mem S y) :
    (IIV.sub a b).mem S (x - y) := by
  unfold IIV.mem IIV.sub; push_cast
  exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

theorem IIV.mem_neg {S : ℤ} {a : IIV} {x : ℝ} (hx : a.mem S x) :
    (IIV.neg a).mem S (-x) := by
  unfold IIV.mem IIV.neg; push_cast
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

theorem IIV.mem_max {S : ℤ} {a b : IIV} {x y : ℝ} (hS : 0 < S)
    (hx : a.mem S x) (hy : b.mem S y) :
    (IIV.max a b).mem S (Max.max x y) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  unfold IIV.mem IIV.max
  rw [mul_max_of_nonneg _ _ (le_of_lt hSR)]
  push_cast
  exact ⟨max_le_max hx.1 hy.1, max_le_max hx.2 hy.2⟩

theorem IIV.mem_min {S : ℤ} {a b : IIV} {x y : ℝ} (hS : 0 < S)
    (hx : a.mem S x) (hy : b.mem S y) :
    (IIV.min a b).mem S (Min.min x y) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  unfold IIV.mem IIV.min
  rw [mul_min_of_nonneg _ _ (le_of_lt hSR)]
  push_cast
  exact ⟨min_le_min hx.1 hy.1, min_le_min hx.2 hy.2⟩

theorem IIV.mem_pos {S : ℤ} {a : IIV} {x : ℝ} (hS : 0 < S) (hx : a.mem S x) :
    (IIV.pos a).mem S (Max.max 0 x) := by
  have h0 : (⟨0, 0⟩ : IIV).mem S 0 := by unfold IIV.mem; simp
  simpa [IIV.pos, IIV.max] using IIV.mem_max hS h0 hx

theorem IIV.mem_pos_right {S : ℤ} {a : IIV} {x : ℝ} (hS : 0 < S) (hx : a.mem S x) :
    (IIV.pos a).mem S (Max.max x 0) := by
  rw [max_comm]; exact IIV.mem_pos hS hx

theorem IIV.mem_abs {S : ℤ} {a : IIV} {x : ℝ} (hS : 0 < S) (hx : a.mem S x) :
    (IIV.abs a).mem S |x| := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  unfold IIV.abs
  split_ifs with h1 h2
  · have hx0 : 0 ≤ x := IIV.nonneg_of_lo_nonneg hS hx h1
    rwa [abs_of_nonneg hx0]
  · have hx0 : x ≤ 0 := IIV.le_zero_of_hi_le hS hx h2
    rw [abs_of_nonpos hx0]
    exact IIV.mem_neg hx
  · unfold IIV.mem
    have hnn : (0 : ℝ) ≤ (S : ℝ) * |x| := mul_nonneg (le_of_lt hSR) (abs_nonneg x)
    have hloR : -((S : ℝ) * x) ≤ -((a.lo : ℝ)) := by linarith [hx.1]
    have hhiR : (S : ℝ) * x ≤ (a.hi : ℝ) := hx.2
    have hSabs : (S : ℝ) * |x| = |(S : ℝ) * x| := by
      rw [abs_mul, abs_of_pos hSR]
    refine ⟨by simpa using hnn, ?_⟩
    rw [hSabs]
    push_cast
    exact abs_le.mpr ⟨by linarith [le_max_left (-((a.lo : ℝ))) (a.hi : ℝ)],
                      le_trans hhiR (le_max_right _ _)⟩

theorem IIV.mem_mulInt {S : ℤ} (k : ℤ) {a : IIV} {x : ℝ} (hx : a.mem S x) :
    (IIV.mulInt k a).mem S ((k : ℝ) * x) := by
  unfold IIV.mem IIV.mulInt
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
    push_cast
    exact ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩

theorem IIV.mem_mulRat {S p q : ℤ} (hq : 0 < q) {a : IIV} {x : ℝ} (hx : a.mem S x) :
    (IIV.mulRat p q a).mem S (((p : ℝ) / (q : ℝ)) * x) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have heq : (S : ℝ) * (((p : ℝ) / (q : ℝ)) * x) = ((p : ℝ) * ((S : ℝ) * x)) / (q : ℝ) := by ring
  unfold IIV.mem IIV.mulRat
  rw [heq]
  split_ifs with hp
  · have hpR : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h1 := divFloor_mul_le_real (p * a.lo) hq
    have h2 := le_divCeil_mul_real (p * a.hi) hq
    push_cast at h1 h2
    constructor
    · rw [le_div_iff₀ hqR]; nlinarith [hx.1]
    · rw [div_le_iff₀ hqR]; nlinarith [hx.2]
  · have hpR : (p : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hp)
    have h1 := divFloor_mul_le_real (p * a.hi) hq
    have h2 := le_divCeil_mul_real (p * a.lo) hq
    push_cast at h1 h2
    constructor
    · rw [le_div_iff₀ hqR]; nlinarith [hx.2]
    · rw [div_le_iff₀ hqR]; nlinarith [hx.1]

private theorem mul_mem_corners {a0 a1 b0 b1 x y : ℝ}
    (ha0 : a0 ≤ x) (ha1 : x ≤ a1) (hb0 : b0 ≤ y) (hb1 : y ≤ b1) :
    Min.min (Min.min (a0 * b0) (a0 * b1)) (Min.min (a1 * b0) (a1 * b1)) ≤ x * y ∧
    x * y ≤ Max.max (Max.max (a0 * b0) (a0 * b1)) (Max.max (a1 * b0) (a1 * b1)) := by
  constructor
  · rcases le_total 0 x with hx | hx
    · have h1 : x * b0 ≤ x * y := mul_le_mul_of_nonneg_left hb0 hx
      rcases le_total 0 b0 with hb | hb
      · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (le_trans (by nlinarith) h1)
      · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (le_trans (by nlinarith) h1)
    · have h1 : x * b1 ≤ x * y := mul_le_mul_of_nonpos_left hb1 hx
      rcases le_total 0 b1 with hb | hb
      · exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (le_trans (by nlinarith) h1)
      · exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (le_trans (by nlinarith) h1)
  · rcases le_total 0 x with hx | hx
    · have h1 : x * y ≤ x * b1 := mul_le_mul_of_nonneg_left hb1 hx
      rcases le_total 0 b1 with hb | hb
      · exact le_trans h1 (le_trans (by nlinarith) (le_trans (le_max_right _ _) (le_max_right _ _)))
      · exact le_trans h1 (le_trans (by nlinarith) (le_trans (le_max_right _ _) (le_max_left _ _)))
    · have h1 : x * y ≤ x * b0 := mul_le_mul_of_nonpos_left hb0 hx
      rcases le_total 0 b0 with hb | hb
      · exact le_trans h1 (le_trans (by nlinarith) (le_trans (le_max_left _ _) (le_max_right _ _)))
      · exact le_trans h1 (le_trans (by nlinarith) (le_trans (le_max_left _ _) (le_max_left _ _)))

theorem IIV.mem_mul {S : ℤ} (hS : 0 < S) {a b : IIV} {x y : ℝ}
    (hx : a.mem S x) (hy : b.mem S y) :
    (IIV.mul S a b).mem S (x * y) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hc := mul_mem_corners hx.1 hx.2 hy.1 hy.2
  have hprod : ((S : ℝ) * x) * ((S : ℝ) * y) = (S : ℝ) * ((S : ℝ) * (x * y)) := by ring
  rw [hprod] at hc
  unfold IIV.mem IIV.mul
  dsimp only
  have h1 := divFloor_mul_le_real
    (Min.min (Min.min (a.lo * b.lo) (a.lo * b.hi)) (Min.min (a.hi * b.lo) (a.hi * b.hi))) hS
  have h2 := le_divCeil_mul_real
    (Max.max (Max.max (a.lo * b.lo) (a.lo * b.hi)) (Max.max (a.hi * b.lo) (a.hi * b.hi))) hS
  push_cast at h1 h2
  exact ⟨by nlinarith [h1, hc.1], by nlinarith [h2, hc.2]⟩

theorem IIV.mem_sq {S : ℤ} (hS : 0 < S) {a : IIV} {x : ℝ} (hx : a.mem S x) :
    (IIV.sq S a).mem S (x ^ 2) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hprod : ((S : ℝ) * x) * ((S : ℝ) * x) = (S : ℝ) * ((S : ℝ) * x ^ 2) := by ring
  unfold IIV.mem IIV.sq
  split_ifs with h1 h2
  · have hlo0 : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast h1
    have hf := divFloor_mul_le_real (a.lo * a.lo) hS
    have hc := le_divCeil_mul_real (a.hi * a.hi) hS
    push_cast at hf hc
    exact ⟨by nlinarith [hx.1, hx.2, hf, hprod], by nlinarith [hx.1, hx.2, hc, hprod]⟩
  · have hhi0 : (a.hi : ℝ) ≤ 0 := by exact_mod_cast h2
    have hf := divFloor_mul_le_real (a.hi * a.hi) hS
    have hc := le_divCeil_mul_real (a.lo * a.lo) hS
    push_cast at hf hc
    exact ⟨by nlinarith [hx.1, hx.2, hf, hprod], by nlinarith [hx.1, hx.2, hc, hprod]⟩
  · have hc := le_divCeil_mul_real (Max.max (a.lo * a.lo) (a.hi * a.hi)) hS
    push_cast at hc
    have hsq : ((S : ℝ) * x) * ((S : ℝ) * x) ≤
        Max.max ((a.lo : ℝ) * (a.lo : ℝ)) ((a.hi : ℝ) * (a.hi : ℝ)) := by
      rcases le_total 0 ((S : ℝ) * x) with h | h
      · exact le_trans (by nlinarith [hx.2]) (le_max_right _ _)
      · exact le_trans (by nlinarith [hx.1]) (le_max_left _ _)
    exact ⟨by positivity, by nlinarith [hc, hsq, hprod]⟩

theorem IIV.mem_invPos {S : ℤ} (hS : 0 < S) {a : IIV} {x : ℝ}
    (hx : a.mem S x) (hpos : 0 < a.lo) :
    (IIV.invPos S a).mem S (1 / x) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hx_pos : 0 < x := IIV.pos_of_lo_pos hS hx hpos
  have hhi_pos : 0 < a.hi := lt_of_lt_of_le hpos (IIV.lo_le_hi_of_mem hx)
  have hSS : 0 ≤ S * S := by nlinarith
  have hlo_nn : (0 : ℝ) ≤ ((divFloor (S * S) a.hi : ℤ) : ℝ) := by
    exact_mod_cast divFloor_nonneg hSS hhi_pos
  have hhi_nn : (0 : ℝ) ≤ ((divCeil (S * S) a.lo : ℤ) : ℝ) := by
    exact_mod_cast divCeil_nonneg hSS hpos
  have hf := divFloor_mul_le_real (S * S) hhi_pos
  have hc := le_divCeil_mul_real (S * S) hpos
  push_cast at hf hc
  unfold IIV.mem IIV.invPos
  constructor
  · rw [mul_one_div, le_div_iff₀ hx_pos]
    have hmul : ((divFloor (S * S) a.hi : ℤ) : ℝ) * ((S : ℝ) * x) ≤ (S : ℝ) * (S : ℝ) := by
      nlinarith [hx.2]
    nlinarith
  · rw [mul_one_div, div_le_iff₀ hx_pos]
    have hmul : (S : ℝ) * (S : ℝ) ≤ ((divCeil (S * S) a.lo : ℤ) : ℝ) * ((S : ℝ) * x) := by
      nlinarith [hx.1]
    nlinarith

theorem IIV.mem_divPos {S : ℤ} (hS : 0 < S) {a b : IIV} {x y : ℝ}
    (hx : a.mem S x) (hy : b.mem S y) (hpos : 0 < b.lo) :
    (IIV.divPos S a b).mem S (x / y) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hy_pos : 0 < y := IIV.pos_of_lo_pos hS hy hpos
  have hbhi_pos : 0 < b.hi := lt_of_lt_of_le hpos (IIV.lo_le_hi_of_mem hy)
  unfold IIV.mem IIV.divPos
  dsimp only
  constructor
  · rw [mul_div_assoc', le_div_iff₀ hy_pos]
    split_ifs with ha0
    · have hnn : (0 : ℝ) ≤ ((divFloor (a.lo * S) b.hi : ℤ) : ℝ) := by
        exact_mod_cast divFloor_nonneg (mul_nonneg ha0 (le_of_lt hS)) hbhi_pos
      have hf := divFloor_mul_le_real (a.lo * S) hbhi_pos
      push_cast at hf
      have h1 : ((divFloor (a.lo * S) b.hi : ℤ) : ℝ) * ((S : ℝ) * y) ≤ (a.lo : ℝ) * (S : ℝ) := by
        nlinarith [hy.2]
      nlinarith [hx.1]
    · have hanp : a.lo * S ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha0) (le_of_lt hS)
      have hnp : ((divFloor (a.lo * S) b.lo : ℤ) : ℝ) ≤ 0 := by
        exact_mod_cast divFloor_nonpos hanp hpos
      have hf := divFloor_mul_le_real (a.lo * S) hpos
      push_cast at hf
      have h1 : ((divFloor (a.lo * S) b.lo : ℤ) : ℝ) * ((S : ℝ) * y) ≤ (a.lo : ℝ) * (S : ℝ) := by
        nlinarith [hy.1]
      nlinarith [hx.1]
  · rw [mul_div_assoc', div_le_iff₀ hy_pos]
    split_ifs with ha0
    · have hnn : (0 : ℝ) ≤ ((divCeil (a.hi * S) b.lo : ℤ) : ℝ) := by
        exact_mod_cast divCeil_nonneg (mul_nonneg ha0 (le_of_lt hS)) hpos
      have hc := le_divCeil_mul_real (a.hi * S) hpos
      push_cast at hc
      have h1 : (a.hi : ℝ) * (S : ℝ) ≤ ((divCeil (a.hi * S) b.lo : ℤ) : ℝ) * ((S : ℝ) * y) := by
        nlinarith [hy.1]
      nlinarith [hx.2]
    · have hanp : a.hi * S ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha0) (le_of_lt hS)
      have hnp : ((divCeil (a.hi * S) b.hi : ℤ) : ℝ) ≤ 0 := by
        exact_mod_cast divCeil_nonpos hanp hbhi_pos
      have hc := le_divCeil_mul_real (a.hi * S) hbhi_pos
      push_cast at hc
      have h1 : (a.hi : ℝ) * (S : ℝ) ≤ ((divCeil (a.hi * S) b.hi : ℤ) : ℝ) * ((S : ℝ) * y) := by
        nlinarith [hy.2]
      nlinarith [hx.2]

end RatIntervalCert
end
