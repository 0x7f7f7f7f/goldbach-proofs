import Conjectures.OddPerfect.ZelinskyZ12First103.GenBounds

namespace Conjectures.OddPerfect.ZelinskyZ12First103
open Conjectures.OddPerfect.ZelinskyZ12First313

/-! An interval refinement using y, uv, u+v and the exact gap equation. -/
namespace Z12Gen
open Z12Reduce

structure Rect where
  y0 : ℕ
  y1 : ℕ
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

def Rect.Holds (b : Rect) (y R : ℕ) :=
  b.y0 ≤ y ∧ y ≤ b.y1 ∧ b.lo ≤ R ∧ R ≤ b.hi

structure Hull where
  ul : ℕ
  uh : ℕ
  vl : ℕ
  vh : ℕ

def Hull.Holds (c : Hull) (u v : ℕ) :=
  c.ul ≤ u ∧ u ≤ c.uh ∧ c.vl ≤ v ∧ v ≤ c.vh

def Rect.prodLo (b : Rect) (F : Param) := b.lo/(F.K*b.y1)
def Rect.prodHi (b : Rect) (F : Param) := b.hi/(F.K*b.y0)
def Rect.sumLo (b : Rect) (F : Param) := 1+(F.E b.y0*b.prodLo F + F.k)/F.A b.y1
def Rect.sumHi (b : Rect) (F : Param) := 1+(F.E b.y1*b.prodHi F + F.k)/F.A b.y0

def Rect.init (b : Rect) (F : Param) : Hull :=
  let ul := max b.y0 (F.A b.y1/F.E b.y1)
  let uh := min (2*F.A b.y0/F.E b.y0) (b.sumHi F/2)
  ⟨ul,uh,max (b.sumLo F-uh) ul,b.sumHi F-ul⟩

def Rect.step (b : Rect) (F : Param) (c : Hull) : Hull :=
  let uh := if F.A b.y0 < F.E b.y0*c.vl then
      min c.uh (F.A b.y0*c.vl/(F.E b.y0*c.vl-F.A b.y0)) else c.uh
  let ul := if F.A b.y1 < F.E b.y1*c.vh then
      max c.ul ((F.A b.y1*(c.vh-1)-F.k)/(F.E b.y1*c.vh-F.A b.y1)) else c.ul
  let vl := max (max c.vl (b.prodLo F/uh)) (max ul (b.sumLo F-uh))
  let vh := min (min c.vh (F.A b.y1*uh)) (min (b.prodHi F/(max 1 ul)) (b.sumHi F-ul))
  ⟨ul,uh,vl,vh⟩

variable {F : Param} {n y u v : ℕ} {b : Rect}

theorem E_mono {a b : ℕ} (h : a ≤ b) : F.E a ≤ F.E b := Nat.sub_le_sub_right h _
theorem A_mono {a b : ℕ} (h : a ≤ b) : F.A a ≤ F.A b :=
  Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _)

private theorem cross {a b : ℕ} (hf : Valid F) (ha : F.B < a) (hab : a ≤ b) :
    F.E a * F.A b ≤ F.E b * F.A a := by
  have hB := hf.Bgt.le
  have ht : F.B*(F.B-1)*a ≤ F.B*(F.B-1)*b := Nat.mul_le_mul_left _ hab
  unfold Param.E Param.A
  zify [hB,ha.le,ha.le.trans hab,hB.trans ha.le,(hB.trans ha.le).trans hab] at ht ⊢
  linarith only [ht]

theorem prod_bounds (s : Case F n y u v) (h : b.Holds y (rad n)) (hy : F.B < b.y0) :
    b.prodLo F ≤ u*v ∧ u*v ≤ b.prodHi F := by
  obtain ⟨hy₀,hy₁,hlo,hhi⟩ := h
  rw [s.product] at hlo hhi
  refine ⟨Nat.div_le_of_le_mul (hlo.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hy₁))),?_⟩
  have hk : 0 < F.K := by
    rw [s.valid.K]
    exact Nat.mul_pos s.valid.gpos (Nat.sub_pos_of_lt s.valid.Bgt)
  have hp := Nat.mul_pos hk (Nat.zero_lt_of_lt hy)
  rw [Rect.prodHi,Nat.le_div_iff_mul_le hp,mul_comm]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hy₀)).trans hhi

theorem sum_bounds (s : Case F n y u v) (h : b.Holds y (rad n)) (hy : F.B < b.y0) :
    b.sumLo F ≤ u+v ∧ u+v ≤ b.sumHi F := by
  obtain ⟨hl,hh⟩ := prod_bounds s h hy
  have hs : F.E y*(u*v)+F.k = F.A y*(u+v-1) := by
    have hsum := s.sum
    rw [Nat.mul_sub, Nat.mul_one]
    omega
  have ha : 0 < F.A b.y0 := Nat.mul_pos (Nat.zero_lt_of_lt s.valid.Bgt)
    (Nat.sub_pos_of_lt (s.valid.Bgt.trans hy))
  constructor
  · have hx : (F.E b.y0*b.prodLo F+F.k)/F.A b.y1 ≤ u+v-1 := by
      apply Nat.div_le_of_le_mul
      exact (Nat.add_le_add_right (Nat.mul_le_mul (E_mono h.1) hl) _).trans
        (hs.trans_le (Nat.mul_le_mul_right _ (A_mono h.2.1)))
    have hu := s.yp.pos.trans_le s.yu
    unfold Rect.sumLo
    omega
  · have hx : u+v-1 ≤ (F.E b.y1*b.prodHi F+F.k)/F.A b.y0 := by
      apply (Nat.le_div_iff_mul_le ha).mpr
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_right _ (A_mono h.1)).trans
        (hs.symm.trans_le (Nat.add_le_add_right (Nat.mul_le_mul (E_mono h.2.1) hh) _))
    unfold Rect.sumHi
    omega

theorem initial (s : Case F n y u v) (h : b.Holds y (rad n)) (hy : F.B < b.y0) :
    (b.init F).Holds u v := by
  obtain ⟨hl,hh⟩ := sum_bounds s h hy
  have hu : u ≤ min (2*F.A b.y0/F.E b.y0) (b.sumHi F/2) := by
    refine le_min ?_ ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by
      have huv := s.uv
      omega))
    apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hy)).mpr
    rw [mul_comm]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < F.E y from Nat.sub_pos_of_lt s.yB)
    calc
      _ = (F.E y*u)*F.E b.y0 := by unfold Param.E; ring
      _ ≤ 2*F.A y*F.E b.y0 := Nat.mul_le_mul_right _ s.uHi
      _ = 2*(F.E b.y0*F.A y) := by ring
      _ ≤ 2*(F.E y*F.A b.y0) := Nat.mul_le_mul_left 2 (cross s.valid hy h.1)
      _ = _ := by ring
  have hd : max b.y0 (F.A b.y1/F.E b.y1) ≤ u := by
    refine max_le (h.1.trans s.yu) (Nat.div_le_of_le_mul ?_)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < F.E y from Nat.sub_pos_of_lt s.yB)
    calc
      _ ≤ F.E b.y1*F.A y := cross s.valid s.yB h.2.1
      _ ≤ F.E b.y1*(F.E y*u) := Nat.mul_le_mul_left _ s.uLo.le
      _ = _ := by ring
  refine ⟨hd,hu,max_le ?_ (hd.trans s.uv),?_⟩
  · omega
  · simp only [Rect.init]
    omega

theorem improve_hi (s : Case F n y u v) (h : b.Holds y (rad n)) (hy : F.B < b.y0)
    {w : ℕ} (hv : w ≤ v) (hm : F.A b.y0 < F.E b.y0*w) :
    u ≤ F.A b.y0*w/(F.E b.y0*w-F.A b.y0) := by
  have hsum := s.sum
  have hcore : F.E b.y0*(u*v) ≤ F.A b.y0*(u+v) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < F.E y from Nat.sub_pos_of_lt s.yB)
    calc
      _ = F.E b.y0*(F.E y*(u*v)) := by ring
      _ ≤ F.E b.y0*(F.A y*(u+v)) := Nat.mul_le_mul_left _ (by omega)
      _ = F.E b.y0*F.A y*(u+v) := by ring
      _ ≤ F.E y*F.A b.y0*(u+v) := Nat.mul_le_mul_right _ (cross s.valid hy h.1)
      _ = _ := by ring
  have hmove : F.E b.y0*w*u ≤ F.A b.y0*w + F.A b.y0*u := by
    apply Nat.le_of_mul_le_mul_right _ (s.yp.pos.trans_le (s.yu.trans s.uv))
    calc
      _ = F.E b.y0*(u*v)*w := by ring
      _ ≤ F.A b.y0*(u+v)*w := Nat.mul_le_mul_right _ hcore
      _ = F.A b.y0*w*v + F.A b.y0*u*w := by ring
      _ ≤ F.A b.y0*w*v + F.A b.y0*u*v := Nat.add_le_add_left
        (Nat.mul_le_mul_left _ hv) _
      _ = _ := by ring
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hm)).mpr
  rw [mul_comm,Nat.sub_mul]
  omega

theorem improve_lo (s : Case F n y u v) {z w : ℕ} (hz : y ≤ z) (hw : v ≤ w) :
    (F.A z*(w-1)-F.k)/(F.E z*w-F.A z) ≤ u := by
  have hy := s.yB
  have hB := s.valid.Bgt
  have hu := s.yu
  have hv := s.uv
  have hs := s.sum
  have hk := s.valid.klt
  have hu' : F.B < u := hy.trans_le hu
  have hw' : 1 ≤ w := ((s.yp.one_lt.le.trans hu).trans hv).trans hw
  have ht' : F.A z ≤ F.E z*u := by
    have hL := s.uLo
    have ha : F.B*(z-y) ≤ u*(z-y) := Nat.mul_le_mul_right _ hu'.le
    unfold Param.E Param.A at hL ⊢
    zify [hz,hy.le,hy.le.trans hz,(hB.trans hy).le,(hB.trans (hy.trans_le hz)).le] at ha hL ⊢
    linarith only [ha,hL]
  have ht : F.A z ≤ F.E z*w := ht'.trans (Nat.mul_le_mul_left _ (hv.trans hw))
  have hvv : F.B ≤ (F.B-1)*(u*v) := by
    have huv : F.B ≤ u*v := hu'.le.trans (le_mul_of_one_le_right (Nat.zero_le _)
      (show 1 ≤ v by omega))
    exact huv.trans (le_mul_of_one_le_left (Nat.zero_le _) (by omega))
  have hslope : F.B*(u+v-1) ≤ u*v := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt (hB.trans hy))
    have hy1 := hB.trans hy
    unfold Param.A Param.E at hs
    zify [hy.le,hy1.le,hB.le,show 1 ≤ u+v by omega] at hs hvv hk ⊢
    linarith only [hs,hvv,hk]
  have hmove := Nat.mul_le_mul_right (z-y) hslope
  have hmove' := Nat.mul_le_mul_right (w-v) ht'
  apply Nat.div_le_of_le_mul
  rw [Nat.sub_le_iff_le_add]
  zify [ht,hw',hw,hz,show 1 ≤ u+v by omega] at hmove hmove' ⊢
  unfold Param.E Param.A at hs hmove' ⊢
  zify [hy.le,hy.le.trans hz,(hB.trans hy).le,(hB.trans (hy.trans_le hz)).le] at hs
  push_cast [hy.le.trans hz,(hB.trans (hy.trans_le hz)).le] at hmove' ⊢
  linarith only [hs,hmove,hmove']

theorem refine_once (s : Case F n y u v) (h : b.Holds y (rad n)) (hy : F.B < b.y0)
    {c : Hull} (hc : c.Holds u v) : (b.step F c).Holds u v := by
  obtain ⟨hl,hh⟩ := sum_bounds s h hy
  obtain ⟨hp,hp'⟩ := prod_bounds s h hy
  obtain ⟨hu,hu',hv,hv'⟩ := hc
  let ul := (b.step F c).ul
  let uh := (b.step F c).uh
  have hul : ul ≤ u := by
    simp only [ul,Rect.step]
    split
    · exact max_le hu (improve_lo s h.2.1 hv')
    · exact hu
  have huh : u ≤ uh := by
    simp only [uh,Rect.step]
    split
    · exact le_min hu' (improve_hi s h hy hv ‹_›)
    · exact hu'
  have hr : v ≤ b.prodHi F/(max 1 ul) := by
    rw [Nat.le_div_iff_mul_le (Nat.zero_lt_one.trans_le (le_max_left _ _)),mul_comm]
    exact (Nat.mul_le_mul_right _ (max_le (s.yp.pos.trans_le s.yu) hul)).trans hp'
  have hlv : b.sumLo F-uh ≤ v := by omega
  have hhv : v ≤ b.sumHi F-ul := by omega
  refine ⟨hul,huh,max_le (max_le hv (Nat.div_le_of_le_mul ?_))
    (max_le (hul.trans s.uv) hlv),
      le_min (le_min hv' ?_) (le_min ?_ hhv)⟩
  · exact hp.trans (Nat.mul_le_mul_right _ huh)
  · exact s.v_bound.trans (Nat.mul_le_mul (A_mono h.2.1) huh)
  · exact hr

def Rect.enclose (b : Rect) (F : Param) := b.step F (b.step F (b.step F (b.init F)))

theorem enclose_sound (s : Case F n y u v) (h : b.Holds y (rad n)) (hy : F.B < b.y0) :
    (b.enclose F).Holds u v :=
  refine_once s h hy (refine_once s h hy (refine_once s h hy (initial s h hy)))

end Z12Gen

end Conjectures.OddPerfect.ZelinskyZ12First103
