import Conjectures.OddPerfect.ZelinskyZ12First397.BoxBounds397

namespace Conjectures.OddPerfect.ZelinskyZ12First397

/-! From a rectangle in y and R obtain a box in the individual primes.
The u upper bound exploits the gap equation twice and does not need
a square-root approximation. -/
namespace Z12Box397
open Z12Reduce

def Rect.Holds (b : Rect) (y R : ℕ) :=
  b.y0 ≤ y ∧ y ≤ b.y1 ∧ b.lo ≤ R ∧ R ≤ b.hi

def Rect.prodLo (b : Rect) := b.lo/(K*b.y1)
def Rect.prodHi (b : Rect) := b.hi/(K*b.y0)
def Rect.sumLo (b : Rect) := 1+(E b.y0*b.prodLo + 1)/A b.y1
def Rect.sumHi (b : Rect) := 1+(E b.y1*b.prodHi + 1)/A b.y0
def Rect.uLo (b : Rect) := max b.y0 (A b.y1/E b.y1)
def Rect.u0 (b : Rect) := min (2*A b.y0/E b.y0) (b.sumHi/2)
def Rect.v0 (b : Rect) := b.sumLo-b.u0
def Rect.uHi (b : Rect) :=
  if A b.y0 < E b.y0*b.v0 then
    min b.u0 (A b.y0*b.v0/(E b.y0*b.v0-A b.y0))
  else b.u0
def Rect.vLo (b : Rect) := max b.v0 (b.prodLo/b.uHi)
def Rect.vHi (b : Rect) := min (b.sumHi-b.uLo) (A b.y1*b.uHi)

private theorem E_mono {a b : ℕ} (h : a ≤ b) : E a ≤ E b := Nat.sub_le_sub_right h _
private theorem A_mono {a b : ℕ} (h : a ≤ b) : A a ≤ A b :=
  Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _)

private theorem cross {a b : ℕ} (ha : B < a) (hab : a ≤ b) :
    E a * A b ≤ E b * A a := by
  have hB : 1 ≤ B := by decide
  have ht : B*(B-1)*a ≤ B*(B-1)*b := Nat.mul_le_mul_left _ hab
  unfold E A
  zify [hB,ha.le,ha.le.trans hab,hB.trans ha.le,(hB.trans ha.le).trans hab] at ht ⊢
  linarith only [ht]

variable {n y u v : ℕ} {b : Rect}

theorem prod_bounds (s : Case n y u v) (h : b.Holds y (rad n)) (hy : B < b.y0) :
    b.prodLo ≤ u*v ∧ u*v ≤ b.prodHi := by
  obtain ⟨hy₀,hy₁,hlo,hhi⟩ := h
  rw [s.product] at hlo hhi
  refine ⟨Nat.div_le_of_le_mul (hlo.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hy₁))),?_⟩
  have hp := Nat.mul_pos (by decide : 0 < K) (Nat.zero_lt_of_lt hy)
  rw [Rect.prodHi,Nat.le_div_iff_mul_le hp,mul_comm]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hy₀)).trans hhi

theorem sum_bounds (s : Case n y u v) (h : b.Holds y (rad n)) (hy : B < b.y0) :
    b.sumLo ≤ u+v ∧ u+v ≤ b.sumHi := by
  obtain ⟨hl,hh⟩ := prod_bounds s h hy
  have hs : E y*(u*v)+1 = A y*(u+v-1) := by
    have hsum := s.sum
    rw [Nat.mul_sub, Nat.mul_one]
    omega
  have ha : 0 < A b.y0 := Nat.mul_pos (by decide : 0 < B)
    (Nat.sub_pos_of_lt ((by decide : 1 ≤ B).trans_lt hy))
  constructor
  · have hx : (E b.y0*b.prodLo+1)/A b.y1 ≤ u+v-1 := by
      apply Nat.div_le_of_le_mul
      exact (Nat.add_le_add_right (Nat.mul_le_mul (E_mono h.1) hl) 1).trans
        (hs.trans_le (Nat.mul_le_mul_right _ (A_mono h.2.1)))
    have hu := s.yp.pos.trans_le s.yu
    unfold Rect.sumLo
    omega
  · have hx : u+v-1 ≤ (E b.y1*b.prodHi+1)/A b.y0 := by
      apply (Nat.le_div_iff_mul_le ha).mpr
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_right _ (A_mono h.1)).trans
        (hs.symm.trans_le (Nat.add_le_add_right (Nat.mul_le_mul (E_mono h.2.1) hh) 1))
    unfold Rect.sumHi
    omega

theorem u_initial (s : Case n y u v) (h : b.Holds y (rad n)) (hy : B < b.y0) :
    b.uLo ≤ u ∧ u ≤ b.u0 ∧ b.v0 ≤ v := by
  obtain ⟨hl,hh⟩ := sum_bounds s h hy
  have hu : u ≤ b.u0 := by
    refine le_min ?_ ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by
      have huv := s.uv
      omega))
    apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hy)).mpr
    rw [mul_comm]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < E y from Nat.sub_pos_of_lt s.yB)
    calc
      _ = (E y*u)*E b.y0 := by unfold E; ring
      _ ≤ 2*A y*E b.y0 := Nat.mul_le_mul_right _ s.uHi
      _ = 2*(E b.y0*A y) := by ring
      _ ≤ 2*(E y*A b.y0) := Nat.mul_le_mul_left 2 (cross hy h.1)
      _ = _ := by ring
  refine ⟨max_le (h.1.trans s.yu) (Nat.div_le_of_le_mul ?_),hu,Nat.sub_le_iff_le_add.mpr (by omega)⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < E y from Nat.sub_pos_of_lt s.yB)
  calc
    _ ≤ E b.y1*A y := cross s.yB h.2.1
    _ ≤ E b.y1*(E y*u) := Nat.mul_le_mul_left _ s.uLo.le
    _ = _ := by ring

theorem u_refined (s : Case n y u v) (h : b.Holds y (rad n)) (hy : B < b.y0) :
    u ≤ b.uHi := by
  obtain ⟨_,hu,hv⟩ := u_initial s h hy
  unfold Rect.uHi
  split
  swap
  · exact hu
  rename_i hm
  have hsum := s.sum
  have hcore : E b.y0*(u*v) ≤ A b.y0*(u+v) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < E y from Nat.sub_pos_of_lt s.yB)
    calc
      _ = E b.y0*(E y*(u*v)) := by ring
      _ ≤ E b.y0*(A y*(u+v)) := Nat.mul_le_mul_left _ (by omega)
      _ = E b.y0*A y*(u+v) := by ring
      _ ≤ E y*A b.y0*(u+v) := Nat.mul_le_mul_right _ (cross hy h.1)
      _ = _ := by ring
  have hmove : E b.y0*b.v0*u ≤ A b.y0*b.v0 + A b.y0*u := by
    apply Nat.le_of_mul_le_mul_right _ (s.yp.pos.trans_le (s.yu.trans s.uv))
    calc
      _ = E b.y0*(u*v)*b.v0 := by ring
      _ ≤ A b.y0*(u+v)*b.v0 := Nat.mul_le_mul_right _ hcore
      _ = A b.y0*b.v0*v + A b.y0*u*b.v0 := by ring
      _ ≤ A b.y0*b.v0*v + A b.y0*u*v := Nat.add_le_add_left
        (Nat.mul_le_mul_left _ hv) _
      _ = _ := by ring
  refine le_min hu ((Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hm)).mpr ?_)
  rw [mul_comm,Nat.sub_mul]
  omega

theorem uv_bounds (s : Case n y u v) (h : b.Holds y (rad n)) (hy : B < b.y0) :
    b.uLo ≤ u ∧ u ≤ b.uHi ∧ b.vLo ≤ v ∧ v ≤ b.vHi := by
  obtain ⟨hul,_,hvl⟩ := u_initial s h hy
  have huh := u_refined s h hy
  have hvh := (sum_bounds s h hy).2
  refine ⟨hul,huh,max_le hvl (Nat.div_le_of_le_mul ?_),le_min (by omega) ?_⟩
  · exact (prod_bounds s h hy).1.trans (Nat.mul_le_mul_right _ huh)
  · exact s.v_bound.trans (Nat.mul_le_mul (A_mono h.2.1) huh)

end Z12Box397

end Conjectures.OddPerfect.ZelinskyZ12First397
