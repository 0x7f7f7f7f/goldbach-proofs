import Conjectures.GaussianBeal.QuarticThirteen.CQBoxes

namespace QuarticOdd

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem boxMul (x y : G) : N (x*y) = N x * N y := by
  unfold N
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem boxCast (t : ℕ) : N (t : G) = t^2 := by
  unfold N
  rw [Zsqrtd.norm_natCast, Int.natAbs_mul, pow_two] <;> simp

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem boxSub (x y : G) : N (x-y) ≤ 2 * (N x + N y) := by
  have hp : N (x-y) + N (x+y) = 2 * (N x + N y) := by
    apply Nat.cast_injective (R := ℤ)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, N, GaussianInt.abs_natCast_norm]
    simp only [Zsqrtd.norm_def, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_add, Zsqrtd.im_add]
    ring
  exact (Nat.le_add_right _ _).trans hp.le

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem boxBound (p q : G) (u : Box) (h : InBox p q u) (a b : G) :
    u.t^2 * N (a*q-b*p) * u.d^2 ≤
      2 * (N ((u.t : G)*a-u.r*b) * u.y^2 * u.d^2 + N b * (u.s*u.t)^2) := by
  have he : (u.t : G) * (a*q-b*p) =
      ((u.t : G)*a-u.r*b)*q - b*((u.t : G)*p-u.r*q) := by ring
  calc
    _ = N (((u.t : G)*a-u.r*b)*q - b*((u.t : G)*p-u.r*q)) * u.d^2 := by
      rw [← he, boxMul, boxCast]
    _ ≤ 2 * (N (((u.t : G)*a-u.r*b)*q) +
        N (b*((u.t : G)*p-u.r*q))) * u.d^2 :=
      Nat.mul_le_mul_right _ (boxSub _ _)
    _ = 2 * (N ((u.t : G)*a-u.r*b) * N q * u.d^2 +
        N b * (N ((u.t : G)*p-u.r*q) * u.d^2)) := by
      rw [boxMul ((u.t : G)*a-u.r*b) q, boxMul b ((u.t : G)*p-u.r*q)]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.1))
      (Nat.mul_le_mul_left _ h.2))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private def axis (m : ℕ) : List ℤ :=
  (List.range (2*m+1)).map fun (i : ℕ) => (i : ℤ) - (m : ℤ)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem memAxis (x : ℤ) (m : ℕ) (h : x.natAbs ≤ m) : x ∈ axis m := by
  unfold axis
  rw [List.mem_map]
  refine ⟨(x + (m : ℤ)).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def circle (n : ℕ) : List G :=
  let l := axis n.sqrt
  (l.flatMap fun i => l.map fun j => (⟨i,j⟩ : G)).filter fun z => decide (N z ≤ n)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem inCircle (x : G) (n : ℕ) (h : N x ≤ n) : x ∈ circle n := by
  have hs := h
  rw [N, GaussianInt.natAbs_norm_eq] at hs
  have hr : x.re.natAbs ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hi : x.im.natAbs ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  unfold circle
  refine List.mem_filter.mpr ⟨?_, decide_eq_true h⟩
  refine List.mem_flatMap.mpr ⟨x.re, memAxis _ _ hr, ?_⟩
  exact List.mem_map.mpr ⟨x.im, memAxis _ _ hi, rfl⟩

end QuarticOdd
