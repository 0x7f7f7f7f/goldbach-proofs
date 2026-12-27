import Conjectures.GaussianBeal.QuarticSevenHigh.Lines

namespace GQ7H.FastCross

private def miss (p mask n : ℕ) : Bool :=
  ((mask >>> (n % p)) &&& 1) == 0

private def obstruct (n j : ℕ) : Bool :=
  if j = 0 then n == 0 || miss 7 67 n || miss 13 4387 n || miss 19 268675 n ||
    miss 31 1753317655 n || miss 37 71613566275 n
  else decide (j^3 < n ∧ n < (j+1)^3)

private def quot (x y : G) : G :=
  let z := x * star y
  ⟨z.re / y.norm, z.im / y.norm⟩

/-- Small determinant bound with either a local cube obstruction or an integer gap. -/
def test (c : G) (f : Form) (r s : G) (g j : ℕ) : Bool :=
  let k := c^3
  let v := V f r s
  let w := quot v k
  decide (0 < N c ∧ (r ≠ 0 ∨ s ≠ 0) ∧ 0 < g ∧ v = k*w ∧
    g^4 * (4*g^2*(N w*2^67 + N (UAt f r s)) + 72*2^44*N (H f r s)) <
      64*N c*N k^2) && obstruct (N w) j

private theorem miss_false (p m : ℕ) (hp : 0 < p)
    (h : ∀ i : Fin p, miss p m (i.val^3) = false) (t : ℕ) :
    miss p m (t^3) = false := by
  have k := h ⟨t % p, Nat.mod_lt _ hp⟩
  change miss p m ((t % p)^3) = false at k
  unfold miss at k ⊢
  rw [Nat.pow_mod]
  exact k

private theorem not_cube (t j : ℕ) (ht : t ≠ 0) : obstruct (t^3) j = false := by
  unfold obstruct
  split
  · rw [miss_false 7 67 (by decide) (by decide),
        miss_false 13 4387 (by decide) (by decide),
        miss_false 19 268675 (by decide) (by decide),
        miss_false 31 1753317655 (by decide) (by decide),
        miss_false 37 71613566275 (by decide) (by decide)]
    simp [ht]
  · apply decide_eq_false
    rintro ⟨a,b⟩
    rcases le_or_gt t j with h|h
    · exact a.not_ge (Nat.pow_le_pow_left h 3)
    · exact b.not_ge (Nat.pow_le_pow_left h 3)

private theorem nm (a b : G) : N (a*b) = N a * N b := by
  unfold N
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]

private theorem np (a : G) (n : ℕ) : N (a^n) = N a ^ n := by
  induction n with
  | zero => simp [N]
  | succ n ih => rw [pow_succ, nm, ih, pow_succ]

private theorem nc (n : ℕ) : N (n : G) = n^2 := by
  unfold N
  rw [Zsqrtd.norm_natCast, Int.natAbs_mul, pow_two]; simp

private theorem nz (x : G) : 0 < N x ↔ x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, N, Ne, Int.natAbs_eq_zero, GaussianInt.norm_eq_zero]

private theorem parallelogram (x y : G) : N (x-y) + N (x+y) = 2*(N x + N y) := by
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, N, GaussianInt.abs_natCast_norm]
  simp only [Zsqrtd.norm_def, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_add, Zsqrtd.im_add]
  ring

private theorem nsub (x y : G) : N (x-y) ≤ 2*(N x + N y) :=
  (Nat.le_add_right _ _).trans (parallelogram x y).le

private theorem nadd (x y : G) : N (x+y) ≤ 2*(N x + N y) :=
  (Nat.le_add_left _ _).trans (parallelogram x y).le

set_option maxHeartbeats 1000000 in
private theorem covariant (f : Form) (p q : G) :
    (UAt f p q)^2 = 4*(H f p q)^3 + Disc f*(V f p q)^2 := by
  unfold UAt J H V Disc
  ring

private theorem bounds (c : G) (f : Form) (p q : G) (h : Hit c f p q) :
    N (H f p q) ≤ 2^44 ∧ N (UAt f p q) ≤ 2^67 := by
  constructor
  · have a := nsub ((H f p q)^3 + c^7) (c^7)
    rw [add_sub_cancel_right, np, np] at a
    apply (pow_le_pow_iff_left₀ (n := 3) (Nat.zero_le _) (Nat.zero_le _) (by decide)).mp
    refine a.trans ?_
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add h.height.le h.heightC.le)).trans (by decide)
  · have a : (UAt f p q)^2 = 4*((H f p q)^3+c^7) := by
      rw [covariant, h.dc, h.value]
      ring
    apply (pow_le_pow_iff_left₀ (n := 2) (Nat.zero_le _) (Nat.zero_le _) (by decide)).mp
    rw [← np, a, nm, show N 4 = 16 by decide]
    exact (Nat.mul_le_mul_left _ h.height.le).trans (by decide)

private theorem lower (d k c g x y : ℕ) (hd : 0 < d) (hk : k ≤ g^2*d)
    (hv : 64*c*d^3 ≤ 4*k*x + 72*d*y) :
    64*c*k^2 ≤ g^4*(4*g^2*x + 72*y) := by
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    _ ≤ 64*c*(g^2*d)^2*d :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _))
    _ = g^4*(64*c*d^3) := by ring
    _ ≤ g^4*(4*k*x+72*d*y) := Nat.mul_le_mul_left _ hv
    _ ≤ g^4*(4*(g^2*d)*x+72*d*y) := Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)) _)
    _ = _ := by ring

private theorem cross_bound (c : G) (f : Form) (p q r s w : G)
    (h : Hit c f p q) (hv : V f r s = c^3*w) :
    64*N c*N (p*s-q*r)^3 ≤
      4*N (c^3)*(N w*2^67 + N (UAt f r s)) +
      72*N (p*s-q*r)*(2^44*N (H f r s)) := by
  let D := p*s-q*r
  have eq : 8*c*D^3 = c^3*(UAt f p q*w + UAt f r s) - 6*D*H f p q*H f r s := by
    have hh := Lines.cross f p q r s
    rw [h.dc, h.value, hv] at hh
    unfold D UAt
    rw [h.value, hv]
    linear_combination 2*hh
  obtain ⟨hh,hu⟩ := bounds c f p q h
  have hx : N (UAt f p q*w + UAt f r s) ≤ 2*(N w*2^67 + N (UAt f r s)) := by
    refine (nadd _ _).trans ?_
    rw [nm, mul_comm (N (UAt f p q))]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _)
  calc
    _ = N (8*c*D^3) := by rw [nm, nm, np, show N 8 = 64 by decide]
    _ ≤ 2*(N (c^3)*N (UAt f p q*w + UAt f r s) +
          36*N D*N (H f p q)*N (H f r s)) := by
        rw [eq]
        refine (nsub _ _).trans ?_
        rw [nm, nm, nm, nm, show N 6 = 36 by decide]
    _ ≤ 2*(N (c^3)*(2*(N w*2^67 + N (UAt f r s))) +
          36*N D*2^44*N (H f r s)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hx)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)))
    _ = _ := by unfold D; ring

private theorem on_line (c : G) (f : Form) (p q r s w : G)
    (h : Hit c f p q) (hc : 0 < N c) (hrs : r ≠ 0 ∨ s ≠ 0)
    (hv : V f r s = c^3*w) (he : p*s-q*r = 0) :
    ∃ t : ℕ, t ≠ 0 ∧ N w = t^3 := by
  obtain ⟨u,v,hprim⟩ := h.prim
  let t := u*r+v*s
  have hr : r = t*p := by
    unfold t
    linear_combination -r*hprim - v*he
  have hs : s = t*q := by
    unfold t
    linear_combination -s*hprim + u*he
  have ht : t ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hr hs
    exact hrs.elim (fun h' => h' hr) (fun h' => h' hs)
  have hw : w = -(t^3) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 ((nz c).mp hc))
    calc
      _ = V f r s := hv.symm
      _ = t^3*V f p q := by rw [hr,hs]; unfold V; ring
      _ = _ := by rw [h.value]; ring
  refine ⟨N t, ((nz t).mpr ht).ne', ?_⟩
  rw [hw, ← np]
  unfold N
  rw [Zsqrtd.norm_neg]

theorem sound (c : G) (f : Form) (p q : G) (h : Hit c f p q) (r s : G) (g j : ℕ)
    (hr : OnRay c p q ⟨(g:G)*r,(g:G)*s⟩) (ht : test c f r s g j = true) : False := by
  unfold test at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  let w := quot (V f r s) (c^3)
  obtain ⟨⟨hc,hrs,hg,hv,hi⟩,ho⟩ := ht
  have he : p*s-q*r = 0 := by
    by_contra hd
    change c^3 ∣ p*((g:G)*s) - q*((g:G)*r) at hr
    rw [show p*((g:G)*s)-q*((g:G)*r) = (g:G)*(p*s-q*r) by ring] at hr
    obtain ⟨a,ha⟩ := hr
    have hk : N (c^3) ≤ g^2*N (p*s-q*r) := by
      refine Nat.le_of_dvd (Nat.mul_pos (pow_pos hg 2) ((nz _).mpr hd)) ⟨N a, ?_⟩
      rw [← nc, ← nm, ha, nm]
    have hl := lower _ _ _ _ _ _ ((nz _).mpr hd) hk (cross_bound c f p q r s w h hv)
    rw [← mul_assoc 72] at hl
    exact hi.not_ge hl
  obtain ⟨t,ht',hw⟩ := on_line c f p q r s w h hc hrs hv he
  change obstruct (N w) j = true at ho
  rw [hw, not_cube t j ht'] at ho
  contradiction

end GQ7H.FastCross
