import Mathlib

section
noncomputable section
namespace TriOrbit

abbrev F (k : Type) [Field k] := LaurentSeries k
abbrev V (k : Type) [Field k] := Fin 8 → F k
abbrev N (k : Type) [Field k] := V k × V k × V k

variable {k : Type} [Field k]

def wt (l p q : ℕ) : Fin 8 → ℤ :=
  if l = 0 then 0
  else if l = p then ![2, 0, 0, 0, 0, 0, 0, -2]
  else if l = q then ![1, 1, 1, -1, 1, -1, -1, -1]
  else ![1, 1, 1, 1, -1, -1, -1, -1]

def Lo (b : ℤ) (x : F k) := ∀ j : ℤ, 2 * j < b → x.coeff j = 0
def Level (d : ℤ) (s t : F k) := Lo (-d) s ∧ Lo (-d-1) t
def Lat (w : Fin 8 → ℤ) (d : ℤ) (v : V k) := ∀ i, Lo (w i - d) (v i)
def Intg (l : ℕ) (A B : ℤ) (x : N k) :=
  Lat (wt l 2 4) A x.1 ∧ Lat (wt l 4 2) B x.2.1 ∧ Lat (wt l 1 2) (A+B) x.2.2

def M (c : F k) (x : V k) : V k :=
  ![c * x 6, x 0 + c * x 7, x 1, x 2, x 2, x 3 + x 4, x 5, x 6]

def cross (u v : V k) : V k :=
        ![u 0 * v 3 + u 1 * v 2 + u 2 * v 1 + u 3 * v 0,
          u 0 * v 5 + u 1 * v 4 + u 4 * v 1 + u 5 * v 0,
          u 0 * v 6 + u 2 * v 4 + u 4 * v 2 + u 6 * v 0,
          u 1 * v 6 + u 2 * v 5 + u 4 * v 3 + u 7 * v 0,
          u 0 * v 7 + u 3 * v 4 + u 5 * v 2 + u 6 * v 1,
          u 1 * v 7 + u 3 * v 5 + u 5 * v 3 + u 7 * v 1,
          u 2 * v 7 + u 3 * v 6 + u 6 * v 3 + u 7 * v 2,
          u 4 * v 7 + u 5 * v 6 + u 6 * v 5 + u 7 * v 4]

def e : V k := ![1, 0, 0, 0, 0, 0, 0, 0]

def mul (x y : N k) : N k :=
        (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2 + cross x.1 y.2.1)

def change (c : F k) (x : N k) : N k :=
        (M c x.1, M c x.2.1, M c x.2.2 + cross x.1 e + cross e x.2.1 + cross x.1 (M c x.2.1))

def obs (c : F k) (x : N k) : N k := (e, e, 0) + change c x
def valid (c : F k) (l : ℕ) (A B : ℤ) (x : N k) := Intg l A B (obs c x)
def wall (c : F k) (l p : ℕ) (d : ℤ) : V k :=
  if d = 0 ∧ l = p then ![0, 0, 0, 0, 0, 0, c⁻¹, 0] else 0
def Normal (c : F k) (l : ℕ) (A B : ℤ) (x : N k) :=
  M c (x.1 - wall c l 2 A) = 0 ∧ M c (x.2.1 - wall c l 4 B) = 0

def K (c s t : F k) : V k := ![c*t,0,0,s,s,0,0,t]
def p₀ (c : F k) (x : V k) : F k := x 0 + c * x 7
def p₁ (x : V k) : F k := x 3 + x 4
def U (x : N k) : F k := x.1 3 + x.2.1 3
def T (x : N k) : F k := x.1 7 + x.2.1 7
def window (A B : ℤ) (s t : F k) (i : Fin (min A B).toNat) : k :=
  let j := -(A+B) + (i.val : ℤ)
  (if j % 2 = 0 then s else t).coeff (j / 2)
def rel (c : F k) (l : ℕ) (A B : ℤ) (x y : N k) :=
  ∃ h b : N k, change c h = 0 ∧ Intg l A B b ∧ mul (mul h x) b = y

end TriOrbit
end
end

section
namespace TriOrbit

variable {k : Type} [Field k]

theorem Lo.mono {a b : ℤ} {x : F k} (h : Lo a x) (hb : b ≤ a) : Lo b x :=
  fun j hj => h j (lt_of_lt_of_le hj hb)

theorem Lo.add {a : ℤ} {x y : F k} (hx : Lo a x) (hy : Lo a y) : Lo a (x+y) := by
  intro j hj
  rw [HahnSeries.coeff_add, hx j hj, hy j hj, zero_add]

theorem Lo.neg {a : ℤ} {x : F k} (hx : Lo a x) : Lo a (-x) := by
  intro j hj
  rw [HahnSeries.coeff_neg, hx j hj, neg_zero]

theorem lo_zero (a : ℤ) : Lo a (0 : F k) := by
  intro j _
  rfl

theorem lo_one : Lo 0 (1 : F k) := by
  intro j hj
  rw [HahnSeries.coeff_one, ite_eq_right (by omega)]

theorem Lo.le_order {a : ℤ} {x : F k} (hx : Lo a x) (hn : x ≠ 0) : a ≤ 2*x.order := by
  by_contra! h
  exact hn (HahnSeries.coeff_order_eq_zero.mp (hx x.order h))

theorem Lo.mul {a b : ℤ} {x y : F k} (hx : Lo a x) (hy : Lo b y) : Lo (a+b) (x*y) := by
  by_cases h : x = 0
  · rw [h, zero_mul]
    exact lo_zero _
  by_cases h' : y = 0
  · rw [h', mul_zero]
    exact lo_zero _
  intro j hj
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul h h']
  have := hx.le_order h
  have := hy.le_order h'
  omega

theorem lo_inv {c : F k} (hc : Lo 2 c) (h : c.coeff 1 ≠ 0) : Lo (-2) c⁻¹ := by
  have hn : c ≠ 0 := by rintro rfl; exact h rfl
  have hm := HahnSeries.order_mul hn (inv_ne_zero hn)
  rw [mul_inv_cancel₀ hn, HahnSeries.order_one] at hm
  have ho : c.order = 1 := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h)
    (by have := hc.le_order hn; omega)
  intro j hj
  apply HahnSeries.coeff_eq_zero_of_lt_order
  omega

end TriOrbit
end

section
namespace TriOrbit

variable {k : Type} [Field k] {w : Fin 8 → ℤ} {d : ℤ} {u v : V k}

theorem Lat.add (hu : Lat w d u) (hv : Lat w d v) : Lat w d (u+v) :=
  fun i => (hu i).add (hv i)

theorem lat_zero (w : Fin 8 → ℤ) (d : ℤ) : Lat w d (0 : V k) := fun _ => lo_zero _

theorem Lat.sub (hu : Lat w d u) (hv : Lat w d v) : Lat w d (u-v) := by
  rw [sub_eq_add_neg]
  exact hu.add (fun i => (hv i).neg)

theorem lat_neg (hu : Lat w d u) : Lat w d (-u) := fun i => (hu i).neg

theorem nz {c : F k} (h1 : c.coeff 1 ≠ 0) : c ≠ 0 := by
  rintro rfl
  exact h1 rfl

theorem M_zero (c : F k) : M c 0 = 0 := by
  funext i
  fin_cases i <;> simp [M]

theorem cross_zero (u : V k) : cross u 0 = 0 := by
  funext i
  fin_cases i <;> simp [cross]

theorem zero_cross (v : V k) : cross 0 v = 0 := by
  funext i
  fin_cases i <;> simp [cross]

variable [CharP k 2]

theorem charF (k : Type) [Field k] [CharP k 2] : CharP (F k) 2 :=
  charP_of_injective_algebraMap (algebraMap k (F k)).injective 2

theorem ker (c : F k) (u : V k) : M c u = 0 ↔ u = K c (u 3) (u 7) := by
  have := charF k
  constructor
  · intro h
    have hh (i) := congrFun h i
    have h0 : u 0 = c * u 7 := CharTwo.add_eq_zero.mp (hh 1)
    have h4 : u 4 = u 3 := (CharTwo.add_eq_zero.mp (show u 3 + u 4 = 0 from hh 5)).symm
    funext i
    fin_cases i
    · exact h0
    · exact hh 2
    · exact hh 3
    · rfl
    · exact h4
    · exact hh 6
    · exact hh 7
    · rfl
  · intro h
    rw [h]
    funext i
    fin_cases i <;> simp [M,K,CharTwo.add_self_eq_zero]

theorem image (c : F k) (u : V k) : p₀ c (M c u) = 0 ∧ p₁ (M c u) = 0 := by
  have := charF k
  simp [p₀,p₁,M,CharTwo.add_self_eq_zero]

theorem lift_central (c : F k) (x : V k) (h0 : p₀ c x = 0) (h1 : p₁ x = 0) :
    ∃ y, M c y = x := by
  have := charF k
  have h : x 0 = c * x 7 := CharTwo.add_eq_zero.mp h0
  have hh : x 3 = x 4 := CharTwo.add_eq_zero.mp h1
  refine ⟨![x 1,x 2,x 3,x 5,0,x 6,x 7,0],?_⟩
  funext i
  fin_cases i <;> simp [M,h,hh]

end TriOrbit
end

section
namespace TriOrbit

set_option maxHeartbeats 800000 in
theorem cross_lat {k : Type} [Field k] {l : ℕ} {A B : ℤ} {u v : V k}
    (hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 4)
    (hu : Lat (wt l 2 4) A u) (hv : Lat (wt l 4 2) B v) :
    Lat (wt l 1 2) (A+B) (cross u v) := by
  have term (i j t : Fin 8) (h : wt l 2 4 i + wt l 4 2 j = wt l 1 2 t) :
      Lo (wt l 1 2 t - (A+B)) (u i * v j) := by
    exact ((hu i).mul (hv j)).mono (by omega)
  intro t
  fin_cases t <;> norm_num [cross]
  all_goals
    refine Lo.add (Lo.add (Lo.add (term _ _ _ ?_) (term _ _ _ ?_))
      (term _ _ _ ?_)) (term _ _ _ ?_)
  all_goals rcases hl with rfl | rfl | rfl | rfl <;> decide +kernel

end TriOrbit
end

section
namespace TriOrbit
variable {k : Type} [Field k]

theorem M_add (c : F k) (x y : V k) : M c (x+y) = M c x + M c y := by
  funext i
  fin_cases i <;> simp [M] <;> ring

theorem cross_add (x y z : V k) : cross x (y+z) = cross x y + cross x z := by
  funext i
  fin_cases i <;> simp [cross] <;> ring

theorem add_cross (x y z : V k) : cross (x+y) z = cross x z + cross y z := by
  funext i
  fin_cases i <;> simp [cross] <;> ring

variable [CharP k 2]

set_option maxHeartbeats 800000 in
theorem M_cross (c : F k) (x y : V k) :
    M c (cross x y) = cross (M c x) y + cross x (M c y) := by
  have h2 : (2 : F k) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap k (F k)) (CharTwo.two_eq_zero (R := k))
  funext i
  fin_cases i <;> simp [M, cross] <;> ring_nf <;> simp [h2]

omit [CharP k 2] in
theorem mul_assoc_N (x y z : N k) : mul (mul x y) z = mul x (mul y z) := by
  simp only [mul, add_cross, cross_add, Prod.mk.injEq]
  exact ⟨by ac_rfl, by ac_rfl, by ac_rfl⟩

theorem obs_mul (c : F k) (x y : N k) :
    obs c (mul x y) =
      ((obs c x).1 + M c y.1, (obs c x).2.1 + M c y.2.1,
       (obs c x).2.2 + M c y.2.2 + cross (obs c x).1 y.2.1 +
         cross y.1 ((obs c x).2.1 + M c y.2.1)) := by
  have h2 : (2 : F k) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap k (F k)) (CharTwo.two_eq_zero (R := k))
  have hcancel (v : V k) : v + v = 0 := by
    funext i
    change v i + v i = 0
    rw [← two_mul, h2, zero_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [obs, TriOrbit.change, mul, Prod.fst_add, Prod.snd_add, M_add, M_cross,
    cross_add, add_cross, zero_add]
  · ac_rfl
  · ac_rfl
  have hshift (v : V k) : v + (cross x.1 (M c y.2.1) + cross x.1 (M c y.2.1)) = v := by
    rw [hcancel, add_zero]
  refine Eq.trans ?_ (hshift _)
  ac_rfl

end TriOrbit
end

section
namespace TriOrbit

variable {k : Type} [Field k] [CharP k 2] {c : F k} {l p q : ℕ} {d : ℤ}

private theorem weight_bounds (l p q : ℕ) :
    let w := wt l p q
    w 0 ≤ 2 + w 6 ∧ w 1 ≤ w 0 ∧ w 1 ≤ 2 + w 7 ∧ w 2 = w 1 ∧
    w 3 ≤ w 2 ∧ w 4 ≤ w 2 ∧ w 5 ≤ w 3 ∧ w 5 ≤ w 4 ∧ w 6 = w 5 ∧ w 7 ≤ w 6 ∧
    (w 0 ≤ w 1 ∨ w 7 ≤ w 1 - 2) ∧ (w 2 ≤ w 3 ∨ w 2 ≤ w 4) ∧
    (w 3 ≤ w 5 ∨ w 4 ≤ w 5) ∧ (w 6 ≤ w 7 ∨ w 6 ≤ w 0 - 2) := by
  unfold wt
  split_ifs <;> decide

theorem saturated (hc : Lo 2 c) (h1 : c.coeff 1 ≠ 0) (x : V k)
    (hx : Lat (wt l p q) d x) (h0 : p₀ c x = 0) (h34 : p₁ x = 0) :
    ∃ y, Lat (wt l p q) d y ∧ M c y = x := by
  have hc0 : c ≠ 0 := by rintro rfl; exact h1 rfl
  have hneg (z : F k) : -z = z := by
    ext j
    rw [HahnSeries.coeff_neg, CharTwo.neg_eq]
  have h07 : x 0 = c * x 7 := by
    unfold p₀ at h0
    exact (eq_neg_of_add_eq_zero_left h0).trans (hneg _)
  have h43 : x 3 = x 4 := by
    unfold p₁ at h34
    exact (eq_neg_of_add_eq_zero_left h34).trans (hneg _)
  obtain ⟨_, _, _, h21, _, _, _, _, h65, _, h01, h23, h35, h67⟩ := weight_bounds l p q
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b : F k, Lo (wt l p q 0 - d) a ∧
      Lo (wt l p q 7 - d) b ∧ a + c * b = x 1 := by
    rcases h01 with h | h
    · exact ⟨x 1, 0, (hx 1).mono (by omega), lo_zero _, by simp⟩
    · exact ⟨0, c⁻¹ * x 1, lo_zero _, ((lo_inv hc h1).mul (hx 1)).mono (by omega),
        by rw [zero_add, mul_inv_cancel_left₀ hc0]⟩
  have h2 : Lo (wt l p q 2 - d) (x 3) := by
    rcases h23 with h | h
    · exact (hx 3).mono (by omega)
    · rw [h43]
      exact (hx 4).mono (by omega)
  obtain ⟨u, v, hu, hv, huv⟩ : ∃ u v : F k, Lo (wt l p q 3 - d) u ∧
      Lo (wt l p q 4 - d) v ∧ u + v = x 5 := by
    rcases h35 with h | h
    · exact ⟨x 5, 0, (hx 5).mono (by omega), lo_zero _, add_zero _⟩
    · exact ⟨0, x 5, lo_zero _, (hx 5).mono (by omega), zero_add _⟩
  have h6 : Lo (wt l p q 6 - d) (x 7) := by
    rcases h67 with h | h
    · exact (hx 7).mono (by omega)
    · have he : c⁻¹ * x 0 = x 7 := by rw [h07, inv_mul_cancel_left₀ hc0]
      rw [← he]
      exact ((lo_inv hc h1).mul (hx 0)).mono (by omega)
  refine ⟨![a, x 2, x 3, u, v, x 6, x 7, b], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact (hx 2).mono (by change wt l p q 1 - d ≤ _; omega)
    · exact h2
    · exact hu
    · exact hv
    · exact (hx 6).mono (by change wt l p q 5 - d ≤ _; omega)
    · exact h6
    · exact hb
  · funext i
    fin_cases i
    · exact h07.symm
    · exact hab
    · rfl
    · rfl
    · exact h43
    · exact huv
    · rfl
    · rfl

omit [CharP k 2] in
theorem M_lat (hc : Lo 2 c) {x : V k} (hx : Lat (wt l p q) d x) :
    Lat (wt l p q) d (M c x) := by
  obtain ⟨h0, h1, h7, h2, h3, h4, h53, h54, h6, h76, _⟩ := weight_bounds l p q
  intro i
  fin_cases i
  · exact (hc.mul (hx 6)).mono (by change wt l p q 0 - d ≤ _; omega)
  · exact ((hx 0).mono (by change wt l p q 1 - d ≤ _; omega)).add
      ((hc.mul (hx 7)).mono (by change wt l p q 1 - d ≤ _; omega))
  · exact (hx 1).mono (by change wt l p q 2 - d ≤ _; omega)
  · exact (hx 2).mono (by change wt l p q 3 - d ≤ _; omega)
  · exact (hx 2).mono (by change wt l p q 4 - d ≤ _; omega)
  · exact ((hx 3).mono (by change wt l p q 5 - d ≤ _; omega)).add
      ((hx 4).mono (by change wt l p q 5 - d ≤ _; omega))
  · exact (hx 5).mono (by change wt l p q 6 - d ≤ _; omega)
  · exact (hx 6).mono (by change wt l p q 7 - d ≤ _; omega)

end TriOrbit
end

section
namespace TriOrbit

variable {k : Type} [Field k] {c : F k} {l p q : ℕ} {d : ℤ}

private theorem weights (q : ℕ) (hp : (l = 0 ∨ l = p) ↔ Even d) :
    let w := wt l p q
    w 7 = -(w 0) ∧ w 4 = -(w 3) ∧
    (((w 0 = 0 ∨ w 0 = 2) ∧ w 3 = 0 ∧ d % 2 = 0) ∨
      (w 0 = 1 ∧ (w 3 = 1 ∨ w 3 = -1) ∧ d % 2 ≠ 0)) := by
  rw [Int.even_iff] at hp
  unfold wt
  split_ifs <;> simp <;> omega

private theorem lo_shift {a b : ℤ} {x : F k} (h : Lo a x)
    (e : ∀ j : ℤ, 2*j < b → 2*j < a) : Lo b x :=
  fun j hj => h j (e j hj)

theorem K_lat (hc : Lo 2 c) (h1 : c.coeff 1 ≠ 0)
    (hp : (l = 0 ∨ l = p) ↔ Even d) {s t : F k} :
    Lat (wt l p q) d (K c s t) ↔ Level d s t := by
  have hn : c ≠ 0 := by rintro rfl; exact h1 rfl
  obtain ⟨hw7,hw4,hw⟩ := weights q hp
  constructor
  · intro h
    have h0 : Lo (wt l p q 0 - d) (c * t) := h 0
    have h3 : Lo (wt l p q 3 - d) s := h 3
    have h4 : Lo (wt l p q 4 - d) s := h 4
    have h7 : Lo (wt l p q 7 - d) t := h 7
    have ht := (lo_inv hc h1).mul h0
    rw [inv_mul_cancel_left₀ hn] at ht
    constructor
    · intro j hj
      by_cases he : 2*j < wt l p q 3 - d
      · exact h3 j he
      · exact h4 j (by omega)
    · intro j hj
      by_cases he : 2*j < wt l p q 7 - d
      · exact h7 j he
      · exact ht j (by omega)
  · rintro ⟨hs,ht⟩ i
    fin_cases i <;> simp [K] <;> first
      | exact lo_zero _
      | exact lo_shift (hc.mul ht) (by intros; omega)
      | exact lo_shift hs (by intros; omega)
      | exact lo_shift ht (by intros; omega)

theorem p_level (hc : Lo 2 c) (hp : (l = 0 ∨ l = p) ↔ Even d)
    {x : V k} (hx : Lat (wt l p q) d x) : Level d (p₀ c x) (p₁ x) := by
  obtain ⟨hw7,hw4,hw⟩ := weights q hp
  exact ⟨((hx 0).mono (by omega)).add ((hc.mul (hx 7)).mono (by omega)),
    ((hx 3).mono (by omega)).add ((hx 4).mono (by omega))⟩

theorem p_onto (hc : Lo 2 c) (h1 : c.coeff 1 ≠ 0)
    (hp : (l = 0 ∨ l = p) ↔ Even d) {s t : F k} (h : Level d s t) :
    ∃ x : V k, Lat (wt l p q) d x ∧ p₀ c x = s ∧ p₁ x = t := by
  have hn : c ≠ 0 := by rintro rfl; exact h1 rfl
  obtain ⟨hw7,hw4,hw⟩ := weights q hp
  obtain ⟨hs,ht⟩ := h
  refine ⟨![if wt l p q 0 = 2 then 0 else s, 0, 0,
    if wt l p q 3 ≤ 0 then t else 0, if wt l p q 3 ≤ 0 then 0 else t,
    0, 0, if wt l p q 0 = 2 then c⁻¹ * s else 0], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> (try split_ifs) <;> first
      | exact lo_zero _
      | exact lo_shift hs (by intros; omega)
      | exact lo_shift ht (by intros; omega)
      | exact lo_shift ((lo_inv hc h1).mul hs) (by intros; omega)
  · by_cases he : wt l p q 0 = 2 <;> simp [p₀, he, mul_inv_cancel_left₀ hn]
  · by_cases he : wt l p q 3 ≤ 0 <;> simp [p₁, he]

end TriOrbit
end

section
namespace TriOrbit

variable {k : Type} [Field k] [CharP k 2] {c : F k} {l p q : ℕ} {d : ℤ}

theorem wall_lat (hc : Lo 2 c) (h1 : c.coeff 1 ≠ 0)
    (hp : (l = 0 ∨ l = p) ↔ Even d) (hd : 0 ≤ d) (hp0 : p ≠ 0) :
    Lat (wt l p q) d (e + M c (wall c l p d)) := by
  have hc0 : c ≠ 0 := by rintro rfl; exact h1 rfl
  by_cases h : d = 0 ∧ l = p
  · obtain ⟨rfl, rfl⟩ := h
    have htwo : (1 : F k) + 1 = 0 := by
      ext j
      rw [HahnSeries.coeff_add, CharTwo.add_self_eq_zero]
      rfl
    have heq : e + M c (wall c l l 0) = ![0,0,0,0,0,0,0,c⁻¹] := by
      funext i
      fin_cases i <;> simp [wall, M, e, hc0, htwo]
    rw [heq, wt, ite_eq_right hp0, ite_eq_left rfl]
    intro i
    fin_cases i
    all_goals first | exact lo_zero _ | exact lo_inv hc h1
  · have hw : wt l p q 0 ≤ d := by
      rw [Int.even_iff] at hp
      unfold wt
      split_ifs <;> norm_num <;> omega
    have heq : e + M c (wall c l p d) = e := by
      funext i
      fin_cases i <;> simp [wall, h, M, e]
    rw [heq]
    intro i
    fin_cases i
    · exact lo_one.mono (sub_nonpos.mpr hw)
    all_goals exact lo_zero _

end TriOrbit
end

section
namespace TriOrbit

variable {k : Type} [Field k] {A B : ℤ}

theorem window_eq (ha : 0 ≤ A) (hb : 0 ≤ B) {s t s' t' : F k}
    (h : Level (A+B) s t) (h' : Level (A+B) s' t') :
    window A B s t = window A B s' t' ↔ Level (max A B) (s-s') (t-t') := by
  constructor
  · intro hw
    constructor
    · intro j hj
      rw [HahnSeries.coeff_sub, sub_eq_zero]
      by_cases low : 2*j < -(A+B)
      · rw [h.1 j low, h'.1 j low]
      let i : Fin (min A B).toNat := ⟨(2*j+A+B).toNat, by omega⟩
      have hi : -(A+B) + (i.val : ℤ) = 2*j := by dsimp [i]; omega
      have hiw := congrFun hw i
      dsimp only [window] at hiw
      rw [hi, ite_eq_left (show 2*j % 2 = 0 by omega), ite_eq_left (show 2*j % 2 = 0 by omega),
        show 2*j/2 = j by omega] at hiw
      exact hiw
    · intro j hj
      rw [HahnSeries.coeff_sub, sub_eq_zero]
      by_cases low : 2*j < -(A+B)-1
      · rw [h.2 j low, h'.2 j low]
      let i : Fin (min A B).toNat := ⟨(2*j+1+A+B).toNat, by omega⟩
      have hi : -(A+B) + (i.val : ℤ) = 2*j+1 := by dsimp [i]; omega
      have hiw := congrFun hw i
      dsimp only [window] at hiw
      rw [hi, ite_eq_right (show (2*j+1) % 2 ≠ 0 by omega), ite_eq_right (show (2*j+1) % 2 ≠ 0 by omega),
        show (2*j+1)/2 = j by omega] at hiw
      exact hiw
  · intro hd
    funext i
    have hi := i.isLt
    dsimp only [window]
    split
    · apply sub_eq_zero.mp
      rw [← HahnSeries.coeff_sub]
      exact hd.1 _ (by omega)
    · apply sub_eq_zero.mp
      rw [← HahnSeries.coeff_sub]
      exact hd.2 _ (by omega)

theorem window_onto (ha : 0 ≤ A) (hb : 0 ≤ B)
    (z : Fin (min A B).toNat → k) :
    ∃ s t : F k, Level (A+B) s t ∧ window A B s t = z := by
  let pick : ℤ → k := fun u =>
    if hu : 0 ≤ u ∧ u < min A B then z ⟨u.toNat, by omega⟩ else 0
  have low (u : ℤ) (hu : u < 0) : pick u = 0 := by
    exact dite_eq_right (fun h => hu.not_ge h.1)
  have at_index (i : Fin (min A B).toNat) : pick i.val = z i := by
    have hi := i.isLt
    dsimp only [pick]
    rw [dite_eq_left (by omega)]
    congr 1
  have supp (d : ℤ) (hd : 0 ≤ d) :
      BddBelow (Function.support (fun j : ℤ => pick (2*j+d))) := by
    refine ⟨-d, ?_⟩
    intro j hj
    by_contra! h
    exact hj (low _ (by omega))
  let series (d : ℤ) (hd : 0 ≤ d) : F k :=
    HahnSeries.mk (fun j => pick (2*j+d)) (Set.IsWF.isPWO (supp d hd).wellFoundedOn_lt)
  have hsum := add_nonneg ha hb
  refine ⟨series (A+B) hsum, series (A+B+1) (by omega), ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    exact low (2*j+(A+B)) (by omega)
  · intro j hj
    exact low (2*j+(A+B+1)) (by omega)
  · funext i
    dsimp only [window]
    split
    · change pick (2*((-(A+B)+(i.val:ℤ))/2)+(A+B)) = z i
      exact (congrArg pick (show 2*((-(A+B)+(i.val:ℤ))/2)+(A+B) = i.val by omega)).trans
        (at_index i)
    · change pick (2*((-(A+B)+(i.val:ℤ))/2)+(A+B+1)) = z i
      exact (congrArg pick (show 2*((-(A+B)+(i.val:ℤ))/2)+(A+B+1) = i.val by omega)).trans
        (at_index i)

end TriOrbit
end

section
noncomputable section

namespace TriOrbit

variable {k : Type} [Field k] {c : F k} {l : ℕ} {A B : ℤ} {x y : N k}

private theorem mul_zero_N (x : N k) : mul x 0 = x := by
  simp [mul, cross_zero]

private theorem zero_mul_N (x : N k) : mul 0 x = x := by
  simp [mul, zero_cross]

private def back (x : N k) : N k :=
  (-x.1, -x.2.1, -(x.2.2 + cross x.1 (-x.2.1)))

private theorem mul_back (x : N k) : mul x (back x) = 0 := by
  refine Prod.ext (add_neg_cancel _) (Prod.ext (add_neg_cancel _) ?_)
  change x.2.2 + -(x.2.2 + cross x.1 (-x.2.1)) + cross x.1 (-x.2.1) = 0
  abel

private theorem back_mul (x : N k) : mul (back x) x = 0 := by
  have h : x = back (back x) := calc
    x = mul x (mul (back x) (back (back x))) := by rw [mul_back, mul_zero_N]
    _ = back (back x) := by rw [← mul_assoc_N, mul_back, zero_mul_N]
  exact (congrArg (mul (back x)) h).trans (mul_back _)

private theorem obs_eq_zero (x : N k) : obs c x = obs c 0 ↔ TriOrbit.change c x = 0 := by
  have hz : TriOrbit.change c 0 = 0 := by
    simp [TriOrbit.change, M_zero, zero_cross, cross_zero]
  rw [obs, obs, add_right_inj, hz]

variable [CharP k 2]

private theorem obs_right (h : obs c x = obs c y) (b : N k) :
    obs c (mul x b) = obs c (mul y b) := by
  rw [obs_mul, obs_mul, h]

theorem rel_iff : rel c l A B x y ↔ ∃ b, Intg l A B b ∧ obs c (mul x b) = obs c y := by
  constructor
  · rintro ⟨h, b, hh, hb, rfl⟩
    refine ⟨b, hb, ?_⟩
    have he := obs_right ((obs_eq_zero h).mpr hh) (mul x b)
    rw [zero_mul_N] at he
    rw [mul_assoc_N, he]
  · rintro ⟨b, hb, h⟩
    refine ⟨mul y (back (mul x b)), b, ?_, hb, ?_⟩
    · apply (obs_eq_zero _).mp
      have he := obs_right h.symm (back (mul x b))
      rwa [mul_back] at he
    · rw [mul_assoc_N, mul_assoc_N, back_mul, mul_zero_N]

theorem rel_equiv (c : F k) (A B : ℤ) (hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 4) :
    Equivalence (rel c l A B) := by
  constructor
  · intro x
    apply rel_iff.mpr
    exact ⟨0, ⟨lat_zero _ _, lat_zero _ _, lat_zero _ _⟩, by rw [mul_zero_N]⟩
  · intro x y h
    obtain ⟨b, hb, he⟩ := rel_iff.mp h
    have hn := lat_neg hb.2.1
    refine rel_iff.mpr ⟨back b, ⟨lat_neg hb.1, hn, lat_neg (hb.2.2.add (cross_lat hl hb.1 hn))⟩, ?_⟩
    have h' := obs_right he.symm (back b)
    rwa [mul_assoc_N, mul_back, mul_zero_N] at h'
  · intro x y z h h'
    obtain ⟨b, hb, he⟩ := rel_iff.mp h
    obtain ⟨d, hd, hf⟩ := rel_iff.mp h'
    refine rel_iff.mpr ⟨mul b d, ⟨hb.1.add hd.1, hb.2.1.add hd.2.1,
      (hb.2.2.add hd.2.2).add (cross_lat hl hb.1 hd.2.1)⟩, ?_⟩
    rw [← mul_assoc_N, obs_right he d, hf]

end TriOrbit
end
end

section
namespace TriOrbit
variable {k : Type} [Field k]

theorem p₀_sub (c : F k) (u v : V k) : p₀ c (u-v) = p₀ c u - p₀ c v := by
  simp only [p₀, Pi.sub_apply]
  ring

theorem p₁_sub (u v : V k) : p₁ (u-v) = p₁ u - p₁ v := by
  simp only [p₁, Pi.sub_apply]
  ring

variable [CharP k 2] {c : F k} {l : ℕ} {A B : ℤ} {x : N k}

theorem obs_proj (h1 : c.coeff 1 ≠ 0) (h : Normal c l A B x) :
    p₀ c (obs c x).2.2 = U x ∧ p₁ (obs c x).2.2 = T x := by
  have := charF k
  have hc := nz h1
  have he : x.1 0 = c * x.1 7 ∧ x.1 4 = x.1 3 := by
    have hx := (ker c _).mp h.1
    have h0 := congrFun hx 0
    have h4 := congrFun hx 4
    by_cases ha : A = 0 ∧ l = 2 <;>
      simp [K, wall, ha] at h0 h4 <;> exact ⟨h0,h4⟩
  have hy : M c x.2.1 = M c (wall c l 4 B) := by
    calc
      _ = M c (x.2.1 - wall c l 4 B + wall c l 4 B) := by rw [sub_add_cancel]
      _ = _ := by rw [M_add, h.2, zero_add]
  have hcross : p₀ c (cross x.1 (M c x.2.1)) = 0 ∧ p₁ (cross x.1 (M c x.2.1)) = 0 := by
    rw [hy]
    by_cases hb : B = 0 ∧ l = 4
    · have hmul (v : F k) : c * v * c⁻¹ = v := by
        rw [mul_comm c v, mul_assoc, mul_inv_cancel₀ hc, mul_one]
      simp [wall, hb, M, cross, p₀, p₁, hc, he.1, he.2, ← mul_assoc,
        hmul, CharTwo.add_self_eq_zero]
    · simp [wall, hb, M_zero, cross_zero, p₀, p₁]
  have h0 (u v : V k) : p₀ c (u+v) = p₀ c u + p₀ c v := by
    simp only [p₀, Pi.add_apply]
    ring
  have h1' (u v : V k) : p₁ (u+v) = p₁ u + p₁ v := by
    simp only [p₁, Pi.add_apply]
    ring
  simp only [obs, TriOrbit.change, Prod.snd_add, zero_add, h0, h1', (image c x.2.2).1,
    (image c x.2.2).2, hcross.1, hcross.2, add_zero]
  simp [U, T, p₀, p₁, cross, e]

end TriOrbit
end

section
namespace TriOrbit

variable {k : Type} [Field k] {c : F k} {l : ℕ} {A B : ℤ}

structure Data (c : F k) (l : ℕ) (A B : ℤ) : Prop where
  hc : Lo 2 c
  h1 : c.coeff 1 ≠ 0
  hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 4
  ha : 0 ≤ A
  hb : 0 ≤ B
  pa : (l = 0 ∨ l = 2) ↔ Even A
  pb : (l = 0 ∨ l = 4) ↔ Even B
  pz : (l = 0 ∨ l = 1) ↔ Even (A+B)

theorem M_sub (c : F k) (x y : V k) : M c (x-y) = M c x - M c y := by
  rw [eq_sub_iff_add_eq,← M_add,sub_add_cancel]

theorem K_zero [CharP k 2] (c s t : F k) : M c (K c s t) = 0 :=
  (ker c _).mpr rfl

theorem normal_iff (c : F k) (l : ℕ) (A B : ℤ) (x : N k) :
    Normal c l A B x ↔
      M c x.1 = M c (wall c l 2 A) ∧ M c x.2.1 = M c (wall c l 4 B) := by
  simp only [Normal,M_sub,sub_eq_zero]

variable [CharP k 2] (D : Data c l A B)

include D in
theorem valid_mul {x y : N k} (hx : valid c l A B x) (hy : Intg l A B y) :
    valid c l A B (mul x y) := by
  unfold valid
  rw [obs_mul]
  have h1 := hx.1.add (M_lat D.hc hy.1)
  have h2 := hx.2.1.add (M_lat D.hc hy.2.1)
  exact ⟨h1,h2,((hx.2.2.add (M_lat D.hc hy.2.2)).add
    (cross_lat D.hl hx.1 hy.2.1)).add (cross_lat D.hl hy.1 h2)⟩

theorem reduce_first {p q : ℕ} {d : ℤ} (hc : Lo 2 c) (h1 : c.coeff 1 ≠ 0)
    (hp : (l = 0 ∨ l = p) ↔ Even d) (hd : 0 ≤ d) (hp0 : p ≠ 0)
    (v : V k) (hv : Lat (wt l p q) d (e + M c v)) :
    ∃ b, Lat (wt l p q) d b ∧ M c (v + b) = M c (wall c l p d) := by
  have h := (wall_lat (q := q) hc h1 hp hd hp0).sub hv
  rw [add_sub_add_left_eq_sub,← M_sub] at h
  obtain ⟨h0,h34⟩ := image c (wall c l p d - v)
  obtain ⟨b,hb,hM⟩ := saturated hc h1 _ h h0 h34
  exact ⟨b,hb,by rw [M_add,hM,M_sub,add_sub_cancel]⟩

include D in
theorem normalize (x : N k) (hx : valid c l A B x) :
    ∃ y, Intg l A B y ∧ valid c l A B (mul x y) ∧ Normal c l A B (mul x y) := by
  obtain ⟨u,hu,he⟩ := reduce_first (q := 4) D.hc D.h1 D.pa D.ha (by decide) x.1 hx.1
  obtain ⟨v,hv,hf⟩ := reduce_first (q := 2) D.hc D.h1 D.pb D.hb (by decide) x.2.1 hx.2.1
  have hi : Intg l A B (u,v,0) := ⟨hu,hv,lat_zero _ _⟩
  exact ⟨_,hi,valid_mul D hx hi,(normal_iff _ _ _ _ _).mpr ⟨he,hf⟩⟩

end TriOrbit
end

section
namespace TriOrbit

variable {k : Type} [Field k] {c : F k} {l : ℕ} {A B : ℤ}

theorem Level.add {d : ℤ} {s t s' t' : F k} (h : Level d s t) (h' : Level d s' t') :
    Level d (s+s') (t+t') := ⟨h.1.add h'.1,h.2.add h'.2⟩

theorem Level.weaken {d f : ℤ} {s t : F k} (h : Level d s t) (hd : d ≤ f) :
    Level f s t := ⟨h.1.mono (by omega),h.2.mono (by omega)⟩

theorem U_mul (x y : N k) : U (mul x y) = U x + U y := by
  simp only [U,mul,Pi.add_apply]
  ac_rfl

theorem T_mul (x y : N k) : T (mul x y) = T x + T y := by
  simp only [T,mul,Pi.add_apply]
  ac_rfl

variable [CharP k 2] (D : Data c l A B) {x y : N k}

theorem central (c : F k) (x : N k) (v : V k) :
    obs c (mul x (0,0,v)) =
      ((obs c x).1,(obs c x).2.1,(obs c x).2.2 + M c v) := by
  rw [obs_mul]
  simp only [M_zero,cross_zero,zero_cross,add_zero]

theorem move {b : N k} (h : Intg l A B b) : rel c l A B x (mul x b) :=
  rel_iff.mpr ⟨b,h,rfl⟩

include D in
theorem level_normal (hv : valid c l A B x) (hx : Normal c l A B x) :
    Level (A+B) (U x) (T x) := by
  obtain ⟨hu,ht⟩ := obs_proj D.h1 hx
  rw [← hu,← ht]
  exact p_level D.hc D.pz hv.2.2

include D in
theorem match_exact (vx : valid c l A B x) (nx : Normal c l A B x)
    (vy : valid c l A B y) (ny : Normal c l A B y)
    (hu : U x = U y) (ht : T x = T y) : rel c l A B x y := by
  obtain ⟨xu,xt⟩ := obs_proj D.h1 nx
  obtain ⟨yu,yt⟩ := obs_proj D.h1 ny
  have he := vy.2.2.sub vx.2.2
  obtain ⟨v,hv,hm⟩ := saturated D.hc D.h1 _ he
    (by rw [p₀_sub,yu,xu,hu,sub_self]) (by rw [p₁_sub,yt,xt,ht,sub_self])
  refine rel_iff.mpr ⟨(0,0,v),⟨lat_zero _ _,lat_zero _ _,hv⟩,?_⟩
  rw [central,hm,add_sub_cancel]
  rw [normal_iff] at nx ny
  apply Prod.ext
  · change e + M c x.1 = e + M c y.1
    rw [nx.1,ny.1]
  · refine Prod.ext ?_ rfl
    change e + M c x.2.1 = e + M c y.2.1
    rw [nx.2,ny.2]

include D in
theorem level_orbit (nx : Normal c l A B x) (ny : Normal c l A B y)
    (h : rel c l A B x y) : Level (max A B) (U y - U x) (T y - T x) := by
  obtain ⟨b,hb,he⟩ := rel_iff.mp h
  have hn : Normal c l A B (mul x b) := by
    rw [normal_iff]
    rw [normal_iff] at ny
    have h₁ : e + M c (mul x b).1 = e + M c y.1 := congrArg Prod.fst he
    have h₂ : e + M c (mul x b).2.1 = e + M c y.2.1 :=
      congrArg (fun r => r.2.1) he
    exact ⟨(add_left_cancel h₁).trans ny.1,(add_left_cancel h₂).trans ny.2⟩
  have hu := (obs_proj D.h1 hn).1
  have ht := (obs_proj D.h1 hn).2
  rw [he,(obs_proj D.h1 ny).1,U_mul] at hu
  rw [he,(obs_proj D.h1 ny).2,T_mul] at ht
  rw [hu,ht,add_sub_cancel_left,add_sub_cancel_left]
  rw [normal_iff] at hn nx
  have h0 : M c b.1 = 0 := by
    have ha : M c (x.1+b.1) = M c x.1 := hn.1.trans nx.1.symm
    rwa [M_add,add_eq_left] at ha
  have h1 : M c b.2.1 = 0 := by
    have ha : M c (x.2.1+b.2.1) = M c x.2.1 := hn.2.trans nx.2.symm
    rwa [M_add,add_eq_left] at ha
  obtain ⟨hba,hbb,_⟩ := hb
  rw [(ker c _).mp h0] at hba
  rw [(ker c _).mp h1] at hbb
  exact (((K_lat (q := 4) D.hc D.h1 D.pa).mp hba).weaken (le_max_left A B)).add
    (((K_lat (q := 2) D.hc D.h1 D.pb).mp hbb).weaken (le_max_right A B))

include D in
theorem orbit_level (vx : valid c l A B x) (nx : Normal c l A B x)
    (vy : valid c l A B y) (ny : Normal c l A B y)
    (h : Level (max A B) (U y - U x) (T y - T x)) : rel c l A B x y := by
  let s := U y - U x
  let t := T y - T x
  let u := K c s t
  have ex : ∃ b : N k, Intg l A B b ∧ M c b.1 = 0 ∧ M c b.2.1 = 0 ∧ U b = s ∧ T b = t := by
    rcases le_total B A with ha|hb
    · rw [max_eq_left ha] at h
      refine ⟨(u,0,0),⟨(K_lat (q := 4) D.hc D.h1 D.pa).mpr h,lat_zero _ _,lat_zero _ _⟩,
        K_zero c s t,M_zero c,?_,?_⟩
      · exact add_zero s
      · exact add_zero t
    · rw [max_eq_right hb] at h
      refine ⟨(0,u,0),⟨lat_zero _ _,(K_lat (q := 2) D.hc D.h1 D.pb).mpr h,lat_zero _ _⟩,
        M_zero c,K_zero c s t,?_,?_⟩
      · exact zero_add s
      · exact zero_add t
  obtain ⟨b,hb,hu,hv,hs,ht⟩ := ex
  have hn : Normal c l A B (mul x b) := by
    rw [normal_iff] at nx ⊢
    change M c (x.1+b.1) = _ ∧ M c (x.2.1+b.2.1) = _
    rw [M_add,M_add,hu,hv,add_zero,add_zero]
    exact nx
  exact (rel_equiv c A B D.hl).trans (move hb)
    (match_exact D (valid_mul D vx hb) hn vy ny
      (by rw [U_mul,hs]; exact add_sub_cancel _ _)
      (by rw [T_mul,ht]; exact add_sub_cancel _ _))

end TriOrbit
end

section
namespace TriOrbit

variable {k : Type} [Field k] [CharP k 2] {c : F k} {l : ℕ} {A B : ℤ}
    (D : Data c l A B)

include D in
theorem realize (z : Fin (min A B).toNat → k) :
    ∃ x : N k, valid c l A B x ∧ Normal c l A B x ∧ window A B (U x) (T x) = z := by
  obtain ⟨s,t,hst,hw⟩ := window_onto D.ha D.hb z
  obtain ⟨v,hv,hv0,hv1⟩ := p_onto (q := 2) D.hc D.h1 D.pz hst
  let x : N k := (wall c l 2 A + K c s t, wall c l 4 B,0)
  have hx : Normal c l A B x := by
    rw [normal_iff]
    change M c (wall c l 2 A + K c s t) = _ ∧ _
    exact ⟨by rw [M_add,K_zero,add_zero],rfl⟩
  have hu : U x = s := by
    simp only [x,U,Pi.add_apply]
    unfold wall
    split_ifs <;> simp [K]
  have ht : T x = t := by
    simp only [x,T,Pi.add_apply]
    unfold wall
    split_ifs <;> simp [K]
  obtain ⟨h0,h1⟩ := obs_proj D.h1 hx
  obtain ⟨y,hy⟩ := lift_central c (v - (obs c x).2.2)
    (by rw [p₀_sub,hv0,h0,hu,sub_self]) (by rw [p₁_sub,hv1,h1,ht,sub_self])
  refine ⟨mul x (0,0,y),?_,?_,?_⟩
  · unfold valid
    rw [central,hy,add_sub_cancel]
    change Lat _ _ (e + M c x.1) ∧ Lat _ _ (e + M c x.2.1) ∧ _
    rw [normal_iff] at hx
    rw [hx.1,hx.2]
    exact ⟨wall_lat D.hc D.h1 D.pa D.ha (by decide),wall_lat D.hc D.h1 D.pb D.hb (by decide),hv⟩
  · simpa only [Normal,mul,add_zero] using hx
  · rw [U_mul,T_mul,hu,ht]
    simpa only [U,T,Pi.zero_apply,add_zero] using hw

include D in
theorem classify :
    ∃ f : N k → Fin (min A B).toNat → k,
      (∀ x : N k, valid c l A B x → Normal c l A B x → f x = window A B (U x) (T x)) ∧
      (∀ z : Fin (min A B).toNat → k, ∃ x : N k, valid c l A B x ∧ Normal c l A B x ∧ f x = z) ∧
      ∀ x y : N k, valid c l A B x → valid c l A B y → (f x = f y ↔ rel c l A B x y) := by
  classical
  have existsN (x : N k) : ∃ y, valid c l A B x →
      valid c l A B y ∧ Normal c l A B y ∧ rel c l A B x y := by
    by_cases hv : valid c l A B x
    · obtain ⟨b,hb,hm,hn⟩ := normalize D x hv
      exact ⟨mul x b,fun _ => ⟨hm,hn,move hb⟩⟩
    · exact ⟨x, fun h => (hv h).elim⟩
  choose f hf using existsN
  let code (x : N k) := window A B (U x) (T x)
  have hiff {x y : N k} (vx : valid c l A B x) (nx : Normal c l A B x)
      (vy : valid c l A B y) (ny : Normal c l A B y) : code x = code y ↔ rel c l A B x y := by
    unfold code
    rw [eq_comm,window_eq D.ha D.hb (level_normal D vy ny) (level_normal D vx nx)]
    exact ⟨orbit_level D vx nx vy ny,level_orbit D nx ny⟩
  have eq := rel_equiv c A B D.hl
  have fx (x : N k) (v : valid c l A B x) (n : Normal c l A B x) : code (f x) = code x := by
    obtain ⟨vf,nf,h⟩ := hf x v
    exact (hiff vf nf v n).mpr (eq.symm h)
  refine ⟨fun x => code (f x),fx,?_,?_⟩
  · intro z
    obtain ⟨x,v,n,h⟩ := realize D z
    exact ⟨x,v,n,(fx x v n).trans h⟩
  · intro x y vx vy
    obtain ⟨v,n,h⟩ := hf x vx
    obtain ⟨v',n',h'⟩ := hf y vy
    exact (hiff v n v' n').trans
      ⟨fun a => eq.trans h (eq.trans a (eq.symm h')),
       fun a => eq.trans (eq.symm h) (eq.trans a h')⟩

end TriOrbit
end

theorem Conjectures.LanglandsBridges.TrialityIntegralRadicalOrbits : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      (c : LaurentSeries k) (a b : ℤ),
      let F := LaurentSeries k
      let V := Fin 8 → F
      let N := V × V × V
      let A := 2 * a - b
      let B := 2 * b - a
      let Z := A + B
      let leaf : ℕ := if a % 2 = 0 then (if b % 2 = 0 then 0 else 4)
        else (if b % 2 = 0 then 2 else 1)
      let wt := fun (p q : ℕ) =>
        if leaf = 0 then (0 : Fin 8 → ℤ)
        else if leaf = p then ![2, 0, 0, 0, 0, 0, 0, -2]
        else if leaf = q then ![1, 1, 1, -1, 1, -1, -1, -1]
        else ![1, 1, 1, 1, -1, -1, -1, -1]
      let lattice := fun (w : Fin 8 → ℤ) (d : ℤ) (v : V) =>
        ∀ (i : Fin 8) (j : ℤ), 2 * j < w i - d → (v i).coeff j = 0
      let integral := fun x : N =>
        lattice (wt 2 4) A x.1 ∧ lattice (wt 4 2) B x.2.1 ∧ lattice (wt 1 2) Z x.2.2
      let M : V → V := fun x =>
        ![c * x 6, x 0 + c * x 7, x 1, x 2, x 2, x 3 + x 4, x 5, x 6]
      let cross : V → V → V := fun u v =>
        ![u 0 * v 3 + u 1 * v 2 + u 2 * v 1 + u 3 * v 0,
          u 0 * v 5 + u 1 * v 4 + u 4 * v 1 + u 5 * v 0,
          u 0 * v 6 + u 2 * v 4 + u 4 * v 2 + u 6 * v 0,
          u 1 * v 6 + u 2 * v 5 + u 4 * v 3 + u 7 * v 0,
          u 0 * v 7 + u 3 * v 4 + u 5 * v 2 + u 6 * v 1,
          u 1 * v 7 + u 3 * v 5 + u 5 * v 3 + u 7 * v 1,
          u 2 * v 7 + u 3 * v 6 + u 6 * v 3 + u 7 * v 2,
          u 4 * v 7 + u 5 * v 6 + u 6 * v 5 + u 7 * v 4]
      let e : V := ![1, 0, 0, 0, 0, 0, 0, 0]
      let mul := fun x y : N =>
        (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2 + cross x.1 y.2.1)
      let change : N → N := fun x =>
        (M x.1, M x.2.1, M x.2.2 + cross x.1 e + cross e x.2.1 + cross x.1 (M x.2.1))
      let S := fun x : N => integral ((e, e, (0 : V)) + change x)
      let wall : V := ![0, 0, 0, 0, 0, 0, c⁻¹, 0]
      let u₀ := if A = 0 ∧ leaf = 2 then wall else 0
      let v₀ := if B = 0 ∧ leaf = 4 then wall else 0
      let normal := fun x : N => M (x.1 - u₀) = 0 ∧ M (x.2.1 - v₀) = 0
      let J := Fin (Int.toNat (min A B))
      let code := fun (x : N) (i : J) =>
        let j : ℤ := -Z + (i.val : ℤ)
        let t : Fin 8 := if j % 2 = 0 then 3 else 7
        (x.1 t + x.2.1 t).coeff (j / 2)
      (∀ i : ℤ, i < 1 → c.coeff i = 0) →
      c.coeff 1 ≠ 0 → 0 ≤ A → 0 ≤ B →
        ∃ f : N → J → k,
          (∀ x : N, S x → normal x → f x = code x) ∧
          (∀ x : N, S x → ∃ y : N, integral y ∧ S (mul x y) ∧ normal (mul x y)) ∧
          (∀ z : J → k, ∃ x : N, S x ∧ normal x ∧ f x = z) ∧
          ∀ x y : N, S x → S y →
            (f x = f y ↔
              ∃ h l : N, change h = 0 ∧ integral l ∧ mul (mul h x) l = y)) := by
  classical
  intro k _ _ _ c a b F V N A B Z leaf wt lattice integral M cross e mul change S wall u₀ v₀ normal
    J code hc h1 ha hb
  have hca : TriOrbit.Lo 2 c := fun j hj => hc j (by omega)
  have ea : Even A ↔ b % 2 = 0 := by
    unfold A
    rw [Int.even_sub,Int.even_mul]
    simp [Int.even_iff]
  have eb : Even B ↔ a % 2 = 0 := by
    unfold B
    rw [Int.even_sub,Int.even_mul]
    simp [Int.even_iff]
  have D : TriOrbit.Data c leaf A B := by
    refine ⟨hca,h1,?_,ha,hb,?_,?_,?_⟩
    · unfold leaf
      split_ifs <;> decide
    · rw [ea]
      by_cases h : a % 2 = 0 <;> by_cases j : b % 2 = 0 <;> simp [leaf,h,j]
    · rw [eb]
      by_cases h : a % 2 = 0 <;> by_cases j : b % 2 = 0 <;> simp [leaf,h,j]
    · rw [Int.even_add,ea,eb]
      by_cases h : a % 2 = 0 <;> by_cases j : b % 2 = 0 <;> simp [leaf,h,j]
  obtain ⟨f,hf,hs,he⟩ := TriOrbit.classify D
  refine ⟨f,?_,TriOrbit.normalize D,hs,he⟩
  intro x hv hn
  rw [hf x hv hn]
  funext i
  dsimp only [code,TriOrbit.window,Z,TriOrbit.U,TriOrbit.T]
  split_ifs <;> rfl
