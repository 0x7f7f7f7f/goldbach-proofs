import Conjectures.Goldbach.DswStepCuspShortBlock

noncomputable section
open Polynomial Finset CuspWindow DSWBlock
open scoped Classical

namespace FixedLevelLS

variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {Q a b : K[X]} {n h t s : ℕ}

/- The chosen Bezout coefficient and the reduced inverse have the same residue. -/

def inverseRep (x c : K[X]) : K[X] :=
  if h : IsCoprime x c then h.choose else 0

omit [Fintype K] in
lemma inverse_congr {x y c : K[X]} (hy : c ∣ x*y-1) :
    c ∣ inverseRep x c - y := by
  have hx := coprime_of_inv hy
  rw [inverseRep, dite_eq_left hx]
  obtain ⟨v, hv⟩ := hx.choose_spec
  have hu : c ∣ x*hx.choose-1 := ⟨-v, by linear_combination hv⟩
  apply hx.symm.dvd_of_dvd_mul_left
  rw [mul_sub, ← sub_sub_sub_cancel_right (x*hx.choose) (x*y) 1]
  exact dvd_sub hu hy

def entry (ψ : K → ℂ) (c a b : K[X]) : ℂ :=
  ∑ x ∈ (univ : Finset (Fin c.natDegree → K)).filter
    (fun x => IsCoprime (OddEulerRemoval.V x) c),
    ψ (((a * OddEulerRemoval.V x + b * inverseRep (OddEulerRemoval.V x) c) %ₘ c).coeff
      (c.natDegree - 1))

omit [Fintype K] in
lemma repr_inj (k : ℕ) : Function.Injective (OddEulerRemoval.V (F := K) (n := k)) := by
  intro r t he
  funext i
  rw [← OddEulerRemoval.low r i, ← OddEulerRemoval.low t i, he]

lemma entry_eq (ψ : K → ℂ) {c : K[X]} (hc : c.Monic) (a b : K[X]) :
    entry ψ c a b = Kl ψ c a b := by
  let f (x : K[X]) := E ψ c (a*x + b*inverseRep x c)
  have hv : V K c.natDegree =
      (univ : Finset (Fin c.natDegree → K)).image OddEulerRemoval.V := rfl
  trans ∑ x ∈ V K c.natDegree, if IsCoprime x c then f x else 0
  · rw [entry, sum_filter, hv, sum_image (repr_inj _).injOn]
    simp only [f, E, modByMonic_eq_mod _ hc]
  rw [Kl]
  refine sum_congr rfl fun x _ => ?_
  rw [show (if IsCoprime x c then f x else 0) = (if IsCoprime x c then 1 else 0) * f x by
    split <;> simp]
  rw [← inv_const hc.ne_zero x (f x)]
  refine sum_congr rfl fun y _ => ?_
  by_cases hxy : c ∣ x*y-1
  · rw [ite_eq_left hxy, ite_eq_left hxy]
    apply E_congr
    rw [add_sub_add_left_eq_sub, ← mul_sub]
    exact dvd_mul_of_dvd_right (inverse_congr hxy) b
  rw [ite_eq_right hxy, ite_eq_right hxy]

def moment (ψ : K → ℂ) (Q a b : K[X]) (n : ℕ) : ℂ :=
  ((Fintype.card K : ℂ)^n)⁻¹ * ∑ c ∈ (M K n).filter (fun c => Q ∣ c), Kl ψ c a b

lemma entry_sum (ψ : K → ℂ) (Q a b : K[X]) (n : ℕ) :
    (∑ c ∈ (univ : Finset (Fin n → K)).filter (fun c => Q ∣ OddEulerRemoval.M c),
      entry ψ (OddEulerRemoval.M c) a b / (((Fintype.card K : ℝ) : ℂ)^n)) =
      moment ψ Q a b n := by
  have hm : M K n = (univ : Finset (Fin n → K)).image OddEulerRemoval.M := by
    rw [M, V, image_image]
    rfl
  have hi : Function.Injective (OddEulerRemoval.M (F := K) (n := n)) :=
    (add_right_injective _).comp (repr_inj n)
  rw [← sum_div, Complex.ofReal_natCast, div_eq_inv_mul, moment, hm, sum_filter, sum_filter,
    sum_image hi.injOn]
  congr 1
  exact sum_congr rfl fun x _ => if_congr Iff.rfl (entry_eq ψ (OddEulerRemoval.spec x).1 a b) rfl

/- A small cross product makes the two residue characters equal. -/

omit [Fintype K] in
lemma cross (hψ : Good ψ) {B D x y : K[X]} (hB : B.Monic) (hD : D.Monic)
    (hd : x*D-y*B = 0 ∨ (x*D-y*B).natDegree + (a.natDegree+1) <
      B.natDegree+D.natDegree) :
    E ψ B (a * -x) = E ψ D (a * -y) := by
  have he : E ψ (B*D) (-a*(x*D-y*B)) = 1 := by
    rcases hd with hz|hd
    · simp [E,hz,zero_char ψ hψ.add hψ.norm]
    have hlt : (-a*(x*D-y*B)).natDegree < (B*D).natDegree-1 := by
      rw [natDegree_mul hB.ne_zero hD.ne_zero]
      apply natDegree_mul_le.trans_lt
      rw [natDegree_neg]
      omega
    rw [E, (mod_eq_self_iff (hB.mul hD).ne_zero).mpr (degree_lt_degree (by omega)),
      coeff_eq_zero_of_natDegree_lt hlt, zero_char ψ hψ.add hψ.norm]
  rw [← CuspFiber.mult_char ψ hD hB.ne_zero (a * -x),
    ← CuspFiber.mult_char ψ hB hD.ne_zero (a * -y), mul_comm D B,
    show D*(a * -x) = -a*(x*D-y*B)+B*(a * -y) by ring, hψ.E_add, he, one_mul]

def wPhase (ψ : K → ℂ) (a : K[X]) (c : Cell K n) := E ψ c.B (a * -c.w)

def zPhase (ψ : K → ℂ) (b : K[X]) (c : Cell K n) := E ψ c.B (b * -c.z)

lemma wPhase_eq (hψ : Good ψ) {c d : Cell K n} (hd : Cell.close (a.natDegree+1) c d) :
    wPhase ψ a c = wPhase ψ a d := by
  apply cross hψ c.monic d.monic
  rw [c.deg, d.deg]
  exact hd

lemma zPhase_join (hψ : Good ψ) (c : Cell K t) (u : Kˣ) (P : ↥(M K s)) (hs : 0 < s)
    (hn : b.natDegree + 1 < t+s+t) :
    zPhase ψ b (c.join u P hs) = zPhase ψ b c := by
  apply cross hψ (c.join u P hs).monic c.monic
  right
  have he : (c.join u P hs).z*c.B - c.z*(c.join u P hs).B = kc u⁻¹ := by
    rw [Cell.join_z, Cell.join_B]
    linear_combination -kc u⁻¹ * c.det
  rw [he, (c.join u P hs).deg, c.deg, kc, natDegree_C, zero_add]
  exact hn

lemma cell_sum (hψ : Good ψ) (a b : K[X]) (n : ℕ) (f : K[X] → ℂ) :
    (∑ c : Cell K n, wPhase ψ a c * zPhase ψ b c * f c.B) =
      ∑ B ∈ M K n, Kl ψ B a b * f B := by
  simp only [wPhase, zPhase, ← hψ.E_add]
  rw [sum_cell n (fun B x y => E ψ B (a*x+b*y) * f B)]
  refine sum_congr rfl fun B hB => ?_
  rw [Kl, (mem_M.mp hB).2]
  simp only [sum_mul, ite_mul, zero_mul]

lemma wPhase_sum (hψ : Good ψ) (b : K[X]) (n : ℕ) :
    (∑ c : Cell K n, wPhase ψ b c) = ∑ B ∈ M K n, Kl ψ B b 0 := by
  have hz : ∀ c : Cell K n, zPhase ψ 0 c = 1 := by
    intro c
    simp [zPhase, E, zero_char ψ hψ.add hψ.norm]
  simpa only [hz, mul_one] using cell_sum hψ b 0 n (fun _ => 1)

/- Insert an additional weight depending on the initial digits of w/B.
The decomposition and the cost function follow DSWBlock.Plane.weighted_bound.
Only the z/B phase has to be carried through each continued fraction step. -/

variable {R : Type} [CommRing R]

def hit (y : R) : ℂ := if y = 0 then 1 else 0

def arc (π : K[X] →+* R) (ψ : K → ℂ) (b : K[X]) (n : ℕ)
    (g : Cell K n → ℂ) (v : R × R) : ℂ :=
  ((Fintype.card K : ℂ)^n)⁻¹ *
    ∑ c : Cell K n, g c * zPhase ψ b c * hit (Plane.act π c v).2

def band (π : K[X] →+* R) (ψ : K → ℂ) (b : K[X]) (n : ℕ)
    (g : Cell K n → ℂ) (v : R × R) (t : ℕ) : ℂ :=
  ((Fintype.card K : ℂ)^n)⁻¹ *
    ∑ c : Cell K n with c.w.natDegree = t, g c * zPhase ψ b c * hit (Plane.act π c v).2

lemma arc_moment (hψ : Good ψ) (Q a b : K[X]) (n : ℕ) :
    arc (AdjoinRoot.mk Q) ψ b n (wPhase ψ a) (0,1) = moment ψ Q a b n := by
  rw [arc, moment, sum_filter]
  simp only [Plane.act, mul_zero, zero_add, mul_one]
  rw [cell_sum hψ a b n (fun B => hit (AdjoinRoot.mk Q B))]
  simp only [hit, AdjoinRoot.mk_eq_zero, mul_ite, mul_one, mul_zero]

structure LocalWeight (h : ℕ) (g : Cell K n → ℂ) : Prop where
  bound : ∀ c, ‖g c‖ ≤ 1
  agree : ∀ c d, Cell.close h c d → g c = g d

lemma local_wPhase (hψ : Good ψ) (a : K[X]) (n : ℕ) :
    LocalWeight (a.natDegree+1) (wPhase ψ a (n := n)) :=
  ⟨fun c => (hψ.E_norm c.B (a * -c.w)).le, fun _ _ => wPhase_eq hψ⟩

lemma LocalWeight.tail {g : Cell K n → ℂ} (hg : LocalWeight h g) :
    ∃ A : ℂ, ‖A‖ ≤ 1 ∧ ∀ c : Cell K n, c.w.natDegree + h < n → g c = A := by
  by_cases he : ∃ c : Cell K n, c.w.natDegree + h < n
  · obtain ⟨d, hd⟩ := he
    exact ⟨g d, hg.bound d, fun c hc => hg.agree _ _ (Cell.close_short c d hc hd)⟩
  exact ⟨0, by simp, fun c hc => (he ⟨c, hc⟩).elim⟩

variable (π : K[X] →+* R)

lemma arc_const (ψ : K → ℂ) (b : K[X]) (n : ℕ) (v : R × R) (A : ℂ) :
    arc π ψ b n (fun _ => A) v = A * arc π ψ b n (fun _ => 1) v := by
  simp only [arc, one_mul, mul_assoc]
  rw [mul_left_comm A, ← mul_sum]

lemma arc_bands (hn : 0 < n) (g : Cell K n → ℂ) (v : R × R) :
    arc π ψ b n g v = ∑ j ∈ range n, band π ψ b n g v (n-(j+1)) := by
  have ht : ∀ c : Cell K n, c ∈ univ → c.w.natDegree ∈ range n :=
    fun c _ => mem_range.mpr (c.w_lt hn)
  rw [arc, ← sum_fiberwise_of_maps_to ht, mul_sum]
  symm
  refine sum_bij (fun j _ => n-(j+1)) ?_ ?_ ?_ (by intros; rfl)
  · exact fun j _ => mem_range.mpr (by omega)
  · intro i hi j hj he
    rw [mem_range] at hi hj
    omega
  · intro i hi
    rw [mem_range] at hi
    exact ⟨n-(i+1), mem_range.mpr (by omega), by omega⟩

lemma arc_decomp (hn : 0 < n) {g : Cell K n → ℂ} (v : R × R) {A : ℂ}
    (ha : ∀ c : Cell K n, c.w.natDegree + h < n → g c = A) :
    arc π ψ b n g v = A * arc π ψ b n (fun _ => 1) v +
      ∑ j ∈ range (min n h), (band π ψ b n g v (n-(j+1)) -
        band π ψ b n (fun _ => A) v (n-(j+1))) := by
  rw [← sub_eq_iff_eq_add', ← arc_const, arc_bands π hn, arc_bands π hn, ← sum_sub_distrib]
  symm
  refine sum_subset (range_mono (min_le_left n h)) ?_
  intro j hj hnj
  rw [mem_range] at hj hnj
  rw [sub_eq_zero, band, band]
  congr 1
  refine sum_congr rfl fun c hc => ?_
  have := (mem_filter.mp hc).2
  rw [ha c (by omega)]

lemma band_eq (hψ : Good ψ) (g : Cell K (t+s) → ℂ) (v : R × R) (hs : 0 < s)
    (hn : b.natDegree+1 < t+s+t) :
    band π ψ b (t+s) g v t =
      ((Fintype.card K : ℂ)^s)⁻¹ * ∑ u : Kˣ, ∑ P : ↥(M K s),
        arc π ψ b t (fun c => g (c.join u P hs)) (Plane.step π (-u⁻¹) P.val v) := by
  rw [band, Cell.sum_join hs, sum_comm]
  simp only [arc, ← mul_sum, ← mul_assoc, pow_add, mul_inv]
  rw [mul_comm ((Fintype.card K : ℂ)^t)⁻¹]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun P _ => sum_congr rfl fun c _ => ?_
  rw [Plane.act_join, zPhase_join hψ c u P hs hn]

lemma digit_bound (G : Kˣ → ↥(M K s) → ℂ) {B : ℝ}
    (hg : ∀ u P, ‖G u P‖ ≤ B) :
    ‖((Fintype.card K : ℂ)^s)⁻¹ * ∑ u : Kˣ, ∑ P : ↥(M K s), G u P‖ ≤
      (Fintype.card Kˣ : ℝ) * B := by
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
  have he := norm_sum_le_of_le (univ : Finset Kˣ) (f := fun u => ∑ P, G u P)
    (fun u _ => norm_sum_le_of_le univ (n := fun _ => B) (fun P _ => hg u P))
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_coe, card_M, Nat.cast_pow] at he
  exact he.trans_eq (by ring)

lemma band_bound (hψ : Good ψ) {g : Cell K n → ℂ} {A : ℂ} {B : ℝ} (v : R × R)
    (hs : 0 < s) (hn : n = t+s) (hb : b.natDegree+1 < n+t) (ha : ‖A‖ ≤ 1)
    (hu : ∀ w, ‖arc π ψ b t (fun _ => 1) w‖ ≤ B) (hg : LocalWeight h g)
    (hi : ∀ (g' : Cell K t → ℂ), LocalWeight (h-2*s) g' →
      ∀ w, ‖arc π ψ b t g' w‖ ≤ Plane.charge K (h-2*s) * B) :
    ‖band π ψ b n g v t - band π ψ b n (fun _ => A) v t‖ ≤
      (Fintype.card Kˣ : ℝ) * ((1 + Plane.charge K (h-2*s)) * B) := by
  subst n
  rw [band_eq π hψ g v hs hb, band_eq π hψ _ v hs hb, ← mul_sub, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  apply digit_bound
  intro u P
  apply (norm_sub_le _ _).trans
  rw [add_mul, one_mul, add_comm B]
  apply add_le_add
  · apply hi
    exact ⟨fun _ => hg.bound _, fun _ _ he => hg.agree _ _ (he.join u P hs)⟩
  · rw [arc_const, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (hu _)

theorem arc_bound (hψ : Good ψ) {B : ℝ} (hn : b.natDegree+1+h < n)
    (hu : ∀ t ≤ n, ∀ w, ‖arc π ψ b t (fun _ => 1) w‖ ≤ B)
    {g : Cell K n → ℂ} (hg : LocalWeight h g) (v : R × R) :
    ‖arc π ψ b n g v‖ ≤ Plane.charge K h * B := by
  induction n using Nat.strong_induction_on generalizing h v with
  | ind n ih =>
    have hp := (norm_nonneg _).trans (hu n le_rfl v)
    obtain ⟨A, ha, he⟩ := hg.tail
    rw [arc_decomp π (by omega) v he]
    refine (norm_add_le _ _).trans (le_trans ?_ (Plane.charge_bound K n h hp))
    apply add_le_add
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (hu n le_rfl v)
    refine norm_sum_le_of_le _ fun j hj => ?_
    rw [mem_range] at hj
    apply band_bound π hψ v (s := j+1) (by omega) (by omega) (by omega) ha
      (hu _ (by omega)) hg
    intro g' hg' w
    exact ih _ (by omega) (by omega) (fun t ht => hu t (by omega)) hg' w

/- Transposition turns the condition on the bottom row into a test
on the primitive last column. Its mean gives a Ramanujan sum. -/

def swapCell : Cell K n ≃ Cell K n where
  toFun c := ⟨c.B, c.z, c.w, c.hB, c.hz, c.hw, by rw [mul_comm]; exact c.hd⟩
  invFun c := ⟨c.B, c.z, c.w, c.hB, c.hz, c.hw, by rw [mul_comm]; exact c.hd⟩
  left_inv _ := rfl
  right_inv _ := rfl

def columnTest (v : R × R) : Plane.Vec R :=
  WithLp.toLp 2 fun z => if Plane.prim z then hit (-z.1*v.1 + z.2*v.2) else 0

lemma test_regular (v : R × R) : Plane.Regular (columnTest v) where
  scale := by
    intro u x y
    simp only [columnTest, WithLp.ofLp_toLp, Plane.prim, Plane.prim_scale u.isUnit]
    have e : -(↑u*x)*v.1 + ↑u*y*v.2 = (u:R)*(-x*v.1 + y*v.2) := by ring
    have eu (t : R) : (u:R)*t = 0 ↔ t = 0 := by
      simpa only [mul_zero] using (u.mul_right_inj (b := t) (c := 0))
    by_cases hx : IsCoprime x y <;> simp only [e, hit, eu, hx, ite_true, ite_false]
  vanish := by
    intro x y hy
    exact ite_eq_right hy

lemma test_act (v : R × R) (c : Cell K n) :
    columnTest v (Plane.act π c (0,1)) = hit (Plane.act π (swapCell c) v).2 := by
  have hp : Plane.prim (π c.z, π c.B) := (coprime_of_inv c.hd).map π
  simp only [Plane.act, mul_zero, zero_add, mul_one, columnTest, WithLp.ofLp_toLp, ite_eq_left hp]
  rfl

def scalarOp (ψ : K → ℂ) (b : K[X]) (c : Cell K n) : Plane.Op R :=
  wPhase ψ b c • LinearMap.id

variable [Fintype R]

omit [CommRing R] in
lemma control (hψ : Good ψ) (b : K[X]) (n : ℕ) :
    Plane.Controlled (b.natDegree+1) (scalarOp (R := R) (n := n) ψ b) where
  norm := by
    intro c F
    rw [scalarOp, LinearMap.smul_apply, LinearMap.id_apply, norm_smul, wPhase, hψ.E_norm, one_mul]
  eq := by
    intro c d he
    rw [scalarOp, scalarOp, wPhase_eq hψ he]

def avgTest (v : R × R) : ℂ :=
  Plane.total (columnTest v) / (Plane.primCount R : ℂ)

def fluct (v : R × R) : Plane.Vec R :=
  columnTest v - avgTest v • Plane.constMass R

lemma fluct_regular (v : R × R) : Plane.Regular (fluct v) :=
  (test_regular v).sub ((Plane.const_regular R).smul _)

lemma fluct_total (v : R × R) : Plane.total (fluct v) = 0 := by
  have hm : (Plane.primCount R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Plane.primCount_pos R).ne'
  rw [fluct, map_sub, map_smul, Plane.total_const, smul_eq_mul, avgTest, div_mul_cancel₀ _ hm,
    sub_self]

lemma fluctuate (v : R × R) (c : Cell K n) :
    hit (Plane.act π (swapCell c) v).2 = fluct v (Plane.act π c (0,1)) + avgTest v := by
  have hp : Plane.prim (π c.z, π c.B) := (coprime_of_inv c.hd).map π
  have hc : Plane.constMass R (Plane.act π c (0,1)) = 1 := by
    simp only [Plane.act, mul_zero, zero_add, mul_one, Plane.constMass, WithLp.ofLp_toLp, ite_eq_left hp]
  rw [← test_act, fluct, PiLp.sub_apply, PiLp.smul_apply, hc, smul_eq_mul, mul_one, sub_add_cancel]

lemma arc_one (ψ : K → ℂ) (b : K[X]) (n : ℕ) (v : R × R) :
    arc π ψ b n (fun _ => 1) v =
      Plane.weighted π (scalarOp (n := n) ψ b) (fluct v) (0,1) +
      (((Fintype.card K : ℂ)^n)⁻¹ * ∑ c : Cell K n, wPhase ψ b c) * avgTest v := by
  rw [arc, Plane.weighted, PiLp.smul_apply, smul_eq_mul, Plane.eval_sum,
    mul_assoc _ _ (avgTest v), ← mul_add, sum_mul, ← sum_add_distrib]
  congr 1
  symm
  refine Fintype.sum_equiv swapCell _ _ fun c => ?_
  rw [one_mul, fluctuate π, mul_add, scalarOp, LinearMap.smul_apply, LinearMap.id_apply,
    PiLp.smul_apply, smul_eq_mul, Plane.pull_eval]
  rfl

def divisorCost (b : K[X]) : ℝ :=
  ∑ d ∈ OddEulerRemoval.divs b, (Fintype.card K : ℝ)^d.natDegree

lemma mean_bound (hψ : Good ψ) (hb : b ≠ 0) (n : ℕ) :
    ‖((Fintype.card K : ℂ)^n)⁻¹ * ∑ c : Cell K n, wPhase ψ b c‖ ≤ divisorCost b := by
  rw [wPhase_sum hψ, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
    inv_mul_le_iff₀ (by positivity)]
  have he : (Fintype.card K : ℝ)^n * divisorCost b =
      ∑ _B ∈ M K n, divisorCost b := by
    rw [sum_const, card_M, nsmul_eq_mul, Nat.cast_pow]
  rw [he]
  refine norm_sum_le_of_le _ fun B hB => (ramanujan_bound hψ (mem_M.mp hB).1 hb).trans ?_
  exact sum_le_sum fun d _ => by split <;> simp

def cost (b : K[X]) (v : R × R) : ℝ :=
  Plane.charge K (b.natDegree+1) * (14*Plane.amplitude K) * ‖fluct v‖ +
    divisorCost b * ‖avgTest v‖

lemma single (hψ : Good ψ) (hb : b ≠ 0) (hp : Plane.EnergyPos π)
    (n : ℕ) (v : R × R) :
    ‖arc π ψ b n (fun _ => 1) v‖ ≤ ((n:ℝ)+1) * cost b v := by
  have ha := (Nat.cast_nonneg (α := ℝ) _).trans (Plane.amplitude_q K)
  have hu : ∀ t ≤ n, ‖Plane.U π t (fluct v)‖ ≤
      ((n:ℝ)+1) * (14*Plane.amplitude K) * ‖fluct v‖ := by
    intro t ht
    apply (Plane.U_energy_bound π hp (fluct_regular v) (fluct_total v) t).trans
    gcongr
  rw [arc_one, cost, mul_add]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (PiLp.norm_apply_le _ _).trans
    exact (Plane.weighted_bound π hu (control hψ b n)).trans_eq (by ring)
  · rw [norm_mul]
    have hm := mean_bound hψ hb n
    have hd := (norm_nonneg _).trans hm
    exact (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans
      (le_mul_of_one_le_left (by positivity) (by simp))

lemma uniform_single (hψ : Good ψ) (hb : b ≠ 0) (hp : Plane.EnergyPos π) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (v : R × R),
      ‖arc π ψ b n (fun _ => 1) v‖ ≤ ((n:ℝ)+1) * D := by
  obtain ⟨D, hD⟩ := (Set.finite_range (cost (R := R) b)).bddAbove
  refine ⟨max 1 D, zero_lt_one.trans_le (le_max_left _ _), fun n v => ?_⟩
  exact (single π hψ hb hp n v).trans (mul_le_mul_of_nonneg_left
    ((hD (Set.mem_range_self v)).trans (le_max_right _ _)) (by positivity))

/- At a fixed level the two phases cost a constant. -/

lemma linear_bound (hψ : Good ψ) (ho : Odd (Fintype.card K))
    (hQ : Q.Monic) (hr : 1 ≤ Q.natDegree) (a : K[X]) (hb : b ≠ 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, b.natDegree + 1 + (a.natDegree + 1) < n →
      ‖moment ψ Q a b n‖ ≤ ((n:ℝ)+1)*D := by
  let := Plane.fin hQ.ne_zero
  have hg : LevelGap Q := (Phase.Design.allRoutes.infinite K ho).level hQ hr
  have hp := (gap_of_level hQ.ne_zero hg).energy (AdjoinRoot.mk Q)
  obtain ⟨D, hD, h⟩ := uniform_single (AdjoinRoot.mk Q) hψ hb hp
  have hc := zero_lt_one.trans_le (Plane.charge_one K (a.natDegree+1))
  refine ⟨Plane.charge K (a.natDegree+1) * D, by positivity, ?_⟩
  intro n hn
  rw [← arc_moment hψ]
  have hu : ∀ t ≤ n, ∀ w, ‖arc (AdjoinRoot.mk Q) ψ b t (fun _ => 1) w‖ ≤
      ((n:ℝ)+1)*D := by
    intro t ht w
    exact (h t w).trans (by gcongr)
  exact (arc_bound _ hψ hn hu (local_wPhase hψ a n) (0,1)).trans_eq (by ring)

theorem bound (ψ : AddChar K ℂ) (ho : Odd (Fintype.card K)) (hψ : ψ ≠ 1)
    (hQ : Q.Monic) (hr : 1 ≤ Q.natDegree) (a : K[X]) (hb : b ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ‖moment ψ Q a b n‖ ≤ C * (Fintype.card K:ℝ) ^ (ε * (n:ℝ)) := by
  have good : Good (ψ : K → ℂ) := by
    refine ⟨ψ.map_add_eq_mul, ψ.norm_apply, ?_⟩
    by_contra! hz
    exact hψ (AddChar.ext _ _ fun x => hz x)
  obtain ⟨D, hD, hd⟩ := linear_bound good ho hQ hr a hb
  obtain ⟨A, hA, ha⟩ := budget ho hε
  let low := range (b.natDegree + 1 + (a.natDegree + 1) + 1)
  let r := fun n => ‖moment ψ Q a b n‖ / (Fintype.card K:ℝ) ^ (ε * (n:ℝ))
  obtain ⟨U, hU⟩ := (low.finite_toSet.image r).bddAbove
  refine ⟨max (A*D) U, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro n
  by_cases hn : b.natDegree + 1 + (a.natDegree + 1) < n
  · have ht := (Nat.cast_le (α := ℝ) |>.mpr (degree_loss K n)).trans
      (ha _ (monic_X_pow _).ne_zero)
    rw [natDegree_X_pow, Nat.cast_add, Nat.cast_one] at ht
    apply (hd n hn).trans
    apply (mul_le_mul_of_nonneg_right ht hD.le).trans
    rw [mul_right_comm A]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hl : n ∈ low := mem_range.mpr (by omega)
    have he : r n ≤ U := hU ⟨n, hl, rfl⟩
    exact (div_le_iff₀ (by positivity : 0 < (Fintype.card K:ℝ) ^ (ε * (n:ℝ)))).mp
      (he.trans (le_max_right _ _))

end FixedLevelLS

end
