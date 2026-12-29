import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

private theorem fd_log (u v : (PowerSeries ℂ)ˣ) :
    let R := PowerSeries ℂ
    let D := fun x : Rˣ => PowerSeries.derivative (x : R) * (↑(x⁻¹) : R)
    D (u*v) = D v + D u := by
  intro R D
  dsimp only [D]
  rw [Units.val_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    mul_inv_rev, Units.val_mul, add_mul]
  apply congrArg₂ (· + ·)
  · calc
      _ = ((u : R) * (↑(u⁻¹) : R)) *
          (PowerSeries.derivative (v : R) * (↑(v⁻¹) : R)) := by ac_rfl
      _ = _ := by rw [Units.mul_inv, one_mul]
  · calc
      _ = ((v : R) * (↑(v⁻¹) : R)) *
          (PowerSeries.derivative (u : R) * (↑(u⁻¹) : R)) := by ac_rfl
      _ = _ := by rw [Units.mul_inv, one_mul]
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.V214Part2FramedOperDisc : (by
  classical
  exact
    ∀ (I J : Type) [Fintype I] (m : J → I → ℕ),
      let R := PowerSeries ℂ
      let T := I → Rˣ
      let D := fun u : Rˣ => PowerSeries.derivative (u : R) * (↑(u⁻¹) : R)
      let F := (I → R) × (I → R) × (J → R)
      let gauge := fun (u : T) (a : F) =>
        ((fun i => (↑((u i)⁻¹) : R) * a.1 i),
          (fun i => a.2.1 i - D (u i)),
          (fun j => (∏ i, (↑(u i) : R) ^ m j i) * a.2.2 j))
      let pure := fun n : I → ℕ => fun i => (PowerSeries.X : R) ^ n i
      (∀ (a : F) (u v : T),
        gauge 1 a = a ∧ gauge (u*v) a = gauge u (gauge v a)) ∧
      ∀ a : F, (∀ i, a.1 i ≠ 0) →
        (∃! z : (I → ℕ) × T, (gauge z.2 a).1 = pure z.1) ∧
        ∀ (n : I → ℕ) (u : T), (gauge u a).1 = pure n →
          (∀ i, PowerSeries.order (a.1 i) = (n i : ℕ∞)) ∧
          (∀ i, a.1 i = (PowerSeries.X : R) ^ n i * (↑(u i) : R)) ∧
          (∀ v : T, (gauge (u*v⁻¹) (gauge v a)).1 = pure n ∧
            (∀ i, PowerSeries.order ((gauge v a).1 i) = (n i : ℕ∞)))) := by
  intro I J _ m R T D F gauge pure
  have hact (a : F) (u v : T) : gauge (u*v) a = gauge u (gauge v a) := by
    apply Prod.ext
    · funext i
      change (↑((u i * v i)⁻¹) : R) * a.1 i =
        (↑((u i)⁻¹) : R) * ((↑((v i)⁻¹) : R) * a.1 i)
      rw [mul_inv_rev, Units.val_mul]
      ac_rfl
    · apply Prod.ext
      · funext i
        change a.2.1 i - D (u i * v i) = a.2.1 i - D (v i) - D (u i)
        have hd : D (u i * v i) = D (v i) + D (u i) := fd_log (u i) (v i)
        rw [hd]
        ring
      · funext j
        change (∏ i : I, (↑(u i * v i) : R)^m j i) * a.2.2 j =
          (∏ i : I, (↑(u i) : R)^m j i) * ((∏ i : I, (↑(v i) : R)^m j i) * a.2.2 j)
        simp only [Units.val_mul, mul_pow, Finset.prod_mul_distrib, mul_assoc]
  have hfactor (a : F) (n : I → ℕ) (u : T) (h : (gauge u a).1 = pure n) (i : I) :
      a.1 i = (PowerSeries.X : R) ^ n i * (↑(u i) : R) := by
    rw [mul_comm]
    exact (Units.inv_mul_eq_iff_eq_mul (u i)).mp (congrFun h i)
  have hord (a : F) (n : I → ℕ) (u : T) (h : (gauge u a).1 = pure n) (i : I) :
      PowerSeries.order (a.1 i) = (n i : ℕ∞) := by
    rw [hfactor a n u h i, PowerSeries.order_mul, PowerSeries.order_X_pow]
    simp [PowerSeries.order_zero_of_isUnit (u i).isUnit]
  constructor
  · intro a u v
    refine ⟨?_, hact a u v⟩
    rw [show (1 : T) = (fun _ : I => (1 : Rˣ)) from rfl]
    simp [gauge, D, PowerSeries.derivative_one]
  intro a ha
  constructor
  · let n : I → ℕ := fun i => (PowerSeries.order (a.1 i)).toNat
    let u : T := fun i => PowerSeries.Unit_of_divided_by_X_pow_order (a.1 i)
    have hcan : (gauge u a).1 = pure n := by
      funext i
      change (↑((u i)⁻¹) : R) * a.1 i = (PowerSeries.X : R) ^ n i
      apply (Units.inv_mul_eq_iff_eq_mul (u i)).mpr
      rw [mul_comm]
      dsimp only [u, n]
      rw [PowerSeries.Unit_of_divided_by_X_pow_order_nonzero (ha i),
        PowerSeries.X_pow_order_mul_divXPowOrder]
    refine ⟨(n, u), hcan, ?_⟩
    rintro ⟨n', u'⟩ h'
    change (gauge u' a).1 = pure n' at h'
    have hn : n' = n := by
      funext i
      change n' i = (PowerSeries.order (a.1 i)).toNat
      rw [hord a n' u' h' i, ENat.toNat_natCast]
    subst n'
    apply Prod.ext
    · rfl
    · change u' = u
      funext i
      apply Units.ext
      apply mul_left_cancel₀ (pow_ne_zero (n i) (PowerSeries.X_ne_zero (R := ℂ)))
      exact (hfactor a n u' h' i).symm.trans (hfactor a n u hcan i)
  · intro n u h
    refine ⟨hord a n u h, hfactor a n u h, ?_⟩
    intro v
    have h' : (gauge (u*v⁻¹) (gauge v a)).1 = pure n := by
      rw [← hact, mul_assoc, inv_mul_cancel, mul_one]
      exact h
    exact ⟨h', hord (gauge v a) n (u*v⁻¹) h'⟩
