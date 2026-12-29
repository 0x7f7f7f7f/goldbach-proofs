import Mathlib

set_option maxHeartbeats 1700000 in
theorem Conjectures.LanglandsBridges.PinnedParameterFiniteQuotientLift : (by
  classical
  exact
    ∀ (N Z G B Q A C : Type)
      [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
      [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [Group B] [Group Q] [CommGroup A] [CommGroup C]
      (z : Z) (action : Z →* MulAut N)
      (F α : A ≃* A) (d : ℕ) (ev : A →* (N →* C))
      (i : C →* G) (p : G →* B) (q : G →* Q)
      (s : N →* G) (t : Z →* G) (c : A),
      let h := t z
      let f := action z
      let u := fun (a : A) (x : N) => i (ev a x)
      DenseRange (fun m : ℤ => z ^ m) →
      (∀ n, Continuous (fun w : Z => action w n)) →
      Continuous s → Continuous t →
      (Set.range (q.comp s)).Finite → (Set.range (q.comp t)).Finite →
      (∀ a, Continuous (u a) ∧ (Set.range (u a)).Finite) →
      (∀ x, p (i x) = 1) →
      (∀ x n, Commute (i x) (s n)) →
      (∀ a n, u (F a) n = u a (f n)) →
      (∀ a n, u (α a) n = h * u a n * h⁻¹) →
      (∀ a, α (F a) = F (α a)) →
      0 < d → α ^ d = 1 →
      Function.Surjective (fun x : A => (F ^ d) x * x⁻¹) →
      (∀ n, h * s n * h⁻¹ = u c n * s (f n)) →
      ∃ (a : A) (τ : N × Z → G),
        F a * (α a)⁻¹ = c ∧
        Continuous τ ∧
        (∀ n w, τ (n,w) = u a n * s n * t w) ∧
        τ (1,1) = 1 ∧
        (∀ n m w v, τ (n * action w m, w * v) = τ (n,w) * τ (m,v)) ∧
        (∀ n w, p (τ (n,w)) = p (s n) * p (t w)) ∧
        (Set.range (fun x => q (τ x))).Finite) := by
  classical
  intro N Z G B Q A C _ _ _ _ _ _ _ _ _ _ _ _ _ _ z act F α d ev i p q s t c h f u
    dense ca cs ct fs ft cu ker commute hf halpha hcomm hd hdα onto twist
  obtain ⟨x,hx⟩ := onto c
  have telesc (n : ℕ) : ∃ a, F a * (α a)⁻¹ = (F^n) x * ((α^n) x)⁻¹ := by
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih =>
      obtain ⟨a,ha⟩ := ih
      refine ⟨(F^n) x * α a, ?_⟩
      have eq := congrArg α ha
      rw [map_mul, map_inv, map_mul, map_inv, hcomm a] at eq
      rw [map_mul, map_mul, pow_succ',pow_succ']
      change F ((F^n) x) * F (α a) * (α ((F^n) x) * α (α a))⁻¹ =
        F ((F^n) x) * (α ((α^n) x))⁻¹
      rw [mul_inv_rev, ← mul_assoc, mul_assoc (F ((F^n) x)), eq]
      simp [mul_comm, mul_left_comm]
  obtain ⟨a,ha⟩ := telesc d
  rw [hdα] at ha
  have sol : F a * (α a)⁻¹ = c := ha.trans hx
  let S (x : N) := u a x * s x
  have cm (n m : N) : S (n*m) = S n * S m := by
    have hh : Commute (u a m) (s n) := commute _ _
    have um : u a (n*m) = u a n * u a m := by simp [u]
    unfold S
    rw [um,map_mul,mul_assoc,← mul_assoc (u a m),hh.eq,mul_assoc,mul_assoc]
  have hz (n : N) : t z * S n = S (act z n) * t z := by
    have e : u a (f n) = u (α a) n * u c n := by
      have fac : F a = α a * c := by rw [mul_comm (α a)]; exact mul_inv_eq_iff_eq_mul.mp sol
      rw [← hf, fac]
      simp only [u,map_mul,MonoidHom.mul_apply]
    change h * (u a n * s n) = u a (f n) * s (f n) * h
    rw [e,halpha, mul_assoc _ (u c n), ← twist]
    group
  let H : Subgroup Z :=
    { carrier := {w | ∀ n, t w * S n = S (act w n) * t w}
      one_mem' := by intro n; simp
      mul_mem' := by
        intro w v hw hv n
        change ∀ n, t w * S n = S (act w n) * t w at hw
        change ∀ n, t v * S n = S (act v n) * t v at hv
        rw [map_mul,map_mul, MulAut.mul_apply,mul_assoc,hv,← mul_assoc,hw,mul_assoc]
      inv_mem' := by
        intro w hw n
        change ∀ n, t w * S n = S (act w n) * t w at hw
        have k := hw (act w⁻¹ n)
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at k
        rw [map_inv]
        apply mul_left_cancel (a := t w)
        rw [← mul_assoc,mul_inv_cancel,one_mul,← mul_assoc,k,mul_assoc,mul_inv_cancel,mul_one] }
  have sc : Continuous S := (cu a).1.mul cs
  have trans (n : N) (w : Z) : t w * S n = S (act w n) * t w := by
    have eq : (fun v => t v * S n) = fun v => S (act v n) * t v := by
      apply dense.equalizer (ct.mul continuous_const) ((sc.comp (ca n)).mul ct)
      funext j
      exact (show ∀ y, t (z^j) * S y = S (act (z^j) y) * t (z^j) from H.zpow_mem hz j) n
    exact congrFun eq w
  refine ⟨a,fun y => S y.1 * t y.2,sol,(sc.comp continuous_fst).mul (ct.comp continuous_snd),
    fun _ _ => rfl,?_,?_,?_,?_⟩
  · simp [S,u]
  · intro n m w v
    change S (n * act w m) * t (w*v) = S n * t w * (S m * t v)
    rw [cm,map_mul,mul_assoc,mul_assoc (S n),← mul_assoc (S (act w m)),← trans,mul_assoc (t w)]
  · intro n w
    simp [S,u,ker]
  · apply (((((cu a).2.image q).image2 (· * ·) fs).image2 (· * ·) ft)).subset
    rintro _ ⟨⟨n,w⟩,rfl⟩
    refine ⟨q (u a n) * q (s n), ⟨_,⟨_,⟨n,rfl⟩,rfl⟩,_,⟨n,rfl⟩,rfl⟩,_,⟨w,rfl⟩,?_⟩
    simp [S]
