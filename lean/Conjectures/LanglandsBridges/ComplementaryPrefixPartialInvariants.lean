import Mathlib

namespace PrefixSeat

theorem coordinate {L : Type} [Field L] (R : Subring L) (t y : L)
    (ht : t ≠ 0) (hy : y ≠ 0) (h2 : (2 : L) = 0)
    (r l : ℕ) (hl : l ≤ r) (htR : t ∈ R)
    (h1 : t ^ r / y ∈ R) (h2' : y / t ^ r ∈ R)
    (x : Fin 3 → L) :
    (x 0 ∈ R ∧ x 1 ∈ R ∧ t ^ l * x 2 ∈ R) ↔
      t ^ r * (x 1 + x 0 / y) ∈ R ∧ t ^ r * (x 2 + x 1 / y) ∈ R ∧
      (t ^ r * x 0 + y * (t ^ r * (x 1 + x 0 / y)) +
        y ^ 2 * (t ^ r * (x 2 + x 1 / y))) / t ^ (3 * r - l) ∈ R := by
  have hd : t ^ (3 * r - l) = (t ^ r) ^ 3 / t ^ l := by
    apply (eq_div_iff (pow_ne_zero _ ht)).mpr
    rw [← pow_add, ← pow_mul, show 3 * r - l + l = r * 3 by omega]
  have ha : t ^ r * x 0 + y * (t ^ r * (x 1 + x 0 / y)) +
      y ^ 2 * (t ^ r * (x 2 + x 1 / y)) = y ^ 2 * t ^ r * x 2 := by
    calc
      _ = 2 * (t ^ r * x 0 + t ^ r * y * x 1) + y ^ 2 * t ^ r * x 2 := by
        field_simp
        ring
      _ = _ := by rw [h2, zero_mul, zero_add]
  have hb : y ^ 2 * t ^ r * x 2 / t ^ (3 * r - l) = (y / t ^ r) ^ 2 * (t ^ l * x 2) := by
    rw [hd]
    field_simp
  have hc : t ^ r * (x 1 + x 0 / y) = t ^ r * x 1 + (t ^ r / y) * x 0 := by
    ring
  have he : t ^ r * (x 2 + x 1 / y) = t ^ (r - l) * (t ^ l * x 2) + (t ^ r / y) * x 1 := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hl]
    ring
  rw [ha, hb, hc, he]
  constructor
  · rintro ⟨ha0, ha1, ha2⟩
    exact ⟨R.add_mem (R.mul_mem (R.pow_mem htR _) ha1) (R.mul_mem h1 ha0),
      R.add_mem (R.mul_mem (R.pow_mem htR _) ha2) (R.mul_mem h1 ha1),
      R.mul_mem (R.pow_mem h2' _) ha2⟩
  · rintro ⟨hb1, hb2, hb3⟩
    have hf : (t ^ r / y) * (y / t ^ r) = 1 := by field_simp
    have hg : (y / t ^ r) * (t ^ r / y) = 1 := by rw [mul_comm, hf]
    have ha2 := R.mul_mem (R.pow_mem h1 2) hb3
    rw [← mul_assoc, ← mul_pow, hf, one_pow, one_mul] at ha2
    have ha1 := R.sub_mem hb2 (R.mul_mem (R.pow_mem htR (r - l)) ha2)
    rw [add_sub_cancel_left] at ha1
    have ha1' := R.mul_mem h2' ha1
    rw [← mul_assoc, hg, one_mul] at ha1'
    have ha0 := R.sub_mem hb1 (R.mul_mem (R.pow_mem htR r) ha1')
    rw [add_sub_cancel_left] at ha0
    have ha0' := R.mul_mem h2' ha0
    rw [← mul_assoc, hg, one_mul] at ha0'
    exact ⟨ha0', ha1', ha2⟩

theorem onto {L : Type} [Field L] (t y : L) (r : ℕ) (ht : t ≠ 0)
    (v : Fin 3 → L) :
    ∃ x : Fin 3 → L, ![t^r*x 0, t^r*(x 1+x 0/y), t^r*(x 2+x 1/y)] = v := by
  let a := v 0 / t ^ r
  let b := v 1 / t ^ r - a / y
  let c := v 2 / t ^ r - b / y
  refine ⟨![a,b,c], ?_⟩
  funext j
  fin_cases j
  · change t ^ r * a = v 0
    exact mul_div_cancel₀ _ (pow_ne_zero _ ht)
  · change t ^ r * (b + a / y) = v 1
    dsimp only [b]
    rw [sub_add_cancel, mul_div_cancel₀ _ (pow_ne_zero _ ht)]
  · change t ^ r * (c + b / y) = v 2
    dsimp only [c]
    rw [sub_add_cancel, mul_div_cancel₀ _ (pow_ne_zero _ ht)]

theorem lattice : (by
  classical
  exact
    ∀ (k E : Type) [Field k] [CharP k 2] [IsAlgClosed k] [Field E] [CharZero E]
      (r c b : ℕ) (z : PowerSeries k), 1 ≤ r → c+b ≤ r →
      PowerSeries.order z = r →
      let O := PowerSeries k
      let L := FractionRing O
      let t := algebraMap O L PowerSeries.X
      let y := algebraMap O L z
      let integral := fun a : L => ∃ x : O, a = algebraMap O L x
      let translate := fun x : Fin 3 → L =>
        ![t^r*x 0, t^r*(x 1+x 0/y), t^r*(x 2+x 1/y)]
      let pure := fun (l : ℕ) (x : Fin 3 → L) =>
        integral (x 0) ∧ integral (x 1) ∧ integral (t^l*x 2)
      let upper := fun (a : ℕ) (x : Fin 3 → L) =>
        integral (x 1) ∧ integral (x 2) ∧
        integral ((x 0+y*x 1+y^2*x 2)/t^a)
      (∀ l : ℕ, (l ≤ r → translate '' {x | pure l x} = {x | upper (3*r-l) x}))) := by
  intro k E _ _ _ _ _ r c b z _ _ hz O L t y integral translate pure upper l hl
  let f : O →+* L := algebraMap O L
  have hz0 : z ≠ 0 := by
    intro hzero
    rw [hzero, PowerSeries.order_zero] at hz
    exact ENat.natCast_ne_top _ hz.symm
  have ht0 : t ≠ 0 := fun h => PowerSeries.X_ne_zero (IsFractionRing.to_map_eq_zero_iff.mp h)
  have hy0 : y ≠ 0 := fun h => hz0 (IsFractionRing.to_map_eq_zero_iff.mp h)
  have htwo : (2 : L) = 0 := by
    have h2 := congrArg (f.comp PowerSeries.C) (CharP.cast_eq_zero k 2)
    rw [map_natCast, map_zero] at h2
    simpa using h2
  let u := PowerSeries.Unit_of_divided_by_X_pow_order z
  have hu : t ^ r * f u.val = y := by
    change (f PowerSeries.X) ^ r * f u.val = f z
    rw [← map_pow, ← map_mul]
    apply congrArg f
    have hx := PowerSeries.X_pow_order_mul_divXPowOrder (f := z)
    rw [hz, ENat.toNat_natCast] at hx
    rw [show u.val = z.divXPowOrder from PowerSeries.Unit_of_divided_by_X_pow_order_nonzero hz0]
    exact hx
  have h1 : t ^ r / y ∈ f.range := by
    refine RingHom.mem_range.mpr ⟨u.inv, (eq_div_iff hy0).mpr ?_⟩
    rw [← hu, mul_left_comm, ← map_mul, u.inv_val, map_one, mul_one]
  have h2 : y / t ^ r ∈ f.range := by
    refine RingHom.mem_range.mpr ⟨u.val, (eq_div_iff (pow_ne_zero _ ht0)).mpr ?_⟩
    rw [mul_comm, hu]
  have mem (a : L) : integral a ↔ a ∈ f.range := by
    exact (exists_congr fun x => eq_comm (a := a) (b := f x)).trans RingHom.mem_range.symm
  have he (x : Fin 3 → L) : pure l x ↔ upper (3*r-l) (translate x) := by
    dsimp only [pure, upper]
    simp only [mem]
    exact coordinate f.range t y ht0 hy0 htwo r l hl (f.mem_range_self _) h1 h2 x
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (he x).mp hx
  · intro hv
    obtain ⟨x, hx⟩ := onto t y r ht0 v
    change translate x = v at hx
    refine ⟨x, (he x).mpr ?_, hx⟩
    rw [hx]
    exact hv


end PrefixSeat

namespace PrefixSeat

theorem extendTail (n b : ℕ) (hbn : b ≤ n) (σ : Equiv.Perm (Fin b)) :
    ∃ g : Equiv.Perm (Fin n), (∀ i : Fin n, i.val < n-b → g i = i) ∧
      ∀ j : Fin b, ∀ i : Fin n, i.val = n-b+j.val → (g i).val = n-b+(σ j).val := by
  let fn := fun (τ : Equiv.Perm (Fin b)) (i : Fin n) =>
    if hi : i.val < n-b then i else
      let j : Fin b := ⟨i.val - (n-b), by omega⟩
      (⟨n-b + (τ j).val, by have := (τ j).isLt; omega⟩ : Fin n)
  have front (τ : Equiv.Perm (Fin b)) (i : Fin n) (hi : i.val < n-b) : fn τ i = i :=
    dite_eq_left hi
  have back (τ : Equiv.Perm (Fin b)) (j : Fin b) (i : Fin n) (h : i.val = n-b+j.val) :
      (fn τ i).val = n-b + (τ j).val := by
    have hne : ¬i.val < n-b := by omega
    let j' : Fin b := ⟨i.val - (n-b), by omega⟩
    have he : j' = j := Fin.ext (by change i.val - (n-b) = j.val; omega)
    unfold fn
    rw [dite_eq_right hne]
    change n-b + (τ j').val = _
    rw [he]
  have inv (τ : Equiv.Perm (Fin b)) (i : Fin n) : fn τ.symm (fn τ i) = i := by
    by_cases hi : i.val < n-b
    · rw [front τ i hi, front τ.symm i hi]
    let j : Fin b := ⟨i.val - (n-b), by omega⟩
    have hj : i.val = n-b+j.val := by change i.val = n-b+(i.val-(n-b)); omega
    apply Fin.ext
    rw [back τ.symm (τ j) _ (back τ j i hj), τ.symm_apply_apply]
    exact hj.symm
  exact ⟨⟨fn σ, fn σ.symm, inv σ, inv σ.symm⟩, front σ, back σ⟩

theorem average {E : Type} [Field E] [CharZero E] (n b : ℕ) (hbn : b ≤ n) : (by
  classical
  exact
      ∀ (H P Y : Type) [AddCommGroup H] [Module E H]
        [AddCommGroup P] [Module E P] [AddCommGroup Y] [Module E Y],
        let G := Equiv.Perm (Fin n)
        let S := Equiv.Perm (Fin b)
        let tail := fun j : Fin b => n-b+j.val
        let ext := fun (σ : S) (g : G) =>
          (∀ i : Fin n, (i.val < n-b → g i = i)) ∧
          ∀ j : Fin b, ∀ i : Fin n, (i.val = tail j → (g i).val = tail (σ j))
        let A := Finset.univ.filter (fun g : G => ∀ i : Fin n, (n-b ≤ i.val → g i = i))
        ∀ (ρ : G →* Module.End E H) (p : G →* Module.End E P)
          (u : S →* Module.End E Y) (push : P ≃ₗ[E] H)
          (f : P →ₗ[E] Y) (d : Y →ₗ[E] P),
          let fixed := fun x : H => ∀ g ∈ A, ρ g x = x
          (∀ g x, push (p g x) = ρ g (push x)) →
          (∀ x, f (d x) = x) →
          (∀ x, (A.card : E) • d (f x) = ∑ g ∈ A, p g x) →
          (∀ σ g, (ext σ g → ∀ y, d (u σ y) = p g (d y))) →
          (∃ i : Y →ₗ[E] H, Function.Injective i ∧
            (∀ x, (x ∈ LinearMap.range i ↔ fixed x)) ∧
            (∀ σ, ∃ g, ext σ g) ∧
            ∀ σ g, (ext σ g → ∀ y, i (u σ y) = ρ g (i y)))) := by
  classical
  intro H P Y _ _ _ _ _ _ G S tail ext A ρ p u push f d fixed hp hf hav he
  have ha : (A.card : E) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    apply Finset.card_ne_zero.mpr
    exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩
  have mul_closed (g h : G) (hg : g ∈ A) (hh : h ∈ A) : g * h ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro i hi
    rw [Equiv.Perm.mul_apply, (Finset.mem_filter.mp hh).2 i hi,
      (Finset.mem_filter.mp hg).2 i hi]
  have inv_closed (g : G) (hg : g ∈ A) : g⁻¹ ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro i hi
    apply g.injective
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, (Finset.mem_filter.mp hg).2 i hi]
  have pfix (g : G) (hg : g ∈ A) (y : Y) : p g (d y) = d y := by
    have hsum : ∑ h ∈ A, p g (p h (d y)) = ∑ h ∈ A, p h (d y) := by
      refine Finset.sum_nbij' (fun h => g*h) (fun h => g⁻¹*h)
        (fun h hh => mul_closed g h hg hh) (fun h hh => mul_closed _ h (inv_closed g hg) hh)
        (fun h _ => inv_mul_cancel_left g h) (fun h _ => mul_inv_cancel_left g h) ?_
      intro h _
      rw [map_mul, mul_apply_eq_comp]
    have heq := hav (d y)
    rw [hf] at heq
    apply smul_right_injective P ha
    dsimp only
    rw [← map_smul, heq, map_sum, hsum]
  have dfix (x : P) (hx : ∀ g ∈ A, p g x = x) : d (f x) = x := by
    apply smul_right_injective P ha
    dsimp only
    rw [hav, Finset.sum_congr rfl hx, Finset.sum_const, Nat.cast_smul_eq_nsmul]
  let i : Y →ₗ[E] H := push.toLinearMap.comp d
  have hd : Function.Injective d := Function.LeftInverse.injective hf
  refine ⟨i, push.injective.comp hd, ?_, extendTail n b hbn, ?_⟩
  · intro x
    constructor
    · rintro ⟨y, rfl⟩ g hg
      change ρ g (push (d y)) = push (d y)
      rw [← hp, pfix g hg]
    · intro hx
      obtain ⟨z, rfl⟩ := push.surjective x
      have hz : ∀ g ∈ A, p g z = z := by
        intro g hg
        exact push.injective ((hp g z).trans (hx g hg))
      exact ⟨f z, congrArg push (dfix z hz)⟩
  · intro σ g h y
    change push (d (u σ y)) = ρ g (push (d y))
    rw [he σ g h, hp]

end PrefixSeat

namespace PrefixSeat

theorem evaluation {E H Y : Type} [Field E] [CharZero E] [AddCommGroup H] [Module E H]
    [AddCommGroup Y] [Module E Y] {n : ℕ} (j : Fin n)
    (ρ : Equiv.Perm (Fin n) →* Module.End E H) (i : Y →ₗ[E] H)
    (hi : Function.Injective i)
    (hr : ∀ x, x ∈ LinearMap.range i ↔ ∀ g : Equiv.Perm (Fin n), g j = j → ρ g x = x) :
    ∃ q : Y →ₗ[E] ((Fin n → E) →ₗ[E] H), Function.Injective q ∧
      ∀ F, F ∈ LinearMap.range q ↔
        ∀ (g : Equiv.Perm (Fin n)) x, F (x ∘ g.symm) = ρ g (F x) := by
  let β := Pi.basisFun E (Fin n)
  let τ : Fin n → Equiv.Perm (Fin n) := fun a => Equiv.swap j a
  have swapj (a : Fin n) : τ a j = a := Equiv.swap_apply_left _ _
  let v : Y →ₗ[E] (Fin n → H) := LinearMap.pi (fun a => (ρ (τ a)).comp i)
  let q : Y →ₗ[E] ((Fin n → E) →ₗ[E] H) := (β.constr E).toLinearMap.comp v
  have hq (y : Y) (a : Fin n) : q y (β a) = ρ (τ a) (i y) :=
    β.constr_basis E (v y) a
  have orbit (y : Y) (g : Equiv.Perm (Fin n)) : q y (β (g j)) = ρ g (i y) := by
    have hs : ((τ (g j))⁻¹ * g) j = j := by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, swapj]
    have hx := (hr (i y)).mp ⟨y, rfl⟩ _ hs
    rw [hq]
    calc
      _ = ρ (τ (g j)) (ρ ((τ (g j))⁻¹ * g) (i y)) := by rw [hx]
      _ = _ := by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  have hj (y : Y) : q y (β j) = i y := by simpa using orbit y 1
  have hb (g : Equiv.Perm (Fin n)) (a : Fin n) : (β a ∘ g.symm) = β (g a) := by
    simp only [β, Pi.basisFun_apply, Pi.single_comp_equiv, Equiv.symm_symm]
  refine ⟨q, ?_, ?_⟩
  · intro y z he
    apply hi
    rw [← hj y, ← hj z, he]
  · intro F
    constructor
    · rintro ⟨y, rfl⟩ g x
      let act : (Fin n → E) →ₗ[E] (Fin n → E) :=
        { toFun := fun u => u ∘ g.symm
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      have hm : (q y).comp act = (ρ g).comp (q y) := by
        apply β.ext
        intro a
        change q y (β a ∘ g.symm) = ρ g (q y (β a))
        have ht := orbit y (g * τ a)
        rw [Equiv.Perm.mul_apply, swapj, map_mul, mul_apply_eq_comp] at ht
        rw [hb, ht, hq y a]
      exact LinearMap.congr_fun hm x
    · intro hF
      have hm : F (β j) ∈ LinearMap.range i := by
        apply (hr _).mpr
        intro g hg
        rw [← hF, hb, hg]
      obtain ⟨y, hy⟩ := hm
      refine ⟨y, β.ext (fun a => ?_)⟩
      rw [hq, hy, ← hF, hb, swapj]

end PrefixSeat

namespace PrefixSeat

theorem splitSpace {E H Y T : Type} [Field E] [CharZero E]
    [AddCommGroup H] [Module E H] [AddCommGroup Y] [Module E Y]
    [AddCommGroup T] [Module E T] {n : ℕ} (hn : 0 < n)
    (ρ : Equiv.Perm (Fin n) →* Module.End E H)
    (a : T →ₗ[E] H) (ha : Function.Injective a)
    (hr : ∀ x, x ∈ LinearMap.range a ↔ ∀ g, ρ g x = x)
    (q : Y →ₗ[E] ((Fin n → E) →ₗ[E] H)) (hq : Function.Injective q)
    (he : ∀ F, F ∈ LinearMap.range q ↔
      ∀ (g : Equiv.Perm (Fin n)) x, F (x ∘ g.symm) = ρ g (F x)) :
    let std := Submodule.span E {F : (Fin n → E) →ₗ[E] H |
      F (fun _ => 1) = 0 ∧
      ∀ (g : Equiv.Perm (Fin n)) x, F (x ∘ g.symm) = ρ g (F x)}
    Nonempty (Y ≃ₗ[E] T × ↥std) := by
  classical
  intro std
  let u : Fin n → E := fun _ => 1
  let ev : ((Fin n → E) →ₗ[E] H) →ₗ[E] H := LinearMap.applyₗ u
  have std_eq : std = LinearMap.ker ev ⊓ LinearMap.range q := by
    have ht : {F : (Fin n → E) →ₗ[E] H | F u = 0 ∧
        ∀ (g : Equiv.Perm (Fin n)) x, F (x ∘ g.symm) = ρ g (F x)} =
        (↑(LinearMap.ker ev ⊓ LinearMap.range q) : Set ((Fin n → E) →ₗ[E] H)) := by
      ext F
      exact and_congr Iff.rfl (he F).symm
    exact (congrArg (Submodule.span E) ht).trans (Submodule.span_eq _)
  have ns : (n : E) ≠ 0 := by exact_mod_cast hn.ne'
  let av : (Fin n → E) →ₗ[E] E :=
    { toFun := fun x => (n : E)⁻¹ * ∑ j, x j
      map_add' := by intro x y; simp [Finset.sum_add_distrib, mul_add]
      map_smul' := by
        intro c x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
        ring }
  have av1 : av u = 1 := by
    change (n : E)⁻¹ * ∑ _ : Fin n, (1 : E) = 1
    simp [ns]
  have avg (g : Equiv.Perm (Fin n)) (x : Fin n → E) : av (x ∘ g.symm) = av x :=
    congrArg ((n : E)⁻¹ * ·) (Equiv.sum_comp g.symm x)
  let lift : T →ₗ[E] ((Fin n → E) →ₗ[E] H) :=
    { toFun := fun t => av.smulRight (a t)
      map_add' := by
        intro t s
        apply LinearMap.ext
        intro x
        simp [smul_add]
      map_smul' := by
        intro c t
        apply LinearMap.ext
        intro x
        change av x • a (c • t) = c • av x • a t
        rw [map_smul]
        exact smul_comm _ _ _ }
  have lift1 (t : T) : lift t u = a t := by
    change av u • a t = a t
    rw [av1, one_smul]
  have liftmem (t : T) : lift t ∈ LinearMap.range q := by
    apply (he _).mpr
    intro g x
    change av (x ∘ g.symm) • a t = ρ g (av x • a t)
    rw [avg, map_smul, (hr _).mp ⟨t,rfl⟩ g]
  let M : (T × ↥std) →ₗ[E] ((Fin n → E) →ₗ[E] H) := lift.coprod std.subtype
  have app (t : T) (F : ↥std) : M (t,F) = lift t + F.val := rfl
  have hm : Function.Injective M := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨t,F⟩ h
    rw [app] at h
    have hz : F.val u = 0 := (show F.val ∈ LinearMap.ker ev ⊓ LinearMap.range q from
      std_eq ▸ F.property).1
    have hx := LinearMap.congr_fun h u
    rw [LinearMap.add_apply, lift1, hz, add_zero, LinearMap.zero_apply] at hx
    have h0 : t = 0 := ha (hx.trans (map_zero a).symm)
    subst t
    rw [map_zero, zero_add] at h
    exact Prod.ext rfl (Subtype.ext h)
  have eqr : LinearMap.range q = LinearMap.range M := by
    apply le_antisymm
    · intro F hF
      have hf : F u ∈ LinearMap.range a := by
        apply (hr _).mpr
        intro g
        exact ((he _).mp hF g u).symm
      obtain ⟨t, ht⟩ := hf
      have hmem : F - lift t ∈ std := by
        rw [std_eq]
        refine ⟨?_, (LinearMap.range q).sub_mem hF (liftmem t)⟩
        change (F - lift t) u = 0
        rw [LinearMap.sub_apply, lift1, ht, sub_self]
      refine ⟨(t, ⟨_,hmem⟩), ?_⟩
      exact add_sub_cancel _ _
    · rintro _ ⟨⟨t,F⟩, rfl⟩
      rw [app]
      apply (LinearMap.range q).add_mem (liftmem t)
      exact (show F.val ∈ LinearMap.ker ev ⊓ LinearMap.range q from std_eq ▸ F.property).2
  exact ⟨(LinearEquiv.ofInjective q hq).trans ((LinearEquiv.ofEq _ _ eqr).trans
    (LinearEquiv.ofInjective M hm).symm)⟩

end PrefixSeat

theorem Conjectures.LanglandsBridges.ComplementaryPrefixPartialInvariants : (by
  classical
  exact
    ∀ (k E : Type) [Field k] [CharP k 2] [IsAlgClosed k] [Field E] [CharZero E]
      (r c b : ℕ) (z : PowerSeries k), 1 ≤ r → c+b ≤ r →
      PowerSeries.order z = r →
      let O := PowerSeries k
      let L := FractionRing O
      let t := algebraMap O L PowerSeries.X
      let y := algebraMap O L z
      let integral := fun a : L => ∃ x : O, a = algebraMap O L x
      let n := 3*r-c
      let translate := fun x : Fin 3 → L =>
        ![t^r*x 0, t^r*(x 1+x 0/y), t^r*(x 2+x 1/y)]
      let pure := fun (l : ℕ) (x : Fin 3 → L) =>
        integral (x 0) ∧ integral (x 1) ∧ integral (t^l*x 2)
      let upper := fun (a : ℕ) (x : Fin 3 → L) =>
        integral (x 1) ∧ integral (x 2) ∧
        integral ((x 0+y*x 1+y^2*x 2)/t^a)
      (∀ l : ℕ, (l ≤ r → translate '' {x | pure l x} = {x | upper (3*r-l) x})) ∧
      ∀ (H P Y T : Type) [AddCommGroup H] [Module E H]
        [AddCommGroup P] [Module E P] [AddCommGroup Y] [Module E Y]
        [AddCommGroup T] [Module E T],
        let G := Equiv.Perm (Fin n)
        let S := Equiv.Perm (Fin b)
        let tail := fun j : Fin b => n-b+j.val
        let ext := fun (σ : S) (g : G) =>
          (∀ i : Fin n, (i.val < n-b → g i = i)) ∧
          ∀ j : Fin b, ∀ i : Fin n, (i.val = tail j → (g i).val = tail (σ j))
        let A := Finset.univ.filter (fun g : G => ∀ i : Fin n, (n-b ≤ i.val → g i = i))
        ∀ (ρ : G →* Module.End E H) (p : G →* Module.End E P)
          (u : S →* Module.End E Y) (push : P ≃ₗ[E] H)
          (f : P →ₗ[E] Y) (d : Y →ₗ[E] P),
          let fixed := fun x : H => ∀ g ∈ A, ρ g x = x
          (∀ g x, push (p g x) = ρ g (push x)) →
          (∀ x, f (d x) = x) →
          (∀ x, (A.card : E) • d (f x) = ∑ g ∈ A, p g x) →
          (∀ σ g, (ext σ g → ∀ y, d (u σ y) = p g (d y))) →
          (c = 0 → ∃ a : T →ₗ[E] H, Function.Injective a ∧
            ∀ x, (x ∈ LinearMap.range a ↔ ∀ g, ρ g x = x)) →
          (∃ i : Y →ₗ[E] H, Function.Injective i ∧
            (∀ x, (x ∈ LinearMap.range i ↔ fixed x)) ∧
            (∀ σ, ∃ g, ext σ g) ∧
            ∀ σ g, (ext σ g → ∀ y, i (u σ y) = ρ g (i y))) ∧
          (c = 0 → b = 1 →
            let std := Submodule.span E {F : (Fin n → E) →ₗ[E] H |
              F (fun _ => 1) = 0 ∧
              ∀ (g : G) x, F (x ∘ g.symm) = ρ g (F x)}
            Nonempty (Y ≃ₗ[E] T × ↥std))) := by
  classical
  intro k E _ _ _ _ _ r c b z hr hcb hz O L t y integral n translate pure upper
  refine ⟨PrefixSeat.lattice k E r c b z hr hcb hz, ?_⟩
  intro H P Y T _ _ _ _ _ _ _ _ G S tail ext A ρ p u push f d fixed hp hf hav he ha
  have hbn : b ≤ n := by dsimp [n]; omega
  obtain ⟨i,hi,hfix,hext,hact⟩ := PrefixSeat.average (E := E) n b hbn
    H P Y ρ p u push f d hp hf hav he
  refine ⟨⟨i,hi,hfix,hext,hact⟩, ?_⟩
  intro hc hb
  obtain ⟨a,hai,har⟩ := ha hc
  have hn : 0 < n := by omega
  let j : Fin n := ⟨n-1, by omega⟩
  have hj : ∀ g : G, g ∈ A ↔ g j = j := by
    intro g
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h j (by dsimp [j]; omega)
    · intro h t ht
      have heq : t = j := Fin.ext (by dsimp [j]; omega)
      rw [heq, h]
  have hs (x : H) : x ∈ LinearMap.range i ↔ ∀ g : G, g j = j → ρ g x = x := by
    rw [hfix]
    exact forall_congr' fun g => imp_congr (hj g) Iff.rfl
  obtain ⟨q,hq,hqr⟩ := PrefixSeat.evaluation j ρ i hi hs
  exact PrefixSeat.splitSpace hn ρ a hai har q hq hqr
