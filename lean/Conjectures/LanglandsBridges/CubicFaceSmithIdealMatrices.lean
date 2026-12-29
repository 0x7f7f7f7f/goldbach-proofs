import Mathlib

namespace CubicLattice

abbrev P := ℕ × ℕ × ℕ
abbrev R (k : Type) := PowerSeries k
abbrev V (k : Type) := Fin 3 → R k
abbrev U (k : Type) := R k × R k × R k

variable {k : Type} [Field k]

noncomputable abbrev t : R k := PowerSeries.X

noncomputable def lattice (p : P) (u : U k) : Submodule (R k) (V k) :=
  Submodule.span (R k) ({(![t^p.1,u.1,u.2.2] : V k),
    (![0,t^p.2.1,u.2.1] : V k), (![0,0,t^p.2.2] : V k)} : Set (V k))

def reduced (p : P) (u : U k) : Prop :=
  (∀ j : ℕ, p.2.1 ≤ j → PowerSeries.coeff j u.1 = 0) ∧
  (∀ j : ℕ, p.2.2 ≤ j → PowerSeries.coeff j u.2.1 = 0 ∧ PowerSeries.coeff j u.2.2 = 0)

def bounded (n : ℕ) (H : Submodule (R k) (V k)) : Prop :=
  ∀ v : V k, (t^n : R k) • v ∈ H

def closedShift (H : Submodule (R k) (V k)) : Prop :=
  ∀ v : V k, v ∈ H → (![0,v 0,v 1] : V k) ∈ H

noncomputable def lengthK (H : Submodule (R k) (V k)) : ℕ :=
  Module.finrank k (V k ⧸ H.restrictScalars k)

def HasBasis (H : Submodule (R k) (V k)) (p : P) (u : U k) : Prop :=
  ∀ v : V k, v ∈ H ↔ ∃ a b c : R k,
    v 0 = a*t^p.1 ∧ v 1 = a*u.1 + b*t^p.2.1 ∧
    v 2 = a*u.2.2 + b*u.2.1 + c*t^p.2.2

end CubicLattice

namespace CubicLattice

variable {k : Type} [Field k]

def cut (n : ℕ) (x : R k) : Prop :=
  ∀ j : ℕ, n ≤ j → PowerSeries.coeff j x = 0

def jet (n : ℕ) (x : R k) : Prop := t ∣ x ∧ cut n x

noncomputable def col (a b : ℕ) (y z W : R k) : Submodule (R k) (V k) :=
  Submodule.span (R k) ({(![t^(a+b),0,0] : V k), (![t^b*y,t^b,0] : V k),
    (![W+y*z,z,1] : V k)} : Set (V k))

def cond (a b : ℕ) (y z W : R k) : Prop :=
  t^a ∣ W+y^2 ∧ t^b ∣ W+y*z+z^2 ∧ t^(a+b) ∣ (y+z)*W+y^2*z

def lengths (H : Submodule (R k) (V k)) (a b : ℕ) : Prop :=
  ∃ f : V k ≃ₗ[R k] V k, ∀ v,
    v ∈ H ↔ t^(a+b) ∣ (f v) 0 ∧ t^b ∣ (f v) 1

end CubicLattice

/- The triangular basis construction and the quotient dimension argument
   are reused from our work on PunctualCubicIdealStrata. -/
open CubicLattice in
private theorem pcDimension {k : Type} [Field k] (p : P) (u : U k)
    (H : Submodule (R k) (V k)) (hb : HasBasis H p u) :
    lengthK H = p.1+p.2.1+p.2.2 := by
  let block (n : ℕ) : (Fin n → k) →ₗ[k] R k :=
    { toFun := fun x => PowerSeries.mk (fun j => if hj : j < n then x ⟨j, hj⟩ else 0)
      map_add' := by
        intro x y
        apply PowerSeries.ext
        intro j
        by_cases hj : j < n <;> simp [hj]
      map_smul' := by
        intro c x
        apply PowerSeries.ext
        intro j
        by_cases hj : j < n <;> simp [hj] }
  have coeff (n : ℕ) (x : Fin n → k) (j : Fin n) :
      PowerSeries.coeff j.val (block n x) = x j := by
    simp [block, j.isLt]
  have rem (n : ℕ) (r : R k) : ∃ x a, r - block n x = a * t^n := by
    let x := fun j : Fin n => PowerSeries.coeff j.val r
    have hd : (t : R k)^n ∣ r - block n x := by
      apply PowerSeries.X_pow_dvd_iff.mpr
      intro i hi
      rw [map_sub, coeff n x ⟨i, hi⟩, sub_self]
    obtain ⟨a, ha⟩ := hd
    exact ⟨x, a, ha.trans (mul_comm _ _)⟩
  have uniq (n : ℕ) (x : Fin n → k) (a : R k) (he : block n x = a*t^n) :
      x = 0 ∧ a = 0 := by
    have hd : (t : R k)^n ∣ block n x := ⟨a, he.trans (mul_comm _ _)⟩
    have hx : x = 0 := by
      funext j
      rw [← coeff n x j]
      exact PowerSeries.X_pow_dvd_iff.mp hd j.val j.isLt
    rw [hx, map_zero] at he
    exact ⟨hx, (mul_eq_zero.mp he.symm).resolve_right (pow_ne_zero _ PowerSeries.X_ne_zero)⟩
  let D := (Fin p.1 → k) × (Fin p.2.1 → k) × (Fin p.2.2 → k)
  let J : D →ₗ[k] V k :=
    { toFun := fun x => ![block p.1 x.1, block p.2.1 x.2.1, block p.2.2 x.2.2]
      map_add' := by
        intro x y
        funext i
        fin_cases i
        · exact map_add (block p.1) x.1 y.1
        · exact map_add (block p.2.1) x.2.1 y.2.1
        · exact map_add (block p.2.2) x.2.2 y.2.2
      map_smul' := by
        intro a x
        funext i
        fin_cases i
        · exact map_smul (block p.1) a x.1
        · exact map_smul (block p.2.1) a x.2.1
        · exact map_smul (block p.2.2) a x.2.2 }
  let Q := H.restrictScalars k
  let f := Q.mkQ.comp J
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hm : J x ∈ H := (Submodule.Quotient.mk_eq_zero Q).mp hx
    obtain ⟨a, b, c, h₀, h₁, h₂⟩ := (hb _).mp hm
    obtain ⟨hx₀, ha⟩ := uniq p.1 x.1 a h₀
    rw [ha, zero_mul, zero_add] at h₁
    obtain ⟨hx₁, hb'⟩ := uniq p.2.1 x.2.1 b h₁
    rw [ha, hb', zero_mul, zero_mul, zero_add, zero_add] at h₂
    obtain ⟨hx₂, _⟩ := uniq p.2.2 x.2.2 c h₂
    exact Prod.ext hx₀ (Prod.ext hx₁ hx₂)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨v, rfl⟩ := Q.mkQ_surjective y
    obtain ⟨x₀, a, h₀⟩ := rem p.1 (v 0)
    obtain ⟨x₁, b, h₁⟩ := rem p.2.1 (v 1 - a*u.1)
    obtain ⟨x₂, c, h₂⟩ := rem p.2.2 (v 2 - (a*u.2.2 + b*u.2.1))
    let x : D := (x₀, x₁, x₂)
    refine ⟨x, ?_⟩
    change Q.mkQ (J x) = Q.mkQ v
    symm
    rw [← sub_eq_zero, ← map_sub]
    apply (Submodule.Quotient.mk_eq_zero Q).mpr
    change v - J x ∈ H
    refine (hb _).mpr ⟨a, b, c, h₀, ?_, ?_⟩
    · change v 1 - block p.2.1 x₁ = a*u.1 + b*t^p.2.1
      rw [← h₁]
      abel
    · change v 2 - block p.2.2 x₂ = a*u.2.2 + b*u.2.1 + c*t^p.2.2
      rw [← h₂]
      abel
  have hd := (LinearEquiv.ofBijective f ⟨hf, hs⟩).finrank_eq
  change Module.finrank k (V k ⧸ Q) = _
  rw [← hd]
  simp [D, Module.finrank_prod, Nat.add_assoc]

open CubicLattice in
private theorem pcNormal {k : Type} [Field k] (n : ℕ)
    (H : Submodule (R k) (V k)) (hb : bounded n H) :
    ∃ (p : P) (u : U k), reduced p u ∧ HasBasis H p u := by
  classical
  let Q (i : Fin 3) (z : R k) := ∃ v ∈ H, (∀ j, j < i → v j = 0) ∧ v i = z
  have hQ (i : Fin 3) : ∃ m : ℕ, Q i (t^m) := by
    refine ⟨n, _, hb (Pi.single i 1), ?_, ?_⟩
    · intro j hji
      simp [Pi.single_eq_of_ne hji.ne]
    · simp
  let m (i : Fin 3) := Nat.find (hQ i)
  have pivot (i : Fin 3) : Q i (t ^ m i) := Nat.find_spec (hQ i)
  have divide (i : Fin 3) (v : V k) (hv : v ∈ H) (h : ∀ j, j < i → v j = 0) :
      ∃ a : R k, v i = a * t ^ m i := by
    by_cases hi : v i = 0
    · exact ⟨0, by rw [hi, zero_mul]⟩
    let d := PowerSeries.Inv_divided_by_X_pow_order hi
    have he : (t : R k) ^ (v i).order.toNat * (v i).divXPowOrder = v i :=
      PowerSeries.X_pow_order_mul_divXPowOrder
    have hm : m i ≤ (v i).order.toNat := by
      refine Nat.find_min' (hQ i) ⟨_, H.smul_mem d hv, ?_, ?_⟩
      · intro j hj
        simp [h j hj]
      · change d * v i = _
        calc
          d * v i = d * (t ^ (v i).order.toNat * (v i).divXPowOrder) := by rw [he]
          _ = _ := by
            rw [mul_left_comm, PowerSeries.Inv_divided_by_X_pow_order_leftInv hi, mul_one]
    obtain ⟨a, ha⟩ := (pow_dvd_pow (t : R k) hm).trans
      (show t ^ (v i).order.toNat ∣ v i from ⟨_, he.symm⟩)
    exact ⟨a, ha.trans (mul_comm _ _)⟩
  have tail (z : R k) (l : ℕ) :
      ∃ d : R k, ∀ j, l ≤ j → PowerSeries.coeff j (z - d * t ^ l) = 0 := by
    refine ⟨PowerSeries.mk (fun i => PowerSeries.coeff (i + l) z), ?_⟩
    intro j hj
    have he : z - PowerSeries.mk (fun i => PowerSeries.coeff (i + l) z) * t ^ l =
        (PowerSeries.trunc l z : R k) := by
      exact sub_eq_iff_eq_add.mpr
        ((PowerSeries.eq_shift_mul_X_pow_add_trunc l z).trans (add_comm _ _))
    rw [he, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_right hj.not_gt]
  obtain ⟨u, hu, _, hu0⟩ := pivot 0
  obtain ⟨v, hv, hv', hv1⟩ := pivot 1
  obtain ⟨w, hw, hw', hw2⟩ := pivot 2
  have hv0 := hv' 0 (by decide)
  have hw0 := hw' 0 (by decide)
  have hw1 := hw' 1 (by decide)
  obtain ⟨d, hd⟩ := tail (v 2) (m 2)
  let g := v - d • w
  have hg : g ∈ H := H.sub_mem hv (H.smul_mem d hw)
  have hg0 : g 0 = 0 := by simp [g, hv0, hw0]
  have hg1 : g 1 = t ^ m 1 := by simp [g, hv1, hw1]
  obtain ⟨e, he⟩ := tail (u 1) (m 1)
  let h := u - e • g
  obtain ⟨r, hr⟩ := tail (h 2) (m 2)
  let f := h - r • w
  have hf : f ∈ H := H.sub_mem (H.sub_mem hu (H.smul_mem e hg)) (H.smul_mem r hw)
  have hf0 : f 0 = t ^ m 0 := by simp [f, h, hu0, hg0, hw0]
  refine ⟨(m 0, m 1, m 2), (f 1, g 2, f 2), ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    simpa [f, h, hw1, hg1] using he j hj
  · intro j hj
    constructor
    · simpa [g, hw2] using hd j hj
    · simpa [f, hw2] using hr j hj
  · intro x
    change x ∈ H ↔ ∃ a b c : R k,
      x 0 = a * t ^ m 0 ∧ x 1 = a * f 1 + b * t ^ m 1 ∧
      x 2 = a * f 2 + b * g 2 + c * t ^ m 2
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := divide 0 x hx (fun _ hj => by omega)
      let y := x - a • f
      have hy : y ∈ H := H.sub_mem hx (H.smul_mem a hf)
      have hy0 : y 0 = 0 := by simp [y, ha, hf0]
      have hyl (j : Fin 3) (hj : j < 1) : y j = 0 := by
        have : j = 0 := by omega
        rwa [this]
      obtain ⟨b, hb'⟩ := divide 1 y hy hyl
      let z := y - b • g
      have hz : z ∈ H := H.sub_mem hy (H.smul_mem b hg)
      have hzl (j : Fin 3) (hj : j < 2) : z j = 0 := by
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl <;> simp [z, hy0, hg0, hb', hg1]
      obtain ⟨c, hc⟩ := divide 2 z hz hzl
      refine ⟨a, b, c, ha, ?_, ?_⟩
      · change x 1 - a * f 1 = _ at hb'
        exact (sub_eq_iff_eq_add.mp hb').trans (add_comm _ _)
      · change x 2 - a * f 2 - b * g 2 = _ at hc
        rw [sub_sub] at hc
        exact (sub_eq_iff_eq_add.mp hc).trans (add_comm _ _)
    · rintro ⟨a,b,c,ha,hb',hc⟩
      have heq : x = a • f + b • g + c • w := by
        funext j
        fin_cases j <;> simp [ha, hb', hc, hf0, hg0, hg1, hw0, hw1, hw2]
      rw [heq]
      exact H.add_mem (H.add_mem (H.smul_mem a hf) (H.smul_mem b hg)) (H.smul_mem c hw)

namespace CubicLattice

variable {k : Type} [Field k]

private theorem power_ne (n : ℕ) : (t : R k) ^ n ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero

private theorem power_le {i j : ℕ} (h : (t : R k) ^ i ∣ t ^ j) : i ≤ j := by
  by_contra! hlt
  have hz := PowerSeries.X_pow_dvd_iff.mp h _ hlt
  rw [PowerSeries.coeff_X_pow_self] at hz
  exact one_ne_zero hz

private theorem power_solve {i j : ℕ} {a : R k} (h : t ^ j = a * t ^ i) :
    i ≤ j ∧ a = t ^ (j-i) := by
  have hle := power_le (k := k) (i := i) (j := j) ⟨a,h.trans (mul_comm _ _)⟩
  refine ⟨hle, mul_right_cancel₀ (power_ne i) ?_⟩
  rw [← pow_add,Nat.sub_add_cancel hle,← h]

private theorem eq_low {i : ℕ} {a b : R k}
    (ha : ∀ j, i ≤ j → PowerSeries.coeff j a = 0)
    (hb : ∀ j, i ≤ j → PowerSeries.coeff j b = 0)
    (hd : (t : R k)^i ∣ a-b) : a = b := by
  ext j
  by_cases h : j < i
  · have hu := PowerSeries.X_pow_dvd_iff.mp hd j h
    simpa only [map_sub,sub_eq_zero] using hu
  · rw [ha j (by omega),hb j (by omega)]

private theorem gen_first {H : Submodule (R k) (V k)} {p : P} {u : U k}
    (hb : HasBasis H p u) : ![t^p.1,u.1,u.2.2] ∈ H := by
  apply (hb _).mpr
  exact ⟨1,0,0,by simp⟩

private theorem gen_second {H : Submodule (R k) (V k)} {p : P} {u : U k}
    (hb : HasBasis H p u) : ![0,t^p.2.1,u.2.1] ∈ H := by
  apply (hb _).mpr
  exact ⟨0,1,0,by simp⟩

private theorem gen_third {H : Submodule (R k) (V k)} {p : P} {u : U k}
    (hb : HasBasis H p u) : ![0,0,t^p.2.2] ∈ H := by
  apply (hb _).mpr
  exact ⟨0,0,1,by simp⟩

private theorem only_second {H : Submodule (R k) (V k)} {p : P} {u : U k}
    (hb : HasBasis H p u) {x y : R k} :
    ![0,x,y] ∈ H ↔ ∃ b c : R k, x = b*t^p.2.1 ∧ y = b*u.2.1 + c*t^p.2.2 := by
  rw [hb]
  constructor
  · rintro ⟨a,b,c,h0,h1,h2⟩
    have ha := (mul_eq_zero.mp h0.symm).resolve_right (power_ne _)
    exact ⟨b,c,by simpa [ha] using h1,by simpa [ha] using h2⟩
  · rintro ⟨b,c,h1,h2⟩
    refine ⟨0,b,c,by simp,?_,?_⟩
    · simpa using h1
    · simpa using h2

end CubicLattice

namespace CubicLattice

variable {k : Type} [Field k]

private noncomputable def backwards : V k →ₗ[R k] V k :=
  { toFun := fun v => ![v 2, v 1, v 0]
    map_add' := by intro x y; funext i; fin_cases i <;> rfl
    map_smul' := by intro a x; funext i; fin_cases i <;> rfl }

private theorem flipBasis {H : Submodule (R k) (V k)} {a b : ℕ} {z y U : R k}
    (hb : HasBasis (H.comap backwards) (0,b,a+b) (z,t^b*y,U)) :
    col a b y z (U - y*z) = H := by
  let c := (![t^(a+b),0,0] : V k)
  let d := (![t^b*y,t^b,0] : V k)
  let e := (![U,z,1] : V k)
  have hc : c ∈ H := gen_third hb
  have hd : d ∈ H := gen_second hb
  have he : e ∈ H := by
    have h := gen_first hb
    simp only [pow_zero] at h
    exact h
  unfold col
  rw [sub_add_cancel]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x (rfl|rfl|hx)
    · exact hc
    · exact hd
    · rw [Set.mem_singleton_iff] at hx
      exact hx.symm ▸ he
  intro v hv
  have hh : ![v 2,v 1,v 0] ∈ H.comap backwards := by
    rw [Submodule.mem_comap, show backwards ![v 2,v 1,v 0] = v by funext i; fin_cases i <;> rfl]
    exact hv
  obtain ⟨u,w,x,h2,h1,h0⟩ := (hb _).mp hh
  apply Submodule.mem_span_triple.mpr
  refine ⟨x,w,u,?_⟩
  change v 0 = u*U + w*(t^b*y) + x*t^(a+b) at h0
  change v 1 = u*z + w*t^b at h1
  change v 2 = u*t^0 at h2
  rw [pow_zero, mul_one] at h2
  funext i
  fin_cases i <;> simp [smul_eq_mul, h0, h1, h2] <;> ring

private theorem cutMul {a b : ℕ} {y z : R k} (hy : cut a y) (hz : cut b z) :
    cut (a+b) (y*z) := by
  intro n hn
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have he : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases h : a ≤ ij.1
  · rw [hy _ h, zero_mul]
  rw [hz _ (by omega), mul_zero]

private theorem columnForm (H : Submodule (R k) (V k)) (n : ℕ) (hn : bounded n H)
    (hclosed : closedShift H) (hunit : ∃ v ∈ H, ∃ i : Fin 3, IsUnit (v i)) :
    ∃ (a b : ℕ) (y z W : R k), cut a y ∧ cut b z ∧ cut (a+b) W ∧ col a b y z W = H := by
  let J := H.comap backwards
  have hJ : bounded n J := by
    intro v
    rw [show J = H.comap backwards from rfl, Submodule.mem_comap, map_smul]
    exact hn _
  obtain ⟨⟨d,b,c⟩,⟨z,Y,U⟩,hr,hb⟩ := pcNormal n J hJ
  have hs (v : V k) (hv : v ∈ J) : ![v 1, v 2, 0] ∈ J :=
    hclosed (backwards v) hv
  have hd : d = 0 := by
    obtain ⟨v,hv,i,hi⟩ := hunit
    have hex : ∃ w ∈ H, IsUnit (w 2) := by
      fin_cases i
      · exact ⟨_, hclosed _ (hclosed _ hv), hi⟩
      · exact ⟨_, hclosed _ hv, hi⟩
      · exact ⟨_, hv, hi⟩
    obtain ⟨w,hw,hw2⟩ := hex
    have hh : ![w 2,w 1,w 0] ∈ J := by
      change backwards ![w 2,w 1,w 0] ∈ H
      rw [show backwards ![w 2,w 1,w 0] = w by funext i; fin_cases i <;> rfl]
      exact hw
    obtain ⟨a,_,_,he,_⟩ := (hb _).mp hh
    change w 2 = a*t^d at he
    have h : (t : R k)^d ∣ (t : R k)^0 :=
      dvd_trans (b := w 2) ⟨a, he.trans (mul_comm _ _)⟩ hw2.dvd
    exact Nat.eq_zero_of_le_zero (power_le h)
  subst d
  have hbc : b ≤ c := by
    obtain ⟨u,_,he,_⟩ := (only_second hb).mp (hs _ (gen_third hb))
    exact (power_solve he).1
  obtain ⟨a,hca⟩ := Nat.exists_eq_add_of_le hbc
  rw [add_comm] at hca
  subst c
  have hY : t^b ∣ Y := by
    obtain ⟨u,w,_,he,hf,_⟩ := (hb _).mp (hs _ (gen_second hb))
    change t^b = u*(t : R k)^0 at he
    change Y = u*z + w*t^b at hf
    rw [pow_zero,mul_one] at he
    exact ⟨z+w, by rw [hf, ← he, mul_add, mul_comm w]⟩
  obtain ⟨y, rfl⟩ := hY
  have hy : cut a y := by
    intro j hj
    rw [← PowerSeries.coeff_X_pow_mul y b j]
    exact (hr.2 (j+b) (by dsimp; omega)).1
  have hz : cut b z := hr.1
  refine ⟨a,b,y,z,U-y*z,hy,hz,?_,flipBasis hb⟩
  intro j hj
  rw [map_sub, (hr.2 j hj).2, cutMul hy hz _ hj, sub_zero]

end CubicLattice

open CubicLattice in
private theorem cfCriteria {k : Type} [Field k] [CharP k 2]
    (a b : ℕ) (y z W : R k) :
    (∀ v : V k, v ∈ col a b y z W ↔
      t^(a+b) ∣ v 0 - y * v 1 - W * v 2 ∧ t^b ∣ v 1 - z * v 2) ∧
    (closedShift (col a b y z W) ↔ cond a b y z W) ∧
    lengths (col a b y z W) a b := by
  let H := col a b y z W
  let A : V k := ![t^(a+b),0,0]
  let B : V k := ![t^b*y,t^b,0]
  let C : V k := ![W+y*z,z,1]
  have hspan (v : V k) : v ∈ H ↔ ∃ u w x : R k, u • A + w • B + x • C = v :=
    Submodule.mem_span_triple
  have hmem (v : V k) : v ∈ H ↔
      t^(a+b) ∣ v 0 - y * v 1 - W * v 2 ∧ t^b ∣ v 1 - z * v 2 := by
    rw [hspan]
    constructor
    · rintro ⟨u, w, x, rfl⟩
      refine ⟨⟨u, ?_⟩, ⟨w, ?_⟩⟩ <;> simp [A, B, C, smul_eq_mul] <;> ring
    · rintro ⟨⟨u, hu⟩, ⟨w, hw⟩⟩
      refine ⟨u, w, v 2, ?_⟩
      funext i
      fin_cases i
      · simp [A, B, C, smul_eq_mul]
        linear_combination -hu - y * hw
      · simp [A, B, C, smul_eq_mul]
        linear_combination -hw
      · simp [A, B, C]
  refine ⟨hmem, ?_, ?_⟩
  · let shift : V k →ₗ[R k] V k :=
      { toFun := fun v => ![0,v 0,v 1]
        map_add' := by
          intro x u
          funext i
          fin_cases i <;> simp
        map_smul' := by
          intro x u
          funext i
          fin_cases i <;> simp }
    have hsh : closedShift H ↔ shift A ∈ H ∧ shift B ∈ H ∧ shift C ∈ H := by
      constructor
      · intro h
        exact ⟨h A (Submodule.subset_span (by simp [A])),
          h B (Submodule.subset_span (by simp [B])),
          h C (Submodule.subset_span (by simp [C]))⟩
      · rintro ⟨ha, hb, hc⟩ v hv
        change shift v ∈ H
        obtain ⟨u, w, x, rfl⟩ := (hspan v).mp hv
        rw [map_add, map_add, map_smul, map_smul, map_smul]
        exact H.add_mem (H.add_mem (H.smul_mem _ ha) (H.smul_mem _ hb)) (H.smul_mem _ hc)
    have hA : shift A ∈ H := by
      rw [hmem]
      change t^(a+b) ∣ 0 - y * t^(a+b) - W * 0 ∧ t^b ∣ t^(a+b) - z * 0
      simp only [mul_zero, sub_zero, zero_sub, dvd_neg]
      exact ⟨dvd_mul_left _ _, pow_dvd_pow _ (by omega)⟩
    have hB : shift B ∈ H ↔ t^a ∣ W+y^2 := by
      rw [hmem]
      change t^(a+b) ∣ 0 - y * (t^b*y) - W * t^b ∧ t^b ∣ t^b*y - z*t^b ↔ _
      rw [show 0 - y * (t^b*y) - W * t^b = -((W+y^2) * t^b) by ring,
        dvd_neg, pow_add, mul_dvd_mul_iff_right (pow_ne_zero _ PowerSeries.X_ne_zero)]
      exact and_iff_left (dvd_sub (dvd_mul_right _ _) (dvd_mul_left _ _))
    have hC : shift C ∈ H ↔
        t^b ∣ W+y*z+z^2 ∧ t^(a+b) ∣ (y+z)*W+y^2*z := by
      rw [hmem]
      have : CharP (R k) 2 := charP_of_injective_ringHom (PowerSeries.C_injective (R := k)) 2
      change t^(a+b) ∣ 0 - y*(W+y*z) - W*z ∧ t^b ∣ W+y*z-z*z ↔ _
      rw [show 0 - y*(W+y*z) - W*z = -((y+z)*W+y^2*z) by ring,
        dvd_neg, CharTwo.sub_eq_add, ← sq, and_comm]
    change closedShift H ↔ _
    rw [hsh, hB, hC, and_iff_right hA]
    rfl
  · let e : V k ≃ₗ[R k] V k :=
      { toFun := fun v => ![v 0 - y*v 1 - W*v 2, v 1 - z*v 2, v 2]
        invFun := fun v => ![v 0 + y*(v 1 + z*v 2) + W*v 2, v 1 + z*v 2, v 2]
        map_add' := by
          intro x u
          funext i
          fin_cases i <;> simp <;> ring
        map_smul' := by
          intro x u
          funext i
          fin_cases i <;> simp [smul_eq_mul] <;> ring
        left_inv := by
          intro x
          funext i
          fin_cases i <;> simp
          ring
        right_inv := by
          intro x
          funext i
          fin_cases i <;> simp
          ring }
    exact ⟨e, hmem⟩

open CubicLattice in
private theorem cfDimEq {k : Type} [Field k]
    (H H' : Submodule (R k) (V k)) (f : V k ≃ₗ[R k] V k)
    (h : ∀ v, v ∈ H ↔ f v ∈ H') : lengthK H = lengthK H' := by
  let g := f.restrictScalars k
  have he : (H.restrictScalars k).map g.toLinearMap = H'.restrictScalars k := by
    ext v
    rw [Submodule.mem_map_equiv]
    change f.symm v ∈ H ↔ v ∈ H'
    rw [h, f.apply_symm_apply]
  exact (Submodule.Quotient.equiv (H.restrictScalars k) (H'.restrictScalars k) g he).finrank_eq

open CubicLattice in
private theorem cfLength {k : Type} [Field k]
    (dim : ∀ (p : P) (u : U k) (H : Submodule (R k) (V k)), HasBasis H p u →
      lengthK H = p.1+p.2.1+p.2.2)
    {H : Submodule (R k) (V k)} {a b : ℕ} (h : lengths H a b) :
    lengthK H = a+2*b ∧ (∀ m, bounded m H ↔ a+b ≤ m) := by
  obtain ⟨f,hf⟩ := h
  constructor
  · let J := H.map f.toLinearMap
    have he : lengthK H = lengthK J := by
      apply cfDimEq H J f
      intro v
      unfold J
      rw [Submodule.mem_map_equiv, f.symm_apply_apply]
    have hb : HasBasis J (a+b,b,0) (0,0,0) := by
      intro v
      unfold J
      rw [Submodule.mem_map_equiv, hf, f.apply_symm_apply]
      simp only [mul_zero, zero_add, add_zero, pow_zero, mul_one]
      constructor
      · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
        exact ⟨x,y,v 2,hx.trans (mul_comm _ _),hy.trans (mul_comm _ _),rfl⟩
      · rintro ⟨x,y,z,hx,hy,_⟩
        exact ⟨⟨x,hx.trans (mul_comm _ _)⟩,⟨y,hy.trans (mul_comm _ _)⟩⟩
    rw [he, dim _ _ _ hb]
    change a+b+b+0 = a+2*b
    omega
  · intro m
    constructor
    · intro hm
      have hd := ((hf _).mp (hm (f.symm (fun _ => 1)))).1
      rw [map_smul, f.apply_symm_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hd
      by_contra! hlt
      have hz := PowerSeries.X_pow_dvd_iff.mp hd m hlt
      rw [PowerSeries.coeff_X_pow_self] at hz
      exact one_ne_zero hz
    · intro hm v
      rw [hf, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      exact ⟨dvd_mul_of_dvd_left (pow_dvd_pow _ hm) _,
        dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _⟩

open CubicLattice in
private theorem cfLast {k : Type} [Field k] [CharP k 2] (a : ℕ) (y z W : R k) :
    (jet a y ∧ jet 1 z ∧ t ∣ W ∧ cond a 1 y z W) ↔
      (jet a y ∧ t^(a+1) ∣ y^3 ∧ z = 0 ∧
       ∃ s : k, (a = 0 → s = 0) ∧ t^(a+1) ∣ W - (y^2 + t^a * PowerSeries.C s)) := by
  have hsub : W - y ^ 2 = W + y ^ 2 := by
    ext j
    rw [map_sub, map_add, CharTwo.sub_eq_add]
  have fac (hy : t ∣ y) (h : t ^ a ∣ W - y ^ 2) :
      t ^ (a + 1) ∣ y * W - y ^ 3 := by
    rw [pow_succ', show y * W - y ^ 3 = y * (W - y ^ 2) by ring]
    exact mul_dvd_mul hy h
  constructor
  · rintro ⟨hy, hz, hw, h₁, _, h₃⟩
    have hz0 : z = 0 := by
      ext j
      cases j with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_zero]
        exact PowerSeries.X_dvd_iff.mp hz.1
      | succ j => rw [hz.2 _ (by omega), map_zero]
    have hdiff : t ^ a ∣ W - y ^ 2 := by
      rw [hsub]
      exact h₁
    have hyw : t ^ (a + 1) ∣ y * W := by
      simpa only [hz0, add_zero, mul_zero] using h₃
    have hy3 : t ^ (a + 1) ∣ y ^ 3 := by
      simpa using dvd_sub hyw (fac hy.1 hdiff)
    obtain ⟨r, hr⟩ := hdiff
    refine ⟨hy,hy3,hz0,PowerSeries.constantCoeff r,?_,?_⟩
    · intro ha
      rw [ha, pow_zero, one_mul] at hr
      apply PowerSeries.X_dvd_iff.mp
      rw [← hr]
      exact dvd_sub hw (dvd_pow hy.1 (by decide : 2 ≠ 0))
    · rw [pow_succ, ← sub_sub, hr, ← mul_sub]
      apply mul_dvd_mul_left
      rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  · rintro ⟨hy, hy3, rfl, s, hs, h⟩
    have hdiff : t ^ a ∣ W - y ^ 2 := by
      rw [← sub_sub] at h
      have h' := (pow_dvd_pow (t : R k) (Nat.le_succ a)).trans h
      simpa using dvd_add h' (dvd_mul_right (t ^ a) (PowerSeries.C s))
    have hw : t ∣ W := by
      have hc : t ∣ (t ^ a * PowerSeries.C s : R k) := by
        by_cases ha : a = 0
        · rw [hs ha, map_zero, mul_zero]
          exact dvd_zero _
        · exact dvd_mul_of_dvd_left (dvd_pow (dvd_refl _) ha) _
      have h' := (dvd_pow (dvd_refl (t : R k)) (Nat.succ_ne_zero a)).trans h
      simpa using dvd_add h' (dvd_add (dvd_pow hy.1 (by decide : 2 ≠ 0)) hc)
    refine ⟨hy, ⟨dvd_zero _, fun j _ => map_zero _⟩, hw, ?_, ?_, ?_⟩
    · rw [← hsub]
      exact hdiff
    · simpa using hw
    · simpa using dvd_add (fac hy.1 hdiff) hy3

open CubicLattice in
private theorem cfScalar {k : Type} [Field k] {a : ℕ} {s s' : k}
    (h : t^(a+1) ∣ t^a * (PowerSeries.C s - PowerSeries.C s')) : s = s' := by
  have hc := PowerSeries.X_pow_dvd_iff.mp h a (Nat.lt_succ_self _)
  simpa [t, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_zero_eq_constantCoeff_apply,
    sub_eq_zero] using hc

open CubicLattice in
private theorem cfLow {k : Type} [Field k] {a b : ℕ} {y z W : R k}
    (h : 0 < a + b) (hy : cut a y) (hz : cut b z) (hc : cond a b y z W) :
    t ∣ y ∧ t ∣ z ∧ t ∣ W := by
  have vanish {n : ℕ} {u : R k} (hn : 0 < n) (hu : t^n ∣ u) :
      PowerSeries.constantCoeff u = 0 :=
    PowerSeries.X_dvd_iff.mp ((dvd_pow_self t hn.ne').trans hu)
  have hlast := vanish h hc.2.2
  rw [map_add, map_mul, map_add, map_mul, map_pow] at hlast
  have hy₀ : PowerSeries.constantCoeff y = 0 := by
    by_cases ha : a = 0
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hy 0 ha.le
    have hm := vanish (Nat.pos_of_ne_zero ha) hc.1
    rw [map_add, map_pow] at hm
    have hcube : PowerSeries.constantCoeff y ^ 3 = 0 := by
      linear_combination (PowerSeries.constantCoeff y + PowerSeries.constantCoeff z) * hm - hlast
    exact Classical.byContradiction fun hn => pow_ne_zero 3 hn hcube
  have hz₀ : PowerSeries.constantCoeff z = 0 := by
    by_cases hb : b = 0
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hz 0 hb.le
    have hm := vanish (Nat.pos_of_ne_zero hb) hc.2.1
    rw [map_add, map_add, map_mul, map_pow, hy₀, zero_mul, add_zero] at hm
    rw [hy₀, zero_add, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at hlast
    have hcube : PowerSeries.constantCoeff z ^ 3 = 0 := by
      linear_combination PowerSeries.constantCoeff z * hm - hlast
    exact Classical.byContradiction fun hn => pow_ne_zero 3 hn hcube
  refine ⟨PowerSeries.X_dvd_iff.mpr hy₀, PowerSeries.X_dvd_iff.mpr hz₀,
    PowerSeries.X_dvd_iff.mpr ?_⟩
  by_cases ha : a = 0
  · simpa [hy₀,hz₀] using vanish (show 0 < b by omega) hc.2.1
  · simpa [hy₀] using vanish (Nat.pos_of_ne_zero ha) hc.1

open CubicLattice in
private theorem cfCompare {k : Type} [Field k] [CharP k 2]
    (hc : ∀ (a b : ℕ) (y z W : R k) (v : V k), v ∈ col a b y z W ↔
      t^(a+b) ∣ v 0 - y * v 1 - W * v 2 ∧ t^b ∣ v 1 - z * v 2)
    (hl : ∀ {i : ℕ} {a b : R k}, cut i a → cut i b → t^i ∣ a-b → a = b)
    {a b : ℕ} {y z W y' z' W' : R k} (hy : cut a y) (hy' : cut a y')
    (hz : cut b z) (hz' : cut b z') :
    col a b y z W = col a b y' z' W' ↔ y = y' ∧ z = z' ∧ t^(a+b) ∣ W-W' := by
  constructor
  · intro he
    have h₂ : (![t^b*y,t^b,0] : V k) ∈ col a b y z W :=
      Submodule.subset_span (by simp)
    have h₃ : (![W+y*z,z,1] : V k) ∈ col a b y z W :=
      Submodule.subset_span (by simp)
    rw [he, hc] at h₂ h₃
    have hyy : y = y' := by
      apply hl hy hy'
      have hd : t^(a+b) ∣ t^b*y - y'*t^b := by simpa using h₂.1
      obtain ⟨s,hs⟩ := hd
      rw [pow_add] at hs
      refine ⟨s, mul_left_cancel₀ (pow_ne_zero b PowerSeries.X_ne_zero) ?_⟩
      calc
        (t : R k)^b * (y-y') = t^b*y - y'*t^b := by ring
        _ = t^a*t^b*s := hs
        _ = t^b*(t^a*s) := by ring
    have hzz : z = z' := hl hz hz' (by simpa using h₃.2)
    exact ⟨hyy, hzz, by simpa [← hyy] using h₃.1⟩
  · rintro ⟨rfl,rfl,hd⟩
    apply Submodule.ext
    intro v
    rw [hc, hc]
    have ht := dvd_mul_of_dvd_left hd (v 2)
    constructor
    · rintro ⟨h₁,h₂⟩
      refine ⟨?_,h₂⟩
      convert dvd_add h₁ ht using 1
      ring
    · rintro ⟨h₁,h₂⟩
      refine ⟨?_,h₂⟩
      convert dvd_sub h₁ ht using 1
      ring

namespace CubicLattice
variable {k : Type} [Field k] [CharP k 2]

omit [CharP k 2] in
private theorem lengthUnique {H : Submodule (R k) (V k)} {a b c d : ℕ}
    (h : lengths H a b) (h' : lengths H c d) : a = c ∧ b = d := by
  obtain ⟨he, hb⟩ := cfLength pcDimension h
  obtain ⟨he', hb'⟩ := cfLength pcDimension h'
  have hl := (hb (c+d)).mp ((hb' _).mpr le_rfl)
  have hr := (hb' (a+b)).mp ((hb _).mpr le_rfl)
  omega

private theorem faceOfShape {a b n : ℕ} {y z W : R k}
    (h : a+2*b = n) (hc : cond a b y z W) :
    let H := col a b y z W
    closedShift H ∧ bounded n H ∧ lengthK H = n ∧ ∃ v ∈ H, ∃ i : Fin 3, IsUnit (v i) := by
  obtain ⟨_, hs, hl⟩ := cfCriteria a b y z W
  obtain ⟨he,hb⟩ := cfLength pcDimension hl
  refine ⟨hs.mpr hc, (hb n).mpr (by omega), he.trans h, ![W+y*z,z,1], ?_, 2, isUnit_one⟩
  apply Submodule.subset_span
  exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private theorem sameColumns {a b : ℕ} {y z W y' z' W' : R k} (hy : cut a y) (hy' : cut a y')
    (hz : cut b z) (hz' : cut b z') :
    col a b y z W = col a b y' z' W' ↔ y = y' ∧ z = z' ∧ t^(a+b) ∣ W-W' :=
  cfCompare (fun i j x u v => (cfCriteria i j x u v).1)
    (fun hx hu hv => eq_low hx hu hv) hy hy' hz hz'

private theorem cfCartan (n a b : ℕ) (h : a+2*b = n) (v : Fin 6 → ℤ) :
    ((![2*v 0-v 1-v 2-v 4, 2*v 1-v 0, 2*v 2-v 0-v 3, 2*v 3-v 2,
       2*v 4-v 0-v 5, 2*v 5-v 4] : Fin 6 → ℤ) =
          ![0,0,0,(n : ℤ)-a,0,-(b : ℤ)] ↔
          v = (b : ℤ) • (![2,1,2,2,1,0] : Fin 6 → ℤ)) := by
  simp only [funext_iff, Fin.forall_fin_succ, Pi.smul_apply, smul_eq_mul]
  simp
  omega

end CubicLattice

theorem Conjectures.LanglandsBridges.CubicFaceSmithIdealMatrices : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2] (n : ℕ),
      1 ≤ n →
      let R := PowerSeries k
      let t : R := PowerSeries.X
      let V := Fin 3 → R
      let shift := fun v : V => (![0,v 0,v 1] : V)
      let ideal := fun H : Submodule R V => ∀ v ∈ H, shift v ∈ H
      let lengths := fun (H : Submodule R V) (a b : ℕ) =>
        ∃ f : V ≃ₗ[R] V, ∀ v,
          (v ∈ H ↔ t^(a+b) ∣ (f v) 0 ∧ t^b ∣ (f v) 1)
      let face := fun H : Submodule R V =>
        ideal H ∧ (∀ v : V, (t^n) • v ∈ H) ∧
        Module.finrank k (V ⧸ H.restrictScalars k) = n ∧
        ∃ v ∈ H, ∃ i : Fin 3, IsUnit (v i)
      let jet := fun (a : ℕ) (y : R) => t ∣ y ∧
        ∀ j : ℕ, (a ≤ j → PowerSeries.coeff j y = 0)
      let col := fun (a b : ℕ) (y z W : R) =>
        Submodule.span R ({(![t^(a+b),0,0] : V), (![t^b*y,t^b,0] : V),
          (![W+y*z,z,1] : V)} : Set V)
      let P := ℕ × ℕ × R × R × R
      let chart := fun p : P =>
        let a := p.1
        let b := p.2.1
        let y := p.2.2.1
        let z := p.2.2.2.1
        let W := p.2.2.2.2
        a+2*b = n ∧ jet a y ∧ jet b z ∧ jet (a+b) W ∧
        t^a ∣ W+y^2 ∧ t^b ∣ W+y*z+z^2 ∧ t^(a+b) ∣ (y+z)*W+y^2*z
      let L := fun p : P => col p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
      let cartan := fun v : Fin 6 → ℤ =>
        ![2*v 0-v 1-v 2-v 4, 2*v 1-v 0, 2*v 2-v 0-v 3, 2*v 3-v 2,
          2*v 4-v 0-v 5, 2*v 5-v 4]
      (∀ H, (face H ↔ ∃! p, chart p ∧ L p = H)) ∧
      (∀ p, (chart p →
        face (L p) ∧
        (∀ a b, (lengths (L p) a b ↔ a = p.1 ∧ b = p.2.1)) ∧
        (∀ v : Fin 6 → ℤ, (cartan v =
          ![0,0,0,(n : ℤ)-p.1,0,-(p.2.1 : ℤ)] ↔
          v = (p.2.1 : ℤ) • (![2,1,2,2,1,0] : Fin 6 → ℤ))))) ∧
      ∀ a : ℕ, a + 2 = n →
        ∀ H, ((face H ∧ lengths H a 1) ↔
          ∃! p : R × k, jet a p.1 ∧ t^(a+1) ∣ p.1^3 ∧
            (a = 0 → p.2 = 0) ∧ H = col a 1 p.1 0 (p.1^2 + t^a * PowerSeries.C p.2))) := by
  classical
  intro k _ _ _ n hn R t V shift ideal lengths face jet col P chart L cartan
  have hcol (a b : ℕ) (y z W : R) : lengths (col a b y z W) a b :=
    (cfCriteria a b y z W).2.2
  have hall (H : Submodule R V) (h : face H) :
      ∃ (a b : ℕ) (y z W : R), a+2*b = n ∧ jet a y ∧ jet b z ∧ jet (a+b) W ∧
        CubicLattice.cond a b y z W ∧ col a b y z W = H := by
    obtain ⟨a,b,y,z,W,hy,hz,hw,he⟩ := CubicLattice.columnForm H n h.2.1 h.1 h.2.2.2
    subst H
    have hs := (cfCriteria a b y z W).2.1.mp h.1
    have hd := (cfLength pcDimension (hcol a b y z W)).1.symm.trans h.2.2.1
    obtain ⟨h₁,h₂,h₃⟩ := cfLow (by omega : 0 < a+b) hy hz hs
    exact ⟨a,b,y,z,W,hd,⟨h₁,hy⟩,⟨h₂,hz⟩,⟨h₃,hw⟩,hs,rfl⟩
  have hface : ∀ p, chart p → face (L p) := by
    rintro ⟨a,b,y,z,W⟩ ⟨h,_,_,_,hc⟩
    exact CubicLattice.faceOfShape h (y := y) (z := z) (W := W) hc
  refine ⟨?_, ?_, ?_⟩
  · intro H
    constructor
    · intro h
      obtain ⟨a,b,y,z,W,hd,hy,hz,hw,hc,he⟩ := hall H h
      refine ⟨(a,b,y,z,W), ⟨⟨hd,hy,hz,hw,hc⟩,he⟩, ?_⟩
      rintro ⟨a',b',y',z',W'⟩ ⟨⟨_,hy',hz',hw',_⟩,he'⟩
      have heq : col a b y z W = col a' b' y' z' W' := he.trans he'.symm
      have h₁ := hcol a b y z W
      rw [heq] at h₁
      obtain ⟨rfl,rfl⟩ := CubicLattice.lengthUnique h₁ (hcol a' b' y' z' W')
      obtain ⟨rfl,rfl,hww⟩ := (CubicLattice.sameColumns hy.2 hy'.2 hz.2 hz'.2).mp heq
      have hw₀ : W = W' := CubicLattice.eq_low hw.2 hw'.2 hww
      subst W'
      rfl
    · rintro ⟨p,⟨hp,rfl⟩,_⟩
      exact hface p hp
  · rintro ⟨a,b,y,z,W⟩ hp
    refine ⟨hface _ hp, ?_, CubicLattice.cfCartan n a b hp.1⟩
    intro a' b'
    exact ⟨fun h => CubicLattice.lengthUnique h (hcol a b y z W),
      fun ⟨h₁,h₂⟩ => by rw [h₁,h₂]; exact hcol a b y z W⟩
  intro a ha H
  have hz : CubicLattice.cut 1 (0 : R) := fun _ _ => map_zero _
  constructor
  · rintro ⟨hf,hl⟩
    obtain ⟨c,d,y,z,W,_,hy,hz',hw,hc,he⟩ := hall H hf
    rw [← he] at hl
    obtain ⟨rfl,rfl⟩ := CubicLattice.lengthUnique (hcol c d y z W) hl
    obtain ⟨_,hdiv,rfl,s,hs,hs'⟩ := (cfLast _ y z W).mp ⟨hy,hz',hw.1,hc⟩
    have heq : H = col c 1 y 0 (y^2 + t^c * PowerSeries.C s) :=
      he.symm.trans ((CubicLattice.sameColumns hy.2 hy.2 hz hz).mpr ⟨rfl,rfl,hs'⟩)
    refine ⟨(y,s), ⟨hy,hdiv,hs,heq⟩, ?_⟩
    rintro ⟨y',s'⟩ ⟨hy',_,_,he'⟩
    obtain ⟨heY,_,heW⟩ := (CubicLattice.sameColumns hy.2 hy'.2 hz hz).mp (heq.symm.trans he')
    change y = y' at heY
    subst y'
    have heS : s = s' := by
      apply cfScalar (a := c)
      change t^(c+1) ∣ y^2 + t^c * PowerSeries.C s - (y^2 + t^c * PowerSeries.C s') at heW
      rw [add_sub_add_left_eq_sub] at heW
      rw [mul_sub]
      exact heW
    subst s'
    rfl
  · rintro ⟨⟨y,s⟩,⟨hy,hdiv,hs,he⟩,_⟩
    let w := y^2 + t^a * PowerSeries.C s
    have hc := ((cfLast a y 0 w).mpr ⟨hy,hdiv,rfl,s,hs,by rw [show w = _ from rfl, sub_self]; exact dvd_zero _⟩).2.2.2
    change H = col a 1 y 0 w at he
    rw [he]
    exact ⟨CubicLattice.faceOfShape (by omega : a + 2*1 = n) hc, hcol a 1 y 0 w⟩
