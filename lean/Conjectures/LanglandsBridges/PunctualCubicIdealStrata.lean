import Mathlib

private theorem pcCharts : (by
  classical
  exact
    ∀ n : ℕ, 1 ≤ n →
      let P := ℕ × ℕ × ℕ
      let shape := fun p : P =>
        p.2.2 ≤ p.2.1 ∧ p.2.1 ≤ p.1 ∧ p.1+p.2.1+p.2.2 = n
      let Cartan := fun v : Fin 6 → ℤ =>
        ![2*v 0-v 1-v 2-v 4, 2*v 1-v 0, 2*v 2-v 0-v 3, 2*v 3-v 2,
          2*v 4-v 0-v 5, 2*v 5-v 4]
      let chart := fun (B : Type) [CommRing B] (p : P)
          (u : PowerSeries B × PowerSeries B × PowerSeries B) =>
        let a := p.1
        let b := p.2.1
        let c := p.2.2
        let x := u.1
        let y := u.2.1
        let z := u.2.2
        (∀ j : ℕ, (b ≤ j → PowerSeries.coeff j x = 0)) ∧
        (∀ j : ℕ, (c ≤ j → PowerSeries.coeff j y = 0 ∧ PowerSeries.coeff j z = 0)) ∧
        (PowerSeries.X : PowerSeries B) ^ c ∣ x - (PowerSeries.X : PowerSeries B) ^ (a-b) * y
      (∀ p : P, (shape p →
        p.2.1+p.2.2 ≤ 2*n/3 ∧
        (∃! v : Fin 6 → ℤ, Cartan v =
            ![0,0,0,3*((p.1 : ℤ)-p.2.1),0,3*((p.2.1 : ℤ)-p.2.2)] ∧
            v 3 = 6*(p.1 : ℤ)-2*(n : ℤ) ∧ v 5 = 2*(n : ℤ)-6*(p.2.2 : ℤ)) ∧
        ∀ (B : Type) [CommRing B],
          let M := PowerSeries B
          let read := fun u : M × M × M =>
            ((fun i : Fin p.2.1 => if i.val < p.2.2 then PowerSeries.coeff i.val u.2.1
              else PowerSeries.coeff i.val u.1),
              fun i : Fin p.2.2 => PowerSeries.coeff i.val u.2.2)
          Function.Bijective (fun u : {v : M × M × M // chart B p v} => read u.val))) ∧
      (∃ p : P, shape p ∧ p.2.1+p.2.2 = 2*n/3)) := by
  intro n _ P shape Cartan chart
  constructor
  · rintro ⟨a,b,c⟩ hp
    change c ≤ b ∧ b ≤ a ∧ a + b + c = n at hp
    rcases hp with ⟨hcb,hba,hsize⟩
    refine ⟨?_,?_,?_⟩
    · change b+c ≤ 2*n/3
      omega
    · let w : Fin 6 → ℤ :=
        ![6*(a:ℤ)-6*c, 3*(a:ℤ)-3*c, 5*(a:ℤ)-b-4*c, 4*(a:ℤ)-2*b-2*c,
          4*(a:ℤ)+b-5*c, 2*(a:ℤ)+2*b-4*c]
      refine ⟨w, ⟨?_,?_,?_⟩, ?_⟩
      · funext i
        fin_cases i <;> norm_num [w, Cartan] <;> omega
      · norm_num [w]
        omega
      · norm_num [w]
        omega
      · rintro v ⟨hv,h₃,h₅⟩
        have h₁ := congrFun hv 1
        have h₂ := congrFun hv 2
        have h₄ := congrFun hv 4
        have h₆ := congrFun hv 5
        norm_num [Cartan] at h₁ h₂ h₃ h₄ h₅ h₆
        funext i
        fin_cases i <;> norm_num [w] <;> omega
    intro B instB M read
    constructor
    · intro u v h
      have hleft (i : ℕ) (hi : i < b) :
          (if i < c then PowerSeries.coeff i u.val.2.1 else PowerSeries.coeff i u.val.1) =
          (if i < c then PowerSeries.coeff i v.val.2.1 else PowerSeries.coeff i v.val.1) :=
        congrFun (congrArg Prod.fst h) ⟨i,hi⟩
      have hy : u.val.2.1 = v.val.2.1 := by
        apply PowerSeries.ext
        intro i
        by_cases hi : i < c
        · simpa only [hi, ite_true] using hleft i (hi.trans_le hcb)
        · exact (u.property.2.1 i (le_of_not_gt hi)).1.trans
            (v.property.2.1 i (le_of_not_gt hi)).1.symm
      have hz : u.val.2.2 = v.val.2.2 := by
        apply PowerSeries.ext
        intro i
        by_cases hi : i < c
        · exact congrFun (congrArg Prod.snd h) ⟨i,hi⟩
        · exact (u.property.2.1 i (le_of_not_gt hi)).2.trans
            (v.property.2.1 i (le_of_not_gt hi)).2.symm
      refine Subtype.ext (Prod.ext ?_ (Prod.ext hy hz))
      apply PowerSeries.ext
      intro i
      by_cases hi : i < c
      · have hu := PowerSeries.X_pow_dvd_iff.mp u.property.2.2 i hi
        have hv := PowerSeries.X_pow_dvd_iff.mp v.property.2.2 i hi
        rw [map_sub, sub_eq_zero, hy] at hu
        rw [map_sub, sub_eq_zero] at hv
        exact hu.trans hv.symm
      by_cases hi' : i < b
      · simpa only [hi, ite_false] using hleft i hi'
      · exact (u.property.1 i (le_of_not_gt hi')).trans
          (v.property.1 i (le_of_not_gt hi')).symm
    · rintro ⟨f,g⟩
      let y : PowerSeries B := PowerSeries.mk fun i => if h : i < c then f ⟨i,h.trans_le hcb⟩ else 0
      let z : PowerSeries B := PowerSeries.mk fun i => if h : i < c then g ⟨i,h⟩ else 0
      let x : PowerSeries B := PowerSeries.mk fun i =>
        if i < c then PowerSeries.coeff i (PowerSeries.X^(a-b) * y)
        else if h : i < b then f ⟨i,h⟩ else 0
      have hchart : chart B (a,b,c) (x,y,z) := by
        refine ⟨?_,?_,?_⟩
        · intro i hi
          change b ≤ i at hi
          change PowerSeries.coeff i x = 0
          simp [x, not_lt.mpr hi, not_lt.mpr (hcb.trans hi)]
        · intro i hi
          change c ≤ i at hi
          change PowerSeries.coeff i y = 0 ∧ PowerSeries.coeff i z = 0
          simp [y,z,not_lt.mpr hi]
        · apply PowerSeries.X_pow_dvd_iff.mpr
          intro i hi
          change i < c at hi
          change PowerSeries.coeff i (x - PowerSeries.X^(a-b) * y) = 0
          simp [x, hi]
      refine ⟨⟨(x,y,z), hchart⟩, Prod.ext ?_ ?_⟩
      · funext i
        change (if i.val < c then PowerSeries.coeff i.val y else PowerSeries.coeff i.val x) = f i
        have hi : i.val < b := i.isLt
        by_cases h : i.val < c <;> simp [h,hi,y,x]
      · funext i
        change PowerSeries.coeff i.val z = g i
        have hi : i.val < c := i.isLt
        simp [z,hi]
  · refine ⟨((n+2)/3,(n+1)/3,n/3), ?_, ?_⟩
    · change n/3 ≤ (n+1)/3 ∧ (n+1)/3 ≤ (n+2)/3 ∧ (n+2)/3+(n+1)/3+n/3=n
      omega
    · change (n+1)/3+n/3=2*n/3
      have hsum : (n+2)/3 + (n+1)/3 + n/3 = n := by omega
      omega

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

open CubicLattice in
private theorem pcStab {k : Type} [Field k] {p q : P} {u w : U k}
    {H H' : Submodule (R k) (V k)} (hb : HasBasis H p u) (hb' : HasBasis H' q w)
    (hle : q.1 ≤ p.1) :
    let K := FractionRing (R k)
    let mapK := fun (v : V k) (i : Fin 3) => algebraMap (R k) K (v i)
    let stab := fun (L : Submodule (R k) (V k)) (A : Matrix (Fin 3) (Fin 3) K) =>
      ∀ v ∈ L, ∃ u ∈ L, A.mulVec (mapK v) = mapK u
    (∀ A, stab H A → stab H' A) → H ≤ H' := by
  intro K mapK stab hstab y hy
  let ι := algebraMap (R k) K
  have hinj : Function.Injective ι := IsFractionRing.injective (R k) K
  have ht : ι (t ^ q.1) ≠ 0 := by
    rw [← map_zero ι]
    exact hinj.ne (pow_ne_zero _ PowerSeries.X_ne_zero)
  let A : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of fun i j => if j = 0 then ι (y i) / ι (t ^ q.1) else 0
  have act (v : V k) (a : R k) (ha : v 0 = a * t ^ q.1) :
      A.mulVec (mapK v) = mapK (a • y) := by
    funext i
    change (A.mulVec (fun j => ι (v j))) i = ι (a * y i)
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ha, map_mul]
    rw [mul_left_comm, div_mul_cancel₀ _ ht]
  have hs : stab H A := by
    intro v hv
    obtain ⟨a,b,c,ha,_⟩ := (hb v).mp hv
    obtain ⟨d,hd⟩ := pow_dvd_pow (t : R k) hle
    refine ⟨_, H.smul_mem (a*d) hy, act v (a*d) ?_⟩
    rw [ha,hd]
    ac_rfl
  let v : V k := ![t ^ q.1, w.1, w.2.2]
  have hv : v ∈ H' := by
    apply (hb' v).mpr
    exact ⟨1,0,0,by simp [v]⟩
  obtain ⟨z,hz,he⟩ := hstab A hs v hv
  have ha : A.mulVec (mapK v) = mapK y := by
    simpa using act v 1 (by simp [v])
  have heq : y = z := funext fun i => hinj (congrFun (ha.symm.trans he) i)
  exact heq.symm ▸ hz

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

private theorem make_basis (p : P) (u : U k) : HasBasis (lattice p u) p u := by
  let g₁ : V k := ![t^p.1,u.1,u.2.2]
  let g₂ : V k := ![0,t^p.2.1,u.2.1]
  let g₃ : V k := ![0,0,t^p.2.2]
  intro v
  constructor
  · intro hv
    change v ∈ Submodule.span (R k) ({g₁,g₂,g₃} : Set (V k)) at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl|rfl
      · exact ⟨1,0,0,by simp [g₁]⟩
      · exact ⟨0,1,0,by simp [g₂]⟩
      · exact ⟨0,0,1,by simp [g₃]⟩
    | zero => exact ⟨0,0,0,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,b,c,h0,h1,h2⟩ := hx
      obtain ⟨e,f,g,h3,h4,h5⟩ := hy
      refine ⟨a+e,b+f,c+g,?_,?_,?_⟩ <;> simp only [Pi.add_apply,h0,h1,h2,h3,h4,h5] <;> ring
    | smul r x _ hx =>
      obtain ⟨a,b,c,h0,h1,h2⟩ := hx
      refine ⟨r*a,r*b,r*c,?_,?_,?_⟩ <;> simp only [Pi.smul_apply,smul_eq_mul,h0,h1,h2] <;> ring
  · rintro ⟨a,b,c,h0,h1,h2⟩
    have hv : v = a • g₁ + b • g₂ + c • g₃ := by
      funext j
      fin_cases j <;> simp [g₁,g₂,g₃,h0,h1,h2]
    rw [hv]
    exact (lattice p u).add_mem ((lattice p u).add_mem
      ((lattice p u).smul_mem _ (Submodule.subset_span (by simp [g₁])))
      ((lattice p u).smul_mem _ (Submodule.subset_span (by simp [g₂]))))
      ((lattice p u).smul_mem _ (Submodule.subset_span (by simp [g₃])))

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

private theorem only_last {H : Submodule (R k) (V k)} {p : P} {u : U k}
    (hb : HasBasis H p u) {z : R k} : ![0,0,z] ∈ H ↔ t^p.2.2 ∣ z := by
  rw [only_second hb]
  constructor
  · rintro ⟨b,c,h1,h2⟩
    have he := (mul_eq_zero.mp h1.symm).resolve_right (power_ne _)
    exact ⟨c,by simpa [he,mul_comm] using h2⟩
  · rintro ⟨c,h⟩
    exact ⟨0,c,by simp,by simpa [mul_comm] using h⟩

private theorem compare_bases {H H' : Submodule (R k) (V k)} {p q : P} {u w : U k}
    (hb : HasBasis H p u) (hb' : HasBasis H' q w) (hr : reduced p u) (hr' : reduced q w)
    (hle : H ≤ H') (hlen : p.1+p.2.1+p.2.2 = q.1+q.2.1+q.2.2) :
    p = q ∧ u = w := by
  obtain ⟨a,b,c,h0,h1,h2⟩ := (hb' _).mp (hle (gen_first hb))
  obtain ⟨d,e,h3,h4⟩ := (only_second hb').mp (hle (gen_second hb))
  have h5 := (only_last hb').mp (hle (gen_third hb))
  change t ^ p.1 = a * t ^ q.1 at h0
  change u.1 = a*w.1 + b*t^q.2.1 at h1
  change u.2.2 = a*w.2.2 + b*w.2.1 + c*t^q.2.2 at h2
  have ha := (power_solve h0).1
  have hd := (power_solve h3).1
  have he := power_le h5
  have hpq : p = q := Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  subst q
  have haa : a = 1 := by simpa using (power_solve h0).2
  have hdd : d = 1 := by simpa using (power_solve h3).2
  rw [haa,one_mul] at h1 h2
  rw [hdd,one_mul] at h4
  have heq : u.1 = w.1 := by
    apply eq_low hr.1 hr'.1
    exact ⟨b, by rw [h1,add_sub_cancel_left,mul_comm]⟩
  have hb0 : b = 0 := by
    have h := h1
    rw [heq] at h
    exact (mul_eq_zero.mp (add_left_cancel (h.symm.trans (add_zero _).symm))).resolve_right
      (power_ne _)
  rw [hb0,zero_mul,add_zero] at h2
  refine ⟨rfl,Prod.ext heq (Prod.ext ?_ ?_)⟩
  · apply eq_low (fun j hj => (hr.2 j hj).1) (fun j hj => (hr'.2 j hj).1)
    exact ⟨e,by rw [h4,add_sub_cancel_left,mul_comm]⟩
  · apply eq_low (fun j hj => (hr.2 j hj).2) (fun j hj => (hr'.2 j hj).2)
    exact ⟨c,by rw [h2,add_sub_cancel_left,mul_comm]⟩

private theorem bounded_all {H : Submodule (R k) (V k)} {p : P} {u : U k}
    (hb : HasBasis H p u) : bounded (p.1+p.2.1+p.2.2) H := by
  intro v
  apply (hb _).mpr
  refine ⟨v 0 * t^p.2.1 * t^p.2.2,
    (v 1 * t^p.1 - v 0 * u.1) * t^p.2.2,
    v 2 * t^p.1 * t^p.2.1 - v 0 * t^p.2.1 * u.2.2 -
      (v 1 * t^p.1 - v 0 * u.1) * u.2.1, ?_, ?_, ?_⟩ <;>
    simp only [Pi.smul_apply,smul_eq_mul,pow_add] <;> ring

private theorem shifted {H : Submodule (R k) (V k)} {p : P} {u : U k}
    (hb : HasBasis H p u) : closedShift H ↔
    p.2.2 ≤ p.2.1 ∧ p.2.1 ≤ p.1 ∧ t^p.2.2 ∣ u.1 - t^(p.1-p.2.1) * u.2.1 := by
  constructor
  · intro h
    have hcb : (t : R k)^p.2.2 ∣ t^p.2.1 :=
      (only_last hb).mp (h _ (gen_second hb))
    have hba : (![0, t^p.1, u.1] : V k) ∈ H := h _ (gen_first hb)
    obtain ⟨b,c,hb',hc⟩ := (only_second hb).mp hba
    obtain ⟨hle,rfl⟩ := power_solve hb'
    exact ⟨power_le hcb,hle,c,by rw [hc,add_sub_cancel_left,mul_comm]⟩
  · rintro ⟨hcb,hba,w,hw⟩ v hv
    obtain ⟨a,b,c,h0,h1,_⟩ := (hb _).mp hv
    apply (only_second hb).mpr
    refine ⟨a*t^(p.1-p.2.1), a*w+b*t^(p.2.1-p.2.2), ?_, ?_⟩
    · rw [h0,mul_assoc,← pow_add,Nat.sub_add_cancel hba]
    · have hpow : (t : R k)^(p.2.1-p.2.2) * t^p.2.2 = t^p.2.1 := by
        rw [← pow_add,Nat.sub_add_cancel hcb]
      rw [h1,sub_eq_iff_eq_add.mp hw]
      linear_combination -b * hpow

private theorem materialize {H : Submodule (R k) (V k)} {p : P} {u : U k}
    (hb : HasBasis H p u) : H = lattice p u := by
  apply SetLike.ext
  intro v
  exact (hb v).trans ((make_basis p u v).symm)

end CubicLattice

set_option maxHeartbeats 820000 in
theorem Conjectures.LanglandsBridges.PunctualCubicIdealStrata : (by
  classical
  exact
    ∀ n : ℕ, 1 ≤ n →
      let P := ℕ × ℕ × ℕ
      let shape := fun p : P =>
        p.2.2 ≤ p.2.1 ∧ p.2.1 ≤ p.1 ∧ p.1+p.2.1+p.2.2 = n
      let Cartan := fun v : Fin 6 → ℤ =>
        ![2*v 0-v 1-v 2-v 4, 2*v 1-v 0, 2*v 2-v 0-v 3, 2*v 3-v 2,
          2*v 4-v 0-v 5, 2*v 5-v 4]
      let chart := fun (B : Type) [CommRing B] (p : P)
          (u : PowerSeries B × PowerSeries B × PowerSeries B) =>
        let a := p.1
        let b := p.2.1
        let c := p.2.2
        let x := u.1
        let y := u.2.1
        let z := u.2.2
        (∀ j : ℕ, (b ≤ j → PowerSeries.coeff j x = 0)) ∧
        (∀ j : ℕ, (c ≤ j → PowerSeries.coeff j y = 0 ∧ PowerSeries.coeff j z = 0)) ∧
        (PowerSeries.X : PowerSeries B) ^ c ∣ x - (PowerSeries.X : PowerSeries B) ^ (a-b) * y
      (∀ p : P, (shape p →
        p.2.1+p.2.2 ≤ 2*n/3 ∧
        (∃! v : Fin 6 → ℤ, Cartan v =
            ![0,0,0,3*((p.1 : ℤ)-p.2.1),0,3*((p.2.1 : ℤ)-p.2.2)] ∧
            v 3 = 6*(p.1 : ℤ)-2*(n : ℤ) ∧ v 5 = 2*(n : ℤ)-6*(p.2.2 : ℤ)) ∧
        ∀ (B : Type) [CommRing B],
          let M := PowerSeries B
          let read := fun u : M × M × M =>
            ((fun i : Fin p.2.1 => if i.val < p.2.2 then PowerSeries.coeff i.val u.2.1
              else PowerSeries.coeff i.val u.1),
              fun i : Fin p.2.2 => PowerSeries.coeff i.val u.2.2)
          Function.Bijective (fun u : {v : M × M × M // chart B p v} => read u.val))) ∧
      (∃ p : P, shape p ∧ p.2.1+p.2.2 = 2*n/3) ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2],
        let R := PowerSeries k
        let K := FractionRing R
        let t := (PowerSeries.X : R)
        let V := Fin 3 → R
        let mapK := fun (v : V) (i : Fin 3) => algebraMap R K (v i)
        let latt := fun (p : P) (u : R × R × R) =>
          Submodule.span R ({(![t^p.1,u.1,u.2.2] : V),
            (![0,t^p.2.1,u.2.1] : V), (![0,0,t^p.2.2] : V)} : Set V)
        let good := fun H : Submodule R V =>
          (∀ v : V, (t^n) • v ∈ H) ∧
          Module.finrank k (V ⧸ H.restrictScalars k) = n ∧
          ∀ v : V, (v ∈ H → (![0,v 0,v 1] : V) ∈ H)
        let stab := fun (H : Submodule R V) (A : Matrix (Fin 3) (Fin 3) K) =>
          ∀ v ∈ H, ∃ u ∈ H, A.mulVec (mapK v) = mapK u
        (∀ H, (good H ↔ ∃! z : P × (R × R × R),
          shape z.1 ∧ chart k z.1 z.2 ∧ H = latt z.1 z.2)) ∧
        (∀ p u, (shape p → chart k p u → good (latt p u))) ∧
        (∀ H H', (good H → good H' → ((∀ A, (stab H A ↔ stab H' A)) ↔ H = H')))) := by
  classical
  intro n hn P shape Cartan chart
  obtain ⟨h1,h2⟩ := pcCharts n hn
  refine ⟨h1,h2,?_⟩
  intro k _ _ _ R K t V mapK latt good stab
  have sound (p : P) (u : R × R × R) (hp : shape p) (hu : chart k p u) :
      good (latt p u) := by
    have hb := CubicLattice.make_basis p u
    have hbound := CubicLattice.bounded_all hb
    have heq : p.1+p.2.1+p.2.2 = n := hp.2.2
    rw [heq] at hbound
    exact ⟨hbound, (pcDimension p u _ hb).trans heq,
      (CubicLattice.shifted hb).mpr ⟨hp.1,hp.2.1,hu.2.2⟩⟩
  have canon (H : Submodule R V) (hh : good H) :
      ∃ (p : P) (u : R × R × R), shape p ∧ chart k p u ∧ CubicLattice.HasBasis H p u := by
    obtain ⟨p,u,hr,hb⟩ := pcNormal n H hh.1
    obtain ⟨hc,hb',hd⟩ := (CubicLattice.shifted hb).mp hh.2.2
    exact ⟨p,u,⟨hc,hb',(pcDimension p u H hb).symm.trans hh.2.1⟩,⟨hr.1,hr.2,hd⟩,hb⟩
  have uniq (H H' : Submodule R V) (p q : P) (u w : R × R × R)
      (hp : shape p) (hq : shape q) (hu : chart k p u) (hw : chart k q w)
      (hb : CubicLattice.HasBasis H p u) (hb' : CubicLattice.HasBasis H' q w)
      (hle : H ≤ H') : p = q ∧ u = w :=
    CubicLattice.compare_bases hb hb' ⟨hu.1,hu.2.1⟩ ⟨hw.1,hw.2.1⟩ hle
      (hp.2.2.trans hq.2.2.symm)
  refine ⟨?_, sound, ?_⟩
  · intro H
    constructor
    · intro hh
      obtain ⟨p,u,hp,hu,hb⟩ := canon H hh
      refine ⟨(p,u),⟨hp,hu,CubicLattice.materialize hb⟩,?_⟩
      rintro ⟨q,w⟩ ⟨hq,hw,he⟩
      have hb' : CubicLattice.HasBasis H q w := by
        rw [he]
        exact CubicLattice.make_basis q w
      obtain ⟨rfl,rfl⟩ := uniq H H p q u w hp hq hu hw hb hb' le_rfl
      rfl
    · rintro ⟨⟨p,u⟩,⟨hp,hu,he⟩,_⟩
      rw [he]
      exact sound p u hp hu
  · intro H H' hh hh'
    constructor
    · intro hs
      obtain ⟨p,u,hp,hu,hb⟩ := canon H hh
      obtain ⟨q,w,hq,hw,hb'⟩ := canon H' hh'
      have huq : p = q ∧ u = w := by
        rcases le_total q.1 p.1 with h|h
        · exact uniq H H' p q u w hp hq hu hw hb hb' (pcStab hb hb' h (fun A => (hs A).mp))
        · obtain ⟨hp',hu'⟩ := uniq H' H q p w u hq hp hw hu hb' hb
            (pcStab hb' hb h (fun A => (hs A).mpr))
          exact ⟨hp'.symm,hu'.symm⟩
      obtain ⟨rfl,rfl⟩ := huq
      exact (CubicLattice.materialize hb).trans (CubicLattice.materialize hb').symm
    · rintro rfl A
      exact Iff.rfl
