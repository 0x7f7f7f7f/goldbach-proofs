import Mathlib

namespace PLift
open Finset Matrix
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

abbrev U (p : ℕ) [Fact p.Prime] (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) (PadicInt p)
abbrev G (p : ℕ) [Fact p.Prime] (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) (Padic p)

def Deep (g : U p n) (d : ℕ) : Prop := ∀ i j, (p : PadicInt p)^d ∣ (g.val - 1) i j
def level (p : ℕ) := if p = 2 then 2 else 1
def PowerLaw (p : ℕ) [Fact p.Prime] (n : ℕ) : Prop :=
  ∀ (g : U p n) (d m : ℕ), level p ≤ d → Deep g d → ¬ Deep g (d+1) → 0 < m →
    Deep (g^m) (d + padicValNat p m) ∧ ¬ Deep (g^m) (d + padicValNat p m + 1)
theorem maxFrame (H : Subgroup (G p n))
    (hc : IsCompact ((fun g : G p n => g.val) '' (H : Set (G p n)))) :
    ∃ B : G p n, ∀ g : H, ∀ i j, ‖((B⁻¹ * g.val * B).val) i j‖ ≤ 1 := by
  let K := (fun g : G p n => g.val) '' (H : Set (G p n))
  let S := ⋃ j : Fin n, (fun X : Matrix (Fin n) (Fin n) (Padic p) => X.col j) '' K
  have cs : IsCompact S := by
    apply isCompact_iUnion
    intro j
    exact hc.image (continuous_pi fun i => by change Continuous (fun X : Matrix _ _ _ => X i j); fun_prop)
  have std (i : Fin n) : (1 : Matrix (Fin n) (Fin n) (Padic p)).col i ∈ S :=
    Set.mem_iUnion.mpr ⟨i,1,⟨1,H.one_mem,rfl⟩,rfl⟩
  have stable (g : H) (x : Fin n → Padic p) (hx : x ∈ S) : g.val.val *ᵥ x ∈ S := by
    obtain ⟨j,M,⟨a,ha,rfl⟩,rfl⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨j,(g.val*a).val,⟨g.val*a,H.mul_mem g.property ha,rfl⟩,rfl⟩
  let Q := Set.univ.pi fun _ : Fin n => S
  let mk := fun f : Fin n → Fin n → Padic p => Matrix.of fun i j => f j i
  have ck : IsCompact Q := isCompact_univ_pi (fun _ => cs)
  have cont : Continuous mk := continuous_matrix fun i j =>
    show Continuous (fun f : Fin n → Fin n → Padic p => f j i) by fun_prop
  have hi : (1 : Matrix (Fin n) (Fin n) (Padic p)).col ∈ Q := fun j _ => std j
  obtain ⟨f,hf,hm⟩ := ck.exists_isMaxOn ⟨_,hi⟩ cont.matrix_det.norm.continuousOn
  have one : 1 ≤ ‖(mk f).det‖ := by
    have e : ‖(1 : Matrix (Fin n) (Fin n) (Padic p)).det‖ ≤ ‖(mk f).det‖ := hm hi
    simpa using e
  have hn : (mk f).det ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one one)
  let B : G p n := Matrix.GeneralLinearGroup.mkOfDetNeZero (mk f) hn
  refine ⟨B,fun g i j => ?_⟩
  let v := g.val.val *ᵥ B.val.col j
  have hv : v ∈ S := stable g _ (hf j (Set.mem_univ _))
  let Y := B.val.updateCol i v
  have hy : Y.col ∈ Q := by
    intro k _
    by_cases hk : k = i
    · subst k
      have he : Y.col i = v := funext fun _ => Matrix.updateCol_self
      rwa [he]
    have he : Y.col k = f k := by
      ext x
      simp [Y,Matrix.col,Matrix.updateCol,hk]
      rfl
    rw [he]
    exact hf k (Set.mem_univ _)
  have hd : ‖Y.det‖ ≤ ‖B.val.det‖ := hm hy
  let D := B⁻¹ * g.val * B
  have hz : B.val * D.val = g.val.val * B.val := by
    change (B * D).val = (g.val * B).val
    simp only [D,← mul_assoc,mul_inv_cancel,one_mul]
  have ht : v = B.val *ᵥ D.val.col j := by
    rw [← Matrix.col_mul_eq_mulVec_col,hz]
    rfl
  have hu : Y.det = B.val.det * D.val i j := by
    change (B.val.updateCol i v).det = _
    rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,ht,Matrix.mulVec_mulVec,
      Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
    rfl
  rw [hu,norm_mul] at hd
  exact (mul_le_mul_iff_right₀ (show 0 < ‖B.val.det‖ from zero_lt_one.trans_le one)).mp
    (hd.trans_eq (mul_one _).symm)



section fcCore

lemma fcDeep (g : U p n) (d : ℕ) :
    Matrix.GeneralLinearGroup.map (PadicInt.toZModPow d) g = 1 ↔ Deep g d := by
  rw [Units.ext_iff, Units.val_one]
  change (PadicInt.toZModPow d).mapMatrix g.val = 1 ↔ _
  rw [← map_one (PadicInt.toZModPow d).mapMatrix, ← sub_eq_zero,
    ← map_sub, ← Matrix.ext_iff]
  unfold Deep
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply, ← RingHom.mem_ker,
    PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

lemma fcTorsion (hp : PowerLaw p n) (g : U p n) (h : Deep g (level p))
    (ht : IsOfFinOrder g) : g = 1 := by
  obtain ⟨m,hm,hpow⟩ := ht.exists_pow_eq_one
  have hall (d : ℕ) (hd : level p ≤ d) : Deep g d := by
    induction d,hd using Nat.le_induction with
    | base => exact h
    | succ d hd ih =>
      by_contra hh
      apply (hp g d m hd ih hh hm).2
      rw [hpow]
      intro i j
      simp
  apply Units.ext
  rw [Units.val_one, ← sub_eq_zero]
  apply Matrix.ext
  intro i j
  rw [Matrix.zero_apply, ← PadicInt.ext_of_toZModPow]
  intro d
  rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  exact (pow_dvd_pow _ (le_max_right (level p) d)).trans (hall _ (le_max_left _ _) i j)

theorem finiteCore (hp : PowerLaw p n) (H : Subgroup (G p n)) (ρ : H →* U p n)
    (inj : Function.Injective ρ) :
    (∀ g : U p n, Deep g (level p) → IsOfFinOrder g → g = 1) ∧
    ∃ N : Subgroup H, N.Normal ∧ N.FiniteIndex ∧
      (∀ g : H, g ∈ N ↔ Deep (ρ g) (level p)) ∧ (∀ g ∈ N, IsOfFinOrder g → g = 1) := by
  let φ := (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (level p))).comp ρ
  have hd (g : H) : g ∈ φ.ker ↔ Deep (ρ g) (level p) :=
    MonoidHom.mem_ker.trans (fcDeep (ρ g) (level p))
  refine ⟨fcTorsion hp,φ.ker,φ.normal_ker,Subgroup.finiteIndex_ker φ,hd,?_⟩
  intro g hg ht
  apply inj
  rw [map_one]
  apply fcTorsion hp _ ((hd g).mp hg)
  obtain ⟨m,hm,hpow⟩ := ht.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,by rw [← map_pow,hpow,map_one]⟩

end fcCore




section

theorem integral (H : Subgroup (G p n)) (B : G p n)
    (bound : ∀ g : H, ∀ i j, ‖((B⁻¹ * g.val * B).val) i j‖ ≤ 1) :
    ∃ ρ : H →* U p n, Function.Injective ρ ∧ ∀ g : H,
      g.val.val * B.val = B.val * (ρ g).val.map (fun x : PadicInt p => (x : Padic p)) := by
  let φ : Matrix (Fin n) (Fin n) (PadicInt p) →+* Matrix (Fin n) (Fin n) (Padic p) :=
    (algebraMap (PadicInt p) (Padic p)).mapMatrix
  have hφ : Function.Injective φ := Matrix.map_injective
    (show Function.Injective (fun x : PadicInt p => (x : Padic p)) from fun _ _ h => PadicInt.ext h)
  let R : H → Matrix (Fin n) (Fin n) (PadicInt p) :=
    fun g => Matrix.of fun i j => ⟨(B⁻¹ * g.val * B).val i j, bound g i j⟩
  have hR (g : H) : φ (R g) = (B⁻¹ * g.val * B).val := rfl
  let r : H →* Matrix (Fin n) (Fin n) (PadicInt p) :=
    { toFun := R
      map_one' := by
        apply hφ
        rw [hR, map_one, Subgroup.coe_one, mul_one, inv_mul_cancel]
        rfl
      map_mul' := by
        intro g h
        apply hφ
        rw [hR, map_mul, hR, hR]
        change (B⁻¹ * (g.val * h.val) * B).val = ((B⁻¹ * g.val * B) * (B⁻¹ * h.val * B)).val
        congr 1
        group }
  refine ⟨r.toHomUnits, ?_, ?_⟩
  · intro g h e
    have he : R g = R h := congrArg Units.val e
    have hz := congrArg φ he
    rw [hR, hR] at hz
    have eq : B⁻¹ * g.val * B = B⁻¹ * h.val * B := Units.ext hz
    exact Subtype.ext (mul_left_cancel (mul_right_cancel eq))
  · intro g
    change g.val.val * B.val = B.val * φ (R g)
    rw [hR]
    change (g.val * B).val = (B * (B⁻¹ * g.val * B)).val
    rw [← mul_assoc, mul_inv_cancel_left]

end




section

theorem pwTaylor {R : Type} [Ring R] (X : R) (m : ℕ) :
    ∃ Y : R, (1+X)^m = 1 + m • X + m.choose 2 • (X*X) + X*X*X*Y := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨Y,hY⟩ := ih
    refine ⟨(m.choose 2) • (1:R) + Y + X*Y, ?_⟩
    rw [pow_succ', hY, show (m+1).choose 2 = m + m.choose 2 by
      rw [Nat.choose_succ_succ m 1, Nat.choose_one_right]]
    simp only [add_smul, smul_add, one_smul, add_mul, mul_add,
      one_mul, mul_one, mul_smul_comm, mul_assoc]
    abel

variable {d e : ℕ}

theorem pwMul {X Y : Matrix (Fin n) (Fin n) (PadicInt p)}
    (hX : ∀ i j, (p : PadicInt p)^d ∣ X i j)
    (hY : ∀ i j, (p : PadicInt p)^e ∣ Y i j) :
    ∀ i j, (p : PadicInt p)^(d+e) ∣ (X*Y) i j := by
  intro i j
  rw [pow_add, Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => mul_dvd_mul (hX i k) (hY k j)

theorem pwError {m r : ℕ} (Y : Matrix (Fin n) (Fin n) (PadicInt p))
    {X : Matrix (Fin n) (Fin n) (PadicInt p)}
    (hX : ∀ i j, (p : PadicInt p)^d ∣ X i j) (hlevel : level p ≤ d)
    (hcase : r = 0 ∨ r = 1 ∧ m = p) :
    ∀ i j, (p : PadicInt p)^(d+r+1) ∣
      (m.choose 2 • (X*X) + X*X*X*Y) i j := by
  have hp : p.Prime := Fact.out
  have hd : 1 ≤ d := by unfold level at hlevel; split_ifs at hlevel <;> omega
  have hr : r ≤ 1 := by omega
  have hXX := pwMul hX hX
  have hXXX := pwMul hXX hX
  intro i j
  rw [Matrix.add_apply, Matrix.smul_apply, nsmul_eq_mul]
  apply dvd_add
  · by_cases h : d + r + 1 ≤ d + d
    · exact dvd_mul_of_dvd_right ((pow_dvd_pow _ h).trans (hXX i j)) _
    have hm : m = p := by omega
    have h2 : 2 < p := by
      have := hp.two_le
      unfold level at hlevel
      split_ifs at hlevel <;> omega
    have hchoose : (p : PadicInt p) ∣ (m.choose 2 : PadicInt p) := by
      rw [hm]
      exact Nat.cast_dvd_cast (hp.dvd_choose_self (by decide) h2)
    refine (pow_dvd_pow _ (show d + r + 1 ≤ 1 + (d+d) by omega)).trans ?_
    rw [pow_add, pow_one]
    exact mul_dvd_mul hchoose (hXX i j)
  · rw [Matrix.mul_apply]
    refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left ?_ _
    exact (pow_dvd_pow _ (show d+r+1 ≤ d+d+d by omega)).trans (hXXX i k)

theorem pwStep {m r : ℕ} (g : U p n) (hlevel : level p ≤ d)
    (h0 : Deep g d) (h1 : ¬ Deep g (d+1))
    (hcase : (r = 0 ∧ ¬p ∣ m) ∨ (r = 1 ∧ m = p)) :
    Deep (g^m) (d+r) ∧ ¬ Deep (g^m) (d+r+1) := by
  let X := g.val - 1
  obtain ⟨Y,hY⟩ := pwTaylor X m
  have hEq : (g^m).val - 1 = m • X + (m.choose 2 • (X*X) + X*X*X*Y) := by
    have hu : 1+X = g.val := by unfold X; abel
    rw [hu] at hY
    rw [show (g^m).val = g.val ^ m from Units.val_pow_eq_pow_val g m, hY]
    abel
  have err := pwError (m:=m) (r:=r) (X:=X) Y (d:=d) h0 hlevel
    (hcase.imp And.left id)
  have mainDiv (a : ℕ) (i j : Fin n) :
      ((p:PadicInt p)^(a+r) ∣ (m:PadicInt p)*X i j) ↔ (p:PadicInt p)^a ∣ X i j := by
    rcases hcase with ⟨rfl,hm⟩ | ⟨rfl,hm⟩
    · have hp : Nat.Prime p := Fact.out
      have hu : IsUnit (m:PadicInt p) := PadicInt.isUnit_iff.mpr
        (PadicInt.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hm))
      exact hu.dvd_mul_left
    · rw [hm, pow_succ', mul_dvd_mul_iff_left (PadicInt.prime_p (p:=p)).ne_zero]
  constructor
  · intro i j
    rw [hEq, Matrix.add_apply, Matrix.smul_apply, nsmul_eq_mul]
    exact dvd_add ((mainDiv d i j).mpr (h0 i j))
      ((pow_dvd_pow _ (show d+r ≤ d+r+1 by omega)).trans (err i j))
  · intro he
    apply h1
    intro i j
    have hz := he i j
    rw [hEq, Matrix.add_apply, Matrix.smul_apply, nsmul_eq_mul] at hz
    have hdiff := dvd_sub hz (err i j)
    rw [add_sub_cancel_right,show d+r+1=d+1+r by omega] at hdiff
    exact (mainDiv (d+1) i j).mp hdiff

end

theorem powerLaw : PowerLaw p n := by
  intro g d m hd h0 h1 hm
  have hp : Nat.Prime p := Fact.out
  rw [Nat.padicValNat_def]
  induction m using Nat.strong_induction_on generalizing g d with
  | ind m ih =>
    by_cases hv : p ∣ m
    · obtain ⟨k, rfl⟩ := hv
      have hk : k ≠ 0 := (mul_ne_zero_iff.mp hm.ne').2
      have hlt : k < p*k := by
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hk)
      have hh := pwStep (r:=1) (m:=p) g hd h0 h1 (Or.inr ⟨rfl,rfl⟩)
      rw [pow_mul, Nat.multiplicity_mul hp.ne_zero hk, Nat.Prime.multiplicity_self, ← Nat.add_assoc d 1]
      exact ih k hlt (g^p) (d+1) (by omega) hh.1 hh.2 (Nat.pos_of_ne_zero hk)
    · rw [multiplicity_eq_zero_of_not_dvd hv]
      exact pwStep (r:=0) (m:=m) g hd h0 h1 (Or.inl ⟨rfl,hv⟩)


end PLift

theorem Conjectures.Liuxiv.PadicStableCongruence : (∀ (p : ℕ) [Fact p.Prime] (n : ℕ),
    let I := Fin n
    let G := Matrix.GeneralLinearGroup I (Padic p)
    let U := Matrix.GeneralLinearGroup I (PadicInt p)
    let D := fun (g : U) (d : ℕ) =>
      ∀ i j, (p : PadicInt p)^d ∣ (g.val - 1) i j
    let b := if p = 2 then 2 else 1
    ∀ H : Subgroup G, IsCompact ((fun g : G => g.val) '' (H : Set G)) →
    ∃ (B : G) (ρ : H →* U),
      (∀ g, (g.val : G).val * B.val =
        B.val * (ρ g).val.map (fun x : PadicInt p => (x : Padic p))) ∧
      (∀ (g : U) (d m : ℕ), b ≤ d → D g d → ¬ D g (d+1) → 0 < m →
        D (g^m) (d + padicValNat p m) ∧ ¬ D (g^m) (d + padicValNat p m + 1)) ∧
      (∀ g : U, D g b → IsOfFinOrder g → g = 1) ∧
      ∃ N : Subgroup H, N.Normal ∧ N.FiniteIndex ∧
        (∀ g : H, g ∈ N ↔ D (ρ g) b) ∧ (∀ g ∈ N, IsOfFinOrder g → g = 1)) := by
  classical
  intro p _ n I G U D b H hc
  obtain ⟨B,hB⟩ := PLift.maxFrame H hc
  obtain ⟨ρ,hinj,eq⟩ := PLift.integral H B hB
  have h : PLift.PowerLaw p n := PLift.powerLaw
  exact ⟨B,ρ,eq,h,PLift.finiteCore h H ρ hinj⟩
