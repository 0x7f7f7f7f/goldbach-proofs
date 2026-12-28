import Conjectures.GeneralizedRamanujan.WeilRestrictionUniqueness.WDRestriction
open ResearchSupport.Defs.Ramanujan.C3 ResearchSupport.Defs.Ramanujan.Integration

namespace FrobCentral
variable {A : Type} [Ring A] [Algebra ℂ A]

open Polynomial in
private theorem extractCoeff (n d : ℕ) (hd : 0 < d) (f : ℕ → A)
    (h : ∀ m : ℕ, ∑ k ∈ Finset.range n, (((d*m+1 : ℕ) : ℂ)^k) • f k = 0)
    (j : ℕ) (hj : j < n) : f j = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  let p : ℂ[X] := ∑ k ∈ Finset.range n, C (l (f k)) * X^k
  have hp : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : Function.Injective (fun m : ℕ => ((d*m+1 : ℕ) : ℂ)) := by
      intro a b e
      dsimp only at e
      have he : d*a+1 = d*b+1 := by exact_mod_cast e
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel he)
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨m,rfl⟩
    have e := congrArg l (h m)
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at e
    change eval _ p = eval _ 0
    unfold p
    rw [eval_finsetSum, eval_zero]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    simpa only [mul_comm] using e
  have e := congrArg (lcoeff ℂ j) hp
  simpa [p, map_sum, coeff_C_mul_X_pow, hj] using e

private theorem unip (u N : A) (c : ℂ) (hu : IsNilpotent (u-1))
    (h : u * N = N * (c • u)) : Commute u N := by
  by_cases hc : c = 1
  · simpa [hc, Commute, SemiconjBy] using h
  have hs : SemiconjBy N (c • u - 1) (u - 1) := by
    change N * _ = _ * N
    rw [mul_sub, sub_mul, h, mul_one, one_mul]
  have hi : IsUnit (c • u - 1) := by
    have h0 : IsUnit ((c-1) • (1 : A)) := by
      rw [Algebra.smul_def, mul_one]
      exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hc)).map (algebraMap ℂ A)
    have h1 : IsNilpotent (c • (u-1)) := by
      obtain ⟨k,hk⟩ := hu
      exact ⟨k, by rw [smul_pow, hk, smul_zero]⟩
    have e := h1.isUnit_add_left_of_commute h0 ((Commute.one_right _).smul_right _)
    rw [sub_smul, one_smul, smul_sub, add_comm, sub_add_sub_cancel] at e
    exact e
  obtain ⟨k,hk⟩ := hu
  have hz : N = 0 := by
    apply (hi.pow k).mul_left_inj.mp
    rw [(hs.pow_right k).eq, hk, zero_mul, zero_mul]
  rw [hz]
  exact Commute.zero_right _

variable {V : Type} [AddCommGroup V] [Module ℂ V]
private theorem compareExp (X R T N : Module.End ℂ V) (a b : ℂ)
    (n d : ℕ) (hn : 2 ≤ n) (hd : 0 < d)
    (h : ∀ m : ℕ, let z : ℂ := ↑(d*m+1 : ℕ)
                  X * (R * truncated n N (z*a)) = T * truncated n N (z*b) * X) :
    X * R = T * X ∧ X * (R * (a • N)) = T * (b • N) * X := by
  let f := fun k : ℕ => X * (R * ((a^k / (k.factorial : ℂ)) • N^k)) -
    T * ((b^k / (k.factorial : ℂ)) • N^k) * X
  have hh : ∀ m : ℕ, ∑ k ∈ Finset.range n, (((d*m+1 : ℕ) : ℂ)^k) • f k = 0 := by
    intro m
    have e := sub_eq_zero.mpr (h m)
    simpa only [f, truncated, Finset.mul_sum, Finset.sum_mul, smul_sub, Finset.sum_sub_distrib,
      mul_pow, mul_div_assoc, mul_smul, mul_smul_comm, smul_mul_assoc] using e
  constructor
  · simpa [f, sub_eq_zero] using extractCoeff n d hd f hh 0 (by omega)
  · simpa [f, sub_eq_zero] using extractCoeff n d hd f hh 1 (by omega)

private theorem tamePow {F : Type} [Field F] {v : Place F} {p : PlaceLift v}
    {ℓ : ℕ} [Fact ℓ.Prime] (t : TameSystem p ℓ) (ι : PadicAlgCl ℓ ≃+* ℂ)
    (a : p.frame.degree.ker) (k : ℕ) :
    tameValue t ι (a^k) = (k : ℂ) * tameValue t ι a := by
  simp [tameValue, map_pow, nsmul_eq_mul, PadicInt.coe_mul, PadicInt.coe_natCast]

end FrobCentral
open FrobCentral

set_option maxHeartbeats 1000000 in
theorem Conjectures.GeneralizedRamanujan.FrobeniusUnipotentCentralizer : (by
  classical
  exact ∀ (F : Type) [Field F] (v : ResearchSupport.Defs.Ramanujan.C3.Place F) (p : ResearchSupport.Defs.Ramanujan.C3.PlaceLift v) (ℓ : ℕ) [Fact ℓ.Prime] (t : ResearchSupport.Defs.Ramanujan.C3.TameSystem p ℓ) (ι : PadicAlgCl ℓ ≃+* ℂ), (∃ a : p.frame.degree.ker, ResearchSupport.Defs.Ramanujan.C3.tameValue t ι a ≠ 0) → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (B : ResearchSupport.Defs.Ramanujan.C3.DualFrame (Field.absoluteGaloisGroup F) V) (s : ResearchSupport.Defs.Ramanujan.C3.GlobalLabel F ℓ ι B) (P : ResearchSupport.Defs.Ramanujan.C3.LocalWD p.frame (ResearchSupport.Defs.Ramanujan.C3.localDual B p)), ResearchSupport.Defs.Ramanujan.C3.WDRestriction s p t P → let u := (↑((P.r p.geometricFrob).val⁻¹) : Module.End ℂ V) * (s.σ (p.toGlobal p.geometricFrob)).val.val; (∀ w, Commute u (P.r w).val.val) ∧ Commute u P.N) := by
  classical
  intro F _ v p ℓ _ t ι ht V _ _ _ B s P hw
  obtain ⟨⟨_, u, hu, hsu, hx⟩, n, hn, _, hi⟩ := hw
  let g := p.geometricFrob
  let r : p.weil →* (Module.End ℂ V)ˣ := (localDual B p).G.subtype.comp P.r
  let q : p.weil →* (Module.End ℂ V)ˣ := B.G.subtype.comp (s.σ.comp p.toGlobal)
  change (q g).val = (r g).val * u at hx
  change Commute (r g).val u at hsu
  change (∀ w, Commute ((↑((r g)⁻¹) : Module.End ℂ V) * (q g).val) (r w).val) ∧
    Commute ((↑((r g)⁻¹) : Module.End ℂ V) * (q g).val) P.N
  rw [hx, ← mul_assoc, Units.inv_mul, one_mul]
  let I := p.frame.degree.ker
  let H := inertiaImage P.r I
  let _ : Finite H := P.inertiaFinite
  let d := Nat.card H
  have hd : 0 < d := Nat.card_pos
  have form (a : I) (m : ℕ) :
      (q (a.val ^ (d*m+1))).val = (r a.val).val *
        truncated n P.N (((d*m+1 : ℕ) : ℂ) * tameValue t ι a) := by
    let z : H := ⟨P.r a.val, ⟨a,rfl⟩⟩
    have hz : P.r a.val ^ d = 1 := congrArg Subtype.val (show z ^ d = 1 from pow_card_eq_one')
    have e := hi (a ^ (d*m+1))
    rw [tamePow, Subgroup.coe_pow, map_pow P.r, pow_succ (P.r a.val), pow_mul (P.r a.val), hz, one_pow, one_mul] at e
    exact e
  have both (a : I) : Commute u (r a.val).val ∧
      ∃ b : ℂ, (q g).val * (tameValue t ι a • P.N) = (b • P.N) * (q g).val := by
    let b : I := ⟨g * a.val * g⁻¹, Subgroup.Normal.conj_mem a.val a.property g⟩
    have eqb : b.val * g = g * a.val := by simp [b, mul_assoc]
    have hr : (r b.val).val * (r g).val = (r g).val * (r a.val).val := by
      rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, eqb]
    have e := compareExp (q g).val (r a.val).val (r b.val).val P.N
      (tameValue t ι a) (tameValue t ι b) n d hn hd (by
        intro m
        dsimp only
        rw [← form a m, ← form b m, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul,
          (show SemiconjBy g a.val b.val from eqb.symm).pow_right (d*m+1) |>.eq])
    obtain ⟨e0,e1⟩ := e
    constructor
    · rw [hx, ← mul_assoc (r b.val).val, hr, mul_assoc, mul_assoc] at e0
      exact ((r g).mul_right_inj).mp e0
    · refine ⟨tameValue t ι b, (r b.val).mul_right_inj.mp ?_⟩
      rw [← mul_assoc, ← e0, mul_assoc, e1, mul_assoc]
  constructor
  · let U := (r g)⁻¹ * q g
    have hU : U.val = u := by
      simp only [U, Units.val_mul, hx, ← mul_assoc, Units.inv_mul, one_mul]
    let S := (Subgroup.centralizer ({U} : Set (Module.End ℂ V)ˣ)).comap r
    have mem (w : p.weil) : w ∈ S ↔ Commute u (r w).val := by
      change r w ∈ Subgroup.centralizer {U} ↔ _
      rw [Subgroup.mem_centralizer_iff]
      simp only [Set.mem_singleton_iff, forall_eq]
      simp only [Units.ext_iff, Units.val_mul, hU,
        Commute, SemiconjBy]
    have hs : Subgroup.closure (insert g (I : Set p.weil)) ≤ S := by
      rw [Subgroup.closure_le]
      rintro w (rfl|hw)
      · exact (mem _).mpr hsu.symm
      · exact (mem _).mpr (both ⟨w,hw⟩).1
    rw [inertiaGenerates p.frame.degree g p.frame.degree_frob] at hs
    exact fun w => (mem w).mp (hs (Subgroup.mem_top w))
  · obtain ⟨a,ha⟩ := ht
    obtain ⟨b,hb⟩ := (both a).2
    let c := (p.frame.half g⁻¹ : ℂ)^2
    have hc : (↑((r g)⁻¹) : Module.End ℂ V) * P.N * (r g).val = c • P.N := by
      have e : conjMap (r (g⁻¹)) P.N = c • P.N := P.covariance _
      rwa [map_inv, conj_apply, inv_inv] at e
    apply unip u P.N ((tameValue t ι a)⁻¹ * (b*c)) hu
    have e := congrArg (fun y : Module.End ℂ V => (↑((r g)⁻¹) : Module.End ℂ V) * y) hb
    rw [hx, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_smul_comm,
      ← mul_assoc, mul_smul_comm, ← mul_assoc, smul_mul_assoc, hc, smul_mul_assoc, smul_mul_assoc] at e
    rw [mul_smul_comm, mul_smul, mul_smul, ← e, inv_smul_smul₀ ha]
