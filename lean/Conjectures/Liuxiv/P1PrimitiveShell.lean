import Mathlib

namespace PrimitiveShell

open Polynomial
open scoped Classical

/-- A chart has a monic first coordinate of degree n. The second coordinate
has degree strictly below n+k, with the zero polynomial always permitted. -/
abbrev Chart (K : Type) [Field K] (n k : ℕ) :=
  {p : K[X] × K[X] // (p.1.Monic ∧ p.1.natDegree = n) ∧ p.2 ∈ degreeLT K (n+k)}

def good {K : Type} [Field K] {n k : ℕ} (p : Chart K n k) :=
  IsCoprime p.val.1 p.val.2

abbrev Primitive (K : Type) [Field K] (n k : ℕ) :=
  {p : Chart K n k // good p}

private noncomputable def coeffs (K : Type) [Field K] (n k : ℕ) :
    Chart K n k ≃ (Fin n → K) × (Fin (n+k) → K) :=
  Equiv.subtypeProdEquivProd.trans <| Equiv.prodCongr
    ((monicEquivDegreeLT n).trans (degreeLTEquiv K n).toEquiv)
    (degreeLTEquiv K (n+k)).toEquiv

local instance chartFinite (K : Type) [Field K] [Fintype K] (n k : ℕ) :
    Finite (Chart K n k) :=
  Finite.of_injective _ (coeffs K n k).injective

theorem chart_card (K : Type) [Field K] [Fintype K] (n k : ℕ) :
    Nat.card (Chart K n k) = Fintype.card K ^ (2*n+k) := by
  rw [Nat.card_congr (coeffs K n k), Nat.card_prod, Nat.card_fun, Nat.card_fun]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [← pow_add, two_mul, add_assoc]

variable {K : Type} [Field K] {n k : ℕ}

private theorem low_iff {f : K[X]} (hn : 0 < n) :
    f ∈ degreeLT K n ↔ f.natDegree < n := by
  by_cases hf : f = 0
  · subst f
    simp [hn]
  rw [mem_degreeLT, natDegree_lt_iff_degree_lt hf]

private theorem low_mul {d b : K[X]} (hd : d.Monic) (m : ℕ) :
    d*b ∈ degreeLT K (d.natDegree+m) ↔ b ∈ degreeLT K m := by
  by_cases hb : b = 0
  · subst b
    simp
  rw [mem_degreeLT, mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero hd.ne_zero hb),
    ← natDegree_lt_iff_degree_lt hb, natDegree_mul hd.ne_zero hb, Nat.add_lt_add_iff_left]

private theorem gcd_monic {a b : K[X]} (ha : a.Monic) : (gcd a b).Monic := by
  have h := monic_normalize (gcd_ne_zero_of_left (b := b) ha.ne_zero)
  rwa [NormalizedGCDMonoid.normalize_gcd] at h

/-- Divide out the monic gcd and keep its primitive cofactors. -/
private structure Parts (K : Type) [Field K] (n k : ℕ) where
  d : K[X]
  a : K[X]
  b : K[X]
  md : d.Monic
  ma : a.Monic
  cop : IsCoprime a b
  size : d.natDegree + a.natDegree = n
  low : b ∈ degreeLT K (a.natDegree+k)

private theorem Parts.ext {r s : Parts K n k} (hd : r.d = s.d)
    (ha : r.a = s.a) (hb : r.b = s.b) : r = s := by
  cases r
  cases s
  simp only at hd ha hb
  cases hd
  cases ha
  cases hb
  rfl

private noncomputable def pack (r : Parts K n k) : Chart K n k :=
  ⟨(r.d*r.a,r.d*r.b),
    ⟨r.md.mul r.ma, (natDegree_mul r.md.ne_zero r.ma.ne_zero).trans r.size⟩, by
    change r.d*r.b ∈ degreeLT K (n+k)
    have h := (low_mul r.md _).mpr r.low
    rw [← add_assoc, r.size] at h
    exact h⟩

private theorem pack_gcd (r : Parts K n k) : gcd (pack r).val.1 (pack r).val.2 = r.d := by
  have he : gcd r.a r.b = 1 :=
    (gcd_monic r.ma).eq_one_of_isUnit ((gcd_isUnit_iff _ _).mpr r.cop)
  change gcd (r.d*r.a) (r.d*r.b) = _
  rw [gcd_mul_left, r.md.normalize_eq_self, he, mul_one]

private theorem pack_good (r : Parts K n k) : good (pack r) ↔ r.d.natDegree = 0 := by
  rw [good, ← gcd_isUnit_iff, pack_gcd, r.md.isUnit_iff, r.md.natDegree_eq_zero]

private theorem pack_injective : Function.Injective (pack (K := K) (n := n) (k := k)) := by
  intro r s h
  have hd : r.d = s.d := by rw [← pack_gcd r, ← pack_gcd s, h]
  have ha : r.d*r.a = s.d*s.a := congrArg (fun x => x.val.1) h
  have hb : r.d*r.b = s.d*s.b := congrArg (fun x => x.val.2) h
  rw [← hd] at ha hb
  exact Parts.ext hd (mul_left_cancel₀ r.md.ne_zero ha) (mul_left_cancel₀ r.md.ne_zero hb)

private theorem pack_surjective : Function.Surjective (pack (K := K) (n := n) (k := k)) := by
  rintro ⟨⟨f,g⟩,⟨hf,hn⟩,hg⟩
  change f.Monic at hf
  change f.natDegree = n at hn
  change g ∈ degreeLT K (n+k) at hg
  obtain ⟨a,ha⟩ := gcd_dvd_left f g
  obtain ⟨b,hb⟩ := gcd_dvd_right f g
  have hd : (gcd f g).Monic := gcd_monic hf
  have hm : a.Monic := hd.of_mul_monic_left (ha ▸ hf)
  have hc := (gcd_isUnit_iff a b).mp (isUnit_gcd_of_eq_mul_gcd ha hb hd.ne_zero)
  have hs : (gcd f g).natDegree + a.natDegree = n := by
    rw [← natDegree_mul hd.ne_zero hm.ne_zero, ← ha, hn]
  have hl : b ∈ degreeLT K (a.natDegree+k) := by
    rw [← low_mul hd, ← add_assoc, hs, ← hb]
    exact hg
  exact ⟨⟨gcd f g, a, b, hd, hm, hc, hs, hl⟩, Subtype.ext (Prod.ext ha.symm hb.symm)⟩

private theorem step_monic {d : K[X]} (hd : d.Monic) (x : K) : (d*X+C x).Monic := by
  apply (hd.mul monic_X).add_of_left
  apply degree_C_le.trans_lt
  rw [degree_eq_natDegree (hd.mul monic_X).ne_zero, natDegree_mul_X hd.ne_zero]
  exact_mod_cast Nat.succ_pos _

private theorem back_monic {d : K[X]} (hd : d.Monic) (h : d.natDegree ≠ 0) :
    d.divX.Monic := by
  change d.divX.coeff d.divX.natDegree = 1
  rw [coeff_divX, natDegree_divX_eq_natDegree_tsub_one, Nat.sub_add_cancel (by omega)]
  exact hd

/-- Inserting one coefficient into the gcd preserves the primitive pair.
This shifts all gcd strata at once, including when the second polynomial vanishes. -/
private noncomputable def step (x : K) (r : Parts K n k) : Parts K (n+1) k where
  d := r.d*X+C x
  a := r.a
  b := r.b
  md := step_monic r.md x
  ma := r.ma
  cop := r.cop
  size := by
    rw [natDegree_add_C, natDegree_mul_X r.md.ne_zero]
    have := r.size
    omega
  low := r.low

private noncomputable def grow (z : K × Parts K n k) :
    {p : Chart K (n+1) k // ¬ good p} :=
  ⟨pack (step z.1 z.2), by
    rw [pack_good]
    change (z.2.d*X+C z.1).natDegree ≠ 0
    rw [natDegree_add_C, natDegree_mul_X z.2.md.ne_zero]
    omega⟩

private theorem grow_injective : Function.Injective (grow (K := K) (n := n) (k := k)) := by
  rintro ⟨x,r⟩ ⟨y,s⟩ h
  have hs : step x r = step y s := pack_injective (congrArg Subtype.val h)
  have eq : r.d*X+C x = s.d*X+C y := congrArg Parts.d hs
  have he : x = y := by
    simpa using congrArg (fun f : K[X] => f.coeff 0) eq
  rw [he] at eq
  have hd := mul_right_cancel₀ X_ne_zero (add_right_cancel eq)
  have ha := congrArg Parts.a hs
  have hb := congrArg Parts.b hs
  exact Prod.ext he (Parts.ext hd ha hb)

private theorem grow_surjective : Function.Surjective (grow (K := K) (n := n) (k := k)) := by
  rintro ⟨p,hp⟩
  obtain ⟨r,rfl⟩ := pack_surjective p
  rw [pack_good] at hp
  have hs : r.d.divX.natDegree + r.a.natDegree = n := by
    rw [natDegree_divX_eq_natDegree_tsub_one]
    have := r.size
    omega
  let s : Parts K n k := ⟨r.d.divX, r.a, r.b, back_monic r.md hp, r.ma, r.cop, hs, r.low⟩
  have eq : step (r.d.coeff 0) s = r := Parts.ext (divX_mul_X_add _) rfl rfl
  refine ⟨(r.d.coeff 0,s), Subtype.ext ?_⟩
  exact congrArg pack eq

theorem chart_recurrence (K : Type) [Field K] [Fintype K] (n k : ℕ) :
    Nat.card (Primitive K (n+1) k) + Fintype.card K * Fintype.card K^(2*n+k) =
      Fintype.card K^(2*(n+1)+k) := by
  let e : Parts K n k ≃ Chart K n k :=
    Equiv.ofBijective pack ⟨pack_injective,pack_surjective⟩
  let h : K × Parts K n k ≃ {p : Chart K (n+1) k // ¬ good p} :=
    Equiv.ofBijective grow ⟨grow_injective,grow_surjective⟩
  have hh := Nat.card_congr (Equiv.sumCompl (good (K := K) (n := n+1) (k := k)))
  rw [Nat.card_sum, ← Nat.card_congr h, Nat.card_prod, Nat.card_congr e, chart_card,
    chart_card, Nat.card_eq_fintype_card (α := K)] at hh
  exact hh

theorem primitive_chart_card (K : Type) [Field K] [Fintype K] (n k : ℕ) :
    let q := Fintype.card K
    Nat.card (Primitive K (n+1) k) = (q-1) * q^(2*n+k+1) := by
  intro q
  have hq : 1 ≤ q := Fintype.card_pos
  have h : Nat.card (Primitive K (n+1) k) + q * q^(2*n+k) = q^(2*(n+1)+k) :=
    chart_recurrence K n k
  rw [← pow_succ', show 2*(n+1)+k = (2*n+k+1)+1 by omega] at h
  have right : (q-1) * q^(2*n+k+1) + q^(2*n+k+1) = q^(2*n+k+1+1) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq, pow_succ' q (2*n+k+1)]
  exact Nat.add_right_cancel (h.trans right.symm)

abbrev Normalized (K : Type) [Field K] (m : ℕ) :=
  {p : K[X] × K[X] // IsCoprime p.1 p.2 ∧ max p.1.natDegree p.2.natDegree = m ∧
    (if p.1.natDegree = m then p.1 else p.2).Monic}

/-- On a tie of degrees the first coordinate is normalized. -/
private def front (K : Type) [Field K] (m : ℕ) :
    {p : Normalized K m // p.val.1.natDegree = m} ≃ Primitive K m 1 where
  toFun p := by
    have h := p.val.property
    have ha := h.2.2
    rw [ite_eq_left p.property] at ha
    have hb := (le_max_right _ _).trans h.2.1.le
    exact ⟨⟨p.val.val,⟨ha,p.property⟩,(low_iff (Nat.succ_pos _)).mpr
      (Nat.lt_succ_of_le hb)⟩, h.1⟩
  invFun p := by
    have ha := p.val.property.1.1
    have hb := p.val.property.1.2
    have hc := p.val.property.2
    have hd := Nat.le_of_lt_succ ((low_iff (Nat.succ_pos _)).mp hc)
    refine ⟨⟨p.val.val, p.property, ?_, ?_⟩, hb⟩
    · rw [hb, max_eq_left hd]
    · rw [ite_eq_left hb]
      exact ha
  left_inv _ := rfl
  right_inv _ := rfl

private def back (K : Type) [Field K] (m : ℕ) (hm : 0 < m) :
    {p : Normalized K m // p.val.1.natDegree ≠ m} ≃ Primitive K m 0 where
  toFun p := by
    have h := p.val.property
    have ha := h.2.2
    rw [ite_eq_right p.property] at ha
    have hb := lt_of_le_of_ne ((le_max_left _ _).trans h.2.1.le) p.property
    have hd : p.val.val.2.natDegree = m := by
      have := h.2.1
      omega
    exact ⟨⟨p.val.val.swap, ⟨ha,hd⟩, (low_iff hm).mpr hb⟩, h.1.symm⟩
  invFun p := by
    have ha := p.val.property.1.1
    have hb := p.val.property.1.2
    have hc := p.val.property.2
    have hd := (low_iff hm).mp hc
    have hp : IsCoprime p.val.val.1 p.val.val.2 := p.property
    refine ⟨⟨p.val.val.swap, hp.symm, ?_, ?_⟩, hd.ne⟩
    · exact (max_eq_right (hd.le.trans_eq hb.symm)).trans hb
    · dsimp only [Prod.swap]
      rw [ite_eq_right hd.ne]
      exact ha
  left_inv _ := rfl
  right_inv _ := rfl

theorem normalized_card (K : Type) [Field K] [Fintype K] (n : ℕ) :
    let q := Fintype.card K
    Nat.card (Normalized K (n+1)) = (q^2-1)*q^(2*n+1) := by
  intro q
  let e : Normalized K (n+1) ≃ Primitive K (n+1) 1 ⊕ Primitive K (n+1) 0 :=
    (Equiv.sumCompl (fun p : Normalized K (n+1) => p.val.1.natDegree = n+1)).symm.trans
      (Equiv.sumCongr (front K (n+1)) (back K (n+1) (Nat.succ_pos _)))
  have hh : (q-1)*(q+1) = q^2-1 := by
    rw [Nat.sub_mul, one_mul, mul_add, mul_one, sq]
    omega
  rw [Nat.card_congr e, Nat.card_sum, primitive_chart_card, primitive_chart_card, ← hh]
  change (q-1)*q^(2*n+1+1) + (q-1)*q^(2*n+1) = _
  rw [pow_succ q (2*n+1)]
  ring

end PrimitiveShell

theorem Conjectures.Liuxiv.P1PrimitiveShell : (∀ (K : Type) [Field K] [Fintype K] (m : ℕ), 1 ≤ m →
  let q := Fintype.card K
  Nat.card {p : Polynomial K × Polynomial K //
    IsCoprime p.1 p.2 ∧ max p.1.natDegree p.2.natDegree = m ∧
      (if p.1.natDegree = m then p.1 else p.2).Monic} =
    (q ^ 2 - 1) * q ^ (2 * m - 1)) := by
  intro K _ _ m hm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  intro q
  rw [show 2*(n+1)-1 = 2*n+1 by omega]
  exact PrimitiveShell.normalized_card K n
