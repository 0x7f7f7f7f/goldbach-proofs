import Mathlib
import Conjectures.LanglandsBridges.ESevenContactIntegralSplitting.Part002

theorem Conjectures.LanglandsBridges.ESevenContactIntegralSplitting : (by
  classical
  exact
    let oddSet : Submonoid ℤ :=
      { carrier := {a : ℤ | Odd a}, one_mem' := odd_one,
        mul_mem' := fun ha hb => Odd.mul ha hb }
    let A := Localization oddSet
    let I := Fin 6 ⊕ Fin 30
    let R := MvPolynomial I A
    let X : I → R := MvPolynomial.X
    let root := fun n : ℕ => fun j : Fin 7 => ((n / 10 ^ (6 - j.val) % 10 : ℕ) : ℤ)
    let top := root 4232321
    let u : Fin 32 → ℕ := ![
      1000,1011100,1011111,2111211,11000,1011000,1111000,1011110,
      1111100,1111110,2111100,1111111,2111110,2121100,2111111,2111210,
      2121110,2121111,2121210,2111221,2121211,3121210,2121221,3121211,
      3221210,3121221,3221211,3121321,3221221,3221321,4221321,4231321]
    let l : Fin 30 → ℕ := ![
      1,10,100,10000,100000,1000000,11,110,1000100,1010000,
      1100000,111,1000110,1010100,1100100,1110000,1000111,1010110,
      1100110,1110100,1010111,1100111,1110110,2110100,1110111,2110110,
      2110111,2110210,2110211,2110221]
    let ht := fun n : ℕ => (∑ j : Fin 7, root n j).toNat
    let wt : I → ℕ := Sum.elim (fun _ => 1) (fun j => 1 + ht (l j))
    let hom := fun (p : R) (a b : ℕ) =>
      ∀ m ∈ MvPolynomial.support p, (∑ j : I, m j * wt j) + a = b
    let sg := fun a b : Fin 7 → ℤ =>
      if ((∑ j, a j * b j) - a 0 * (b 1 + b 2 + b 4) -
          a 2 * b 3 - a 4 * b 5 - a 5 * b 6) % 2 = 0 then (1 : R) else -1
    let M := fun j k : Fin 32 =>
      let a := root (u j)
      let b := root (u k)
      let t := b - top
      let r := a + t
      sg b (-top) *
        (if r = 0 then
          -(∑ s : Fin 6, ((a s.castSucc - a 6 * top s.castSucc : ℤ) : R) *
            X (Sum.inl s))
        else sg a t *
          ((if ∃ s : Fin 7, r = Pi.single s (1 : ℤ) then 1 else 0) +
            ∑ s : Fin 30, if r = -root (l s) then X (Sum.inr s) else 0))
    let Q := fun v : Fin 32 → R =>
      ∑ j : Fin 32, ∑ k : Fin 32, if j < k then M j k * v j * v k else 0
    let B : Matrix (Fin 28) (Fin 28) R :=
      Matrix.of fun j k => M j.succ.succ.succ.succ k.succ.succ.succ.succ
    IsUnit B.det ∧
    ∃ (F G : I → R) (P : Matrix (Fin 32) (Fin 32) R) (a c : A),
      IsUnit a ∧ IsUnit P.det ∧
      (∀ j : I, MvPolynomial.bind₁ F (G j) = X j ∧
        MvPolynomial.bind₁ G (F j) = X j ∧ hom (F j) 0 (wt j)) ∧
      (∀ j k : Fin 32, hom (P j k) (ht (u k)) (ht (u j))) ∧
      ∀ v : Fin 32 → R,
        let x := v 0
        let y := v 1
        let z := v 2
        let w := v 3
        let e := F (Sum.inr 6)
        let f := F (Sum.inr 16)
        let g := F (Sum.inr 26)
        let h := F (Sum.inr 20)
        let i := F (Sum.inr 29)
        let D := 4 * i * h - i * e ^ 2 - h * f ^ 2 - g ^ 2 + g * e * f
        MvPolynomial.C a * Q (Matrix.mulVec P v) =
          MvPolynomial.C a * Q (fun j => if j.val < 4 then 0 else v j) +
          (w ^ 2 + e * z * w + f * y * w + g * y * z + h * z ^ 2 + i * y ^ 2 +
            x * (i * e * y + h * f * z + (e * f - g) * w) +
            x ^ 2 * (i * h + MvPolynomial.C c * D))) := by
  intro oddSet A
  have hn : oddSet ≤ nonZeroDivisors ℤ := by
    intro z hz
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    obtain ⟨a,ha⟩ := (show Odd z from hz)
    omega
  have : IsDomain A := IsLocalization.isDomain_localization hn
  have : CharZero A := by
    constructor
    intro a b h
    apply Nat.cast_injective (R := ℤ)
    apply IsLocalization.injective A hn
    simpa only [map_natCast] using h
  exact Seven67.standard A
