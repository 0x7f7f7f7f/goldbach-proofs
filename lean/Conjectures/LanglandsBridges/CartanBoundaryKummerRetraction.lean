import Mathlib

theorem Conjectures.LanglandsBridges.CartanBoundaryKummerRetraction : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      let k := AlgebraicClosure (Padic p)
      let V := fun n : ℕ => Fin n → k
      ∀ (B : ℕ) (t a c d e : ℤ → ℕ),
        let N := fun j => V (B * t j)
        let Z := fun j => V (a j)
        ∀ (boundary : ∀ j, Z j →ₗ[k] V (c (j+1)))
          (inc : ∀ j, V (c j) →ₗ[k] V (d j))
          (ev : ∀ j, V (d j) →ₗ[k] Z j)
          (res : ∀ j, V (e j) →ₗ[k] V (d j))
          (lift : ∀ j, V (d j) →ₗ[k] V (e j))
          (proj : ∀ j, Module.End k (V (e j)))
          (op : ∀ j, Module.End k (V (c j)))
          (compact : ∀ j, N (j-1) →ₗ[k] V (c (j+1)))
          (trace : ∀ j, V (c (j+1)) →ₗ[k] N (j-1))
          (unit : ∀ j, N j →ₗ[k] Z j)
          (star : ∀ j, Z j →ₗ[k] (N j × N (j-1))),
          (∀ j, LinearMap.range (boundary j) = LinearMap.ker (inc (j+1))) →
          (∀ j x, ev j (inc j x) = 0) →
          (∀ j x, lift j (res j x) = proj j x) →
          (∀ j x, res j (lift j (inc j x)) = inc j (op j x)) →
          (∀ j x, ev j (res j (proj j x)) = 0 → proj j x = 0) →
          (∀ j x, op (j+1) (compact j x) = compact j x) →
          (∀ j x, trace j (compact j x) = x) →
          (∀ j x, star j (unit j x) = (x,0)) →
          (∀ j x, (star j x).2 = trace j (boundary j x)) →
          (∃ sectionMap : ∀ j, (N j × N (j-1)) →ₗ[k] Z j,
            ∀ j y, star j (sectionMap j y) = y) ∧
          (∀ j, B * (t j + t (j-1)) ≤ a j)) := by
  classical
  intro p _ hp k V B t a c d e N Z boundary inc ev res lift proj op compact trace unit star
    hker hev hlift hres hdetect hop htrace hunit hstar
  have hinc (j : ℤ) (y : N (j-1)) : inc (j+1) (compact j y) = 0 := by
    let v := lift (j+1) (inc (j+1) (compact j y))
    have hrv : res (j+1) v = inc (j+1) (compact j y) := by
      change res (j+1) (lift (j+1) (inc (j+1) (compact j y))) = _
      rw [hres, hop]
    have hpv : proj (j+1) v = v := by
      rw [← hlift, hrv]
    have hz : proj (j+1) v = 0 := hdetect (j+1) v (by rw [hpv, hrv, hev])
    have hv : v = 0 := hpv.symm.trans hz
    rw [← hrv, hv, map_zero]
  have hsurj (j : ℤ) : Function.Surjective (star j) := by
    rintro ⟨x, y⟩
    have hm : compact j y ∈ LinearMap.ker (inc (j+1)) := LinearMap.mem_ker.mpr (hinc j y)
    rw [← hker j] at hm
    obtain ⟨z, hz⟩ := hm
    have hsecond : (star j z).2 = y := by rw [hstar, hz, htrace]
    refine ⟨z + unit j (x - (star j z).1), ?_⟩
    rw [map_add, hunit]
    apply Prod.ext
    · change (star j z).1 + (x - (star j z).1) = x
      abel
    · change (star j z).2 + 0 = y
      rw [add_zero, hsecond]
  have hSec (j : ℤ) : ∃ f : (N j × N (j-1)) →ₗ[k] Z j,
      (star j).comp f = LinearMap.id :=
    (star j).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (hsurj j))
  choose sec hs using hSec
  refine ⟨⟨sec, fun j y => DFunLike.congr_fun (hs j) y⟩, ?_⟩
  intro j
  have hd := LinearMap.finrank_le_finrank_of_surjective (hsurj j)
  simpa [N, Z, V, Module.finrank_prod, Module.finrank_pi, Nat.mul_add] using hd
