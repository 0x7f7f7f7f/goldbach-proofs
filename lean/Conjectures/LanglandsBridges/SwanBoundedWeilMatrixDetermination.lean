import Mathlib

namespace Sw48

theorem adj48 {I J : Type} [Fintype I] [Fintype J] (u : I → ℕ)
    (w : J → ℚ) (f : J → I → ℕ) (h : J → I → I → ℕ)
    (hw : ∀ j, 0 ≤ w j) (hh : ∀ j i l, f j i * f j l ≤ h j i l) (r : ℕ) :
    (∑ j, w j * ((r : ℚ)^2 - ∑ i, ∑ l, (u i : ℚ)*u l*h j i l)) ≤
      2 * (r : ℚ) * ∑ j, w j * ((r : ℚ) - ∑ i, (u i : ℚ)*f j i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hsq : (∑ i, (u i : ℚ) * f j i)^2 ≤ ∑ i, ∑ l, (u i : ℚ) * u l * h j i l := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh j i l) (by positivity)
  rw [mul_left_comm (2 * (r : ℚ))]
  apply mul_le_mul_of_nonneg_left _ (hw j)
  nlinarith only [hsq, sq_nonneg ((r : ℚ) - ∑ i, (u i : ℚ) * f j i)]


end Sw48
namespace Sw48

theorem uniq48 {I : Type} [Fintype I] (u v : I → ℕ) (pole : (I → ℕ) → ℤ)
    (hu : pole (u+u) = (∑ i, (((u+u) i : ℕ) : ℤ)^2) - 1)
    (hv : pole (v+v) = (∑ i, (((v+v) i : ℕ) : ℤ)^2) - 1)
    (huv : pole (u+v) = (∑ i, (((u+v) i : ℕ) : ℤ)^2) - 1)
    (h1 : pole (u+u) = pole (u+v)) (h2 : pole (v+v) = pole (u+v)) :
    u = v := by
  have hzero : 2 * ∑ i, ((u i : ℤ) - v i)^2 = 0 := by
    calc
      _ = (∑ i, (((u+u) i : ℕ) : ℤ)^2) + (∑ i, (((v+v) i : ℕ) : ℤ)^2) -
          2 * (∑ i, (((u+v) i : ℕ) : ℤ)^2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.add_apply, Nat.cast_add]
        ring
      _ = 0 := by omega
  have hz : (∑ i, ((u i : ℤ) - v i)^2) = 0 := by omega
  funext i
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ((u j : ℤ) - v j))).mp
    hz i (Finset.mem_univ i)
  exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp he)


end Sw48

theorem Conjectures.LanglandsBridges.SwanBoundedWeilMatrixDetermination : (by
  classical
  exact
    ∀ (X Z I J : Type) [Fintype Z] [Fintype I] [Fintype J]
      (g N : ℕ) (deg : X → ℕ) (dz D : Z → ℕ)
      (dim : I → ℕ) (eigen : X → I → ℂ → ℕ)
      (fixed : Z → J → I → ℕ) (hom : Z → J → I → I → ℕ)
      (wt : Z → J → ℚ) (pole : (I → ℕ) → ℤ),
      0 < N →
      (∀ z, 0 < D z) →
      (∀ z j, 0 ≤ wt z j) →
      (∀ z j i, fixed z j i ≤ dim i) →
      (∀ z j i l, fixed z j i * fixed z j l ≤ hom z j i l) →
      let rank := fun u : I → ℕ => ∑ i, u i * dim i
      let mult := fun (u : I → ℕ) (v : X) (a : ℂ) => ∑ i, u i * eigen v i a
      let sw := fun (u : I → ℕ) (z : Z) =>
        ∑ j, wt z j * ((rank u : ℚ) - ∑ i, (u i : ℚ) * fixed z j i)
      let adj := fun (u : I → ℕ) (z : Z) =>
        ∑ j, wt z j * ((rank u : ℚ) ^ 2 -
          ∑ i, ∑ l, (u i : ℚ) * u l * hom z j i l)
      let agree := fun (a b : I → ℕ) (c : ℕ) =>
        ∀ v : X, (deg v ≤ c → ∀ x : ℂ, mult a v x = mult b v x)
      let size := fun d : Z → ℕ => ∑ z, dz z * d z
      (∀ a : I → ℕ, (2 ≤ rank a →
        pole a = (∑ i, (a i : ℤ) ^ 2) - 1)) →
      (∀ (a b : I → ℕ) (B : Z → ℕ) (r : ℕ),
        (2 ≤ r → rank a = r → rank b = r →
          (∀ z, 0 < B z ∧ adj a z ≤ B z ∧ adj b z ≤ B z) →
          agree a b ((r ^ 2 - 1) * (2 * g + 2 * size B + 3)) →
          pole a = pole b)) →
      ∀ u v : I → ℕ,
        (rank u = N → rank v = N →
        (∀ z, sw u z ≤ D z ∧ sw v z ≤ D z) →
        agree u v ((4 * N ^ 2 - 1) * (2 * g + 16 * N * size D + 3)) →
        u = v)) := by
  intro X Z I J _ _ _ g N deg dz D dim eigen fixed hom wt pole hN hD hw _ hh
  intro rank mult sw adj agree size hp htest u v hu hv hsw hag
  let B := fun z => 8 * N * D z
  have hsz : size B = 8 * N * size D := by
    unfold size B
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have ra (a b : I → ℕ) : rank (a+b) = rank a + rank b := by
    simp [rank, add_mul, Finset.sum_add_distrib]
  have ma (a b : I → ℕ) (x : X) (y : ℂ) : mult (a+b) x y = mult a x y + mult b x y := by
    simp [mult, add_mul, Finset.sum_add_distrib]
  have sa (a b : I → ℕ) (z : Z) : sw (a+b) z = sw a z + sw b z := by
    unfold sw
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [ra, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    ring
  have high (a b : I → ℕ) (ha : rank a = N) (hb : rank b = N) (z : Z)
      (h1 : sw a z ≤ D z) (h2 : sw b z ≤ D z) : adj (a+b) z ≤ B z := by
    refine (Sw48.adj48 (a+b) (wt z) (fixed z) (hom z) (hw z) (hh z) (rank (a+b))).trans ?_
    change 2 * (rank (a+b) : ℚ) * sw (a+b) z ≤ _
    rw [sa, ra, ha, hb]
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : (0:ℚ) ≤ 2 * (↑(N+N : ℕ) : ℚ))).trans ?_
    unfold B
    push_cast
    exact le_of_eq (by ring)
  have ru : rank (u+u) = 2*N := by rw [ra,hu,two_mul]
  have rv : rank (v+v) = 2*N := by rw [ra,hv,two_mul]
  have ruv : rank (u+v) = 2*N := by rw [ra,hu,hv,two_mul]
  have hpos : ∀ z, 0 < B z := fun z => Nat.mul_pos (by omega) (hD z)
  have hcut : ((2*N)^2 - 1) * (2*g + 2*size B + 3) =
      (4*N^2 - 1) * (2*g + 16*N*size D + 3) := by
    rw [hsz, show (2*N)^2 = 4*N^2 by ring,show 2*(8*N*size D) = 16*N*size D by ring]
  refine Sw48.uniq48 u v pole (hp _ (by omega)) (hp _ (by omega)) (hp _ (by omega)) ?_ ?_
  · apply htest _ _ B (2*N) (by omega) ru ruv
    · exact fun z => ⟨hpos z, high u u hu hu z (hsw z).1 (hsw z).1, high u v hu hv z (hsw z).1 (hsw z).2⟩
    rw [hcut]
    intro x hx a
    rw [ma, ma, hag x hx a]
  · apply htest _ _ B (2*N) (by omega) rv ruv
    · exact fun z => ⟨hpos z, high v v hv hv z (hsw z).2 (hsw z).2, high u v hu hv z (hsw z).1 (hsw z).2⟩
    rw [hcut]
    intro x hx a
    rw [ma, ma, hag x hx a]
