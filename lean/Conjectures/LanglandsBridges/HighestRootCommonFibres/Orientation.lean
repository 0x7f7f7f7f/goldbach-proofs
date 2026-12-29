import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Weyl
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.FiniteRoots
import Conjectures.LanglandsBridges.HighestRootCommonFibres.Roots

/- The Weyl group and lattice identities come from E8IntegralCartanObstruction
   by blhqqqqq (Goldbach Proofs, Apache-2.0). -/
noncomputable section
open scoped Classical
namespace HRC
open EIC

theorem theta_ip (b : L) : ip theta b = b 7 := by
  simp [ip, D, theta, Fin.sum_univ_succ]
  ring

theorem theta_negative {b : L} (hb : Rt b) (h : ht b < 0) : ip theta b ≤ 0 := by
  rw [theta_ip]
  exact rt_neg_coord hb h 7

namespace Orientation

theorem weyl_ip (l : List I) (a b : L) : ip (weyl l a) (weyl l b) = ip a b := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [weyl_cons, weyl_cons, ← ih]
    simp only [EIC.refl, ip_sub_left, ip_sub_right, ip_smul_left, ip_smul_right,
      ip_self (rt_e i), ip_comm (weyl l a) (e i)]
    ring

private theorem basis_sum (v : L) : (∑ i : I, v i • e i) = v := by
  funext j
  simp [Finset.sum_apply, e, mul_ite]

/-- An orbit is finite because a Weyl word is determined by the images
    of the eight simple roots, each of which is again a root. -/
private theorem orbit_finite (v : L) : (Set.range fun l : List I => weyl l v).Finite := by
  let eval : (I → Root) → L := fun f => ∑ i : I, v i • (f i).val
  refine (Set.finite_range eval).subset ?_
  rintro _ ⟨l, rfl⟩
  let w : L →+ L := AddMonoidHom.mk' (weyl l) (weyl_add l)
  refine ⟨fun i => ⟨weyl l (e i), weyl_rt l (rt_e i)⟩, ?_⟩
  change (∑ i : I, v i • w (e i)) = w v
  conv_rhs => rw [← basis_sum v, map_sum]
  simp only [map_zsmul]

private theorem dominant (v : L) :
    ∃ l : List I, ∀ i : I, 0 ≤ ip (e i) (weyl l v) := by
  let S := Set.range fun l : List I => weyl l v
  have hs : S.Finite := orbit_finite v
  obtain ⟨u, hu, hmax⟩ := S.exists_max_image ht hs ⟨v, [], rfl⟩
  obtain ⟨l, rfl⟩ := hu
  refine ⟨l, fun i => ?_⟩
  have hm : ht (weyl (i :: l) v) ≤ ht (weyl l v) := hmax _ ⟨i :: l, rfl⟩
  rw [weyl_cons, EIC.refl, sub_eq_add_neg, ht_add, ht_neg, ht_smul, ht_e, mul_one] at hm
  omega

private theorem chamber_pair {u b : L} (hu : ∀ i, 0 ≤ ip (e i) u) (hb : Rt b) (h : ht b < 0) :
    ip u b ≤ 0 := by
  let f : L →+ ℤ := AddMonoidHom.mk' (fun x => ip x u) (fun x y => ip_add_left x y u)
  rw [ip_comm]
  change f b ≤ 0
  rw [← basis_sum b, map_sum]
  refine Finset.sum_nonpos fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul, Int.cast_id]
  exact mul_nonpos_of_nonpos_of_nonneg (rt_neg_coord hb h i) (hu i)

end Orientation

/-- Choose a negative chamber contained in the nonpositive half-space of v. -/
theorem orient (v : L) : ∃ l : List I, ∀ b, Rt b → ht (weyl l b) < 0 → ip v b ≤ 0 := by
  obtain ⟨l, hl⟩ := Orientation.dominant v
  refine ⟨l, fun b hb h => ?_⟩
  rw [← Orientation.weyl_ip l v b]
  exact Orientation.chamber_pair hl (weyl_rt l hb) h

end HRC
end
