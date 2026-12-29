import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Common
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Lattice
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.BruhatDefs

noncomputable section
open scoped Classical
namespace EIC

theorem ht_e (i : I) : ht (e i) = 1 := by
  simp [ht, e]

theorem wt_e (κ : I → ℕ) (i : I) : wt κ (e i) = (κ i : ℤ) := by
  simp [wt, e, ite_mul]

theorem rt_refl {a b : L} (ha : Rt a) (hb : Rt b) : Rt (EIC.refl a b) := by
  change D a a = 1 at ha
  change D b b = 1 at hb
  simp only [Rt, EIC.refl, D_sub_left, D_sub_right, D_smul_left, D_smul_right, ip, ha, hb]
  ring

private theorem cross_nonpos {p n : L} (hp : ∀ i, 0 ≤ p i) (hn : ∀ i, 0 ≤ n i)
    (hz : ∀ i, p i * n i = 0) : D p n ≤ 0 := by
  unfold D
  rw [Finset.sum_eq_zero (fun i _ => hz i)]
  simp only [sub_eq_add_neg]
  repeat' first
    | exact le_rfl
    | exact neg_nonpos.mpr (mul_nonneg (hp _) (hn _))
    | apply add_nonpos

private theorem rt_sign {a : L} (h : Rt a) : (∀ i, 0 ≤ a i) ∨ (∀ i, a i ≤ 0) := by
  let p : L := fun i => max (a i) 0
  let n : L := fun i => max (-a i) 0
  have hp (i : I) : 0 ≤ p i := le_max_right _ _
  have hn (i : I) : 0 ≤ n i := le_max_right _ _
  have ha : a = p - n := by
    funext i
    change a i = max (a i) 0 - max (-a i) 0
    omega
  by_cases h₁ : p = 0
  · right
    intro i
    rw [ha, h₁, zero_sub, Pi.neg_apply]
    exact neg_nonpos.mpr (hn i)
  by_cases h₂ : n = 0
  · left
    intro i
    rw [ha, h₂, sub_zero]
    exact hp i
  have hz (i : I) : p i * n i = 0 := by
    rcases le_total (a i) 0 with hi | hi
    · simp [p, max_eq_right hi]
    · simp [n, max_eq_right (neg_nonpos.mpr hi)]
  have hpn := cross_nonpos hp hn hz
  have hnp := cross_nonpos hn hp (fun i => (mul_comm _ _).trans (hz i))
  have hpp := norm_pos p h₁
  have hnn := norm_pos n h₂
  change D a a = 1 at h
  rw [ha, D_sub_left, D_sub_right, D_sub_right] at h
  omega

theorem rt_pos {a : L} (h : Rt a) (hp : 0 < ht a) (i : I) : 0 ≤ a i := by
  rcases rt_sign h with hx | hx
  · exact hx i
  · exact False.elim (hp.not_ge (Finset.sum_nonpos (fun j _ => hx j)))

theorem rt_neg_coord {a : L} (h : Rt a) (hn : ht a < 0) (i : I) : a i ≤ 0 := by
  rcases rt_sign h with hx | hx
  · exact False.elim (hn.not_ge (Finset.sum_nonneg (fun j _ => hx j)))
  · exact hx i

private theorem root_ht_ne {a : L} (h : Rt a) : ht a ≠ 0 := by
  intro hz
  apply rt_ne_zero h
  funext i
  unfold ht at hz
  rcases rt_sign h with hx | hx
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hx j)).mp hz i (Finset.mem_univ i)
  · exact (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hx j)).mp hz i (Finset.mem_univ i)

private theorem simple_refl_ht (i : I) (a : L) :
    ht (EIC.refl (e i) a) = ht a - ip (e i) a := by
  rw [EIC.refl, sub_eq_add_neg, ht_add, ht_neg, ht_smul, ht_e, mul_one, sub_eq_add_neg]

private theorem simple_sum_ip (a b : L) : ∑ i, a i * ip (e i) b = ip a b := by
  let f : L →+ ℤ := ⟨⟨fun x => ip x b, ip_zero_left b⟩, fun x y => ip_add_left x y b⟩
  have ha : ∑ i, a i • e i = a := by
    funext j
    simp [Finset.sum_apply, e, mul_ite]
  calc
    ∑ i, a i * ip (e i) b = ∑ i, f (a i • e i) :=
      Finset.sum_congr rfl fun i _ => (ip_smul_left (a i) (e i) b).symm
    _ = f (∑ i, a i • e i) := (map_sum f _ _).symm
    _ = ip a b := by rw [ha]; rfl

theorem bruhatRoots : BruhatRoots where
  simple := rt_e
  neg _ h := rt_neg h
  ht_ne _ h := root_ht_ne h
  reflect i _ h := rt_refl (rt_e i) h
  stable i a h hn hne := by
    have he : a ≠ e i := by
      intro he
      rw [he, ht_e] at hn
      omega
    have hb := (ip_bound (rt_e i) h he hne).1
    have hz := root_ht_ne (rt_refl (rt_e i) h)
    rw [simple_refl_ht] at hz ⊢
    omega
  descend a h hp := by
    by_contra! hn
    have hs : ∑ i, a i * ip (e i) a ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (rt_pos h hp i) ?_
      have hi := hn i
      rw [simple_refl_ht] at hi
      omega
    rw [simple_sum_ip, ip_self h] at hs
    omega

end EIC
