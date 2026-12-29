import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Common
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Basic
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EicLattice

noncomputable section
open scoped Classical
namespace ECO

variable {n : ℕ} {a : Fin n → Vec 8} {u v : Vec 8}

theorem len_eight (i : Fin 8) : len 5 i = 1 := by simp [len]

theorem e_eight (i : Fin 8) : e i = EIC.e i := rfl

set_option maxHeartbeats 2000000 in
theorem B_eight (x y : Vec 8) : B 5 x y = EIC.D x y := by
  norm_num [B, EIC.D, len_eight, edge, Fin.sum_univ_succ]
  ring

theorem mem_eight (ha : Good 5 a) (v : Vec 8) :
    v ∈ Set.range a ↔ (∀ i, 0 ≤ v i) ∧ EIC.Rt v := by
  rw [ha.2 v, B_eight]
  simp [EIC.Rt]

theorem rt_eight (ha : Good 5 a) (i : Fin n) : EIC.Rt (a i) :=
  ((mem_eight ha _).mp ⟨i, rfl⟩).2

theorem root_eight (ha : Good 5 a) (t : Bool × Fin n) : EIC.Rt (root a (.inr t)) := by
  rcases t with ⟨_ | _, i⟩
  · exact EIC.rt_neg (rt_eight ha i)
  · exact rt_eight ha i

private theorem cross_eight (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hz : ∀ i, u i * v i = 0) : EIC.D u v ≤ 0 := by
  unfold EIC.D
  rw [Finset.sum_eq_zero (fun i _ => hz i)]
  simp only [sub_eq_add_neg]
  repeat' first
    | exact le_rfl
    | exact neg_nonpos.mpr (mul_nonneg (hu _) (hv _))
    | apply add_nonpos

private theorem coord_sign_eight (hv : EIC.Rt v) :
    (∀ i, 0 ≤ v i) ∨ (∀ i, 0 ≤ (-v) i) := by
  let x : Vec 8 := fun i => max (v i) 0
  let y : Vec 8 := fun i => max (-v i) 0
  have hx (i : Fin 8) : 0 ≤ x i := le_max_right _ _
  have hy (i : Fin 8) : 0 ≤ y i := le_max_right _ _
  have he : v = x - y := by
    funext i
    change v i = max (v i) 0 - max (-v i) 0
    omega
  by_cases h : x = 0
  · right
    rw [he, h, zero_sub, neg_neg]
    exact hy
  by_cases h' : y = 0
  · left
    rw [he, h', sub_zero]
    exact hx
  have hz (i : Fin 8) : x i * y i = 0 := by
    rcases le_total (v i) 0 with hi | hi
    · simp [x, max_eq_right hi]
    · simp [y, max_eq_right (neg_nonpos.mpr hi)]
  have hxy := cross_eight hx hy hz
  have hyx := cross_eight hy hx (fun i => (mul_comm _ _).trans (hz i))
  have hxx := EIC.norm_pos x h
  have hyy := EIC.norm_pos y h'
  rw [EIC.Rt, he, EIC.D_sub_left, EIC.D_sub_right, EIC.D_sub_right] at hv
  omega

theorem isRoot_eight (ha : Good 5 a) (v : Vec 8) : isRoot a v ↔ EIC.Rt v := by
  rw [isRoot, mem_eight ha, mem_eight ha]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact h
    · simpa only [neg_neg] using EIC.rt_neg h
  · intro h
    rcases coord_sign_eight h with hp | hn
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hn, EIC.rt_neg h⟩

private theorem norm_along_eight (hu : EIC.Rt u) (hv : EIC.Rt v) (d : ℤ) :
    EIC.D (v + d • u) (v + d • u) = 1 + d * (d + EIC.ip v u) := by
  simp only [EIC.D_add_left, EIC.D_add_right, EIC.D_smul_left, EIC.D_smul_right, hu, hv, EIC.ip]
  ring

theorem string_eight (ha : Good 5 a) (hu : EIC.Rt u) (hv : EIC.Rt v)
    (h : EIC.Rt (v + u)) :
    ((Finset.range 3).filter (fun m => isRoot a (v - (m + 1) • u))).card = 0 := by
  have hi := (EIC.rt_add_iff hv hu).mp h
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro m hm
  have hr := (isRoot_eight ha _).mp (Finset.mem_filter.mp hm).2
  rw [EIC.Rt, sub_eq_add_neg, ← natCast_zsmul, ← neg_smul, norm_along_eight hu hv] at hr
  have he : -((m + 1 : ℕ) : ℤ) * (-((m + 1 : ℕ) : ℤ) + EIC.ip v u) > 0 :=
    mul_pos_of_neg_of_neg (by omega) (by omega)
  omega

private theorem ip_lower_eight (hu : EIC.Rt u) (hv : EIC.Rt v) (hne : v ≠ -u) :
    -1 ≤ EIC.ip v u := by
  by_cases h : v = u
  · rw [h, EIC.ip_self hu]
    omega
  rw [EIC.ip_comm]
  exact (EIC.ip_bound hu hv h hne).1

theorem no_higher_eight (hu : EIC.Rt u) (hv : EIC.Rt v) (hne : v ≠ -u)
    {d : ℕ} (hd : 2 ≤ d) : ¬ EIC.Rt (v + d • u) := by
  have hi := ip_lower_eight hu hv hne
  have hp : (0 : ℤ) < d * ((d : ℤ) + EIC.ip v u) := mul_pos (by omega) (by omega)
  rw [EIC.Rt, ← natCast_zsmul, norm_along_eight hu hv]
  omega

theorem no_zero_eight (hu : EIC.Rt u) (hv : EIC.Rt v) (hne : v ≠ -u)
    {d : ℕ} (hd : 1 ≤ d) : v + d • u ≠ 0 := by
  have hi := ip_lower_eight hu hv hne
  have hp : (0 : ℤ) ≤ d * ((d : ℤ) + EIC.ip v u) := mul_nonneg (by omega) (by omega)
  intro he
  have h := norm_along_eight hu hv d
  rw [natCast_zsmul, he, EIC.D_zero_left] at h
  omega

theorem gen_inr_eight (S : Type) [CommRing S] (ha : Good 5 a) (i : Fin n)
    (l : Slot 8 n) (t : Bool × Fin n) (hne : root a (.inr t) ≠ -a i) :
    gen a S 5 i l (.inr t) = if root a l = root a (.inr t) + a i then
      EIC.sign S (a i) (root a (.inr t)) else 0 := by
  simp only [gen, Matrix.of_apply, ite_eq_right hne, one_smul]
  by_cases he : root a l = root a (.inr t) + a i
  · have hrt : EIC.Rt (root a (.inr t) + a i) := by
      rcases l with b | t'
      · have hz := no_zero_eight (rt_eight ha i) (root_eight ha t) hne (d := 1) le_rfl
        rw [one_smul] at hz
        exact (hz (he.symm.trans (root_cart a b))).elim
      · rw [← he]
        exact root_eight ha t'
    rw [ite_eq_left he, ite_eq_left he, string_eight ha (rt_eight ha i) (root_eight ha t) hrt]
    simp [B_eight, EIC.sign]
  · rw [ite_eq_right he, ite_eq_right he]

end ECO
