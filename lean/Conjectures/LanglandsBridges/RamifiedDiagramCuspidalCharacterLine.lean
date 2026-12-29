import Mathlib

namespace RamifiedSeat

theorem good {k F I J : Type*} [Field k] [Fintype k] [Field F] [Algebra k F]
    [Fintype I] [Fintype J] (line : I → J → F)
    (hc : Fintype.card I < Fintype.card k) (hl : ∀ i, line i ≠ 0) :
    ∃ a : J → k, ∀ i, ∑ j, algebraMap k F (a j) * line i j ≠ 0 := by
  classical
  let val (i : I) (a : J → k) := ∑ j, algebraMap k F (a j) * line i j
  have coord (i : I) : ∃ j, line i j ≠ 0 := by
    by_contra! hz
    exact hl i (funext hz)
  choose j hj using coord
  let addAt (i : I) (t : k) : J → k := fun l => if l = j i then t else 0
  have shift (i : I) (a : J → k) (t : k) (h : val i a = 0) :
      val i (a + addAt i t) = algebraMap k F t * line i (j i) := by
    unfold val at *
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, h, zero_add]
    rw [Finset.sum_eq_single (j i)]
    · simp [addAt]
    · intro l _ hn
      simp [addAt, hn]
    · simp
  by_contra! hn
  choose idx hidx using hn
  let pack (p : (J → k) × k) : I × (J → k) :=
    (idx p.1, p.1 + addAt (idx p.1) p.2)
  have hinj : Function.Injective pack := by
    rintro ⟨a,t⟩ ⟨b,s⟩ he
    obtain ⟨hi,hab⟩ := Prod.mk.inj he
    change idx a = idx b at hi
    change a + addAt (idx a) t = b + addAt (idx b) s at hab
    rw [hi] at hab
    have ha : val (idx b) a = 0 := hi ▸ hidx a
    have eqv := congrArg (val (idx b)) hab
    rw [shift _ _ _ ha, shift _ _ _ (hidx b)] at eqv
    have ht : t = s := (algebraMap k F).injective (mul_right_cancel₀ (hj _) eqv)
    subst t
    exact Prod.ext (add_right_cancel hab) rfl
  have bound := Fintype.card_le_of_injective pack hinj
  rw [Fintype.card_prod, Fintype.card_prod, Nat.mul_comm (Fintype.card I)] at bound
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left hc Fintype.card_pos)) bound

end RamifiedSeat

namespace RamifiedSeat

theorem detect {k F J : Type*} [Field k] [Field F] [Algebra k F] [Fintype J]
    (a : J → k) (l : J → F) (B : Submodule k (J → k)) (psi : k → ℂ)
    (hpsi : ∃ c, psi c ≠ 1) (ha : ∑ j, algebraMap k F (a j) * l j ≠ 0)
    (hl : l ∈ Submodule.span F ((fun (v : J → k) (j : J) => algebraMap k F (v j)) ''
      (B : Set (J → k)))) : ∃ v ∈ B, psi (∑ j, a j * v j) ≠ 1 := by
  obtain ⟨c, hc⟩ := hpsi
  have hex : ∃ v ∈ B, (∑ j, a j * v j) ≠ 0 := by
    by_contra! h
    apply ha
    clear ha
    induction hl using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      simpa only [map_sum, map_mul, map_zero] using congrArg (algebraMap k F) (h v hv)
    | zero => simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul r x _ hx =>
      calc
        _ = r * ∑ j, algebraMap k F (a j) * x j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          exact mul_left_comm _ _ _
        _ = 0 := by rw [hx, mul_zero]
  obtain ⟨v, hv, hn⟩ := hex
  let r := c / ∑ j, a j * v j
  refine ⟨r • v, B.smul_mem r hv, ?_⟩
  have hs : (∑ j, a j * (r • v) j) = c := by
    calc
      _ = r * ∑ j, a j * v j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact mul_left_comm _ _ _
      _ = c := div_mul_cancel₀ c hn
  rw [hs]
  exact hc

end RamifiedSeat

theorem Conjectures.LanglandsBridges.RamifiedDiagramCuspidalCharacterLine : (by
  classical
  exact
    ∀ (k F I J K Y D : Type*) [Field k] [Fintype k] [Field F] [Algebra k F]
      [Fintype I] [Fintype J] [Group K] [MulAction K Y]
      (line : I → J → F) (psi : k → ℂ) (lev : K → J → k)
      (o : Y) (side : Y → I → ℚ) (root : D → I → ℚ) (marks : I → ℕ)
      (globV : Y → Submodule k (J → k)) (localV : D → Submodule k (J → k))
      (ct : D → (Y → ℂ) → ℂ),
      let phi := fun (a v : J → k) => ∑ j, a j * v j
      let liftV := fun (v : J → k) (j : J) => algebraMap k F (v j)
      let good := fun a : J → k =>
        ∀ i, ∑ j, liftV a j * line i j ≠ 0
      let hits := fun (B : Submodule k (J → k)) (i : I) =>
        line i ∈ Submodule.span F (liftV '' (B : Set (J → k)))
      let fixed := fun f : Y → ℂ =>
        ∀ h, (lev h = 0 → ∀ y, f (h • y) = f y)
      let cell := Set.range fun h : K => h • o
      Fintype.card I < Fintype.card k → (∀ i, line i ≠ 0) →
      psi 0 = 1 → (∀ a, psi a ≠ 0) → (∀ a b, psi (a+b) = psi a * psi b) →
      (∃ a, psi a ≠ 1) →
      lev 1 = 0 → (∀ g h, lev (g*h) = lev g + lev h) →
      (∀ y i, side y i ≠ 0) → (∀ y, ((∀ i, 0 < side y i) → y ∈ cell)) →
      (∀ y i, (side y i < 0 → hits (globV y) i)) →
      (∀ y v, (v ∈ globV y → ∃ h, h • y = y ∧ lev h = v)) →
      (∀ i, 0 < marks i) →
      (∀ d, (∑ i, (marks i : ℚ) * root d i) = 0 ∧ ∃ i, root d i ≠ 0) →
      (∀ d i, (0 < root d i → hits (localV d) i)) →
      (∀ d v, (v ∈ localV d → ∃ h, lev h = v ∧
        ∀ f, (fixed f → ct d (fun y => f (h • y)) = ct d f))) →
      (∀ d (c : ℂ) f, ct d (c • f) = c * ct d f) →
      (∃ a, good a) ∧
      (∀ a, (good a → ∀ f : Y → ℂ,
        ((∀ h, f (h • o) = psi (phi a (lev h))) →
          (∀ y, (y ∉ cell → f y = 0)) →
          let invf := fun y => (f y)⁻¹
          let typ := fun b : Y → ℂ =>
            ∀ h y, b (h • y) = (psi (phi a (lev h)))⁻¹ * b y
          invf o = 1 ∧ typ invf ∧ (∀ b, (typ b ↔ ∃ c : ℂ, b = c • invf)) ∧
          ∀ b, (typ b → ∀ d, ct d b = 0))))) := by
  classical
  intro k F I J K Y D _ _ _ _ _ _ _ _ line psi lev o side root marks globV localV ct
    phi liftV good hits fixed cell hc hl h0 _ hadd hn h1 hmul hside hcell hg hstab
    hm hr hloc htrans hct
  refine ⟨RamifiedSeat.good (k := k) line hc hl, ?_⟩
  intro a ha f hf hout invf typ
  have det (B : Submodule k (J → k)) (i : I) (hi : hits B i) :
      ∃ v ∈ B, psi (phi a v) ≠ 1 :=
    RamifiedSeat.detect a (line i) B psi hn (ha i) hi
  have hz : psi (phi a 0) = 1 := by simp [phi, h0]
  have ho : invf o = 1 := by
    have h := hf 1
    rw [one_smul, h1, hz] at h
    exact inv_eq_one.mpr h
  have hinv : typ invf := by
    intro h y
    by_cases hy : y ∈ cell
    · obtain ⟨g, rfl⟩ := hy
      have hp : phi a (lev (h * g)) = phi a (lev h) + phi a (lev g) := by
        simp [phi, hmul, mul_add, Finset.sum_add_distrib]
      change (f (h • (g • o)))⁻¹ = _ * (f (g • o))⁻¹
      rw [← mul_smul, hf, hp, hadd, hf, mul_inv]
    · have hy' : h • y ∉ cell := by
        rintro ⟨g, hg'⟩
        change g • o = h • y at hg'
        exact hy ⟨h⁻¹ * g, by change (h⁻¹ * g) • o = y; rw [mul_smul, hg', inv_smul_smul]⟩
      simp [invf, hout y hy, hout _ hy']
  refine ⟨ho, hinv, ?_, ?_⟩
  · intro b
    constructor
    · intro hb
      refine ⟨b o, ?_⟩
      funext y
      by_cases hy : y ∈ cell
      · obtain ⟨g,rfl⟩ := hy
        change b (g • o) = b o * invf (g • o)
        rw [hb, hinv, ho, mul_one, mul_comm]
      · have hnside : ¬ ∀ i, 0 < side y i := fun h => hy (hcell y h)
        obtain ⟨i, hneg⟩ := not_forall.mp hnside
        obtain ⟨v,hv,hp⟩ := det _ i (hg y i (lt_of_le_of_ne (le_of_not_gt hneg) (hside y i)))
        obtain ⟨h,hyh,hh⟩ := hstab y v hv
        have hby : b y = 0 := by
          by_contra hne
          have hh' := hb h y
          rw [hyh, hh] at hh'
          exact (inv_ne_one.mpr hp) ((mul_eq_right₀ hne).mp hh'.symm)
        change b y = b o * (f y)⁻¹
        rw [hby, hout y hy, inv_zero, mul_zero]
    · rintro ⟨c, rfl⟩ h y
      change c * invf (h • y) = _ * (c * invf y)
      rw [hinv, mul_left_comm]
  · intro b hb d
    have hfix : fixed b := by
      intro h hh y
      rw [hb, hh, hz, inv_one, one_mul]
    obtain ⟨hs,i,hi⟩ := hr d
    have hp : ∃ j, 0 < root d j := by
      by_contra! hh
      have hnneg (j : I) (_ : j ∈ Finset.univ) : (marks j : ℚ) * root d j ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (hh j)
      have hm0 : (marks i : ℚ) ≠ 0 := by exact_mod_cast (hm i).ne'
      exact (mul_ne_zero hm0 hi) ((Finset.sum_eq_zero_iff_of_nonpos hnneg).mp hs i
        (Finset.mem_univ _))
    obtain ⟨j,hj⟩ := hp
    obtain ⟨v,hv,hp⟩ := det _ j (hloc d j hj)
    obtain ⟨h,hh,hu⟩ := htrans d v hv
    have hy : (fun y => b (h • y)) = (psi (phi a v))⁻¹ • b := by
      funext y
      rw [hb,hh]
      rfl
    have he := hu b hfix
    rw [hy,hct] at he
    by_contra hne
    exact (inv_ne_one.mpr hp) ((mul_eq_right₀ hne).mp he)
