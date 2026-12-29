import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.Defs

noncomputable section
open scoped Classical
open ACG EIC
namespace AQ.Weyl

/-!
Reduction of extremal vectors by the elementary root groups.
The integral lattice operations, elementary transformations and extremal identities
come from AdjointCyclicCartanGrowth by blhqqqqq in Goldbach Proofs,
commit 30cb9dbf11cc8538702d3a4ceb47b34fe27e4885 (Apache 2.0).
-/

variable {K : Type} [Field K] {a b c d : L} {g : Op K}

structure Aut (g : Op K) : Prop where
  bij : Function.Bijective g
  br : ∀ u v : Space K, g (ad u v) = ad (g u) (g v)

theorem Aut.cone (hg : Aut g) {u : Space K} (hu : u ∈ Cone K) : g u ∈ Cone K := by
  refine ⟨fun h => hu.1 (hg.bij.1 (h.trans (map_zero g).symm)), ?_⟩
  intro v
  obtain ⟨w, rfl⟩ := hg.bij.2 v
  obtain ⟨t, ht⟩ := hu.2 w
  exact ⟨t, by rw [← hg.br, ← hg.br, ht, map_smul]⟩

theorem Aut.mul (hg : Aut g) {h : Op K} (hh : Aut h) : Aut (g * h) := by
  refine ⟨hg.bij.comp hh.bij, fun u v => ?_⟩
  change g (h (ad u v)) = ad (g (h u)) (g (h v))
  rw [hh.br, hg.br]

theorem x_cancel (ha : Rt a) (t : K) (v : Space K) : x a (-t) (x a t v) = v := by
  rw [← mul_apply_eq_comp, x_add a ha, neg_add_cancel, x_zero, one_apply_eq_self]

theorem aut_x [CharZero K] (ha : Rt a) (t : K) : Aut (x a t) := by
  refine ⟨⟨(show Function.LeftInverse (x a (-t)) (x a t) from x_cancel ha t).injective,
    fun v => ⟨x a (-t) v, by simpa only [neg_neg] using x_cancel ha (-t) v⟩⟩, ?_⟩
  exact fun u v => LinearMap.congr_fun (x_ad_of_unit two_ne_zero.isUnit ha t u) v

theorem ip_le_two (ha : Rt a) (hb : Rt b) : ip a b ≤ 2 := by
  by_cases h : b = a
  · rw [h, ip_self ha]
  by_cases hn : b = -a
  · rw [hn, ip_neg_right, ip_self ha]; omega
  have := (ip_bound ha hb h hn).2
  omega

theorem ip_lt_two (ha : Rt a) (hb : Rt b) (h : b ≠ a) : ip a b ≤ 1 := by
  by_cases hn : b = -a
  · rw [hn, ip_neg_right, ip_self ha]; omega
  exact (ip_bound ha hb h hn).2

theorem rt_not_zero : ¬Rt 0 := by simp [Rt, D_zero_left]

theorem ip_one_ne (hb : Rt b) (h : ip b d = 1) : d ≠ b := by
  rintro rfl
  rw [ip_self hb] at h
  omega

theorem coord_x (ha : Rt a) (v : Space K) (t : K) (h : a ≠ c) :
    coord (x c t v) a = coord v a + t * (sign K c (a - c) * coord v (a - c)) := by
  rw [x_apply, coord_add, coord_add, coord_smul, coord_smul, coord_smul,
    coord_rootOp _ _ ha, coord_rv _ _ ha, ite_eq_right h, ite_eq_right h]
  ring

theorem coord_x_same (ha : Rt a) (v : Space K) (t : K) (h : a ≠ c) (h' : ¬ Rt (a - c)) :
    coord (x c t v) a = coord v a := by
  rw [coord_x ha v t h, coord_not _ h', mul_zero, mul_zero, add_zero]

theorem coord_x_top (hb : Rt b) (hc : Rt c) (hp : ip b c < 0) (v : Space K) (t : K) :
    coord (x c t v) b = coord v b := by
  refine coord_x_same hb v t (fun e => ?_) ?_
  · rw [← e, ip_self hb] at hp; omega
  · rw [rt_sub_iff hb hc]; omega

theorem coord_x_next (hb : Rt b) (_hc : Rt c) (hd : Rt d) (hp : ip b c < 0)
    (he : ip b d = 1) (hn : d - c ≠ b) (v : Space K) (t : K) :
    coord (x c t v) d = coord v d := by
  apply coord_x_same hd _ _ (fun e => by rw [e] at he; omega)
  intro hs
  have := ip_lt_two hb hs hn
  rw [ip_sub_right] at this
  omega

theorem coord_tor (v : Space K) (hd : Rt d) :
    coord (ad (cor K b) v) d = (ip d b : K) * coord v d := by
  rw [show cor K b = cart (cor K b).1 by rfl, ad_cart, coord_rt _ hd, coord_rt _ hd,
    ← charge_cor K d b]
  rfl

theorem coord_ortho [CharZero K] {v : Space K} (hd : Rt d)
    (hv : ad (cor K b) v = 0) (hne : coord v d ≠ 0) : ip d b = 0 := by
  have h := coord_tor (b := b) v hd
  rw [hv, coord_zero, eq_comm, mul_eq_zero] at h
  exact Int.cast_injective (α := K) ((h.resolve_right hne).trans Int.cast_zero.symm)

theorem x_cor (_hc : Rt c) (hip : ip c b = 0) (t : K) : x c t (cor K b) = cor K b := by
  rw [x_apply, rootOp_cor, hip]
  simp [cor]


theorem x_rv_opp (hb : Rt b) (hc : Rt c) (hip : ip b c < 0) (t : K) :
    x c t (rv K (-b)) = rv K (-b) := by
  have hn : -b ≠ -c := by
    intro h
    rw [← neg_inj.mp h, ip_self hb] at hip
    omega
  have hs : ¬ Rt (c + -b) := by
    rw [rt_add_iff hc (rt_neg hb), ip_neg_right, ip_comm]
    omega
  rw [x_apply, rootOp_rv K hc (rt_neg hb), coord_rv K _ (rt_neg hc),
    ite_eq_right hn, ite_eq_right hs, ite_eq_right (Ne.symm hn)]
  simp

theorem charge_x_opp (v : Space K) (hb : Rt b) (t : K) :
    charge b (x (-b) t v).1 = charge b v.1 + t * (coord v b * 2) := by
  have hu : (rootOp K (-b) v).1 = coord v b • (cor K b).1 := by
    funext i
    change -(coord v (- -b) * ↑((-b) i)) = coord v b * ↑(b i)
    rw [neg_neg, Pi.neg_apply, Int.cast_neg, mul_neg, neg_neg]
  rw [x_apply, Prod.fst_add, Prod.fst_add, Prod.smul_fst, hu, Prod.smul_fst, Prod.smul_fst]
  simp only [rv, smul_zero, add_zero, charge_add, charge_smul, charge_cor,
    ip_self hb, Int.cast_ofNat]

theorem cor_eigen [CharZero K] (hb : Rt b) {v : Space K}
    (hv : ad (cor K b) v = (2 : K) • v) : v = coord v b • rv K b := by
  apply space_ext
  · intro i
    rw [show cor K b = cart (cor K b).1 from rfl, ad_cart] at hv
    have h := congrArg (fun z => z.1 i) hv
    change 0 = (2 : K) * v.1 i at h
    change v.1 i = coord v b * 0
    rw [mul_zero]
    exact (mul_eq_zero.mp h.symm).resolve_left two_ne_zero
  · intro d hd
    rw [coord_smul, coord_rv K _ hd]
    by_cases e : d = b
    · rw [ite_eq_left e, mul_one, e]
    rw [ite_eq_right e, mul_zero]
    have h := coord_tor (b := b) v hd
    rw [hv, coord_smul] at h
    have hn : (2 : K) - (ip d b : K) ≠ 0 := by
      rw [sub_ne_zero]
      have he := ip_lt_two hb hd e
      rw [ip_comm d b]
      exact_mod_cast (show (2 : ℤ) ≠ ip b d by omega)
    exact (mul_eq_zero.mp (by rw [sub_mul, h, sub_self] :
      ((2 : K) - (ip d b : K)) * coord v d = 0)).resolve_left hn

theorem extremal_top [CharZero K] (hb : Rt b) {v : Space K}
    (hv : v ∈ Cone K) (hz : coord v b ≠ 0)
    (h₁ : ∀ d, Rt d → ip b d = 1 → coord v d = 0)
    (h₀ : charge b v.1 = 0) : v = coord v b • rv K b := by
  have hop : rootOp K (-b) v = coord v b • cor K b := by
    apply space_ext
    · intro i
      change -(coord v (- -b) * ↑((-b) i)) = coord v b * ↑(b i)
      rw [neg_neg, Pi.neg_apply, Int.cast_neg, mul_neg, neg_neg]
    · intro d hd
      have h : coord v (d - -b) = 0 := by
        by_cases he : Rt (d - -b)
        · apply h₁ _ he
          have := (rt_sub_iff hd (rt_neg hb)).mp he
          rw [ip_neg_right, ip_comm] at this
          rw [ip_sub_right, ip_neg_right, ip_self hb]
          omega
        · exact coord_not _ he
      rw [coord_rootOp _ _ hd, charge_neg_left, h₀, h, coord_smul]
      simp [cor]
  have hh := extremal_rv_neg ⟨v,hv⟩ ⟨b,hb⟩
  change ad v (ad v (rv K (-b))) = ((2 : K) * v.2 ⟨b,hb⟩) • v at hh
  rw [ad_rv_right _ (rt_neg hb), hop, map_neg, map_smul, ad_skew v,
    smul_neg, neg_neg, ← coord_rt v hb, mul_comm, mul_smul] at hh
  exact cor_eigen hb (smul_right_injective _ hz hh)

variable [CharZero K]

/-- Eliminate the grade one coordinates, retaining any prescribed perpendicular
coroots. Only transformations in negative grades are needed. -/
theorem clear_next (hb : Rt b) (u : Space K) (S : Set L) (P : Op K → Prop)
    (hS : ∀ g, P g → ∀ r ∈ S, ad (cor K r) (g u) = 0)
    (hx : ∀ g, P g → ∀ c, Rt c → ip b c < 0 → (∀ r ∈ S, ip c r = 0) →
      ∀ t, P (x c t * g))
    (hg : P g) (hz : coord (g u) b ≠ 0) (s : Finset Root) :
    ∃ h, P h ∧ coord (h u) b ≠ 0 ∧
      ∀ d ∈ s, ip b d.val = 1 → coord (h u) d.val = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨g, hg, hz, by simp⟩
  | @insert d s hd ih =>
    obtain ⟨h, hh, ht, he⟩ := ih
    by_cases test : ip b d.val = 1 ∧ coord (h u) d.val ≠ 0
    · obtain ⟨hip, hdv⟩ := test
      let c := d.val - b
      have hc : Rt c := (rt_sub_iff d.property hb).mpr ((ip_comm _ _).trans hip)
      have hn : ip b c = -1 := by rw [show c = d.val - b from rfl, ip_sub_right, hip, ip_self hb]; omega
      have hcs (r : L) (hr : r ∈ S) : ip c r = 0 := by
        rw [show c = d.val - b from rfl, ip_sub_left, coord_ortho d.property (hS h hh r hr) hdv,
          coord_ortho hb (hS h hh r hr) ht, sub_zero]
      let t := -coord (h u) d.val / (sign K c b * coord (h u) b)
      have hn' : ip b c < 0 := by omega
      refine ⟨x c t * h, hx h hh c hc hn' hcs t, ?_, ?_⟩
      · rw [mul_apply_eq_comp, coord_x_top hb hc hn']
        exact ht
      · intro d' hd' hj
        rw [mul_apply_eq_comp]
        by_cases hde : d' = d
        · subst d'
          have j : d.val ≠ c := fun e => by rw [e] at hip; omega
          have k : d.val - c = b := sub_sub_cancel _ _
          rw [coord_x d.property _ _ j, k, show t = -coord (h u) d.val / (sign K c b * coord (h u) b) from rfl,
            div_mul_cancel₀ _ (mul_ne_zero (sign_ne_zero K c b) ht), add_neg_cancel]
        have hdn : d'.val - c ≠ b := by
          intro e
          apply hde
          apply Subtype.ext
          rw [sub_eq_iff_eq_add] at e
          exact e.trans (by rw [show c = d.val - b from rfl, add_comm, sub_add_cancel])
        rw [coord_x_next hb hc d'.property hn' hj hdn]
        exact he d' ((Finset.mem_insert.mp hd').resolve_left hde) hj
    · refine ⟨h, hh, ht, ?_⟩
      intro d' hd' hj
      rcases Finset.mem_insert.mp hd' with rfl | hr
      · exact Classical.byContradiction fun hne => test ⟨hj,hne⟩
      · exact he _ hr hj

theorem clear_root (hb : Rt b) (u : Space K) (S : Set L) (P : Op K → Prop)
    (hcone : ∀ h, P h → h u ∈ Cone K)
    (hS : ∀ h, P h → ∀ r ∈ S, ad (cor K r) (h u) = 0)
    (hx : ∀ h, P h → ∀ c, Rt c → ip b c < 0 → (∀ r ∈ S, ip c r = 0) →
      ∀ t, P (x c t * h))
    (hg : P g) (hz : coord (g u) b ≠ 0) :
    ∃ h, P h ∧ ∃ z : K, z ≠ 0 ∧ h u = z • rv K b := by
  obtain ⟨h, hh, ht, he⟩ := clear_next hb u S P hS hx hg hz Finset.univ
  let t := -charge b (h u).1 / (coord (h u) b * 2)
  have hn : ip b (-b) < 0 := by rw [ip_neg_right, ip_self hb]; omega
  have hs (r : L) (hr : r ∈ S) : ip (-b) r = 0 := by
    rw [ip_neg_left, coord_ortho hb (hS h hh r hr) ht, neg_zero]
  have hx' := hx h hh (-b) (rt_neg hb) hn hs t
  have hnz : coord ((x (-b) t * h) u) b ≠ 0 := by
    rw [mul_apply_eq_comp, coord_x_top hb (rt_neg hb) hn]
    exact ht
  refine ⟨_, hx', _, hnz, extremal_top hb (hcone _ hx') hnz ?_ ?_⟩
  · intro d hd hip
    have hne : d - -b ≠ b := by
      intro e
      have heq := congrArg (ip b) e
      rw [ip_sub_right, ip_neg_right, hip, ip_self hb] at heq
      omega
    rw [mul_apply_eq_comp, coord_x_next hb (rt_neg hb) hd hn hip hne]
    exact he ⟨d,hd⟩ (Finset.mem_univ _) hip
  · rw [mul_apply_eq_comp, charge_x_opp _ hb, show t = -charge b (h u).1 / (coord (h u) b * 2) from rfl,
      div_mul_cancel₀ _ (mul_ne_zero ht two_ne_zero), add_neg_cancel]

end AQ.Weyl
