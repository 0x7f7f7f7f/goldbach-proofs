import Mathlib

section
namespace TameLift

theorem pair_fin {X Y Z U : Type} (f : X → Y) (g : X → Z)
    (hf : Set.Finite (Set.range f)) (hg : Set.Finite (Set.range g))
    (u : Y → Z → U) : Set.Finite (Set.range (fun x => u (f x) (g x))) := by
  apply ((hf.prod hg).image (fun p => u p.1 p.2)).subset
  rintro _ ⟨x,rfl⟩
  exact ⟨(f x,g x),⟨⟨x,rfl⟩,⟨x,rfl⟩⟩,rfl⟩

theorem sub_fin {X Y Z : Type} (f : X → Y) (g : Y → Z) (h : Set.Finite (Set.range g)) :
    Set.Finite (Set.range (fun x => g (f x))) :=
  h.subset (by rintro _ ⟨x,rfl⟩; exact ⟨f x,rfl⟩)

theorem power_mix {A : Type} [CommGroup A] (e m : ℕ) (i j l : ℤ) (z : A)
    (hz : z^e = 1) (hi : i + (m : ℤ) * j + (e : ℤ) * l = 1) (x y u v : A) :
    (x * y * z)^i * (u * v * z^m)^j = (x^i*u^j) * (y^i*v^j) * z := by
  have he : z^i * (z^m)^j = z := by
    have hh := congrArg (fun n : ℤ => z^n) hi
    rw [zpow_add,zpow_add,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,hz,one_zpow,
      mul_one,zpow_one] at hh
    exact hh
  rw [mul_zpow,mul_zpow,mul_zpow,mul_zpow]
  calc
    _ = (x^i*u^j) * (y^i*v^j) * (z^i * (z^m)^j) := by ac_rfl
    _ = _ := by rw [he]

theorem quotient_rule {A : Type} [CommGroup A] (x y u v z : A) (f : MulAut A) :
    x * f u * z / (y * f v * z) = x / y * f (u / v) := by
  rw [mul_div_mul_right_eq_div,map_div,mul_div_mul_comm]

theorem kill {A : Type} [CommGroup A] (x : A) {K N : ℕ} {i : ℤ}
    (hx : x ^ K = 1) (h : (K : ℤ) ∣ i * (N : ℤ)) : (x^i)^N = 1 := by
  obtain ⟨t,ht⟩ := h
  rw [← zpow_natCast,← zpow_mul,ht,zpow_mul,zpow_natCast,hx,one_zpow]

end TameLift
end

section
namespace TameLift

theorem bezout (p e m K : ℕ) (_he : 0 < e) (_hm : 0 < m)
    (hcop : Nat.Coprime p m) (hk : 0 < K) :
    ∃ (N : ℕ) (i j l : ℤ), 0 < N ∧ Nat.Coprime p N ∧
      (∀ t : ℕ, t.Prime → t ∣ N → t ∣ e ∧ t ∣ m) ∧
      (K : ℤ) ∣ i * (N : ℤ) ∧ i + (m : ℤ) * j + (e : ℤ) * l = 1 := by
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    let d := Nat.gcd m e
    by_cases hd : Nat.Coprime K d
    · have h1 := Nat.gcd_eq_gcd_ab K d
      rw [hd.gcd_eq_one, Nat.cast_one] at h1
      have h2 : (d : ℤ) = (m : ℤ) * Nat.gcdA m e + (e : ℤ) * Nat.gcdB m e :=
        Nat.gcd_eq_gcd_ab m e
      refine ⟨1, (K : ℤ) * Nat.gcdA K d, Nat.gcdA m e * Nat.gcdB K d,
        Nat.gcdB m e * Nat.gcdB K d, Nat.one_pos, Nat.coprime_one_right _, ?_, ?_, ?_⟩
      · intro t ht ht1
        exact (ht.not_dvd_one ht1).elim
      · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      · rw [h1, h2]
        ring
    · obtain ⟨s, hs, hsK, hsd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hd
      have hsm := dvd_trans hsd (Nat.gcd_dvd_left m e)
      have hse := dvd_trans hsd (Nat.gcd_dvd_right m e)
      obtain ⟨k, rfl⟩ := hsK
      have hk' : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
      obtain ⟨N, i, j, l, hN, hc, hpr, hdvd, heq⟩ :=
        ih k (lt_mul_of_one_lt_left hk' hs.one_lt) hk'
      refine ⟨s * N, i, j, l, Nat.mul_pos hs.pos hN,
        (hcop.of_dvd_right hsm).mul_right hc, ?_, ?_, heq⟩
      · intro t ht htN
        rcases ht.dvd_mul.mp htN with hts | htN
        · exact ⟨dvd_trans hts hse, dvd_trans hts hsm⟩
        · exact hpr t ht htN
      · rw [Nat.cast_mul, Nat.cast_mul, mul_left_comm i]
        exact mul_dvd_mul_left _ hdvd

end TameLift
end

section
namespace TameLift

theorem down :
    ∀ (E Q G : Type) [Group E] [Group Q] [Group G]
      (q : E →* Q) (D D₀ : Subgroup E) (σ : G →* E),
      Function.Surjective q → D₀.Normal → D₀ ≤ D → q.ker ≤ D →
      (∀ a ∈ q.ker, ∀ x ∈ D, a * x = x * a) →
      (∀ x ∈ D, ∃ y ∈ D₀, q y = q x) →
      Set.Finite ((D₀ ⊓ q.ker : Subgroup E) : Set E) →
      (∀ g : E, ∃ x ∈ D, ∃ h : G, g = x * σ h) →
      (∀ f : D →* E, (Set.Finite (Set.range f) →
        (∀ x, f x ∈ q.ker) → ∀ x, f x = 1)) →
      (∃ T : Finset G, ∀ x ∈ D, ((∀ h ∈ T, x * σ h = σ h * x) →
        ∀ h, x * σ h = σ h * x)) →
      ((∃ S : Finset E, ∀ x ∈ D, ((∀ h, x * σ h = σ h * x) →
        ∃ y ∈ S, ∀ g : E, (x * y⁻¹) * g = g * (x * y⁻¹))) →
       (∃ S : Finset Q, ∀ x ∈ D.map q, ((∀ h, x * q (σ h) = q (σ h) * x) →
        ∃ y ∈ S, ∀ g : Q, (x * y⁻¹) * g = g * (x * y⁻¹)))) := by
  classical
  rintro E Q G _ _ _ q D D₀ σ hq hn hsub _ _ hl hfin _ _ ⟨T,hT⟩ ⟨S,hS⟩
  let X := {x : E // x ∈ D₀ ∧ ∀ h, q x * q (σ h) = q (σ h) * q x}
  let K := D₀ ⊓ q.ker
  let : Fintype K := hfin.fintype
  have hδ (x : X) (h : G) : x.val⁻¹ * (σ h * x.val * (σ h)⁻¹) ∈ K := by
    constructor
    · exact D₀.mul_mem (D₀.inv_mem x.property.1) (hn.conj_mem _ x.property.1 _)
    · change q (x.val⁻¹ * (σ h * x.val * (σ h)⁻¹)) = 1
      rw [map_mul, map_inv, map_mul, map_mul, map_inv,
        ← x.property.2 h, mul_inv_cancel_right, inv_mul_cancel]
  let δ := fun (x : X) (h : T) =>
    (⟨x.val⁻¹ * (σ h.val * x.val * (σ h.val)⁻¹), hδ x h.val⟩ : K)
  choose rep hrep using fun d : Set.range δ => d.property
  let A := Set.range (fun d : Set.range δ => (rep d).val)
  have hA : A.Finite := Set.finite_range _
  let B := (S ×ˢ hA.toFinset).image fun z => q (z.1 * z.2)
  refine ⟨B, ?_⟩
  rintro _ ⟨x,hx,rfl⟩ hc
  obtain ⟨u,hu,hqu⟩ := hl x hx
  let a : X := ⟨u,hu,fun h => by rw [hqu, hc h]⟩
  let d : Set.range δ := ⟨δ a,a,rfl⟩
  let y := rep d
  have hcomm (h : G) (hh : h ∈ T) :
      (u * y.val⁻¹) * σ h = σ h * (u * y.val⁻¹) := by
    have he := congrArg Subtype.val (congrFun (hrep d) ⟨h,hh⟩)
    change y.val⁻¹ * (σ h * y.val * (σ h)⁻¹) = u⁻¹ * (σ h * u * (σ h)⁻¹) at he
    calc
      _ = u * (y.val⁻¹ * (σ h * y.val * (σ h)⁻¹)) * σ h * y.val⁻¹ := by group
      _ = _ := by rw [he]; group
  have hmem : u * y.val⁻¹ ∈ D := D.mul_mem (hsub hu) (D.inv_mem (hsub y.property.1))
  obtain ⟨s,hs,hcenter⟩ := hS _ hmem (hT _ hmem hcomm)
  refine ⟨q (s * y.val), ?_, ?_⟩
  · apply Finset.mem_image.mpr
    exact ⟨(s,y.val), Finset.mem_product.mpr ⟨hs, hA.mem_toFinset.mpr ⟨d,rfl⟩⟩, rfl⟩
  · intro g
    obtain ⟨g,rfl⟩ := hq g
    rw [← hqu, ← map_inv, ← map_mul, mul_inv_rev, ← mul_assoc,
      ← map_mul, ← map_mul, hcenter]

end TameLift
end

section
namespace TameLift

theorem up_ell :
    ∀ (E Q G : Type) [Group E] [Group Q] [Group G]
      (q : E →* Q) (D D₀ : Subgroup E) (σ : G →* E),
      Function.Surjective q → D₀.Normal → D₀ ≤ D → q.ker ≤ D →
      (∀ a ∈ q.ker, ∀ x ∈ D, a * x = x * a) →
      (∀ x ∈ D, ∃ y ∈ D₀, q y = q x) →
      Set.Finite ((D₀ ⊓ q.ker : Subgroup E) : Set E) →
      (∀ g : E, ∃ x ∈ D, ∃ h : G, g = x * σ h) →
      (∀ f : D →* E, (Set.Finite (Set.range f) →
        (∀ x, f x ∈ q.ker) → ∀ x, f x = 1)) →
      (∃ T : Finset G, ∀ x ∈ D, ((∀ h ∈ T, x * σ h = σ h * x) →
        ∀ h, x * σ h = σ h * x)) →
      (∃ S : Finset Q, ∀ x ∈ D.map q, ((∀ h, x * q (σ h) = q (σ h) * x) →
        ∃ y ∈ S, ∀ g : Q, (x * y⁻¹) * g = g * (x * y⁻¹))) →
      (∃ S : Finset E, ∀ x ∈ D, ((∀ h, x * σ h = σ h * x) →
        ∃ y ∈ S, ∀ g : E, (x * y⁻¹) * g = g * (x * y⁻¹))) := by
  classical
  intro E Q G _ _ _ q D D₀ σ _ normal _ _ hcent hlift hfin hdec htriv _
  rintro ⟨S,hS⟩
  -- A lift commuting with σ and central modulo the kernel is central in E.
  have lift_center (w : E) (hw : w ∈ D) (hs : ∀ h, Commute w (σ h))
      (hq : ∀ g : Q, Commute (q w) g) : ∀ g : E, Commute w g := by
    let c (d : D) := w * d.val * w⁻¹ * d.val⁻¹
    have ck (d : D) : c d ∈ q.ker := by
      rw [MonoidHom.mem_ker]
      unfold c
      rw [map_mul, map_mul, map_mul, map_inv, map_inv,
        (hq (q d.val)).mul_inv_cancel, mul_inv_cancel]
    let f : D →* E :=
      { toFun := c
        map_one' := by simp [c]
        map_mul' := by
          intro a b
          calc
            c (a*b) = c a * (a.val * c b * a.val⁻¹) := by
              simp only [c, Subgroup.coe_mul]
              group
            _ = c a * c b := by
              rw [← hcent (c b) (ck b) _ a.property, mul_inv_cancel_right] }
    have hf : Set.Finite (Set.range f) := by
      apply hfin.subset
      rintro _ ⟨d,rfl⟩
      refine ⟨?_, ck d⟩
      obtain ⟨y,hy,hqy⟩ := hlift d.val d.property
      have hk : y⁻¹ * d.val ∈ q.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hqy, inv_mul_cancel]
      have heq : c d = w * y * w⁻¹ * y⁻¹ := by
        let a := y⁻¹ * d.val
        calc
          c d = w * y * (a * w⁻¹ * a⁻¹) * y⁻¹ := by unfold c a; group
          _ = _ := by
            have ha : Commute a w := hcent _ hk _ hw
            rw [ha.inv_right.mul_inv_cancel]
      change c d ∈ D₀
      rw [heq]
      exact D₀.mul_mem (normal.conj_mem y hy w) (D₀.inv_mem hy)
    have hcomm (d : D) : Commute w d.val := by
      have h : w * d.val * w⁻¹ * d.val⁻¹ = 1 := htriv f hf ck d
      have h' := mul_inv_eq_one.mp h
      exact (mul_inv_eq_iff_eq_mul.mp h')
    intro g
    obtain ⟨d,hd,h,rfl⟩ := hdec g
    exact (hcomm ⟨d,hd⟩).mul_right (hs h)
  -- For each relevant class choose an actual commuting representative in D.
  let good (y : Q) (x : E) := x ∈ D ∧ (∀ h, Commute x (σ h)) ∧
    ∀ g : Q, Commute (q x * y⁻¹) g
  have pick (y : Q) : ∃ x : E, (∃ z, good y z) → good y x := by
    by_cases h : ∃ z, good y z
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨1, fun he => (h he).elim⟩
  choose b hb using pick
  refine ⟨S.image b, ?_⟩
  intro x hx hs
  have hxs (h : G) : Commute x (σ h) := hs h
  have hqs (h : G) : q x * q (σ h) = q (σ h) * q x := by
    rw [← map_mul, hs h, map_mul]
  obtain ⟨y,hy,hq⟩ := hS (q x) ⟨x,hx,rfl⟩ hqs
  obtain ⟨hbd,hbs,hbq⟩ := hb y ⟨x,hx,hxs,hq⟩
  refine ⟨b y, Finset.mem_image_of_mem b hy, ?_⟩
  apply lift_center _ (D.mul_mem hx (D.inv_mem hbd))
  · exact fun h => (hxs h).mul_left (hbs h).inv_left
  · intro g
    have hc : Commute (q x * y⁻¹) g := hq g
    rw [map_mul, map_inv]
    simpa [mul_assoc] using hc.mul_left (hbq g).inv_left

end TameLift
end

theorem Conjectures.LanglandsBridges.CentralLiftTameCorrectionEllipticity : (by
  classical
  exact
    (∀ (G P L A E Q Y : Type)
      [Group G] [Group P] [Group L] [CommGroup A] [Group E] [Group Q] [Group Y]
      [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace L]
      [TopologicalSpace A] [IsTopologicalGroup A] [TopologicalSpace E] [IsTopologicalGroup E]
      (p e m : ℕ) (π : P →* G) (loc : L →* P) (r : L →* L)
      (act : G →* MulAut A) (ι : A →* E) (q : E →* Q) (d : E →* Y)
      (b : G → E) (z : G → G → A) (red : A →* A),
      p.Prime → 0 < e → 0 < m → Nat.Coprime p m →
      Continuous π → Continuous loc → Continuous r → Continuous b → Continuous ι →
      (∀ h, π (loc (r h)) = π (loc h)) →
      (∀ h, (π (loc h) = 1 → r h = 1)) →
      b 1 = 1 → Set.Finite (Set.range fun g => d (b g)) →
      Function.Injective ι → (∀ a, q (ι a) = 1) →
      (∀ g a, b g * ι a = ι (act g a) * b g) →
      (∀ g h, b g * b h = ι (z g h) * b (g * h) ∧ z g h ^ e = 1) →
      Continuous red → Set.Finite (Set.range red) →
      (∀ a, (a ^ e = 1 → red a = a)) →
      (∀ g a, red (act g a) = act g (red a)) →
      let sol := fun (a : G → A) (n : ℕ) =>
        Continuous a ∧ ∀ g h, a (g * h) = a g * act g (a h) * z g h ^ n
      let up := fun a : P → A =>
        Continuous a ∧ ∀ g h, a (g * h) = a g * act (π g) (a h) * z (π g) (π h)
      let lift := fun (a : P → A) (g : P) => ι (a g) * b (π g)
      (∃ a, up a) → (∃ a, sol a m) →
      ((∃ a, sol a 1) → ∃ a, sol a 1 ∧
        Set.Finite (Set.range fun g => d (ι (a g) * b g))) ∧
      (∀ x y, (sol x 1 → sol y 1 →
        Continuous (fun g => y g / x g) ∧
        (∀ g h, y (g*h) / x (g*h) = (y g / x g) * act g (y h / x h)))) ∧
      (∀ x y, (up x → up y →
        Continuous (fun g => y g / x g) ∧
        (∀ g h, y (g*h) / x (g*h) = (y g / x g) * act (π g) (y h / x h)) ∧
        (∀ g, lift y g = ι (y g / x g) * lift x g))) ∧
      (∃ (a : P → A) (σ : P →* E) (N : ℕ) (u : L → A),
        up a ∧ Continuous σ ∧ (∀ g, σ g = lift a g ∧ q (σ g) = q (b (π g))) ∧
        Set.Finite (Set.range (d ∘ σ)) ∧ 0 < N ∧ Nat.Coprime p N ∧
        (∀ t : ℕ, (t.Prime → t ∣ N → t ∣ e ∧ t ∣ m)) ∧
        Set.Finite {x : E | ∃ g, π g = 1 ∧ σ g = x} ∧
        (∀ g, (π g = 1 → σ g = ι (a g) ∧ a g ^ N = 1)) ∧
        Continuous u ∧ Set.Finite (Set.range u) ∧
        (∀ g h, u (g * h) = u g * act (π (loc g)) (u h)) ∧
        (∀ h, ι (u h) * σ (loc h) = σ (loc (r h))))) ∧
    (∀ (E Q G : Type) [Group E] [Group Q] [Group G]
      (q : E →* Q) (D D₀ : Subgroup E) (σ : G →* E),
      Function.Surjective q → D₀.Normal → D₀ ≤ D → q.ker ≤ D →
      (∀ a ∈ q.ker, ∀ x ∈ D, a * x = x * a) →
      (∀ x ∈ D, ∃ y ∈ D₀, q y = q x) →
      Set.Finite ((D₀ ⊓ q.ker : Subgroup E) : Set E) →
      (∀ g : E, ∃ x ∈ D, ∃ h : G, g = x * σ h) →
      (∀ f : D →* E, (Set.Finite (Set.range f) →
        (∀ x, f x ∈ q.ker) → ∀ x, f x = 1)) →
      (∃ T : Finset G, ∀ x ∈ D, ((∀ h ∈ T, x * σ h = σ h * x) →
        ∀ h, x * σ h = σ h * x)) →
      ((∃ S : Finset E, ∀ x ∈ D, ((∀ h, x * σ h = σ h * x) →
        ∃ y ∈ S, ∀ g : E, (x * y⁻¹) * g = g * (x * y⁻¹))) ↔
       (∃ S : Finset Q, ∀ x ∈ D.map q, ((∀ h, x * q (σ h) = q (σ h) * x) →
        ∃ y ∈ S, ∀ g : Q, (x * y⁻¹) * g = g * (x * y⁻¹)))))) := by
  classical
  constructor
  · intro G P L A E Q Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ p e m π loc r act ι q d b z red
      _hp he hm hcop hπ hloc hr hb hι hlocπ _hkill hb1 hdb hιinj hq hact hz hc hfin hred hcom
      sol up lift hx hy
    have hz1 : z 1 1 = 1 := by
      apply hιinj
      simpa [hb1] using ((hz 1 1).1).symm
    have dup (x y : P → A) (hx : up x) (hy : up y) (g h : P) :
        y (g*h)/x (g*h) = (y g/x g)*act (π g) (y h/x h) := by
      rw [hx.2,hy.2]
      exact TameLift.quotient_rule _ _ _ _ _ _
    have lift_rel (x y : P → A) (g : P) : lift y g = ι (y g / x g) * lift x g := by
      unfold lift
      rw [← mul_assoc,← map_mul ι, div_mul_cancel]
    refine ⟨?_,?_,?_,?_⟩
    · rintro ⟨a,ha⟩
      refine ⟨fun g => red (a g), ⟨hc.comp ha.1,?_⟩,?_⟩
      · intro g h
        dsimp only
        rw [ha.2, map_mul red, map_mul red, hcom, pow_one,hred _ (hz _ _).2]
      · simp only [map_mul d]
        exact TameLift.pair_fin _ _ (TameLift.sub_fin a red hfin) hdb (fun x y => d (ι x)*y)
    · intro x y hx hy
      refine ⟨hy.1.div' hx.1,fun g h => ?_⟩
      rw [hx.2,hy.2]
      exact TameLift.quotient_rule _ _ _ _ _ _
    · intro x y hx hy
      exact ⟨hy.1.div' hx.1,dup x y hx hy,lift_rel x y⟩
    · obtain ⟨x,hx⟩ := hx
      obtain ⟨y,hy⟩ := hy
      have hy1 : y 1 = 1 := by
        have h := hy.2 1 1
        simp only [map_one,MulAut.one_apply,hz1,one_pow,mul_one] at h
        exact mul_left_cancel (show y 1 * y 1 = y 1 * 1 by rw [mul_one]; exact h.symm)
      let K := Nat.card ↥red.range
      let : Fintype ↥red.range := hfin.fintype
      have hK (u : A) : red u ^ K = 1 := congrArg Subtype.val
        (show (red.rangeRestrict u)^K=1 from pow_card_eq_one')
      obtain ⟨N,i,j,l,hN,hpn,hprime,hd,hij⟩ := TameLift.bezout p e m K he hm hcop Nat.card_pos
      let a (g : P) := red (x g)^i * red (y (π g))^j
      have ha : up a := by
        refine ⟨((hc.comp hx.1).zpow i).mul ((hc.comp (hy.1.comp hπ)).zpow j),?_⟩
        intro g h
        unfold a
        rw [hx.2,map_mul π,hy.2]
        simp only [map_mul red,map_pow red,hcom,hred _ (hz (π g) (π h)).2,map_mul (act _),
          map_zpow (act _)]
        exact TameLift.power_mix e m i j l _ (hz _ _).2 hij _ _ _ _
      have hfa : Set.Finite (Set.range a) := TameLift.pair_fin _ _
        (TameLift.sub_fin x red hfin) (TameLift.sub_fin (fun g => y (π g)) red hfin)
        (fun u v => u^i*v^j)
      let σ : P →* E := MonoidHom.mk' (lift a) (by
        intro g h
        unfold lift
        rw [ha.2,map_mul π,map_mul ι,map_mul ι,mul_assoc (ι (a g)) (b (π g)),
          ← mul_assoc (b (π g)), hact, mul_assoc (ι (act (π g) (a h))) (b (π g)), (hz _ _).1]
        simp only [mul_assoc])
      let u (h : L) := a (loc (r h)) / a (loc h)
      refine ⟨a,σ,N,u,ha,(hι.comp ha.1).mul (hb.comp hπ),?_,?_,hN,hpn,hprime,?_,?_,?_,?_,?_,?_⟩
      · intro g
        refine ⟨rfl,?_⟩
        change q (ι (a g)*b (π g)) = _
        rw [map_mul,hq,one_mul]
      · change Set.Finite (Set.range fun g => d (ι (a g)*b (π g)))
        simp only [map_mul d]
        exact TameLift.pair_fin _ _ hfa (TameLift.sub_fin π (fun g => d (b g)) hdb)
          (fun u v => d (ι u)*v)
      · apply (hfa.image ι).subset
        rintro _ ⟨g,hg,rfl⟩
        refine ⟨_,Set.mem_range_self g,?_⟩
        change _ = ι (a g) * b (π g)
        rw [hg,hb1,mul_one]
      · intro g hg
        constructor
        · change ι (a g)*b (π g)=_
          rw [hg,hb1,mul_one]
        · unfold a
          rw [hg,hy1,map_one,one_zpow,mul_one]
          exact TameLift.kill _ (hK _) hd
      · exact (ha.1.comp (hloc.comp hr)).div' (ha.1.comp hloc)
      · exact TameLift.pair_fin _ _ (TameLift.sub_fin (fun g => loc (r g)) a hfa)
          (TameLift.sub_fin loc a hfa) (· / ·)
      · intro g h
        unfold u
        rw [map_mul r,map_mul loc,map_mul loc,ha.2,ha.2,hlocπ,hlocπ]
        exact TameLift.quotient_rule _ _ _ _ _ _
      · intro h
        change ι (a (loc (r h))/a (loc h)) * (ι (a (loc h))*b (π (loc h))) =
          ι (a (loc (r h))) * b (π (loc (r h)))
        rw [hlocπ,←mul_assoc,←map_mul ι,div_mul_cancel]
  · intro E Q G _ _ _ q D D₀ σ hq hn hsub hker hcen hl hfin hgen htriv hT
    exact ⟨TameLift.down E Q G q D D₀ σ hq hn hsub hker hcen hl hfin hgen htriv hT,
      TameLift.up_ell E Q G q D D₀ σ hq hn hsub hker hcen hl hfin hgen htriv hT⟩
