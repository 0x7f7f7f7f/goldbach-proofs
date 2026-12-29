import Mathlib

theorem kummer_two_cancel {k X : Type} [Field k] [CharZero k] [AddCommGroup X] [Module k X]
    {x y : X} (h : x + x = y + y) : x = y := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  have hs : (2 : k) • x = (2 : k) • y := by rw [two_smul, two_smul, h]
  rw [← inv_smul_smul₀ h2 x, hs, inv_smul_smul₀ h2 y]

theorem kummer_exchange_z_surj {k N R U' N' : Type} [Field k]
    [AddCommGroup N] [Module k N] [AddCommGroup R] [Module k R]
    [AddCommGroup U'] [Module k U'] [AddCommGroup N'] [Module k N']
    (z : N →ₗ[k] R) (δ : R →ₗ[k] U') (ι : U' →ₗ[k] N') (a' : N' →ₗ[k] U')
    (h21 : LinearMap.range z = LinearMap.ker δ) (h22 : ∀ v, ι (δ v) = 0)
    (h23 : ∀ v, a' (ι v) = v) : Function.Surjective z := by
  intro w
  have hw : w ∈ LinearMap.ker δ := by
    rw [LinearMap.mem_ker, ← h23 (δ w), h22, map_zero]
  rw [← h21] at hw
  exact LinearMap.mem_range.mp hw

theorem kummer_exchange_quot_equiv {k N X Y : Type} [Field k]
    [AddCommGroup N] [Module k N] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (z : N →ₗ[k] X) (φ : N →ₗ[k] Y) (hz : Function.Surjective z) (hφ : Function.Surjective φ)
    (hker : LinearMap.ker z = LinearMap.ker φ) : ∃ e : X ≃ₗ[k] Y, ∀ v, e (z v) = φ v := by
  refine ⟨((z.quotKerEquivOfSurjective hz).symm.trans (Submodule.quotEquivOfEq _ _ hker)).trans
    (φ.quotKerEquivOfSurjective hφ), fun v => ?_⟩
  have h1 : (z.quotKerEquivOfSurjective hz).symm (z v) = Submodule.Quotient.mk v := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h1, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

theorem kummer_exchange_pair_bijective {k L H M A N B R H' L' M' : Type} [Field k]
    [AddCommGroup L] [Module k L] [AddCommGroup H] [Module k H] [AddCommGroup M] [Module k M]
    [AddCommGroup A] [Module k A] [AddCommGroup N] [Module k N] [AddCommGroup B] [Module k B]
    [AddCommGroup R] [Module k R] [AddCommGroup H'] [Module k H'] [AddCommGroup L'] [Module k L']
    [AddCommGroup M'] [Module k M']
    (unit : L →ₗ[k] H) (ev : H →ₗ[k] L) (tr : H →ₗ[k] M) (exc : M →ₗ[k] H)
    (j : A →ₗ[k] H) (ρ : A →ₗ[k] M) (q : H →ₗ[k] N) (b : N →ₗ[k] B) (r : M →ₗ[k] R)
    (d : R →ₗ[k] B) (l : N →ₗ[k] L) (g : N →ₗ[k] R) (j' : B →ₗ[k] H') (ev' : H' →ₗ[k] L')
    (tr' : H' →ₗ[k] M')
    (h4 : ∀ v, ev (unit v) = v) (h5 : ∀ v, tr (exc v) = -v)
    (h6 : LinearMap.ker tr = LinearMap.range unit)
    (h7 : ∀ v, ev (j v) = 0) (h8 : ∀ v, tr (j v) = ρ v)
    (h9 : LinearMap.ker q = LinearMap.range j)
    (h10 : LinearMap.ker b = LinearMap.range q)
    (h11 : LinearMap.ker r = LinearMap.range ρ)
    (h12 : LinearMap.ker d = LinearMap.range r)
    (h13 : LinearMap.range b = LinearMap.ker j')
    (h14 : LinearMap.range d = LinearMap.ker (tr'.comp j'))
    (h15 : ∀ v, ev' (j' v) = 0) (h16 : ∀ v, tr' v = 0 → ev' v = 0 → v = 0)
    (h17 : ∀ v, l (q v) = ev v) (h18 : ∀ v, g (q v) = r (tr v)) (h19 : ∀ v, d (g v) = b v) :
    Function.Bijective (fun v => (l v, g v)) := by
  have htu : ∀ v, tr (unit v) = 0 := by
    intro v
    have hv := LinearMap.mem_range_self unit v
    rw [← h6] at hv
    exact LinearMap.mem_ker.mp hv
  have hinj : ∀ x, ev x = 0 → tr x = 0 → x = 0 := by
    intro x he ht
    have hx : x ∈ LinearMap.range unit := by
      rw [← h6]
      exact LinearMap.mem_ker.mpr ht
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hx
    rw [h4] at he
    rw [he, map_zero]
  have hsurj : ∀ x y, ∃ w, ev w = x ∧ tr w = y := by
    intro x y
    refine ⟨exc (-y) + unit (x - ev (exc (-y))), ?_, ?_⟩
    · rw [map_add, h4]
      abel
    · rw [map_add, htu, h5, neg_neg, add_zero]
  have hqj : ∀ a, q (j a) = 0 := by
    intro a
    have ha := LinearMap.mem_range_self j a
    rw [← h9] at ha
    exact LinearMap.mem_ker.mp ha
  constructor
  · intro n1 n2 hn
    have hl : l n1 = l n2 := congrArg Prod.fst hn
    have hg : g n1 = g n2 := congrArg Prod.snd hn
    have hl' : l (n1 - n2) = 0 := by rw [map_sub, hl, sub_self]
    have hg' : g (n1 - n2) = 0 := by rw [map_sub, hg, sub_self]
    have hb : n1 - n2 ∈ LinearMap.ker b := by
      rw [LinearMap.mem_ker, ← h19, hg', map_zero]
    rw [h10] at hb
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hb
    rw [← hx, h17] at hl'
    rw [← hx, h18] at hg'
    have hr : tr x ∈ LinearMap.ker r := LinearMap.mem_ker.mpr hg'
    rw [h11] at hr
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hr
    have hzero : x - j a = 0 := by
      apply hinj
      · rw [map_sub, hl', h7, sub_zero]
      · rw [map_sub, ← ha, h8, sub_self]
    have hfin : n1 - n2 = 0 := by
      rw [← hx, sub_eq_zero.mp hzero, hqj]
    exact sub_eq_zero.mp hfin
  · rintro ⟨x, y⟩
    have hk : d y ∈ LinearMap.ker (tr'.comp j') := by
      rw [← h14]
      exact LinearMap.mem_range_self d y
    have hk' : tr' (j' (d y)) = 0 := LinearMap.mem_ker.mp hk
    have hdy : d y ∈ LinearMap.range b := by
      rw [h13, LinearMap.mem_ker]
      exact h16 _ hk' (h15 _)
    obtain ⟨n0, hn0⟩ := LinearMap.mem_range.mp hdy
    have hy : y - g n0 ∈ LinearMap.ker d := by
      rw [LinearMap.mem_ker, map_sub, h19, hn0, sub_self]
    rw [h12] at hy
    obtain ⟨m, hm⟩ := LinearMap.mem_range.mp hy
    obtain ⟨w, hev, htr⟩ := hsurj (x - l n0) m
    refine ⟨n0 + q w, ?_⟩
    refine Prod.ext ?_ ?_
    · show l (n0 + q w) = x
      rw [map_add, h17, hev]
      abel
    · show g (n0 + q w) = y
      rw [map_add, h18, htr, hm]
      abel

theorem Conjectures.LanglandsBridges.PointedPoleKummerExchangeDecomposition : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k]
      (U L A H M N B R U' N' H' M' L' : ℕ → Type)
      [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
      [∀ i, AddCommGroup (L i)] [∀ i, Module k (L i)]
      [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
      [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)]
      [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
      [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)]
      [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)]
      [∀ i, AddCommGroup (R i)] [∀ i, Module k (R i)]
      [∀ i, AddCommGroup (U' i)] [∀ i, Module k (U' i)]
      [∀ i, AddCommGroup (N' i)] [∀ i, Module k (N' i)]
      [∀ i, AddCommGroup (H' i)] [∀ i, Module k (H' i)]
      [∀ i, AddCommGroup (M' i)] [∀ i, Module k (M' i)]
      [∀ i, AddCommGroup (L' i)] [∀ i, Module k (L' i)]
      (deck : ∀ i, L i →ₗ[k] L i) (u : ∀ i, U i →ₗ[k] L i) (av : ∀ i, L i →ₗ[k] U i)
      (unit : ∀ i, L i →ₗ[k] H i) (ev : ∀ i, H i →ₗ[k] L i) (tr : ∀ i, H i →ₗ[k] M i)
      (exc : ∀ i, M i →ₗ[k] H i) (j : ∀ i, A i →ₗ[k] H i) (ρ : ∀ i, A i →ₗ[k] M i)
      (q : ∀ i, H i →ₗ[k] N i) (b : ∀ i, N i →ₗ[k] B i)
      (r : ∀ i, M i →ₗ[k] R i) (d : ∀ i, R i →ₗ[k] B i)
      (l : ∀ i, N i →ₗ[k] L i) (g : ∀ i, N i →ₗ[k] R i)
      (z : ∀ i, N i →ₗ[k] R (i+1))
      (j' : ∀ i, B i →ₗ[k] H' i) (ev' : ∀ i, H' i →ₗ[k] L' i)
      (tr' : ∀ i, H' i →ₗ[k] M' i)
      (δ : ∀ i, R (i+1) →ₗ[k] U' i) (ι : ∀ i, U' i →ₗ[k] N' i)
      (a' : ∀ i, N' i →ₗ[k] U' i),
      (∀ i, (i ≤ 16 →
        (0 < i → deck i = LinearMap.id) ∧
        (∀ v, av i (u i v) = v) ∧
        (∀ v, u i (av i v) + u i (av i v) = v + deck i v) ∧
        (∀ v, ev i (unit i v) = v) ∧ (∀ v, tr i (exc i v) = -v) ∧
        LinearMap.ker (tr i) = LinearMap.range (unit i) ∧
        (∀ v, ev i (j i v) = 0) ∧ (∀ v, tr i (j i v) = ρ i v) ∧
        LinearMap.ker (q i) = LinearMap.range (j i) ∧
        LinearMap.ker (b i) = LinearMap.range (q i) ∧
        LinearMap.ker (r i) = LinearMap.range (ρ i) ∧
        LinearMap.ker (d i) = LinearMap.range (r i) ∧
        LinearMap.range (b i) = LinearMap.ker (j' i) ∧
        LinearMap.range (d i) = LinearMap.ker ((tr' i).comp (j' i)) ∧
        (∀ v, ev' i (j' i v) = 0) ∧
        (∀ v, (tr' i v = 0 → ev' i v = 0 → v = 0)) ∧
        (∀ v, l i (q i v) = ev i v) ∧
        (∀ v, g i (q i v) = r i (tr i v)) ∧ (∀ v, d i (g i v) = b i v) ∧
        LinearMap.ker (z i) = LinearMap.range ((q i).comp ((unit i).comp (u i))) ∧
        LinearMap.range (z i) = LinearMap.ker (δ i) ∧
        (∀ v, ι i (δ i v) = 0) ∧ (∀ v, a' i (ι i v) = v))) →
      let neg := LinearMap.ker (deck 0 + LinearMap.id)
      (∀ i, (i ≤ 16 →
        Function.Surjective (z i) ∧ Function.Bijective (fun v => (l i v, g i v)))) ∧
      (∀ i, (0 < i → i ≤ 16 → ∃! e : R (i+1) ≃ₗ[k] R i,
        ∀ v, e (z i v) = g i v)) ∧
      ∃! e : R 17 ≃ₗ[k] (↥neg × R 0),
        ∀ v : (∀ i, N i), ((∀ i, (i < 16 → g (i+1) (v (i+1)) = z i (v i))) →
          ((e (z 16 (v 16))).1 : L 0) = l 0 (v 0) - u 0 (av 0 (l 0 (v 0))) ∧
          (e (z 16 (v 16))).2 = g 0 (v 0))) := by
  intro k _ _ U L A H M N B R U' N' H' M' L' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    deck u av unit ev tr exc j ρ q b r d l g z j' ev' tr' δ ι a' hyp neg
  have hbij : ∀ i, i ≤ 16 → Function.Bijective (fun v => (l i v, g i v)) := by
    intro i hi
    obtain ⟨-, -, -, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      -, -, -, -⟩ := hyp i hi
    exact kummer_exchange_pair_bijective (unit i) (ev i) (tr i) (exc i) (j i) (ρ i) (q i) (b i)
      (r i) (d i) (l i) (g i) (j' i) (ev' i) (tr' i) h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
      h16 h17 h18 h19
  have hzs : ∀ i, i ≤ 16 → Function.Surjective (z i) := by
    intro i hi
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h21, h22, h23⟩ := hyp i hi
    exact kummer_exchange_z_surj (z i) (δ i) (ι i) (a' i) h21 h22 h23
  have htu : ∀ i, i ≤ 16 → ∀ y, tr i (unit i y) = 0 := by
    intro i hi y
    obtain ⟨-, -, -, -, -, h6, -⟩ := hyp i hi
    have hv := LinearMap.mem_range_self (unit i) y
    rw [← h6] at hv
    exact LinearMap.mem_ker.mp hv
  have hII : ∀ i, (0 < i → i ≤ 16 → ∃! e : R (i+1) ≃ₗ[k] R i, ∀ v, e (z i v) = g i v) := by
    intro i hpos hi
    obtain ⟨h1, -, h3, h4, -, -, -, -, -, -, -, -, -, -, -, -, h17, h18, -, h20, -, -, -⟩ :=
      hyp i hi
    have hdeck := h1 hpos
    have hua : ∀ v, u i (av i v) = v := by
      intro v
      apply kummer_two_cancel (k := k)
      rw [h3, hdeck, LinearMap.id_apply]
    have hker : LinearMap.ker (z i) = LinearMap.ker (g i) := by
      rw [h20]
      apply le_antisymm
      · intro w hw
        obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hw
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, h18, htu i hi,
          map_zero]
      · intro w hw
        rw [LinearMap.mem_ker] at hw
        refine LinearMap.mem_range.mpr ⟨av i (l i w), ?_⟩
        apply (hbij i hi).1
        refine Prod.ext ?_ ?_
        · show l i (q i (unit i (u i (av i (l i w))))) = l i w
          rw [h17, h4, hua]
        · show g i (q i (unit i (u i (av i (l i w))))) = g i w
          rw [h18, htu i hi, map_zero, hw]
    have hgs : Function.Surjective (g i) := by
      intro y
      obtain ⟨w, hw⟩ := (hbij i hi).2 (0, y)
      exact ⟨w, congrArg Prod.snd hw⟩
    obtain ⟨e, he⟩ := kummer_exchange_quot_equiv (z i) (g i) (hzs i hi) hgs hker
    refine ⟨e, he, fun e' he' => ?_⟩
    apply LinearEquiv.ext
    intro x
    obtain ⟨v, rfl⟩ := hzs i hi x
    rw [he, he']
  have hchain : ∀ i, i ≤ 16 → ∃ Φ : R (i+1) ≃ₗ[k] R 1, ∀ v : (∀ i, N i),
      (∀ m, m < i → g (m+1) (v (m+1)) = z m (v m)) → Φ (z i (v i)) = z 0 (v 0) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨LinearEquiv.refl k (R 1), fun v _ => rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨Φ, hΦ⟩ := ih (by omega)
      obtain ⟨e, he, -⟩ := hII (i+1) (by omega) hi
      refine ⟨e.trans Φ, fun v hv => ?_⟩
      rw [LinearEquiv.trans_apply, he, hv i (by omega)]
      exact hΦ v (fun m hm => hv m (by omega))
  have hreach : ∀ i, i ≤ 16 → ∀ t : R (i+1), ∃ v : (∀ i, N i),
      z i (v i) = t ∧ ∀ m, m < i → g (m+1) (v (m+1)) = z m (v m) := by
    intro i
    induction i with
    | zero =>
      intro _ t
      obtain ⟨s, hs⟩ := hzs 0 (Nat.zero_le _) t
      refine ⟨Function.update (fun i => (0 : N i)) 0 s, ?_, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
      rw [Function.update_self]
      exact hs
    | succ i ih =>
      intro hi t
      obtain ⟨s, hs⟩ := hzs (i+1) hi t
      obtain ⟨v, hv0, hv⟩ := ih (by omega) (g (i+1) s)
      refine ⟨Function.update v (i+1) s, ?_, ?_⟩
      · rw [Function.update_self]
        exact hs
      · intro m hm
        rcases Nat.lt_or_ge m i with hmi | hmi
        · rw [Function.update_of_ne (show m + 1 ≠ i + 1 by omega),
            Function.update_of_ne (show m ≠ i + 1 by omega)]
          exact hv m hmi
        · have hmi' : m = i := by omega
          rw [hmi', Function.update_self, Function.update_of_ne (show i ≠ i + 1 by omega)]
          exact hv0.symm
  obtain ⟨-, h2, h3, h4, -, -, -, -, -, -, -, -, -, -, -, -, h17, h18, -, h20, -, -, -⟩ :=
    hyp 0 (Nat.zero_le _)
  have hd : ∀ y, deck 0 y = u 0 (av 0 y) + u 0 (av 0 y) - y := by
    intro y
    rw [h3]
    abel
  have hneg_mem : ∀ x, x - u 0 (av 0 x) ∈ neg := by
    intro x
    show x - u 0 (av 0 x) ∈ LinearMap.ker (deck 0 + LinearMap.id)
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, map_sub, hd x,
      hd (u 0 (av 0 x)), h2]
    abel
  let φ1 : N 0 →ₗ[k] neg := LinearMap.codRestrict neg
    ((LinearMap.id - (u 0).comp (av 0)).comp (l 0)) (fun w => hneg_mem (l 0 w))
  let φ : N 0 →ₗ[k] (neg × R 0) := φ1.prod (g 0)
  have hφs : Function.Surjective φ := by
    rintro ⟨⟨x, hx⟩, y⟩
    obtain ⟨w, hw⟩ := (hbij 0 (Nat.zero_le _)).2 (x, y)
    have hw1 : l 0 w = x := congrArg Prod.fst hw
    have hw2 : g 0 w = y := congrArg Prod.snd hw
    have hx' : deck 0 x + x = 0 := by
      have hx2 := LinearMap.mem_ker.mp hx
      rwa [LinearMap.add_apply, LinearMap.id_apply] at hx2
    have hPx : u 0 (av 0 x) = 0 := by
      apply kummer_two_cancel (k := k)
      rw [h3, add_zero, add_comm]
      exact hx'
    refine ⟨w, Prod.ext (Subtype.ext ?_) hw2⟩
    show l 0 w - u 0 (av 0 (l 0 w)) = x
    rw [hw1, hPx, sub_zero]
  have hker0 : LinearMap.ker (z 0) = LinearMap.ker φ := by
    rw [h20]
    apply le_antisymm
    · intro w hw
      obtain ⟨a, rfl⟩ := LinearMap.mem_range.mp hw
      rw [LinearMap.mem_ker]
      refine Prod.ext (Subtype.ext ?_) ?_
      · show l 0 (q 0 (unit 0 (u 0 a))) - u 0 (av 0 (l 0 (q 0 (unit 0 (u 0 a))))) = 0
        rw [h17, h4, h2, sub_self]
      · show g 0 (q 0 (unit 0 (u 0 a))) = 0
        rw [h18, htu 0 (Nat.zero_le _), map_zero]
    · intro w hw
      rw [LinearMap.mem_ker] at hw
      have hw1 : l 0 w - u 0 (av 0 (l 0 w)) = 0 := congrArg (fun p => ((p.1 : neg) : L 0)) hw
      have hw2 : g 0 w = 0 := congrArg Prod.snd hw
      refine LinearMap.mem_range.mpr ⟨av 0 (l 0 w), ?_⟩
      apply (hbij 0 (Nat.zero_le _)).1
      refine Prod.ext ?_ ?_
      · show l 0 (q 0 (unit 0 (u 0 (av 0 (l 0 w))))) = l 0 w
        rw [h17, h4]
        exact (sub_eq_zero.mp hw1).symm
      · show g 0 (q 0 (unit 0 (u 0 (av 0 (l 0 w))))) = g 0 w
        rw [h18, htu 0 (Nat.zero_le _), map_zero, hw2]
  obtain ⟨E0, hE0⟩ := kummer_exchange_quot_equiv (z 0) φ (hzs 0 (Nat.zero_le _)) hφs hker0
  obtain ⟨Φ, hΦ⟩ := hchain 16 le_rfl
  refine ⟨fun i hi => ⟨hzs i hi, hbij i hi⟩, hII, Φ.trans E0, fun v hv => ?_, fun e' he' => ?_⟩
  · have hval : (Φ.trans E0) (z 16 (v 16)) = φ (v 0) := by
      rw [LinearEquiv.trans_apply, hΦ v hv, hE0]
    rw [hval]
    exact ⟨rfl, rfl⟩
  · apply LinearEquiv.ext
    intro x
    obtain ⟨v, hvx, hv⟩ := hreach 16 le_rfl x
    have h1 := he' v hv
    rw [hvx] at h1
    have hval : (Φ.trans E0) x = φ (v 0) := by
      rw [← hvx, LinearEquiv.trans_apply, hΦ v hv, hE0]
    rw [hval]
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [h1.1]
      rfl
    · rw [h1.2]
      rfl
