import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Prod
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Continuous
import Mathlib.Topology.LocallyConstant.Basic

private theorem wt_red {W A B : Type} [Group W] [Group A] [Group B]
    (b : W →* B) (M : Subgroup W) (z : W) (d : W → ℤ)
    (L : Subgroup (A × B)) (T : Subgroup B) (Ua : Set A) (Ub : Set B)
    (hfin : (b '' (M : Set W)).Finite) (hd : ∀ w, w * (z ^ d w)⁻¹ ∈ M) :
    let red := fun {G : Type} [Group G] (H : Subgroup G) (V : Set G) =>
      ∀ N : Subgroup G, N ≤ H → (N : Set G) ⊆ V →
        (∀ h ∈ H, ∀ n ∈ N, h*n*h⁻¹ ∈ N) → N = ⊥
    red (L.map (MonoidHom.fst A B)) Ua →
    b z ∈ T →
    (∀ x ∈ Ub, ∀ n : ℕ, 0 < n → x^n ∈ T → x = 1) →
    (∀ Z : Finset B, (∀ w, ∃ y ∈ Z, y⁻¹ * b w ∈ T) →
      ∀ x ∈ L, ∃ y ∈ Z, y⁻¹ * x.2 ∈ T) →
    red L (Ua ×ˢ Ub) := by
  classical
  intro red ha hz hb hcover N hN hU hnormal
  have hproj : N.map (MonoidHom.fst A B) = ⊥ := by
    apply ha
    · exact Subgroup.map_mono hN
    · rintro _ ⟨x, hx, rfl⟩
      exact (hU hx).1
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact ⟨x*y*x⁻¹, hnormal x hx y hy, rfl⟩
  let Z := hfin.toFinset
  have hc (w : W) : ∃ y ∈ Z, y⁻¹ * b w ∈ T := by
    refine ⟨b (w * (z ^ d w)⁻¹), hfin.mem_toFinset.mpr ⟨_, hd w, rfl⟩, ?_⟩
    rw [map_mul, map_inv, map_zpow, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    exact T.zpow_mem hz (d w)
  apply eq_bot_iff.mpr
  intro x hx
  apply Subgroup.mem_bot.mpr
  apply Prod.ext
  · have he : x.1 ∈ N.map (MonoidHom.fst A B) := ⟨x, hx, rfl⟩
    rw [hproj] at he
    exact Subgroup.mem_bot.mp he
  · change x.2 = 1
    have hp (n : ℕ) : ∃ y : ↥Z, y.val⁻¹ * x.2 ^ n ∈ T := by
      obtain ⟨y, hy, hyT⟩ := hcover Z hc (x^n) (L.pow_mem (hN hx) n)
      have he : (x^n).2 = x.2 ^ n := map_pow (MonoidHom.snd A B) x n
      rw [he] at hyT
      exact ⟨⟨y, hy⟩, hyT⟩
    let y := fun n => (hp n).choose
    have hy (n : ℕ) : (y n).val⁻¹ * x.2 ^ n ∈ T := (hp n).choose_spec
    have hex : ∃ n m : ℕ, n < m ∧ y n = y m := by
      obtain ⟨n, m, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite y
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨n, m, h, he⟩
      · exact ⟨m, n, h, he.symm⟩
    obtain ⟨n, m, hnm, he⟩ := hex
    apply hb x.2 (hU hx).2 (m-n) (Nat.sub_pos_of_lt hnm)
    have hm := hy m
    rw [← he, ← pow_mul_pow_sub x.2 hnm.le, ← mul_assoc] at hm
    have hmem := T.mul_mem (T.inv_mem (hy n)) hm
    rw [inv_mul_cancel_left] at hmem
    exact hmem

private theorem wt_local {P W B C : Type}
    [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
    (S Uπ : Set P) (I : P → Subgroup W) (a : W →* C) (ι : C ≃* B)
    (M : Subgroup W)
    (hS : (Sᶜ).Finite) (hSπ : S ⊆ Uπ)
    (hI : ∀ O : Set W, IsOpen O → 1 ∈ O → {v | ¬ (I v : Set W) ⊆ O}.Finite)
    (hC : ∃ O : Set C, IsOpen O ∧ 1 ∈ O ∧
      ∀ H : Subgroup C, (H : Set C) ⊆ O → H = ⊥)
    (ha : Continuous a) (hM : IsCompact (M : Set W))
    (hW : ∀ O : Set W, IsOpen O → 1 ∈ O →
      ∃ H : Subgroup W, IsOpen (H : Set W) ∧ (H : Set W) ⊆ O) :
    let b := ι.toMonoidHom.comp a
    let U := {v | v ∈ S ∧ I v ≤ a.ker}
    (Uᶜ).Finite ∧ U ⊆ Uπ ∧ (b '' (M : Set W)).Finite ∧ Continuous b := by
  intro b U
  obtain ⟨O, hO, h1, hsmall⟩ := hC
  obtain ⟨H, ho, hsub⟩ := hW (a ⁻¹' O) (hO.preimage ha) (by
    change a 1 ∈ O
    rwa [map_one])
  have hH : H ≤ a.ker := by
    apply (H.map_eq_bot_iff).mp
    apply hsmall
    rintro _ ⟨x, hx, rfl⟩
    exact hsub hx
  have hla : IsLocallyConstant a := by
    apply (IsLocallyConstant.iff_exists_open a).mpr
    intro x
    refine ⟨(fun y : W => y * x⁻¹) ⁻¹' (H : Set W),
      ho.preimage (continuous_id.mul continuous_const), ?_, ?_⟩
    · change x * x⁻¹ ∈ H
      rw [mul_inv_cancel]
      exact H.one_mem
    · intro y hy
      have h : a (y * x⁻¹) = 1 := hH hy
      apply div_eq_one.mp
      rwa [div_eq_mul_inv, ← map_inv, ← map_mul]
  have hlb : IsLocallyConstant b := hla.comp ι
  have hker : IsOpen (a.ker : Set W) := hla.isOpen_fiber 1
  refine ⟨?_, fun _ hv => hSπ hv.1, ?_, hlb.continuous⟩
  · apply (hS.union (hI _ hker a.ker.one_mem)).subset
    intro v hv
    by_cases hs : v ∈ S
    · exact Or.inr (fun h => hv ⟨hs, h⟩)
    · exact Or.inl hs
  · letI : CompactSpace ↥(M : Set W) := isCompact_iff_compactSpace.mp hM
    have h : IsLocallyConstant (fun x : ↥(M : Set W) => b x.val) :=
      hlb.comp_continuous continuous_subtype_val
    apply h.range_finite.subset
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

private theorem wt_lift {W Y B : Type} [Group W] [TopologicalSpace W]
    [Group Y] [TopologicalSpace Y] [Group B] [TopologicalSpace B]
    (π : W →* Y) (hop : IsOpenMap π) (hs : Function.Surjective π)
    (f : W →* B) (hc : Continuous f) (hk : π.ker ≤ f.ker) :
    ∃ c : Y →* B, Continuous c ∧ ∀ w, c (π w) = f w := by
  let s : Y → W := fun y => Classical.choose (hs y)
  have hsec (y : Y) : π (s y) = y := Classical.choose_spec (hs y)
  have hf (x y : W) (h : π x = π y) : f x = f y := by
    have hx : x * y⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
    have he := MonoidHom.mem_ker.mp (hk hx)
    rwa [map_mul, map_inv, mul_inv_eq_one] at he
  let c : Y →* B :=
    { toFun := fun y => f (s y)
      map_one' := by
        exact (hf (s 1) 1 (by rw [hsec, map_one])).trans (map_one f)
      map_mul' := fun y z => by
        exact (hf (s (y*z)) (s y * s z) (by rw [hsec, map_mul, hsec, hsec])).trans
          (map_mul f (s y) (s z)) }
  have he (w : W) : c (π w) = f w := hf _ _ (hsec (π w))
  refine ⟨c, continuous_def.mpr ?_, he⟩
  intro U hU
  have hpre : c ⁻¹' U = π '' (f ⁻¹' U) := by
    apply Set.ext
    intro y
    constructor
    · intro hy
      exact ⟨s y, hy, hsec y⟩
    · rintro ⟨w, hw, rfl⟩
      change c (π w) ∈ U
      rw [he]
      exact hw
  rw [hpre]
  exact hop _ (hU.preimage hc)
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.V22Part5WeilTransferOnEveryInputPlace : (by
  classical
  exact
    ∀ (P W Y A B C D : Type)
      [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
      [Group Y] [TopologicalSpace Y] [Group A] [TopologicalSpace A] [T2Space A]
      [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
      [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [T2Space C] [Group D]
      (S Uπ : Set P) (I : P → Subgroup W)
      (r : W →* A) (a : W →* C) (ι : C ≃* B)
      (p : A →* D) (q : B →* D) (f : A → B)
      (π : W →* Y) (M : Subgroup W) (z : W) (d : W → ℤ)
      (L : Subgroup (A × B)) (T : Subgroup B)
      (Ua : Set A) (Ub : Set B)
      (E : ℕ → Subgroup A) (F : ℕ → Subgroup B)
      (ss : A → A) (tt : B → B) (φ : P → W) (s : P → A),
      let b := ι.toMonoidHom.comp a
      let pair := fun w => (r w, b w)
      let eval := fun x : A × B => f x.1 * x.2
      let U := {v | v ∈ S ∧ I v ≤ a.ker}
      let red := fun {G : Type} [Group G] (H : Subgroup G) (V : Set G) =>
        ∀ N : Subgroup G, N ≤ H → (N : Set G) ⊆ V →
          (∀ h ∈ H, ∀ n ∈ N, h*n*h⁻¹ ∈ N) → N = ⊥
      (Sᶜ).Finite → S ⊆ Uπ →
      (∀ O : Set W, IsOpen O → 1 ∈ O → {v | ¬ (I v : Set W) ⊆ O}.Finite) →
      (∃ O : Set C, IsOpen O ∧ 1 ∈ O ∧
        ∀ H : Subgroup C, (H : Set C) ⊆ O → H = ⊥) →
      Continuous a → Continuous r → Continuous f →
      IsOpen (M : Set W) → IsCompact (M : Set W) →
      (∀ O : Set W, IsOpen O → 1 ∈ O →
        ∃ H : Subgroup W, IsOpen (H : Set W) ∧ (H : Set W) ⊆ O) →
      (∀ w, w * (z ^ d w)⁻¹ ∈ M) →
      IsOpenMap π → Function.Surjective π →
      (∀ H : Subgroup W, H.Normal → IsClosed (H : Set W) →
        (∀ v ∈ U, I v ≤ H) → π.ker ≤ H) →
      (∀ v ∈ Uπ, I v ≤ r.ker) →
      (∀ w, p (r w) = q (b w)) →
      (∀ x, q (f x) = 1) →
      Monotone F → (∀ y, ∃ n, y ∈ F n) →
      (∃ n, ∀ w, r w ∈ E n) → (∀ n, ∃ m, ∀ x ∈ E n, f x ∈ F m) →
      (∀ w, pair w ∈ L) →
      (∀ x ∈ L, ∀ y ∈ L, f (x.1*y.1) * x.2 = f x.1 * x.2 * f y.1) →
      red (L.map (MonoidHom.fst A B)) Ua →
      b z ∈ T →
      (∀ x ∈ Ub, ∀ n : ℕ, 0 < n → x^n ∈ T → x = 1) →
      (∀ Z : Finset B, (∀ w, ∃ y ∈ Z, y⁻¹ * b w ∈ T) →
        ∀ x ∈ L, ∃ y ∈ Z, y⁻¹ * x.2 ∈ T) →
      (∀ w, tt (b w) = b w) →
      (∀ h : ↥L →* B, (∀ x, h x = eval x.val) →
        ∀ x : ↥L, tt (h x) = eval (ss x.val.1,tt x.val.2)) →
      (∀ v ∈ Uπ, ss (r (φ v)) = s v) →
      (Uᶜ).Finite ∧ U ⊆ Uπ ∧ (b '' (M : Set W)).Finite ∧
      red L (Ua ×ˢ Ub) ∧
      ∃ (c ρ : Y →* B) (h : ↥L →* B) (n : ℕ),
        Continuous c ∧ Continuous ρ ∧
        (∀ y, c y ∈ F n ∧ ρ y ∈ F n ∧ q (ρ y) = q (c y)) ∧
        (∀ w, c (π w) = b w ∧ ρ (π w) = f (r w) * b w) ∧
        (∀ x, h x = eval x.val) ∧
        (∀ v ∈ U, tt (ρ (π (φ v))) = f (s v) * c (π (φ v)))) := by
  classical
  intro P W Y A B C D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro S Uπ I r a ι p q f π M z d L T Ua Ub E F ss tt φ s b pair eval U red
  intro hS hSπ hI hC ha hr hf _ hM hW hd hop hsur hsub hru _ hq hmono hex hE hEF hL hcoc hred hz hb hcover ht htt hss
  obtain ⟨hfinU,hU,hfin,hbc⟩ := wt_local S Uπ I a ι M hS hSπ hI hC ha hM hW
  refine ⟨hfinU,hU,hfin,wt_red b M z d L T Ua Ub hfin hd hred hz hb hcover,?_⟩
  have hka : π.ker ≤ a.ker := by
    apply hsub a.ker (by infer_instance) (isClosed_eq ha continuous_const)
    exact fun _ hv => hv.2
  have hkr : π.ker ≤ r.ker := by
    apply hsub r.ker (by infer_instance) (isClosed_eq hr continuous_const)
    exact fun _ hv => hru _ (hU hv)
  have hkb : π.ker ≤ b.ker := by
    intro w hw
    change ι (a w) = 1
    rw [show a w = 1 from hka hw,map_one]
  have h1 : f 1 = 1 := by
    have h : f (1 * 1) * 1 = f 1 * 1 * f 1 := hcoc 1 L.one_mem 1 L.one_mem
    simp only [mul_one] at h
    exact (mul_left_cancel ((mul_one (f 1)).trans h)).symm
  let h : ↥L →* B :=
    { toFun := fun x => eval x.val
      map_one' := by change f 1 * 1 = 1; rw [h1,mul_one]
      map_mul' := by
        intro x y
        change f (x.val.1 * y.val.1) * (x.val.2 * y.val.2) =
          f x.val.1 * x.val.2 * (f y.val.1 * y.val.2)
        rw [← mul_assoc,hcoc _ x.property _ y.property,mul_assoc (f x.val.1 * x.val.2)] }
  let φL : W →* ↥L := (r.prod b).codRestrict L hL
  let R := h.comp φL
  have hR : Continuous R := (hf.comp hr).mul hbc
  have hkR : π.ker ≤ R.ker := by
    intro w hw
    change f (r w) * b w = 1
    rw [show r w = 1 from hkr hw, show b w = 1 from hkb hw,h1,mul_one]
  obtain ⟨c,cc,hc⟩ := wt_lift π hop hsur b hbc hkb
  obtain ⟨ρ,cρ,hρ⟩ := wt_lift π hop hsur R hR hkR
  have hρ' (w : W) : ρ (π w) = f (r w) * b w := hρ w
  obtain ⟨n,hn⟩ := hE
  obtain ⟨m,hm⟩ := hEF n
  choose k hk using hex
  let t := hfin.toFinset
  let l := max (max m (k (b z))) (t.sup k)
  have hbw (w : W) : b w ∈ F l := by
    let u := w * (z ^ d w)⁻¹
    have hu : b u ∈ t := hfin.mem_toFinset.mpr ⟨u,hd w,rfl⟩
    have hu' : b u ∈ F l :=
      hmono (le_trans (Finset.le_sup (f := k) hu) (le_max_right _ _)) (hk _)
    have hz' : b z ∈ F l := hmono (le_trans (le_max_right _ _) (le_max_left _ _)) (hk _)
    have he : b u * b z ^ d w = b w := by
      dsimp only [u]
      rw [map_mul,map_inv,map_zpow,inv_mul_cancel_right]
    exact he ▸ (F l).mul_mem hu' ((F l).zpow_mem hz' _)
  refine ⟨c,ρ,h,l,cc,cρ,?_,fun w => ⟨hc w,hρ' w⟩,fun _ => rfl,?_⟩
  · intro y
    obtain ⟨w,rfl⟩ := hsur y
    rw [hc,hρ',map_mul,hq,one_mul]
    have hfm : f (r w) ∈ F l :=
      hmono (le_trans (le_max_left _ _) (le_max_left _ _)) (hm _ (hn w))
    exact ⟨hbw w,(F l).mul_mem hfm (hbw w),rfl⟩
  · intro v hv
    rw [hc,hρ]
    have hh := htt h (fun _ => rfl) (φL (φ v))
    change tt (R (φ v)) = f (ss (r (φ v))) * tt (b (φ v)) at hh
    rw [hss v (hU hv),ht] at hh
    exact hh
