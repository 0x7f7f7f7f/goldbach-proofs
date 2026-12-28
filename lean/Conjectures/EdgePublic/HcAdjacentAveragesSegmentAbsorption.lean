import Mathlib

namespace EH
open MeasureTheory
variable {F : Type} [Field F] {n : ℕ} (v : AddValuation F (WithTop ℝ))
  (p : Fin n → ℝ)

def good (m : ℝ) (A : Matrix (Fin n) (Fin n) F) :=
  ∀ i j, ((m - (p i - p j) : ℝ) : WithTop ℝ) < v (A i j)

lemma plus {p : Fin n → ℝ} {m : ℝ} {A B : Matrix (Fin n) (Fin n) F}
    (h : good v p m A) (k : good v p m B) : good v p m (A+B) := by
  intro i j
  exact lt_of_lt_of_le (lt_min (h i j) (k i j)) (v.map_add _ _)

lemma times {p : Fin n → ℝ} {m l : ℝ} {A B : Matrix (Fin n) (Fin n) F}
    (h : good v p m A) (k : good v p l B) : good v p (m+l) (A*B) := by
  intro i j
  rw [Matrix.mul_apply]
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, v.map_zero]; exact WithTop.coe_lt_top _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    apply lt_of_lt_of_le _ (v.map_add _ _)
    refine lt_min ?_ ih
    rw [v.map_mul, show m+l-(p i-p j) = (m-(p i-p a))+(l-(p a-p j)) by ring,
      WithTop.coe_add]
    exact WithTop.add_lt_add (h i a) (k a j)

lemma threshold (m b : ℝ) (a : WithTop ℝ) :
    (m : WithTop ℝ) < a + ↑b ↔ ((m-b : ℝ) : WithTop ℝ) < a := by
  rw [← WithTop.add_lt_add_iff_right (WithTop.coe_ne_top (a := b)) (x := (↑(m-b) : WithTop ℝ)) (y := a),
    ← WithTop.coe_add, sub_add_cancel]

lemma face (t z : ℝ) (h : ∀ k : ℤ, ((k:ℝ)=t → (k:ℝ)=z) ∧
    ((k:ℝ)<t ∧ t<(k:ℝ)+1 → (k:ℝ)≤z ∧ z≤(k:ℝ)+1))
    (l : ℤ) (hl : (l:ℝ)<z) : (l:ℝ)<t := by
  rcases (Int.floor_le t).eq_or_lt with he|ht
  · rw [← he, (h _).1 he]
    exact hl
  have hh := hl.trans_le ((h _).2 ⟨ht, Int.lt_floor_add_one t⟩).2
  have hi : l < ⌊t⌋ + 1 := by exact_mod_cast hh
  exact lt_of_le_of_lt (by exact_mod_cast (show l ≤ ⌊t⌋ by omega)) ht


variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
open scoped ENNReal

noncomputable def conv (a b : Measure G) := (a.prod b).map (fun g => g.1*g.2)

lemma integrate (a b : Measure G) [SFinite b] (f : G → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ g, f g ∂conv a b = ∫⁻ x, ∫⁻ y, f (x*y) ∂b ∂a := by
  unfold conv
  rw [lintegral_map hf (by fun_prop), lintegral_prod _ (by fun_prop)]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] in
lemma swapInt (a b : Measure G) [SFinite a] [SFinite b] (f : G → G → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ x, ∫⁻ y, f x y ∂b ∂a = ∫⁻ y, ∫⁻ x, f x y ∂a ∂b :=
  (lintegral_prod _ hf.aemeasurable).symm.trans (lintegral_prod_symm _ hf.aemeasurable)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] in
lemma shift (a : Measure G) (u : G → G) (hu : Measurable u) (he : a.map u = a)
    (f : G → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f (u x) ∂a = ∫⁻ x, f x ∂a := by
  rw [← lintegral_map hf hu, he]

def InvOn (a : Measure G) (H : Subgroup G) :=
  ∀ h ∈ H, a.map (fun g => h*g)=a ∧ a.map (fun g => g*h)=a

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] in
lemma lintegral_const_prob {μ : Measure G} [IsProbabilityMeasure μ] (t : ℝ≥0∞) :
    (∫⁻ _x, t ∂μ) = t := by simp

lemma commuteAvg (a b : Measure G) [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    (H K : Subgroup G) (ha : ∀ᵐ x ∂a, x ∈ H) (hb : ∀ᵐ y ∂b, y ∈ K)
    (hi : InvOn a H)
    (hn : ∀ y ∈ K, ∀ x ∈ H, y*x*y⁻¹ ∈ H ∧ y⁻¹*x*y ∈ H) :
    conv a b = conv b a := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [integrate _ _ _ hf, integrate _ _ _ hf, swapInt a b (fun x y => f (x*y)) (by
    unfold Function.uncurry
    fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [hb] with y hy
  calc
    _ = ∫⁻ z, ∫⁻ x, f (x*y*z) ∂a ∂a := by
      conv_lhs => rw [← lintegral_const_prob (μ := a) (∫⁻ x, f (x*y) ∂a)]
      apply lintegral_congr_ae
      filter_upwards [ha] with z hz
      have e := shift a (fun x => x * (y*z*y⁻¹)) (by fun_prop) (hi _ (hn y hy z hz).1).2
        (fun x => f (x*y)) (by fun_prop)
      simp only [mul_assoc, inv_mul_cancel, mul_one] at e ⊢
      exact e.symm
    _ = ∫⁻ x, ∫⁻ z, f (x*y*z) ∂a ∂a := swapInt a a (fun z x => f (x*y*z)) (by
      unfold Function.uncurry
      fun_prop)
    _ = _ := by
      conv_rhs => rw [← lintegral_const_prob (μ := a) (∫⁻ z, f (y*z) ∂a)]
      apply lintegral_congr_ae
      filter_upwards [ha] with x hx
      have e := shift a (fun z => (y⁻¹*x*y)*z) (by fun_prop) (hi _ (hn y hy x hx).2).1
        (fun z => f (y*z)) (by fun_prop)
      simp only [← mul_assoc, mul_inv_cancel, one_mul] at e ⊢
      exact e

lemma absorb (a b c : Measure G) [IsProbabilityMeasure a] [IsProbabilityMeasure b]
    [IsProbabilityMeasure c] (H K : Subgroup G) (ha : InvOn a H) (hc : InvOn c K)
    (hb : ∀ᵐ y ∂b, ∃ h ∈ H, ∃ k ∈ K, y=h*k) :
    conv a c = conv (conv a b) c := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [integrate _ _ _ hf, integrate _ _ _ hf]
  have hm : Measurable (fun x => ∫⁻ z, f (x*z) ∂c) :=
    Measurable.lintegral_prod_right (by unfold Function.uncurry; fun_prop)
  rw [integrate a b _ hm, swapInt a b (fun x y => ∫⁻ z, f (x*y*z) ∂c)
    (hm.comp (measurable_fst.mul measurable_snd))]
  conv_lhs => rw [← lintegral_const_prob (μ := b) (∫⁻ x, ∫⁻ z, f (x*z) ∂c ∂a)]
  apply lintegral_congr_ae
  filter_upwards [hb] with y hy
  obtain ⟨h,hh,k,hk,rfl⟩ := hy
  rw [← shift a (fun x => x*h) (by fun_prop) (ha h hh).2 _ hm]
  apply lintegral_congr
  intro x
  simpa only [mul_assoc] using (shift c (fun z => k*z) (by fun_prop) (hc k hk).1
    (fun z => f (x*h*z)) (by fun_prop)).symm

lemma transport (a b : Measure G) [SFinite b] (c : G) :
    let u := fun g => c*g*c⁻¹
    conv (a.map u) (b.map u) = (conv a b).map u := by
  intro u
  have hu : Measurable u := by unfold u; fun_prop
  apply Measure.ext_of_lintegral
  intro f hf
  rw [integrate _ _ _ hf, lintegral_map hf hu, integrate a b (fun x => f (u x)) (hf.comp hu)]
  rw [lintegral_map (Measurable.lintegral_prod_right (by unfold Function.uncurry; fun_prop)) hu]
  apply lintegral_congr
  intro x
  rw [lintegral_map (by fun_prop) hu]
  simp only [u, mul_assoc, inv_mul_cancel_left]
end EH

set_option maxHeartbeats 5000000 in
theorem Conjectures.EdgePublic.HcAdjacentAveragesSegmentAbsorption : (by
  classical
  exact (∀ (F G : Type) [Field F] [Group G]
      [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
      (v : AddValuation F (WithTop ℝ)) (n d D : ℕ)
      (r : G →* (Matrix (Fin n) (Fin n) F)ˣ)
      (b : Fin n → ℚ) (μ : Fin n → (Fin d → ℝ) →ₗ[ℝ] ℝ)
      (m : ℝ) (J : (Fin d → ℝ) → Subgroup G),
    let X := Fin d → ℝ
    let M := Matrix (Fin n) (Fin n) F
    let a := fun g : G => (↑(r g):M)
    let β := fun i j (x : X) => μ i x-μ j x
    let w := fun (x : X) (B : M) => Finset.univ.inf (fun ij : Fin n × Fin n =>
      v (B ij.1 ij.2)+(((b ij.1:ℝ)-(b ij.2:ℝ)+β ij.1 ij.2 x:ℝ):WithTop ℝ))
    let fc := fun (t z : X) => ∀ i j, ∀ k : ℤ,
      (((k:ℝ)=(D:ℝ)*β i j t) → (k:ℝ)=(D:ℝ)*β i j z) ∧
      (((k:ℝ)<(D:ℝ)*β i j t ∧ (D:ℝ)*β i j t<(k:ℝ)+1) →
        (k:ℝ)≤(D:ℝ)*β i j z ∧ (D:ℝ)*β i j z≤(k:ℝ)+1)
    0 < D → 1/(D:ℝ) ≤ m →
    (∀ c : F, c≠0 → ∃ k : ℤ, v c=(((k:ℝ)/(D:ℝ):ℝ):WithTop ℝ)) →
    (∀ i j, ∃ k : ℤ, (D:ℝ)*((b i:ℝ)-(b j:ℝ))=k) →
    (∃ k : ℤ, (D:ℝ)*m=k) →
    (∀ x g, g ∈ J x ↔ (m:WithTop ℝ)<w x (a g-1)) →
    (∀ (q : Fin d → ℚ) x g, g ∈ J x → ∃ u ∈ J x, ∃ l ∈ J x, ∃ z ∈ J x,
      g=u*l*z ∧
      (∀ i j, μ i (fun k => (q k:ℝ))≤μ j (fun k => (q k:ℝ)) →
        a u i j=if i=j then 1 else 0) ∧
      (∀ i j, μ i (fun k => (q k:ℝ))≠μ j (fun k => (q k:ℝ)) → a l i j=0) ∧
      (∀ i j, μ j (fun k => (q k:ℝ))≤μ i (fun k => (q k:ℝ)) →
        a z i j=if i=j then 1 else 0)) →
    (∀ x y : X, (∀ i j, |β i j x-β i j y|≤1/(D:ℝ)) →
      ∀ h ∈ J y, ∀ g ∈ J x, h*g*h⁻¹ ∈ J x ∧ h⁻¹*g*h ∈ J x) ∧
    (∀ t z : X, fc t z → J z ≤ J t) ∧
    (∀ (x y : Fin d → ℚ) (s : ℝ) (z : X), 0≤ s → s≤1 →
      let xx : X := fun k => (x k:ℝ)
      let yy : X := fun k => (y k:ℝ)
      let t := (1-s) • xx+s • yy
      fc t z → ∀ g ∈ J z, ∃ h ∈ J yy, ∃ k ∈ J xx, g=h*k) ∧
    (∀ (c : G),
      let T := fun x => (J x).map (MulAut.conj c).toMonoidHom
      (∀ x y : X, (∀ i j, |β i j x-β i j y|≤1/(D:ℝ)) →
        ∀ h ∈ T y, ∀ g ∈ T x, h*g*h⁻¹ ∈ T x) ∧
      (∀ t z : X, fc t z → T z ≤ T t) ∧
      (∀ (x y : Fin d → ℚ) (s : ℝ) (z : X), 0≤ s → s≤1 →
        let xx : X := fun k => (x k:ℝ)
        let yy : X := fun k => (y k:ℝ)
        fc ((1-s) • xx+s • yy) z → ∀ g ∈ T z, ∃ h ∈ T yy, ∃ k ∈ T xx, g=h*k)) ∧
    ∀ (e : X → MeasureTheory.Measure G),
      (∀ x, MeasureTheory.IsProbabilityMeasure (e x) ∧ e x (J x:Set G)ᶜ=0 ∧
        ∀ h ∈ J x, (e x).map (fun g => h*g)=e x ∧
          (e x).map (fun g => g*h)=e x) →
      let cv := fun (a b : MeasureTheory.Measure G) =>
        (a.prod b).map (fun gh : G × G => gh.1*gh.2)
      (∀ x y : X, (∀ i j, |β i j x-β i j y|≤1/(D:ℝ)) →
        cv (e x) (e y)=cv (e y) (e x)) ∧
      (∀ (x y : Fin d → ℚ) (s : ℝ) (z : X), 0≤ s → s≤1 →
        let xx : X := fun k => (x k:ℝ)
        let yy : X := fun k => (y k:ℝ)
        fc ((1-s) • xx+s • yy) z →
          cv (e yy) (e xx)=cv (cv (e yy) (e z)) (e xx)) ∧
      ∀ c : G,
        let ee := fun x => (e x).map (fun g => c*g*c⁻¹)
        (∀ x y : X, (∀ i j, |β i j x-β i j y|≤1/(D:ℝ)) →
          cv (ee x) (ee y)=cv (ee y) (ee x)) ∧
        (∀ (x y : Fin d → ℚ) (s : ℝ) (z : X), 0≤ s → s≤1 →
          let xx : X := fun k => (x k:ℝ)
          let yy : X := fun k => (y k:ℝ)
          fc ((1-s) • xx+s • yy) z →
            cv (ee yy) (ee xx)=cv (cv (ee yy) (ee z)) (ee xx)))) := by
  classical
  intro F G _ _ _ _ _ _ _ _ v n d D r b μ m J X M a β w fc hD hm hv hb hd hJ htri
  let P := fun (x : X) i => (b i : ℝ) + μ i x
  have mem (x : X) (g : G) : g ∈ J x ↔ EH.good v (P x) m (a g-1) := by
    rw [hJ]
    unfold w EH.good
    rw [Finset.lt_inf_iff (WithTop.coe_lt_top _)]
    simp only [Finset.mem_univ, forall_const, Prod.forall, EH.threshold]
    unfold P β
    simp only [show ∀ i j, (b i:ℝ)-(b j:ℝ)+(μ i x-μ j x) =
        (b i:ℝ)+μ i x-((b j:ℝ)+μ j x) from fun i j => by ring]
  have near (x y : X) (h : ∀ i j, |β i j x-β i j y|≤1/(D:ℝ))
      (u : G) (hu : u ∈ J y) : EH.good v (P x) 0 (a u-1) := by
    intro i j
    apply lt_of_le_of_lt _ ((mem y u).mp hu i j)
    rw [WithTop.coe_le_coe]
    have he := (abs_le.mp (h i j)).1
    unfold P
    unfold β at he
    linarith
  have amul (g h : G) : a (g*h) = a g * a h := by simp [a]
  have conj (x y : X) (h : ∀ i j, |β i j x-β i j y|≤1/(D:ℝ))
      (u : G) (hu : u ∈ J y) (g : G) (hg : g ∈ J x) :
      u*g*u⁻¹ ∈ J x := by
    have hg' := (mem x g).mp hg
    have h₁ := EH.times v (near x y h u hu) hg'
    rw [zero_add, sub_mul, one_mul] at h₁
    have h₂ := EH.plus v h₁ hg'
    rw [sub_add_cancel] at h₂
    have h₃ := EH.times v h₂ (near x y h _ ((J y).inv_mem hu))
    rw [add_zero, mul_sub, mul_one] at h₃
    have h₄ := EH.plus v h₃ h₂
    rw [sub_add_cancel, mul_sub, mul_one, sub_mul, ← amul, ← amul, ← amul,
      mul_inv_cancel, show a 1 = 1 by simp [a]] at h₄
    exact (mem _ _).mpr h₄
  have normal (x y : X) (h : ∀ i j, |β i j x-β i j y|≤1/(D:ℝ))
      (u : G) (hu : u ∈ J y) (g : G) (hg : g ∈ J x) :
      u*g*u⁻¹ ∈ J x ∧ u⁻¹*g*u ∈ J x :=
    ⟨conj x y h u hu g hg, by simpa using conj x y h _ ((J y).inv_mem hu) g hg⟩
  have dp : (0:ℝ) < D := by exact_mod_cast hD
  have closure (t z : X) (hf : fc t z) : J z ≤ J t := by
    intro g hg
    apply (mem _ _).mpr
    intro i j
    have hz := (mem z g).mp hg i j
    by_cases he : (a g-1) i j = 0
    · rw [he, v.map_zero]
      exact WithTop.coe_lt_top _
    obtain ⟨k,hk⟩ := hv _ he
    obtain ⟨l,hl⟩ := hb i j
    obtain ⟨o,ho⟩ := hd
    rw [hk, WithTop.coe_lt_coe, lt_div_iff₀ dp] at hz ⊢
    unfold P at hz ⊢
    have ht := EH.face _ _ (hf i j) (o-l-k) (by
      push_cast
      unfold β
      linarith)
    push_cast at ht
    unfold β at ht
    linarith
  have move (t x : X) (g : G) (hg : g ∈ J t)
      (hs : ∀ i j, (a g-1) i j ≠ 0 → β i j t ≤ β i j x) : g ∈ J x := by
    apply (mem _ _).mpr
    intro i j
    by_cases he : (a g-1) i j = 0
    · rw [he, v.map_zero]
      exact WithTop.coe_lt_top _
    apply lt_of_le_of_lt _ ((mem t g).mp hg i j)
    rw [WithTop.coe_le_coe]
    have hh := hs i j he
    unfold β at hh
    unfold P
    linarith
  refine ⟨normal, closure, ?_⟩
  suffices segment : ∀ (x y : Fin d → ℚ) (s : ℝ) (z : X), 0≤ s → s≤1 →
        let xx : X := fun k => (x k:ℝ)
        let yy : X := fun k => (y k:ℝ)
        fc ((1-s) • xx+s • yy) z → ∀ g ∈ J z, ∃ h ∈ J yy, ∃ k ∈ J xx, g=h*k by
    refine ⟨segment, ?_, ?_⟩
    · intro c T
      refine ⟨?_, ?_, ?_⟩
      · rintro x y h _ ⟨u, hu, rfl⟩ _ ⟨g, hg, rfl⟩
        exact ⟨_, conj x y h u hu g hg, by simp only [map_mul, map_inv]⟩
      · intro t z h
        exact Subgroup.map_mono (closure t z h)
      · rintro x y s z hs ht xx yy hf _ ⟨g, hg, rfl⟩
        obtain ⟨u,hu,k,hk,rfl⟩ := segment x y s z hs ht hf g hg
        exact ⟨_, ⟨u,hu,rfl⟩, _, ⟨k,hk,rfl⟩, map_mul _ _ _⟩
    intro e he cv
    have prob (x : X) := (he x).1
    have supp (x : X) : ∀ᵐ g ∂(e x), g ∈ J x := MeasureTheory.ae_iff.mpr (he x).2.1
    have comm (x y : X) (h : ∀ i j, |β i j x-β i j y|≤1/(D:ℝ)) :
        EH.conv (e x) (e y) = EH.conv (e y) (e x) :=
      EH.commuteAvg _ _ _ _ (supp x) (supp y) (he x).2.2 (normal x y h)
    have ab (x y : Fin d → ℚ) (s : ℝ) (z : X) (hs : 0≤ s) (ht : s≤1) :
        let xx : X := fun k => (x k:ℝ)
        let yy : X := fun k => (y k:ℝ)
        fc ((1-s) • xx+s • yy) z →
          EH.conv (e yy) (e xx)=EH.conv (EH.conv (e yy) (e z)) (e xx) := by
      intro xx yy hf
      apply EH.absorb _ _ _ (J yy) (J xx) (he yy).2.2 (he xx).2.2
      exact (supp z).mono (segment x y s z hs ht hf)
    refine ⟨comm, ab, ?_⟩
    intro c ee
    constructor
    · intro x y h
      unfold cv ee
      change EH.conv _ _ = EH.conv _ _
      rw [EH.transport, EH.transport, comm x y h]
    · intro x y s z hs ht xx yy hf
      unfold cv ee
      change EH.conv _ _ = EH.conv (EH.conv _ _) _
      rw [EH.transport, EH.transport (e yy) (e z), EH.transport, ab x y s z hs ht hf]
  intro x y s z hs ht xx yy hf g hg
  let t := (1-s) • xx+s • yy
  let q : Fin d → ℚ := y-x
  obtain ⟨u,hu,l,hl,w',hw,eqg,up,mid,low⟩ := htri q t g (closure t z hf hg)
  have qe : (fun k => (q k:ℝ)) = yy-xx := by
    funext k
    exact Rat.cast_sub (y k) (x k)
  rw [qe] at up mid low
  have lin (i j : Fin n) : β i j t = (1-s)*β i j xx+s*β i j yy := by
    simp only [β,t,map_add,map_smul,smul_eq_mul]
    ring
  have left (i j : Fin n) (h : μ i (yy-xx) ≤ μ j (yy-xx)) :
      β i j t ≤ β i j xx := by
    rw [lin]
    rw [map_sub,map_sub] at h
    unfold β
    nlinarith
  refine ⟨u, move t yy u hu ?_, l*w', (J xx).mul_mem (move t xx l hl ?_)
    (move t xx w' hw ?_), eqg.trans (mul_assoc _ _ _)⟩
  · intro i j hn
    have hh : μ j (yy-xx) < μ i (yy-xx) := by
      by_contra! h
      exact hn (by rw [Matrix.sub_apply, up i j h, Matrix.one_apply, sub_self])
    rw [lin]
    rw [map_sub,map_sub] at hh
    unfold β
    nlinarith
  · intro i j hn
    apply left
    by_contra! h
    have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ h
    exact hn (by rw [Matrix.sub_apply, mid i j h.ne', Matrix.one_apply, ite_eq_right ne, sub_self])
  · intro i j hn
    apply left
    by_contra! h
    exact hn (by rw [Matrix.sub_apply, low i j h.le, Matrix.one_apply, sub_self])
