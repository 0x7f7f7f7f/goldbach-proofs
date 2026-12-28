import Mathlib
import Conjectures.SampleCompression.FiniteCoverMenu
import Conjectures.SampleCompression.MenuBlockDecoding
import Conjectures.SampleCompression.UniformToWeightedCover.Tensor
import Conjectures.SampleCompression.UniformToWeightedCover.Bounds

open Finset
private theorem forceCover {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (L : (J → K → ℝ) →ₗ[ℝ] (I → ℝ)) (z : ℝ)
    (h : ∀ p : I → ℝ, (∀ i, 0 ≤ p i) →
      ∃ q : J → K → ℝ, (∀ j, q j ∈ stdSimplex ℝ K) ∧
        (∑ i, p i) * z ≤ ∑ i, p i * L q i) :
    ∃ q : J → K → ℝ, (∀ j, q j ∈ stdSimplex ℝ K) ∧ ∀ i, z ≤ L q i := by
  classical
  let C : Set (J → K → ℝ) := {q | ∀ j, q j ∈ stdSimplex ℝ K}
  have hc : IsCompact C := isCompact_pi_infinite (s := fun _ : J => stdSimplex ℝ K)
    fun _ => isCompact_stdSimplex ℝ K
  have hv : Convex ℝ C := by
    intro x hx y hy a b ha hb he j
    exact convex_stdSimplex ℝ K (hx j) (hy j) ha hb he
  let d : I → ℝ := fun _ => z
  by_contra hn
  have hd : Disjoint (L '' C) (Set.Ici d) := by
    rw [Set.disjoint_left]
    rintro _ ⟨q,hq,rfl⟩ hq'
    exact hn ⟨q,hq,hq'⟩
  obtain ⟨f,u,v,hu,huv,hv'⟩ := geometric_hahn_banach_compact_closed
    (hv.linear_image L) (hc.image L.continuous_of_finiteDimensional)
    (convex_Ici d) isClosed_Ici hd
  have hfd := hv' d Set.self_mem_Ici
  let p : I → ℝ := fun i => f (Pi.single i 1)
  have hp : ∀ i, 0 ≤ p i := by
    intro i
    by_contra! hn'
    let a := (v - f d) / p i
    have ha : 0 ≤ a := div_nonneg_of_nonpos (by linarith) hn'.le
    have hm : d + a • (Pi.single i 1 : I → ℝ) ∈ Set.Ici d := by
      intro j
      simp only [Pi.add_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,le_add_iff_nonneg_right]
      split <;> simp [ha]
    have hlt := hv' _ hm
    rw [map_add,map_smul,smul_eq_mul] at hlt
    change v < f d + (v - f d) / p i * p i at hlt
    rw [div_mul_cancel₀ _ hn'.ne] at hlt
    linarith
  have hf : ∀ x : I → ℝ, f x = ∑ i, p i * x i := by
    intro x
    have eq : x = ∑ i, x i • (Pi.single i 1 : I → ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      _ = f (∑ i, x i • (Pi.single i 1 : I → ℝ)) := congrArg f eq
      _ = _ := by simp [map_sum,p,mul_comm]
  obtain ⟨q,hq,hh⟩ := h p hp
  have hlo := hu _ ⟨q,hq,rfl⟩
  rw [hf] at hlo hfd
  simp only [d,← Finset.sum_mul] at hfd
  linarith

set_option maxHeartbeats 1200000 in
private theorem discDual : (by
  classical
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let covers (X : Type) [Fintype X] (H : Set (X → Bool)) (r : ℕ) (z : ℝ) : Prop :=
    ∃ q : Finset (X × Bool) → (X → Bool) → ℝ,
      (∀ T f, 0 ≤ q T f) ∧ (∀ T, (∑ f, q T f) = 1) ∧
      ∀ S, real X H S →
        z^r ≤ ∑ T ∈ S.powerset, z^T.card *
          (∑ f : X → Bool, if (∀ x b, (x,b) ∈ S → f x = b) then q T f else 0)
  let Fits {X : Type} (f : X → Bool) (S : Finset (X × Bool)) :=
    ∀ x b, (x,b) ∈ S → f x = b
  let Dual (X : Type) [Fintype X] (F : Finset (Finset (X × Bool)))
      (p U : Finset (X × Bool) → ℝ) :=
    (∀ S ∈ F, 0 ≤ p S) ∧ ∀ T : Finset (X × Bool), ∀ f : X → Bool,
      (∑ S ∈ F, if T ⊆ S ∧ Fits f S then p S else 0) ≤ U T
  exact ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (k : ℕ) (z : ℝ),
    0 < z → z < 1 →
    (covers X H k z ↔
      ∀ (F : Finset (Finset (X × Bool))) (p U : Finset (X × Bool) → ℝ),
        (∀ S ∈ F, real X H S) → Dual X F p U →
        (∑ S ∈ F, p S) * z^k ≤ ∑ T : Finset (X × Bool), z^T.card * U T)) := by
  classical
  intro real covers Fits Dual X _ H k z hz _
  let R (S : Finset (X × Bool)) := ∃ f ∈ H, ∀ x b, (x,b) ∈ S → f x = b
  let fit (f : X → Bool) (S : Finset (X × Bool)) := ∀ x b, (x,b) ∈ S → f x = b
  let score (q : Finset (X × Bool) → (X → Bool) → ℝ) (S : Finset (X × Bool)) :=
      ∑ T ∈ S.powerset, z^T.card * (∑ f, if fit f S then q T f else 0)
  let weight (F : Finset (Finset (X × Bool))) (p : Finset (X × Bool) → ℝ)
      (T : Finset (X × Bool)) (f : X → Bool) :=
      ∑ S ∈ F, if T ⊆ S ∧ fit f S then p S else 0
  have exchange : ∀ F p q, (∑ S ∈ F, p S * score q S) =
      ∑ T, z^T.card * ∑ f, q T f * weight F p T f := by
    intro F p q
    have hs : ∀ S, p S * score q S = ∑ T : Finset (X × Bool),
        z^T.card * ∑ f, q T f * (if T ⊆ S ∧ fit f S then p S else 0) := by
      intro S
      have hpow : S.powerset = univ.filter (fun T => T ⊆ S) := by ext; simp
      unfold score
      rw [hpow,Finset.sum_filter,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T _
      by_cases ht : T ⊆ S
      · simp only [ht,if_true,true_and,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro f _
        by_cases hf : fit f S <;> simp [hf] <;> ring
      · simp [ht]
    simp_rw [hs]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T _
    rw [← Finset.mul_sum,Finset.sum_comm]
    simp only [weight,Finset.mul_sum]
  constructor
  · rintro ⟨q,hq,hs,hc⟩ F p U hF ⟨hp,hu⟩
    calc
      _ ≤ ∑ S ∈ F, p S * score q S := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun S h => mul_le_mul_of_nonneg_left (hc S (hF S h)) (hp S h)
      _ ≤ _ := by
        rw [exchange]
        refine Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hz.le _)
        calc
          _ ≤ ∑ f, q T f * U T :=
            Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hu T f) (hq T f)
          _ = _ := by rw [← Finset.sum_mul, hs,one_mul]
  intro h
  let F := univ.filter R
  let L : (Finset (X × Bool) → (X → Bool) → ℝ) →ₗ[ℝ] (↥F → ℝ) :=
    { toFun := fun q S => score q S.val
      map_add' := by
        intro q q'
        ext S
        simp only [score,Pi.add_apply,ite_add_zero,Finset.sum_add_distrib,mul_add]
      map_smul' := by
        intro c q
        ext S
        simp only [score, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T _
        apply Finset.sum_congr rfl
        intro f _
        by_cases hf : fit f S.val <;> simp [hf] <;> ring }
  have main : ∃ q : Finset (X × Bool) → (X → Bool) → ℝ, (∀ T, q T ∈ stdSimplex ℝ (X → Bool)) ∧
      ∀ S : ↥F, z^k ≤ L q S := by
    apply forceCover
    intro r hr
    let p (S : Finset (X × Bool)) := if h : S ∈ F then r ⟨S,h⟩ else 0
    have pp (S : ↥F) : p S = r S := by simp [p,S.property]
    choose g _ hg using fun T => Finset.exists_max_image univ (weight F p T) univ_nonempty
    let U := fun T => weight F p T (g T)
    have hh := h F p U (fun S hS => (Finset.mem_filter.mp hS).2)
      ⟨fun S hS => by simpa [p,hS] using hr ⟨S,hS⟩,fun T f => hg T f (mem_univ f)⟩
    let q (T : Finset (X × Bool)) (f : X → Bool) : ℝ := if g T = f then 1 else 0
    refine ⟨q,fun T => ⟨fun f => by simp [q]; split <;> simp,by simp [q]⟩,?_⟩
    have hv : (∑ S ∈ F, p S) * z^k ≤ ∑ S ∈ F, p S * score q S := by
      rw [exchange]
      simpa [q,U] using hh
    rw [Finset.sum_subtype F (fun _ => Iff.rfl),Finset.sum_subtype F (fun _ => Iff.rfl)] at hv
    simp_rw [pp] at hv
    exact hv
  obtain ⟨q,hq,hscore⟩ := main
  exact ⟨q,fun T => (hq T).1,fun T => (hq T).2,fun S hS =>
    hscore ⟨S,Finset.mem_filter.mpr ⟨mem_univ _,hS⟩⟩⟩



open Finset SC32
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {n : ℕ} {p : Sample X → ℝ} {z : ℝ} {D : Table X}

private def pack : (Fin n → Sample X) ≃ Sample (Fin n × X) :=
  Equiv.ofBijective assemble ⟨SC32.inj, SC32.split_key⟩

private lemma revenueTensor (hp : ∀ S, 0 ≤ p S) (hz : 0 ≤ z) (hd : optimal p z D)
    (E : Table (Fin n × X)) :
    revenue (fun S => ∏ i, p (pack.symm S i)) z E ≤ revenue p z D ^ n := by
  refine le_trans (le_of_eq ?_) (tensor hp hz hd E univ)
  unfold revenue
  rw [sum_comm,← Equiv.sum_comp (pack (n := n) (X := X))]
  apply sum_congr rfl
  intro s _
  rw [← Equiv.sum_comp (pack (n := n) (X := X))]
  apply sum_congr rfl
  intro t _
  unfold cell pay
  simp only [Equiv.symm_apply_apply]
  change (if assemble t ⊆ assemble s ∧ fits (E (assemble t)) (assemble s)
    then (∏ i, p (s i)) * z^(assemble t).card else 0) = _
  have hh : (assemble t ⊆ assemble s ∧ fits (E (assemble t)) (assemble s)) ↔
      ∀ i, t i ⊆ s i ∧ fits (fun x => E (assemble t) (i,x)) (s i) := by
    constructor
    · intro h i
      refine ⟨?_,fun x b hb => h.2 (i,x) b ((member ..).mpr hb)⟩
      rintro ⟨x,b⟩ hb
      exact (member ..).mp (h.1 ((member ..).mpr hb))
    · intro h
      constructor
      · rintro ⟨⟨i,x⟩,b⟩ hb
        exact (member ..).mpr ((h i).1 ((member ..).mp hb))
      · rintro ⟨i,x⟩ b hb
        exact (h i).2 x b ((member ..).mp hb)
  split
  · rename_i h
    rw [SC32.size,← prod_pow_eq_pow_sum,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => (if_pos ((hh.mp h) i)).symm
  · rename_i h
    rw [hh] at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    symm
    exact prod_eq_zero (mem_univ i) (if_neg (fun he => hi he.1 he.2))

private lemma charge (hp : ∀ S, 0 ≤ p S) (hz : 0 ≤ z) (h1 : z ≤ 1)
    (hd : optimal p z D) (G : Finset (Sample X)) {k q : ℕ} (hq : 0 < q)
    (E : Table (Fin q × X))
    (h : ∀ s : Fin q → Sample X, (∀ i, s i ∈ G) → ∃ m ≤ k*q, served E m (assemble s)) :
    (∑ S ∈ G, p S) * z^k ≤ revenue p z D := by
  let B (s : Fin q → ↥G) : Fin q → Sample X := fun i => (s i).val
  have hb : Function.Injective B := by
    intro a b e
    exact funext fun i => Subtype.ext (congrFun e i)
  apply (pow_le_pow_iff_left₀ (mul_nonneg (sum_nonneg (fun S _ => hp S)) (pow_nonneg hz _))
    (revenue_pos hp hz D) hq.ne').mp
  refine le_trans ?_ (tensor hp hz hd E (univ.image B))
  rw [sum_image hb.injOn,mul_pow,← pow_mul]
  have he : (∑ S ∈ G, p S)^q = ∑ s : Fin q → ↥G, ∏ i, p (B s i) := by
    rw [show (∑ S ∈ G,p S) = (∑ S : ↥G,p S.val) from (sum_attach G p).symm]
    simpa [B] using Fintype.prod_sum (fun (_ : Fin q) (S : ↥G) => p S.val)
  rw [he,sum_mul]
  apply sum_le_sum
  intro s _
  obtain ⟨m,hm,hs⟩ := h (B s) fun i => (s i).property
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz h1 hm)
    (prod_nonneg fun i _ => hp _)).trans (payment hp hz E _ hs)

private lemma budgetVC {H : Set (X → Bool)} {w : (X → Bool) → ℕ} {b : ℕ}
    (h : ∀ j : ℕ, SC32.vc {f | f ∈ H ∧ w f ≤ j} j) :
    SC32.vc {f : Fin n × X → Bool | (∀ i, (fun x => f (i,x)) ∈ H) ∧
      (∑ i, w (fun x => f (i,x))) ≤ b} b := by
  intro A hA
  let B (i : Fin n) := univ.filter fun x : X => (i,x) ∈ A
  have bad (i : Fin n) : ∃ f : X → Bool, ∀ g ∈ H, (∀ x ∈ B i, g x = f x) → (B i).card ≤ w g := by
    by_contra! hn
    have hb := h ((B i).card - 1) (B i) (fun f => by
      obtain ⟨g,hg,e,hlt⟩ := hn f
      exact ⟨g,⟨hg,by omega⟩,e⟩)
    obtain ⟨g,_,_,_⟩ := hn fun _ => true
    omega
  choose f hf using bad
  obtain ⟨g,⟨hg,hs⟩,e⟩ := hA (fun t => f t.1 t.2)
  have hc : A ⊆ univ.biUnion (fun i => (B i).image (Prod.mk i)) := by
    rintro ⟨i,x⟩ hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨x,by simp [B,hx],rfl⟩⟩
  exact (card_le_card hc).trans (card_biUnion_le.trans ((sum_le_sum
    (fun i _ => card_image_le.trans (hf i _ (hg i)
      (fun x hx => e (i,x) (mem_filter.mp hx).2)))).trans hs))

private lemma pick (A d : ℕ) (c : Sample X → ℕ)
    (hp : ∀ S, 0 ≤ p S) (hz : 0 < z) {R : ℝ} (hR : 0 ≤ R)
    (gap : R < ∑ S, p S * z^(A*c S)) :
    ∃ n b : ℕ, 0 < n ∧ d ≤ b ∧ ∃ G : Finset (Fin n → Sample X),
      (∀ s ∈ G, (∀ i, p (s i) ≠ 0) ∧ (∑ i, c (s i)) ≤ b) ∧
      R^n < (∑ s ∈ G, ∏ i, p (s i)) * z^(A*b) := by
  let M := ∑ S, c S
  let C := (z^(A*d))⁻¹
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (((M:ℝ)+1)*C) (show (1:ℝ)<2 by norm_num)
  by_contra! hn
  apply gap.not_ge
  apply root_bound (hR.trans gap.le) hR (1+L)
  intro n hpos
  let f (s : Fin n → Sample X) := ∑ i, c (s i)
  let W (s : Fin n → Sample X) := ∏ i, p (s i)
  let P (s : Fin n → Sample X) := ∏ i, p (s i) * z^(A*c (s i))
  let B := univ.filter (fun s : Fin n → Sample X => ∀ i, p (s i) ≠ 0)
  have hh : (∑ S, p S * z^(A*c S))^n = ∑ s ∈ B, P s := by
    have ht : (∑ S, p S * z^(A*c S))^n = ∑ s, P s := by
      simpa [P] using Fintype.prod_sum (fun (_ : Fin n) S => p S * z^(A*c S))
    rw [ht]
    symm
    apply sum_subset (subset_univ _)
    intro s _ hs
    simp [B] at hs
    obtain ⟨i,hi⟩ := hs
    exact prod_eq_zero (mem_univ i) (by rw [hi,zero_mul])
  have hf : ∀ s ∈ B, f s ∈ range (n*M+1) := by
    intro s _
    rw [mem_range,Nat.lt_succ_iff]
    calc
      _ ≤ ∑ _ : Fin n, M := sum_le_sum fun i _ => single_le_sum
        (f := c) (fun _ _ => Nat.zero_le _) (mem_univ (s i))
      _ = _ := by simp
  rw [hh,← sum_fiberwise_of_maps_to hf P]
  have hb (j : ℕ) : (∑ s ∈ B with f s = j, P s) ≤ C * R^n := by
    let G := B.filter fun s => f s = j
    have he (s) (hs : s ∈ G) : P s = W s * z^(A*j) := by
      have he' : f s = j := (mem_filter.mp hs).2
      unfold P W
      rw [prod_mul_distrib,prod_pow_eq_pow_sum,← mul_sum]
      rw [← he']
    have hh := hn n (j+d) hpos (by omega) G fun s hs => by
      obtain ⟨hB,hj⟩ := mem_filter.mp hs
      exact ⟨(mem_filter.mp hB).2,(show f s ≤ j+d by omega)⟩
    change (∑ s ∈ G, P s) ≤ _
    rw [sum_congr rfl he,← sum_mul]
    rw [Nat.mul_add,pow_add,← mul_assoc] at hh
    rw [mul_comm C]
    exact (le_div_iff₀ (by positivity : 0 < z^(A*d))).mpr hh |>.trans (by rw [div_eq_mul_inv])
  calc
    _ ≤ ∑ _ ∈ range (n*M+1), C * R^n := sum_le_sum (fun j _ => hb j)
    _ = ((n:ℝ)*M+1)*C*R^n := by simp [mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hR n)
      rw [pow_add,pow_one]
      have htwo : (2:ℝ) ≤ n+1 := by exact_mod_cast (show 2 ≤ n+1 by omega)
      have hle := hL.le.trans (pow_le_pow_left₀ (by norm_num) htwo L)
      calc
        _ ≤ (((n:ℝ)+1)*(M+1))*C := mul_le_mul_of_nonneg_right (by nlinarith) hC.le
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hle (by positivity)

set_option maxHeartbeats 1200000 in


private theorem ampPrice : (by
  classical
  let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
    ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let comp (X : Type) (H : Set (X → Bool)) (k : ℕ) : Prop :=
    ∃ (enc : Finset (X × Bool) → Finset (X × Bool)) (dec : Finset (X × Bool) → X → Bool),
      ∀ S, real X H S → enc S ⊆ S ∧ (enc S).card ≤ k ∧
        ∀ x b, (x,b) ∈ S → dec (enc S) x = b
  let joint (X : Type) (H : Set (X → Bool)) (n a : ℕ) : Prop :=
    comp (Fin n × X) {f | ∀ i, (fun x => f (i,x)) ∈ H} a
  let Fits {X : Type} (f : X → Bool) (S : Finset (X × Bool)) :=
    ∀ x b, (x,b) ∈ S → f x = b
  let Dual (X : Type) [Fintype X] (F : Finset (Finset (X × Bool)))
      (p U : Finset (X × Bool) → ℝ) :=
    (∀ S ∈ F, 0 ≤ p S) ∧ ∀ T : Finset (X × Bool), ∀ f : X → Bool,
      (∑ S ∈ F, if T ⊆ S ∧ Fits f S then p S else 0) ≤ U T
  let Layers (X : Type) (H : Set (X → Bool)) (w : (X → Bool) → ℕ) :=
    ∀ j : ℕ, vc X {h | h ∈ H ∧ w h ≤ j} j
  let Gap (A : ℕ) (X : Type) [Fintype X] (H : Set (X → Bool)) (w : (X → Bool) → ℕ) :=
    ∃ (z : ℝ) (F : Finset (Finset (X × Bool))) (c : Finset (X × Bool) → ℕ)
      (p U : Finset (X × Bool) → ℝ),
      0 < z ∧ z < 1 ∧
      (∀ S ∈ F, (∃ h ∈ H, Fits h S ∧ w h = c S) ∧
        ∀ h ∈ H, Fits h S → c S ≤ w h) ∧ Dual X F p U ∧
      (∑ T : Finset (X × Bool), z^T.card * U T) < ∑ S ∈ F, p S * z^(A*c S)
  let Budget (X : Type) (H : Set (X → Bool)) (w : (X → Bool) → ℕ) (n b : ℕ) :=
    {h : Fin n × X → Bool | (∀ i, (fun x => h (i,x)) ∈ H) ∧
      (∑ i, w (fun x => h (i,x))) ≤ b}
  exact ∀ (A : ℕ), 0 < A → ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (w : (X → Bool) → ℕ),
    Layers X H w → Gap A X H w →
    ∀ D : ℕ, ∃ n b : ℕ, 0 < n ∧ D ≤ b ∧ 0 < b ∧
      vc (Fin n × X) (Budget X H w n b) b ∧
      ∀ q : ℕ, 0 < q → ¬ joint (Fin n × X) (Budget X H w n b) q (A*b*q)) := by
  classical
  intro vc real comp joint Fits Dual Layers Gap Budget A _ X _ H w hL hG d
  obtain ⟨z,F,c,p,U,hz,h1,hf,⟨hp,hu⟩,hg⟩ := hG
  let v (S : Sample X) := if S ∈ F then p S else 0
  have hv (S : Sample X) : 0 ≤ v S := by
    unfold v
    split
    · apply hp; assumption
    · exact le_rfl
  obtain ⟨D,hd⟩ := best v z
  have hr : revenue v z D ≤ ∑ T, z^T.card * U T := by
    unfold revenue
    apply sum_le_sum
    intro T _
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hu T (D T)) (pow_nonneg hz.le _))
    rw [mul_sum]
    have hi : (∑ S, cell v z T (D T) S) = ∑ S ∈ F, cell v z T (D T) S := by
      symm
      apply sum_subset (subset_univ _)
      intro S _ hS
      simp [cell,v,hS]
    rw [hi]
    apply sum_congr rfl
    intro S hS
    by_cases ht : T ⊆ S ∧ SC32.fits (D T) S
    · have ht' : T ⊆ S ∧ Fits (D T) S := ht
      simp [cell,v,hS,ht,ht',mul_comm]
    · have ht' : ¬(T ⊆ S ∧ Fits (D T) S) := ht
      simp [cell,v,hS,ht,ht']
  have he : (∑ S ∈ F,p S * z^(A*c S)) = ∑ S,v S * z^(A*c S) := by
    calc
      _ = ∑ S ∈ F,v S * z^(A*c S) := sum_congr rfl fun S hS => by simp [v,hS]
      _ = _ := sum_subset (subset_univ _) (fun S _ hS => by simp [v,hS])
  rw [he] at hg
  obtain ⟨n,b,hn,hb,G,hg1,hg2⟩ :=
    pick A (d+1) c hv hz (revenue_pos hv hz.le D) (hr.trans_lt hg)
  refine ⟨n,b,hn,by omega,by omega,budgetVC hL,?_⟩
  rintro q hq ⟨enc,dec,good⟩
  let v' (S : Sample (Fin n × X)) := ∏ i, v (pack.symm S i)
  have hv' (S) : 0 ≤ v' S := prod_nonneg fun i _ => hv _
  obtain ⟨E,hE⟩ := best v' z
  let K := G.image (pack (n := n) (X := X))
  have hk (S : Sample (Fin n × X)) (hS : S ∈ K) :
      ∃ f ∈ Budget X H w n b, SC32.fits f S := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hS
    obtain ⟨hs1,hs2⟩ := hg1 s hs
    have hmem (i) : s i ∈ F := by
      by_contra hi
      exact hs1 i (by simp [v,hi])
    choose f hmc hfit hw using fun i => (hf _ (hmem i)).1
    refine ⟨fun t => f t.1 t.2,⟨hmc,?_⟩,?_⟩
    · simpa only [hw] using (show (∑ i, w (f i)) ≤ b by simp_rw [hw]; exact hs2)
    · rintro ⟨i,x⟩ y hy
      exact hfit i x y ((member ..).mp hy)
  have hc : (∑ S ∈ K, v' S) * z^(A*b) ≤ revenue v' z E := by
    apply charge hv' hz.le h1.le hE K hq dec
    intro s hs
    choose f hm hfit using fun i => hk _ (hs i)
    have hf' : real (Fin q × (Fin n × X)) {f | ∀ i, (fun x => f (i,x)) ∈ Budget X H w n b}
        (assemble s) := by
      refine ⟨fun t => f t.1 t.2,hm,?_⟩
      rintro ⟨i,x⟩ y hy
      exact hfit i x y ((member ..).mp hy)
    obtain ⟨ht,hlen,hdec⟩ := good _ hf'
    exact ⟨_,hlen,_,ht,rfl,hdec⟩
  have hq' : (∑ S ∈ K,v' S) = ∑ s ∈ G,∏ i,v (s i) := by
    unfold K
    rw [sum_image (Equiv.injective _).injOn]
    simp only [v',Equiv.symm_apply_apply]
  rw [hq'] at hc
  exact hg2.not_ge (hc.trans (revenueTensor hv hz.le hd E))


end

set_option maxHeartbeats 1600000 in

theorem Conjectures.SampleCompression.PricedJointEquivalence : (by
  let Joint : Prop := by
    classical
    let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
      ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
    let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
      ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
    let comp (X : Type) (H : Set (X → Bool)) (k : ℕ) : Prop :=
      ∃ (enc : Finset (X × Bool) → Finset (X × Bool)) (dec : Finset (X × Bool) → X → Bool),
        ∀ S, real X H S → enc S ⊆ S ∧ (enc S).card ≤ k ∧
          ∀ x b, (x,b) ∈ S → dec (enc S) x = b
    let joint (X : Type) (H : Set (X → Bool)) (n a : ℕ) : Prop :=
      comp (Fin n × X) {f | ∀ i, (fun x => f (i,x)) ∈ H} a
    exact ∃ A : ℕ, ∀ (X : Type), Finite X → ∀ (H : Set (X → Bool)) (d : ℕ),
      0 < d → vc X H d → ∃ n : ℕ, 0 < n ∧ joint X H n (A*d*n)
  let Discount : Prop := by
    classical
    let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
      ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
    let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
      ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
    let covers (X : Type) [Fintype X] (H : Set (X → Bool)) (r : ℕ) (z : ℝ) : Prop :=
      ∃ q : Finset (X × Bool) → (X → Bool) → ℝ,
        (∀ T f, 0 ≤ q T f) ∧ (∀ T, (∑ f, q T f) = 1) ∧
        ∀ S, real X H S →
          z^r ≤ ∑ T ∈ S.powerset, z^T.card *
            (∑ f : X → Bool, if (∀ x b, (x,b) ∈ S → f x = b) then q T f else 0)
    exact ∃ A : ℕ, 0 < A ∧ ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d : ℕ),
      0 < d → vc X H d → ∀ z : ℝ, 0 < z → z < 1 → covers X H (A*d) z
  let NoGap : Prop := by
    classical
    let vc (X : Type) (H : Set (X → Bool)) (d : ℕ) : Prop :=
      ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
    let Fits {X : Type} (f : X → Bool) (S : Finset (X × Bool)) :=
      ∀ x b, (x,b) ∈ S → f x = b
    let Dual (X : Type) [Fintype X] (F : Finset (Finset (X × Bool)))
        (p U : Finset (X × Bool) → ℝ) :=
      (∀ S ∈ F, 0 ≤ p S) ∧ ∀ T : Finset (X × Bool), ∀ f : X → Bool,
        (∑ S ∈ F, if T ⊆ S ∧ Fits f S then p S else 0) ≤ U T
    let Layers (X : Type) (H : Set (X → Bool)) (w : (X → Bool) → ℕ) :=
      ∀ j : ℕ, vc X {h | h ∈ H ∧ w h ≤ j} j
    let Gap (A : ℕ) (X : Type) [Fintype X] (H : Set (X → Bool)) (w : (X → Bool) → ℕ) :=
      ∃ (z : ℝ) (F : Finset (Finset (X × Bool))) (c : Finset (X × Bool) → ℕ)
        (p U : Finset (X × Bool) → ℝ),
        0 < z ∧ z < 1 ∧
        (∀ S ∈ F, (∃ h ∈ H, Fits h S ∧ w h = c S) ∧
          ∀ h ∈ H, Fits h S → c S ≤ w h) ∧ Dual X F p U ∧
        (∑ T : Finset (X × Bool), z^T.card * U T) < ∑ S ∈ F, p S * z^(A*c S)
    exact ∃ A : ℕ, 0 < A ∧ ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (w : (X → Bool) → ℕ),
      Layers X H w → ¬ Gap A X H w
  exact (Joint ↔ Discount) ∧ (Discount ↔ NoGap) ∧ (Joint ↔ NoGap)) := by
  classical
  intro Joint Discount NoGap
  have jn : Joint → NoGap := by
    rintro ⟨A,hA⟩
    refine ⟨A+1,by omega,?_⟩
    intro X _ H w hl hg
    obtain ⟨n,b,_,_,hb,hv,hno⟩ :=
      ampPrice (A+1) (by omega) X H w hl hg 1
    obtain ⟨q,hq,enc,dec,h⟩ := hA (Fin n × X) inferInstance _ b hb hv
    apply hno q hq
    refine ⟨enc,dec,?_⟩
    intro S hs
    obtain ⟨ht,he,hf⟩ := h S hs
    exact ⟨ht,he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ A))),hf⟩
  have nd : NoGap → Discount := by
    rintro ⟨A,ha,hA⟩
    refine ⟨A,ha,?_⟩
    intro X _ H d hd hv z hz h1
    apply (discDual X H (A*d) z hz h1).mpr
    intro F p U hF hu
    by_contra! he
    apply hA X H (fun _ => d)
    · intro j B hB
      obtain ⟨_,⟨_,hle⟩,_⟩ := hB (fun _ => false)
      exact (hv B (fun f => by
        obtain ⟨g,hg,h⟩ := hB f
        exact ⟨g,hg.1,h⟩)).trans hle
    refine ⟨z,F,fun _ => d,p,U,hz,h1,?_,hu,?_⟩
    · intro S hS
      obtain ⟨h,hm,hf⟩ := hF S hS
      exact ⟨⟨h,hm,hf,rfl⟩,fun _ _ _ => le_rfl⟩
    · rw [← Finset.sum_mul]
      exact he
  have dj : Discount → Joint := by
    rintro ⟨A,ha,hA⟩
    refine ⟨A+2,?_⟩
    intro X hfin H d hd hv
    letI := Fintype.ofFinite X
    by_cases he : H.Nonempty
    · let r : ℝ := ↑(A*d)
      have hr : 0 ≤ r := by dsimp [r]; positivity
      have hm := Conjectures.SampleCompression.FiniteCoverMenu X H he false r (r+1) hr
        (by linarith) (by
          intro z hz h1
          obtain ⟨q,hq,hs,hc⟩ := hA X H d hd hv z hz h1
          refine ⟨q,⟨hq,hs,by simp⟩,?_⟩
          intro S hS
          simpa only [r,Real.rpow_natCast] using hc S hS)
      obtain ⟨n,k,hn,hk,enc,dec,_,hc⟩ := Conjectures.SampleCompression.MenuBlockDecoding
        X H he false (r+1) (((A+2)*d : ℕ) : ℝ) (by linarith) (by
          have h : A*d+1 < (A+2)*d := by rw [Nat.add_mul]; omega
          dsimp [r]
          exact_mod_cast h) hm
      refine ⟨n,hn,enc,dec,?_⟩
      intro S hS
      obtain ⟨ht,hs,hf⟩ := hc S hS
      exact ⟨ht,hs.trans (by exact_mod_cast hk.le),hf⟩
    · refine ⟨1,by decide,fun _ => ∅,fun _ _ => false,?_⟩
      rintro S ⟨f,hf,_⟩
      exact (he ⟨_,hf 0⟩).elim
  exact ⟨⟨nd ∘ jn,dj⟩,⟨jn ∘ dj,nd⟩,⟨jn,dj ∘ nd⟩⟩
