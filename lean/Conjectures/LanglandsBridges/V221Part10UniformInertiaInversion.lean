import Mathlib

private theorem inertiaSuccPow {M : Type} [Monoid M] (x : M) (n : ℕ) :
    x ^ (n + 1) = x ^ n * x := pow_succ x n

namespace InertiaSteps

private lemma uiExpand (s a n : ℕ) :
    ∃ z : ℕ, (1+s*a)^n = 1+s*(a*n+s*z) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z + a*(a*n+s*z), ?_⟩
    rw [pow_succ, hz]
    ring

-- Keeping two prime factors in the initial modulus handles the prime two as well.
private lemma uiPower {ℓ s X a : ℕ} (hs : ℓ^2 ∣ s)
    (ha : ¬ ℓ ∣ a) (hx : X = 1+s*a) (j : ℕ) :
    ∃ b, ¬ ℓ ∣ b ∧ X^(ℓ^j) = 1 + (s*ℓ^j)*b := by
  induction j with
  | zero => exact ⟨a, ha, by simpa using hx⟩
  | succ j ih =>
    obtain ⟨b, hb, he⟩ := ih
    obtain ⟨z, hz⟩ := uiExpand (s*ℓ^j) b ℓ
    obtain ⟨d, hd⟩ := dvd_mul_of_dvd_left hs (ℓ^j)
    refine ⟨b+ℓ*(d*z), ?_, ?_⟩
    · intro hc
      exact hb ((Nat.dvd_add_iff_left (dvd_mul_right ℓ (d*z))).mpr hc)
    · rw [pow_succ, pow_mul, he, hz, ← mul_assoc s, hd]
      ring

private lemma uiCorrect {ℓ s a Y : ℕ} (hl : ℓ.Prime)
    (hs : ℓ ∣ s) (ha : ¬ ℓ ∣ a) (hy : s ∣ Y+1) :
    ∃ c : ℕ, s*ℓ ∣ Y*(1+s*a)^c+1 := by
  obtain ⟨d, hd⟩ := hy
  obtain ⟨c, _, hc⟩ := Nat.exists_mul_mod_eq_of_coprime d
    (hl.coprime_iff_not_dvd.mpr ha).symm hl.ne_zero
  obtain ⟨z, hz⟩ := uiExpand s a c
  have hz' : Nat.ModEq ℓ (a*c+s*z) d :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left hs z)).trans hc
  have hy' : ℓ ∣ Y+1 := dvd_trans hs ⟨d, hd⟩
  have hh : ℓ ∣ d+Y*(a*c+s*z) := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply ((hz'.mul_left Y).add_left d).trans
    rw [show d+Y*d = (Y+1)*d by ring]
    exact (dvd_mul_of_dvd_left hy' d).modEq_zero_nat
  refine ⟨c, ?_⟩
  rw [hz, show Y*(1+s*(a*c+s*z))+1 = (Y+1)+s*(Y*(a*c+s*z)) by ring, hd, ← mul_add]
  exact mul_dvd_mul_left s hh

private lemma uiSequence {ℓ X m : ℕ} (hl : ℓ.Prime) (hx : 1 < X)
    (hp : ℓ^2 ∣ X-1) (hm : X-1 ∣ m+1) :
    ∃ e : ℕ → ℕ, ∀ j, Nat.ModEq (ℓ^j) (e (j+1)) (e j) ∧
      ℓ^j ∣ m*X^(e j)+1 := by
  obtain ⟨t, ht⟩ := hp
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, mul_zero] at ht
    omega
  obtain ⟨v, a, ha, hv⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht0 ℓ hl.ne_one
  let s := ℓ^2 * ℓ^v
  have hs : ℓ^2 ∣ s := dvd_mul_right _ _
  have hs' : ℓ ∣ s := dvd_trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) hs
  have hX : X-1 = s*a := by rw [ht, hv, ← mul_assoc]
  have hx' : X = 1+s*a := by omega
  let V := fun j : ℕ => {e : ℕ // s*ℓ^j ∣ m*X^e+1}
  have base : s*ℓ^0 ∣ m*X^0+1 := by
    simp only [pow_zero, mul_one]
    exact dvd_trans ⟨a, hX⟩ hm
  have step : ∀ j, ∀ e : V j, ∃ f : V (j+1), Nat.ModEq (ℓ^j) f.val e.val := by
    intro j e
    obtain ⟨b, hb, he⟩ := uiPower hs ha hx' j
    obtain ⟨c, hc⟩ := uiCorrect hl (dvd_mul_of_dvd_left hs' (ℓ^j)) hb e.property
    refine ⟨⟨e.val + ℓ^j*c, ?_⟩, Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)⟩
    rw [pow_succ, ← mul_assoc s, pow_add, pow_mul, he, ← mul_assoc m]
    exact hc
  choose next hn using step
  let E : ∀ j, V j := Nat.rec (motive := V) ⟨0, base⟩ next
  refine ⟨fun j => (E j).val, fun j => ⟨hn j (E j), ?_⟩⟩
  exact dvd_trans (dvd_mul_left _ _) (E j).property

theorem arithmetic :
    ∀ (q ℓ D B : ℕ) (R : Finset ℕ),
      1 < q → ℓ.Prime → Nat.Coprime q ℓ → 0 < D → 0 < B →
      ∃ (n₁ m₀ : ℕ) (e : ℕ → ℕ → ℕ → ℕ),
        0 < n₁ ∧ D ∣ n₁ ∧ B.factorial ∣ n₁ ∧ D.totient ∣ n₁ ∧ 0 < m₀ ∧ D ∣ m₀ ∧
        ∀ r ∈ R, (0 < r →
          let good := fun m : ℕ => 0 < m ∧ m₀ ∣ m+1
          ∀ m, (good m → ∀ j : ℕ,
            Nat.ModEq (ℓ^j) (e r m (j+1)) (e r m j) ∧
            ℓ^j ∣ m * (q^r)^(n₁ * e r m j) + 1)) := by
  classical
  intro q ℓ D B R hq hl hc hD _
  let n := (ℓ^2).totient * (D * B.factorial * D.totient)
  have hn : 0 < n := Nat.mul_pos (Nat.totient_pos.mpr (pow_pos hl.pos _))
    (Nat.mul_pos (Nat.mul_pos hD (Nat.factorial_pos _)) (Nat.totient_pos.mpr hD))
  have hqn : Nat.ModEq (ℓ^2) (q^n) 1 := by
    unfold n
    rw [pow_mul]
    simpa using (Nat.ModEq.pow_totient (hc.pow_right 2)).pow (D * B.factorial * D.totient)
  let f := fun r : ℕ => (q^(max r 1))^n - 1
  let M := ∏ r ∈ R, f r
  have hM : 0 < M := by
    apply Finset.prod_pos
    intro r _
    exact Nat.sub_pos_of_lt (Nat.one_lt_pow hn.ne' (Nat.one_lt_pow (by omega) hq))
  have hseq : ∀ r m : ℕ, ∃ e : ℕ → ℕ,
      r ∈ R → 0 < r → M ∣ m+1 → ∀ j,
      Nat.ModEq (ℓ^j) (e (j+1)) (e j) ∧ ℓ^j ∣ m*(q^r)^(n*e j)+1 := by
    intro r m
    by_cases hg : r ∈ R ∧ 0 < r ∧ M ∣ m+1
    · obtain ⟨hr, hr0, hm⟩ := hg
      have hp : ℓ^2 ∣ (q^r)^n - 1 := by
        have he : Nat.ModEq (ℓ^2) ((q^r)^n) 1 := by
          rw [← pow_mul, mul_comm r, pow_mul]
          simpa using hqn.pow r
        exact he.symm.dvd'
      have hf : (q^r)^n - 1 ∣ M := by
        simpa only [f, M, max_eq_left (show 1 ≤ r from hr0)] using (Finset.dvd_prod_of_mem f hr)
      obtain ⟨e, he⟩ := uiSequence hl (Nat.one_lt_pow hn.ne' (Nat.one_lt_pow hr0.ne' hq))
        hp (dvd_trans hf hm)
      refine ⟨e, fun _ _ _ j => ?_⟩
      rw [pow_mul]
      exact he j
    · exact ⟨fun _ => 0, fun hr hr0 hm => (hg ⟨hr, hr0, hm⟩).elim⟩
  choose e he using hseq
  exact ⟨n, D*M, e, hn, dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _,
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,
    dvd_mul_of_dvd_right (dvd_mul_left _ _) _, Nat.mul_pos hD hM, dvd_mul_right _ _,
    fun r hr hr0 m hm => he r m hr hr0 (dvd_trans (dvd_mul_left _ _) hm.2)⟩

theorem combine (D ℓ j x : ℕ) (hl : ℓ.Prime) (hd : 0 < D)
    (hdx : D ∣ x) (hlx : ℓ^(D+j) ∣ x) : D * ℓ^j ∣ x := by
  obtain ⟨v, d, hdiv, hD⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' ℓ hl.ne_one
  have hv : v ≤ D := le_trans (Nat.lt_pow_self hl.one_lt).le
    (Nat.le_of_dvd hd ⟨d, hD⟩)
  have he : ℓ^(v+j) ∣ x := dvd_trans (pow_dvd_pow ℓ (Nat.add_le_add_right hv j)) hlx
  have hdx' : d ∣ x := dvd_trans (by rw [hD]; exact dvd_mul_left d _) hdx
  rw [hD, mul_comm (ℓ^v), mul_assoc, ← pow_add]
  exact ((hl.coprime_iff_not_dvd.mpr hdiv).symm.pow_right _).mul_dvd_of_dvd_of_dvd hdx' he

end InertiaSteps

namespace InertiaSteps

variable {Q : Type} [Group Q] {H : ℕ → Type} [∀ j, Group (H j)] (π : ∀ j, Q →* H j)

lemma eq_down (hd : ∀ j, (π (j+1)).ker ≤ (π j).ker) (j : ℕ) {x y : Q}
    (h : π (j+1) x = π (j+1) y) : π j x = π j y := by
  have he : x * y⁻¹ ∈ (π (j+1)).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  have hh := hd j he
  rwa [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hh

private lemma iter_conj {M : Type} [Group M] (G T : M) (a : ℕ)
    (h : G*T*G⁻¹ = T^a) (i m : ℕ) :
    G^i * T^m * (G^i)⁻¹ = T^(m*a^i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc
      _ = G * (G^i * T^m * (G^i)⁻¹) * G⁻¹ := by
        simp only [pow_succ' G, mul_inv_rev, mul_assoc]
      _ = _ := by
        rw [ih, ← conj_pow, h, ← pow_mul, pow_succ]
        congr 1
        ring

theorem power_pair (D ℓ q : ℕ) (g t : Q) (a : ℕ → ℕ)
    (hsep : ∀ x y, (∀ j, π j x = π j y) → x = y)
    (hp : ∀ x j, π j x ^ (D * ℓ^j) = 1)
    (ha : ∀ j, Nat.Coprime (a j) D ∧ Nat.ModEq (ℓ^(D+j)) (a j) q ∧
      π j (g*t*g⁻¹) = π j t ^ a j) :
    g*t^D*g⁻¹ = (t^D)^q ∧
      ∀ j i m : ℕ, π j (g^i * t^m * (g^i)⁻¹) = π j t ^ (m * (a j)^i) := by
  constructor
  · apply hsep
    intro j
    rw [← conj_pow, map_pow, (ha j).2.2, map_pow, map_pow, ← pow_mul, mul_comm (a j), pow_mul]
    have he : Nat.ModEq (ℓ^j) (a j) q :=
      (ha j).2.1.of_dvd (pow_dvd_pow ℓ (Nat.le_add_left j D))
    exact pow_eq_pow_of_modEq he (by rw [← pow_mul]; exact hp t j)
  · intro j i m
    have he := (ha j).2.2
    simp only [map_mul, map_inv, map_pow] at he ⊢
    exact iter_conj _ _ _ he i m

variable [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
  (ho : ∀ j, IsOpen ((π j).ker : Set Q)) (hd : ∀ j, (π (j+1)).ker ≤ (π j).ker)

include ho hd

-- The fibers are translates of open subgroups, hence compact and closed.
lemma compact_limit (x : ℕ → Q) (S : Set Q) (hs : IsClosed S) (hx : ∀ j, x j ∈ S)
    (he : ∀ j, π j (x (j+1)) = π j (x j)) :
    ∃ b ∈ S, ∀ j, π j b = π j (x j) := by
  let F : ℕ → Set Q := fun j => S ∩ {b | π j b = π j (x j)}
  have hcl (j) : IsClosed (F j) := by
    apply hs.inter
    have heq : {b : Q | π j b = π j (x j)} =
        (fun b => b * (x j)⁻¹) ⁻¹' ((π j).ker : Set Q) := by
      ext b
      simp [MonoidHom.mem_ker, mul_inv_eq_one]
    rw [heq]
    exact ((π j).ker.isClosed_of_isOpen (ho j)).preimage
      (continuous_id.mul continuous_const)
  have hsub (j) : F (j+1) ⊆ F j :=
    fun _ hb => ⟨hb.1, (eq_down π hd j hb.2).trans (he j)⟩
  obtain ⟨b,hb⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    hsub (fun j => ⟨x j,hx j,rfl⟩) (hcl 0).isCompact hcl
  rw [Set.mem_iInter] at hb
  exact ⟨b, (hb 0).1, fun j => (hb j).2⟩

lemma compact_closure (hsep : ∀ x y, (∀ j, π j x = π j y) → x = y)
    (x : Q) (S : Set Q) (h : ∀ j, ∃ y ∈ S, π j y = π j x) : x ∈ closure S := by
  choose y hy he using h
  obtain ⟨b,hb,hbe⟩ := compact_limit π ho hd y (closure S) isClosed_closure
    (fun j => subset_closure (hy j))
    (fun j => (eq_down π hd j (he (j+1))).trans (he j).symm)
  exact hsep b x (fun j => (hbe j).trans (he j)) ▸ hb

end InertiaSteps

namespace InertiaSteps

theorem fixed_power (Q : Type) [Group Q] (A : Type) [Monoid A] (ρ : Q →* A)
    (g : Q) (s : A) (B i : ℕ) (hB : 0 < B) (hs : s^B = 1)
    (hi : ρ g * s * ρ (g⁻¹) = s^i) : Commute (ρ (g^B.factorial)) s := by
  classical
  let T : A →* A := {
    toFun := fun x => ρ g * x * ρ (g⁻¹)
    map_one' := by rw [mul_one,←map_mul,mul_inv_cancel,map_one]
    map_mul' := by
      intro a b
      have h : ρ (g⁻¹)*ρ g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
      simp only [mul_assoc, ← mul_assoc (ρ (g⁻¹)) (ρ g), h, one_mul] }
  have hT : Function.Injective T := by
    intro a b h
    exact ((Group.isUnit g).map ρ).mul_left_cancel
      (((Group.isUnit (g⁻¹)).map ρ).mul_right_cancel h)
  let p : Fin B → A := fun j => s^j.val
  let V := Set.range p
  have hm (n : ℕ) : s^n ∈ V := by
    refine ⟨⟨n % B,Nat.mod_lt n hB⟩,?_⟩
    change s^(n % B) = s^n
    calc
      s^(n % B) = s^(n % B) * (s^B)^(n/B) := by rw [hs,one_pow,mul_one]
      _ = _ := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
  have hmem (x : ↥V) : T x.val ∈ V := by
    obtain ⟨j,hj⟩ := x.property
    rw [← hj]
    change T (s^j.val) ∈ V
    rw [map_pow, show T s = s^i from hi, ← pow_mul]
    exact hm _
  let f : ↥V → ↥V := fun x => ⟨T x.val, hmem x⟩
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext (hT (congrArg Subtype.val hab))
  let x : ↥V := ⟨s, by simpa using hm 1⟩
  have hl : Function.minimalPeriod f x ≤ B :=
    Function.minimalPeriod_le_card.trans ((Fintype.card_range_le p).trans (Fintype.card_fin _).le)
  have hp := Function.minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts x)
  have hh : f^[B.factorial] x = x :=
    Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr (Nat.dvd_factorial hp hl)
  have hlift (m : ℕ) : (f^[m] x).val * ρ (g^m) = ρ (g^m) * s := by
    induction m with
    | zero => simp [x]
    | succ m ih =>
      rw [Function.iterate_succ_apply',pow_succ',map_mul]
      change ρ g * (f^[m] x).val * ρ (g⁻¹) * (ρ g * ρ (g^m)) = _
      have he : ρ (g⁻¹)*ρ g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
      rw [mul_assoc, ←mul_assoc (ρ (g⁻¹)), he, one_mul, mul_assoc, ih, mul_assoc]
  have ht := hlift B.factorial
  rw [hh] at ht
  exact ht.symm

end InertiaSteps

noncomputable section
namespace InertiaSteps

abbrev Mat (k : Type) (d : ℕ) := Matrix (Fin d) (Fin d) k

variable {k : Type} [Field k] {d : ℕ}

lemma nil_pow {x : Mat k d} (hx : IsNilpotent x) : x^d = 0 := by
  have hh := (hx.map Matrix.toLinAlgEquiv').charpoly_eq_X_pow_finrank
  change x.toLin'.charpoly = Polynomial.X ^ Module.finrank k (Fin d → k) at hh
  rw [Matrix.charpoly_toLin', Module.finrank_pi, Fintype.card_fin] at hh
  simpa [hh] using x.aeval_self_charpoly

variable [IsAlgClosed k]

private lemma spec_card (x : Mat k d) : x.charpoly.roots.card = d := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin]

private lemma spec_cayley (x : Mat k d)
    (hs : ∀ c ∈ spectrum k x, c = 1) : (x-1)^d = 0 := by
  have hr : x.charpoly.roots = Multiset.replicate d 1 :=
    Multiset.eq_replicate.mpr ⟨spec_card x, fun c hc =>
      hs c (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
        ((Polynomial.mem_roots x.charpoly_monic.ne_zero).mp hc))⟩
  have hh := x.aeval_self_charpoly
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic x.charpoly_monic, hr] at hh
  simpa using hh

private lemma spec_period (x : Mat k d) (q : ℕ) (hq : 1 < q)
    (hs : spectrum k (x^q) = spectrum k x) (c : k) (hc : c ∈ spectrum k x) :
    ∃ n : ℕ, 0 < n ∧ n ≤ d ∧ c^(q^n) = c := by
  classical
  let V := x.charpoly.roots.toFinset
  have he (a : k) : a ∈ V ↔ a ∈ spectrum k x := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, ← Polynomial.mem_roots x.charpoly_monic.ne_zero]
    exact Multiset.mem_toFinset
  let f : ↥V → ↥V := fun a =>
    ⟨a.val^q, (he _).mpr (hs ▸ spectrum.pow_mem_pow x q ((he _).mp a.property))⟩
  have hsur : Function.Surjective f := by
    intro y
    have hy := (he _).mp y.property
    rw [← hs, spectrum.map_pow_of_pos _ (show 0 < q by omega)] at hy
    obtain ⟨z,hz,hzy⟩ := hy
    exact ⟨⟨z,(he _).mpr hz⟩, Subtype.ext hzy⟩
  let a : ↥V := ⟨c,(he _).mpr hc⟩
  let n := Function.minimalPeriod f a
  have hinj := Finite.injective_iff_surjective.mpr hsur
  have hpos : 0 < n :=
    Function.minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts a)
  have hle : n ≤ d := by
    refine Function.minimalPeriod_le_card.trans ?_
    rw [Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans (spec_card x).le
  have hv (j : ℕ) : (f^[j] a).val = c^(q^j) := by
    induction j with
    | zero => simp [a]
    | succ j ih =>
      rw [Function.iterate_succ_apply',pow_succ,pow_mul]
      exact congrArg (· ^ q) ih
  refine ⟨n,hpos,hle,?_⟩
  rw [← hv]
  exact congrArg Subtype.val (show f^[n] a = a from Function.isPeriodicPt_minimalPeriod _ _)

lemma spec_unipotent (x : Mat k d) (q : ℕ) (hq : 1 < q) (hx : IsUnit x)
    (hs : spectrum k (x^q) = spectrum k x) :
    let L := ∏ i ∈ Finset.range d, (q^(i+1)-1)
    0 < L ∧ (x^L - 1)^d = 0 := by
  intro L
  have hL : 0 < L := Finset.prod_pos fun i _ =>
    Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero i) hq)
  refine ⟨hL,spec_cayley _ ?_⟩
  intro b hb
  rw [spectrum.map_pow_of_pos _ hL] at hb
  obtain ⟨a,ha,rfl⟩ := hb
  have hnz : a ≠ 0 := fun he => (spectrum.zero_notMem_iff k).mpr hx (he ▸ ha)
  obtain ⟨n,hn,hn',he⟩ := spec_period x q hq hs a ha
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hz : a^(q^(i+1)-1) = 1 := by
    apply mul_right_cancel₀ hnz
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_lt_pow (Nat.succ_ne_zero i) hq).le,
      one_mul, he]
  have hv : q^(i+1)-1 ∣ L := Finset.dvd_prod_of_mem
    (fun j => q^(j+1)-1) (Finset.mem_range.mpr hn')
  obtain ⟨j,hj⟩ := hv
  change a ^ L = 1
  rw [hj,pow_mul,hz,one_pow]

end InertiaSteps
end

noncomputable section
namespace InertiaSteps

open IsNilpotent
variable {R : Type} [Ring R] [Algebra ℚ R]

lemma exp_comm {a b : R} (h : Commute a b) : Commute a (exp b) :=
  Commute.sum_right _ _ _ fun i _ => (h.pow_right i).smul_right _

private lemma exp_tail {x : R} (h : IsNilpotent x) :
    ∃ y : R, Commute x y ∧ exp x = 1 + x + x^2*y := by
  obtain ⟨k,hk⟩ := h
  let y : R := ∑ j ∈ Finset.range k, (((2+j).factorial : ℚ)⁻¹) • x^j
  refine ⟨y,Commute.sum_right _ _ _ fun j _ =>
    ((Commute.refl x).pow_right j).smul_right _, ?_⟩
  rw [exp_eq_sum (pow_eq_zero_of_le (show k ≤ 2+k by omega) hk),
    Finset.sum_range_add]
  congr 1
  · simp [Finset.sum_range_succ]
  · dsimp [y]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_smul_comm,pow_add]

lemma exp_nil_inj {x y : R} (hx : IsNilpotent x) (hy : IsNilpotent y)
    (hxy : Commute x y) (he : exp x = exp y) : x = y := by
  have hnil := hxy.neg_right.isNilpotent_add hx hy.neg
  have ht : exp (x + -y) = 1 := by
    rw [exp_add_of_commute hxy.neg_right hx hy.neg, he, exp_mul_exp_neg_self hy]
  obtain ⟨b,hb,hab⟩ := exp_tail hnil
  have hp : (x + -y) * (1 + (x + -y) * b) = 0 := by
    rw [mul_add,mul_one,←mul_assoc,←sq]
    rw [hab,add_assoc] at ht
    exact add_left_cancel (ht.trans (add_zero _).symm)
  have hunit := (hb.isNilpotent_mul_right hnil).isUnit_one_add
  have hz : x + -y = 0 := hunit.mul_right_cancel (hp.trans (zero_mul _).symm)
  exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])

private lemma log_ind (m : ℕ) (x : R) (hx : x^(m+1) = 0) :
    ∃ y : R, IsNilpotent y ∧ exp y = 1+x ∧ ∀ v : R, Commute v x → Commute v y := by
  induction m generalizing x with
  | zero =>
    simp only [zero_add,pow_one] at hx
    exact ⟨0,IsNilpotent.zero,by rw [exp_zero,hx,add_zero],fun _ _ => Commute.zero_right _⟩
  | succ n ih =>
    have hn : IsNilpotent x := ⟨_,hx⟩
    let r := (1+x)*exp (-x)-1
    have hc (v : R) (hv : Commute v x) : Commute v r :=
      (((Commute.one_right _).add_right hv).mul_right (exp_comm hv.neg_right)).sub_right
        (Commute.one_right _)
    have hr : r^(n+1) = 0 := by
      obtain ⟨b,hb,he⟩ := exp_tail hn
      have hf : r = x^2*(-b*exp (-x)) := by
        calc
          r = (1+x)*exp (-x)-exp x*exp (-x) := by rw [exp_mul_exp_neg_self hn]
          _ = _ := by rw [he, add_mul, neg_mul]; noncomm_ring
      have hs := ((hb.neg_right).mul_right (exp_comm (Commute.refl x).neg_right)).pow_left 2
      rw [hf, hs.mul_pow, ← pow_mul, pow_eq_zero_of_le
        (show n+1+1 ≤ 2*(n+1) by omega) hx, zero_mul]
    obtain ⟨w,hw,hew,hcw⟩ := ih r hr
    have hwx := (hcw x (hc x (Commute.refl x))).symm
    refine ⟨w+x,hwx.isNilpotent_add hw hn, ?_, fun v hv => (hcw v (hc v hv)).add_right hv⟩
    rw [exp_add_of_commute hwx hw hn,hew]
    dsimp [r]
    rw [add_sub_cancel, mul_assoc, exp_neg_mul_exp_self hn,mul_one]

lemma take_log {x : R} (hx : IsNilpotent (x-1)) :
    ∃ y : R, IsNilpotent y ∧ exp y = x ∧ ∀ v : R, Commute v x → Commute v y := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨y,hy,he,hc⟩ := log_ind m (x-1) (pow_eq_zero_of_le (Nat.le_succ _) hm)
  exact ⟨y,hy,by simpa using he,fun v hv => hc v (hv.sub_right (Commute.one_right _))⟩

lemma exp_nsmul {x : R} (hx : IsNilpotent x) (n : ℕ) :
    exp (n • x) = exp x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, exp_add_of_commute ((Commute.refl x).smul_left n) (hx.smul n) hx,
      ih,inertiaSuccPow]

lemma torsion_unipotent {v : R} {L : ℕ} (hL : 0 < L)
    (hu : IsNilpotent (v-1)) (hv : v^L = 1) : v = 1 := by
  obtain ⟨y,hy,he,_⟩ := take_log hu
  have hy0 : L • y = 0 :=
    exp_nil_inj (hy.smul L) IsNilpotent.zero (Commute.zero_right _) (by
      rw [exp_nsmul hy,he,hv,exp_zero])
  have hh : y = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℚ,smul_eq_zero] at hy0
    exact hy0.resolve_left (by exact_mod_cast hL.ne')
  rw [← he,hh,exp_zero]

lemma torsion_close {x y : R} {L : ℕ} (hL : 0 < L)
    (hx : x^L = 1) (hy : y^L = 1) (hxy : Commute x y)
    (hu : IsNilpotent (x-y)) : x = y := by
  let z := y^(L-1)
  have hzy : z*y = 1 := by
    dsimp [z]
    rw [← inertiaSuccPow, Nat.sub_add_cancel hL, hy]
  have hyz : y*z = 1 := (Commute.self_pow y _).eq.trans hzy
  have hcz : Commute x z := hxy.pow_right _
  have h1 : (x*z)^L = 1 := by
    rw [hcz.mul_pow,hx,one_mul]
    dsimp [z]
    rw [pow_right_comm,hy,one_pow]
  have h2 : IsNilpotent (x*z - 1) := by
    rw [← hyz, ← sub_mul]
    exact (hcz.sub_left (Commute.self_pow _ _)).isNilpotent_mul_right hu
  have h3 := torsion_unipotent hL h2 h1
  exact (show x = x*z*y by rw [mul_assoc,hzy,mul_one]).trans (by rw [h3,one_mul])

lemma exp_unique {x y : R} (hx : IsNilpotent x) (hy : IsNilpotent y)
    (he : exp x = exp y) : x = y := by
  obtain ⟨z,hz,hze,hcz⟩ := take_log hx.isNilpotent_exp_sub_one
  have hz1 : x = z := exp_nil_inj hx hz (hcz x (exp_comm (Commute.refl x))) hze.symm
  have hz2 : y = z := exp_nil_inj hy hz (hcz y (by rw [he]; exact exp_comm (Commute.refl y)))
    (hze.trans he).symm
  exact hz1.trans hz2.symm

end InertiaSteps
end

noncomputable section
namespace InertiaSteps

variable {R : Type} [Ring R]

def reframe (g : Rˣ) : R →+* R where
  toFun x := (↑g:R)*x*(↑g⁻¹:R)
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by rw [mul_add, add_mul]
  map_mul' x y := by simp [mul_assoc]

variable [Algebra ℚ R]
open IsNilpotent

lemma split_inertia {T : R} (g : Rˣ) {q L : ℕ} (hL : 0 < L)
    (hu : IsNilpotent (T^L-1)) (ht : reframe g (T^L) = (T^L)^q) :
    ∃ s n : R, s^L = 1 ∧ IsNilpotent n ∧ Commute s n ∧
      T = s * exp n ∧ reframe g n = q • n := by
  obtain ⟨y,hy,hey,hcy⟩ := take_log hu
  have htY := hcy T (Commute.self_pow _ _)
  let n : R := (L : ℚ)⁻¹ • y
  have hn : IsNilpotent n := hy.smul _
  have htn : Commute T n := htY.smul_right _
  have hl : L • n = y := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact smul_inv_smul₀ (by exact_mod_cast hL.ne') y
  have hen : exp n ^ L = T^L := by rw [← exp_nsmul hn,hl,hey]
  let s := T * exp (-n)
  have hs : s^L = 1 := by
    dsimp [s]
    rw [(exp_comm htn.neg_right).mul_pow, ← hen, ← (exp_comm
      (exp_comm (Commute.refl n).neg_right.symm).symm).mul_pow,
      exp_mul_exp_neg_self hn, one_pow]
  have hes : T = s * exp n := by
    dsimp [s]
    rw [mul_assoc,exp_neg_mul_exp_self hn,mul_one]
  refine ⟨s, n, hs, hn, htn.mul_left (exp_comm (Commute.refl n).neg_right).symm,
    hes, ?_⟩
  have he : reframe g y = q • y := by
    apply exp_unique (hy.map _) (hy.smul q)
    rw [← hy.map_exp,exp_nsmul hy,hey,ht]
  dsimp [n]
  rw [map_rat_smul,he,smul_comm]

lemma pow_unipotent {s n : R} (hn : IsNilpotent n) (hc : Commute s n)
    (j : ℕ) : IsNilpotent ((s*exp n)^j - s^j) := by
  rw [(exp_comm hc).mul_pow,← exp_nsmul hn,← mul_sub_one]
  exact ((exp_comm ((hc.pow_left j).smul_right j)).sub_right (Commute.one_right _)).isNilpotent_mul_left
    (hn.smul j).isNilpotent_exp_sub_one

lemma torsion_spec {s n w : R} {L : ℕ} (hL : 0 < L) (hs : s^L = 1) (hw : w^L = 1)
    (hn : IsNilpotent n) (hsn : Commute s n) (hwn : Commute w n)
    (hwte : Commute w (s * exp n)) (hu : IsNilpotent (s*exp n-w)) : s = w := by
  have hws : Commute w s := by
    have hp := hwte.mul_right (exp_comm hwn.neg_right)
    simpa only [mul_assoc, exp_mul_exp_neg_self hn, mul_one] using hp
  have hsx : Commute s (s*exp n) := (Commute.refl s).mul_right (exp_comm hsn)
  have hk : IsNilpotent (s*exp n - s) := by simpa using pow_unipotent hn hsn 1
  have hb : Commute (s*exp n-s) (s*exp n-w) :=
    ((Commute.refl (s*exp n)).sub_left hsx).sub_right (hwte.sub_right hws).symm
  have ht := hb.neg_left.isNilpotent_add hk.neg hu
  apply torsion_close hL hs hw hws.symm
  rwa [show s-w = -(s*exp n-s)+(s*exp n-w) by abel]

end InertiaSteps
end

noncomputable section
namespace InertiaSteps
open IsNilpotent

private lemma torsion_closed {Q k : Type} [Group Q] [TopologicalSpace Q]
    [Field k] [CharZero k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
    {d L q : ℕ} (ρ : Q →* Mat k d) (hρ : Continuous ρ)
    (t x : Q) (hcl : x ∈ closure (Set.range (fun i : ℕ => t^i)))
    (g : (Mat k d)ˣ) (hx : ρ x = reframe g (ρ t))
    (s n : Mat k d) (hL : 0 < L) (hs : s^L = 1) (hn : IsNilpotent n)
    (hsn : Commute s n) (he : ρ t = s * exp n) (hg : reframe g n = q • n) :
    ∃ i : ℕ, reframe g s = s^i := by
  let U (i : Fin L) := {v : Q | (ρ v - s ^ i.val)^d = 0 ∧
    s ^ i.val * ρ v = ρ v * s ^ i.val}
  have hc : IsClosed (⋃ i, U i) := by
    apply isClosed_iUnion_of_finite
    intro i
    exact (isClosed_eq ((hρ.sub continuous_const).pow d) continuous_const).inter
      (isClosed_eq (continuous_const.mul hρ) (hρ.mul continuous_const))
  have hp : Set.range (fun j : ℕ => t^j) ⊆ ⋃ i, U i := by
    rintro _ ⟨j,rfl⟩
    have hsj : s^(j % L) = s^j := by
      calc
        s^(j % L) = s^(j % L) * (s^L)^(j/L) := by rw [hs,one_pow,mul_one]
        _ = s^j := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
    refine Set.mem_iUnion.mpr ⟨⟨j % L,Nat.mod_lt _ hL⟩,?_⟩
    change (ρ (t^j) - s^(j % L))^d = 0 ∧ Commute (s^(j % L)) (ρ (t^j))
    rw [map_pow,he,hsj]
    exact ⟨nil_pow (pow_unipotent hn hsn j),
      (((Commute.refl s).mul_right (exp_comm hsn)).pow_left j).pow_right j⟩
  obtain ⟨i,hi,hi'⟩ := Set.mem_iUnion.mp (closure_minimal hp hc hcl)
  have hy : ρ x = reframe g s * exp (reframe g n) := by
    rw [hx,he,map_mul,hn.map_exp]
  refine ⟨i.val,torsion_spec (n := reframe g n) hL ?_ ?_ (hn.map _) (hsn.map _) ?_ ?_ ?_⟩
  · rw [← map_pow,hs,map_one]
  · rw [pow_right_comm,hs,one_pow]
  · rw [hg]
    exact (hsn.pow_left _).smul_right _
  · rw [← hy]
    exact hi'
  · rw [← hy]
    exact ⟨d,hi⟩

theorem decomposition (D q : ℕ) (hD : 0 < D) (hq : 1 < q)
    (Q : Type) [Group Q] [TopologicalSpace Q]
    (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
    (d : ℕ) (ρ : Q →* Matrix (Fin d) (Fin d) k)
    (g t : Q) (_hd : 0 < d) (hρ : Continuous ρ)
    (hpow : g * t^D * g⁻¹ = (t^D)^q)
    (hcl : g*t*g⁻¹ ∈ closure (Set.range (fun i : ℕ => t^i))) :
    let M := Matrix (Fin d) (Fin d) k
    let exp := fun x : M => ∑ i ∈ Finset.range d,
      ((i.factorial : k)⁻¹) • x^i
    let L := D * ∏ i ∈ Finset.range d, (q^(i+1)-1)
    ∃ s n : M, 0 < L ∧ s^L = 1 ∧ n^d = 0 ∧ Commute s n ∧
      ρ t = s * exp n ∧ ρ g * n * ρ (g⁻¹) = (q:k) • n ∧
      ∃ i : ℕ, ρ g * s * ρ (g⁻¹) = s^i := by
  intro M exp' L
  let u : (Mat k d)ˣ :=
    ⟨ρ g, ρ (g⁻¹),by rw [← map_mul,mul_inv_cancel,map_one],
      by rw [← map_mul,inv_mul_cancel,map_one]⟩
  have hg : reframe u (ρ t ^ D) = (ρ t ^ D)^q := by
    change ρ g * (ρ t ^ D) * ρ (g⁻¹) = _
    rw [← map_pow,← map_mul,← map_mul,hpow,map_pow]
  have hsp : spectrum k ((ρ t ^ D)^q) = spectrum k (ρ t ^ D) := by
    rw [← hg]
    exact spectrum.units_conjugate (u:=u)
  have hu : IsUnit (ρ t) := (Group.isUnit t).map ρ
  obtain ⟨hv,hnil⟩ := spec_unipotent _ q hq (hu.pow D) hsp
  have hL : 0 < L := Nat.mul_pos hD hv
  have hn : IsNilpotent (ρ t ^ L - 1) := by
    refine ⟨d,?_⟩
    dsimp [L]
    rwa [pow_mul]
  have hg' : reframe u (ρ t ^ L) = (ρ t ^ L)^q := by
    dsimp [L]
    rw [pow_mul,map_pow,hg,pow_right_comm]
  obtain ⟨s,n,hs,hN,hc,he,hgN⟩ := split_inertia u hL hn hg'
  have hnd := nil_pow hN
  have hExp : exp n = exp' n := by
    rw [exp_eq_sum hnd]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Rat.cast_smul_eq_qsmul k, Rat.cast_inv,Rat.cast_natCast]
  refine ⟨s,n,hL,hs,hnd,hc,he.trans (congrArg (s * ·) hExp),?_,?_⟩
  · rw [Nat.cast_smul_eq_nsmul]
    exact hgN
  · exact torsion_closed ρ hρ t _ hcl u (by rw [map_mul,map_mul]; rfl)
      s n hL hs hN hc he hgN

end InertiaSteps
end

set_option maxHeartbeats 2000000 in
theorem Conjectures.LanglandsBridges.V221Part10UniformInertiaInversion : (by
  classical
  exact
    ∀ (q ℓ D B : ℕ) (R : Finset ℕ),
      1 < q → ℓ.Prime → Nat.Coprime q ℓ → 0 < D → 0 < B →
      ∃ (n₁ m₀ : ℕ) (e : ℕ → ℕ → ℕ → ℕ),
        0 < n₁ ∧ D ∣ n₁ ∧ 0 < m₀ ∧
        ∀ r ∈ R, (0 < r →
          let good := fun m : ℕ => 0 < m ∧ m₀ ∣ m+1
          (∀ m, (good m → ∀ j : ℕ,
            Nat.ModEq (ℓ^j) (e r m (j+1)) (e r m j) ∧
            ℓ^j ∣ m * (q^r)^(n₁ * e r m j) + 1)) ∧
          ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
            [T2Space Q] [CompactSpace Q]
            (H : ℕ → Type) [∀ j, Group (H j)] (π : ∀ j, Q →* H j)
            (N : Subgroup Q)
            (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
            [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
            (d : ℕ) (ρ : Q →* Matrix (Fin d) (Fin d) k)
            (g t : Q) (a : ℕ → ℕ),
            0 < d → Continuous ρ →
            (∀ j, IsOpen ((π j).ker : Set Q)) →
            (∀ j, (π (j+1)).ker ≤ (π j).ker) →
            (∀ x y, (∀ j, π j x = π j y) → x = y) →
            (∀ x j, π j x ^ (D * ℓ^j) = 1) →
            (∀ j, Nat.Coprime (a j) D ∧
              Nat.ModEq (ℓ^(D+j)) (a j) (q^r) ∧
              π j (g*t*g⁻¹) = π j t ^ a j) →
            let M := Matrix (Fin d) (Fin d) k
            let exp := fun x : M => ∑ i ∈ Finset.range d,
              ((i.factorial : k)⁻¹) • x^i
            let L := D * ∏ i ∈ Finset.range d, ((q^r)^(i+1)-1)
            ∃ s n : M, 0 < L ∧ s^L = 1 ∧ n^d = 0 ∧ Commute s n ∧
              ρ t = s * exp n ∧
              ρ g * n * ρ (g⁻¹) = ((q^r : ℕ) : k) • n ∧
              (∃ i : ℕ, ρ g * s * ρ (g⁻¹) = s^i) ∧
              ((IsClosed (N : Set Q) ∧ (∀ x : Q, x^D ∈ N) ∧ s^B = 1) →
                ∀ m, (good m →
                  ∃ b : Q, b ∈ N ∧
                    b ∈ closure (Set.range (fun i : ℕ => g^i)) ∧
                    (∀ j, π j b = π j ((g^n₁)^(e r m j))) ∧
                    Commute b g ∧ Commute (ρ b) s ∧
                    b * t^m * b⁻¹ = t⁻¹)))) := by
  classical
  intro q ℓ D B R hq hl hc hD hB
  obtain ⟨n₁,m₀,e,hn,hdn,hfn,htn,hm₀,hDm,he⟩ :=
    InertiaSteps.arithmetic q ℓ D B R hq hl hc hD hB
  refine ⟨n₁,m₀,e,hn,hdn,hm₀,?_⟩
  intro r hr hr₀ good
  refine ⟨he r hr hr₀, ?_⟩
  intro Q _ _ _ _ _ H _ π N k _ _ _ _ _ _ d ρ g t a hd hρ ho hk hsep hp ha M exp L
  have hqr : 1 < q^r := Nat.one_lt_pow hr₀.ne' hq
  obtain ⟨hpow,hiter⟩ :=
    InertiaSteps.power_pair π D ℓ (q^r) g t a hsep hp ha
  have hcl : g*t*g⁻¹ ∈ closure (Set.range (fun i : ℕ => t^i)) := by
    apply InertiaSteps.compact_closure π ho hk hsep
    intro j
    exact ⟨t^(a j), ⟨_, rfl⟩, (map_pow _ _ _).trans (ha j).2.2.symm⟩
  obtain ⟨s,n,hL,hs,hnil,hcomm,hfac,hconj,i,hi⟩ :=
    InertiaSteps.decomposition D (q^r) hD hqr Q k d ρ g t hd hρ hpow hcl
  refine ⟨s,n,hL,hs,hnil,hcomm,hfac,hconj,⟨i,hi⟩,?_⟩
  rintro ⟨hclosed,hN,hB'⟩ m hm
  have hfix : Commute (ρ (g^n₁)) s := by
    obtain ⟨c,hc'⟩ := hfn
    rw [hc', pow_mul, map_pow]
    exact (InertiaSteps.fixed_power Q M ρ g s B i hB hB' hi).pow_left _
  let S : Set Q := (N : Set Q) ∩ closure (Set.range (fun j : ℕ => g^j)) ∩
    {x : Q | x*g = g*x} ∩ {x : Q | ρ x * s = s * ρ x}
  have hS : IsClosed S :=
    ((hclosed.inter isClosed_closure).inter (isClosed_eq (continuous_id.mul continuous_const)
      (continuous_const.mul continuous_id))).inter
      (isClosed_eq (hρ.mul continuous_const) (continuous_const.mul hρ))
  have hgN : g ^ n₁ ∈ N := by
    obtain ⟨c,hc'⟩ := hdn
    rw [hc',pow_mul]
    exact N.pow_mem (hN g) _
  let x := fun j => (g^n₁)^(e r m j)
  have hmem (j) : x j ∈ S := by
    refine ⟨⟨⟨N.pow_mem hgN _,subset_closure ⟨n₁*(e r m j),pow_mul _ _ _⟩⟩,?_⟩,?_⟩
    · exact (((Commute.refl g).pow_left n₁).pow_left _).eq
    · change ρ ((g^n₁)^(e r m j)) * s = s * ρ ((g^n₁)^(e r m j))
      rw [map_pow]
      exact (hfix.pow_left _).eq
  have ht (j) : π j (x (j+1)) = π j (x j) := by
    dsimp only [x]
    simp only [map_pow]
    apply pow_eq_pow_of_modEq (he r hr hr₀ m hm j).1
    obtain ⟨c,hc'⟩ := hdn
    rw [← pow_mul, hc', mul_right_comm, pow_mul, hp, one_pow]
  obtain ⟨b,⟨⟨⟨hbN,hbg⟩,hbc⟩,hbs⟩,hb⟩ :=
    InertiaSteps.compact_limit π ho hk x S hS hmem ht
  refine ⟨b,hbN,hbg,hb,hbc,hbs,?_⟩
  apply hsep
  intro j
  let p := D+j
  have down (u v : Q) (k : ℕ) (hh : π (k+j) u = π (k+j) v) :
      π j u = π j v := by
    induction k with
    | zero => rwa [Nat.zero_add] at hh
    | succ k ih =>
      rw [Nat.succ_add] at hh
      exact ih (InertiaSteps.eq_down π hk _ hh)
  have hbj : π j b = π j (g^(n₁ * e r m p)) := by
    rw [pow_mul]
    exact down b (x p) D (hb p)
  have hres : D * ℓ^j ∣ m * (a j)^(n₁ * e r m p) + 1 := by
    apply InertiaSteps.combine D ℓ j _ hl hD
    · have hau : Nat.ModEq D ((a j)^n₁) 1 := by
        obtain ⟨w, hw⟩ := htn
        rw [hw,pow_mul]
        simpa using (Nat.ModEq.pow_totient (ha j).1).pow w
      rw [pow_mul]
      apply ((((hau.pow (e r m p)).mul_left m).add_right 1).dvd_iff (dvd_refl D)).mpr
      simpa using dvd_trans hDm hm.2
    · apply (((((ha j).2.1.pow (n₁ * e r m p)).mul_left m).add_right 1).dvd_iff
        (dvd_refl (ℓ^(D+j)))).mpr
      exact (he r hr hr₀ m hm p).2
  have hj := hiter j (n₁ * e r m p) m
  simp only [map_mul, map_inv] at hj ⊢
  rw [hbj, hj]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ]
  obtain ⟨w, hw⟩ := hres
  rw [hw, pow_mul, hp, one_pow]
