import Mathlib

set_option maxHeartbeats 4000000 in
theorem Conjectures.EdgePublic.HcShrinkingCharactersAndFrequencyExclusion : (by
  classical
  exact ((∀ (F E G:Type) [NontriviallyNormedField F] [IsUltrametricDist F]
 [ProperSpace F] [NormedAddCommGroup E] [IsUltrametricDist E]
 [NormedSpace F E] [FiniteDimensional F E] [Group G]
 [TopologicalSpace G] [IsTopologicalGroup G]
 (π:F) (q:ℝ) (ψ:F → ℂ) (u:OpenPartialHomeomorph E G) (prod:E → E → E) (inv:E → E) (C:ℕ),
 1<q → ‖π‖=q⁻¹ → ψ 0=1 → (∀ x y,ψ (x+y)=ψ x*ψ y) →
 (∀ x,‖x‖≤1 → ψ x=1) → (∀ x,‖ψ x‖=1) →
 u 0=1 → Metric.closedBall (0:E) 1⊆u.source →
 (∀ X Y:E, ‖X‖≤1 → ‖Y‖≤1 →
   u (prod X Y)=u X*u Y ∧ ‖prod X Y-X-Y‖≤q^(C:ℝ)*‖X‖*‖Y‖) →
 (∀ X:E,‖X‖≤1 → u (inv X)=(u X)⁻¹ ∧ ‖inv X+X‖≤q^(C:ℝ)*‖X‖^2) →
 ∃ c:ℕ, ∀ (k:ℕ) (ℓ:E →L[F] F) (f:E → F),
 ‖ℓ‖≤q^(C:ℝ) →
 (∀ X:E,‖X‖≤1 → ‖f X-f 0-ℓ X‖≤q^(C:ℝ)*‖X‖^2) →
 let s:ℕ:=(k+1)/2+c
 ∃ (H:Subgroup G) (χ:G → ℂ),
 (H:Set G)=u '' {Y:E | ‖Y‖≤q^(-(s:ℝ))} ∧
 IsCompact (H:Set G) ∧ IsOpen (H:Set G) ∧ χ 1=1 ∧
 (∀ g∈H,∀ h∈H,χ (g*h)=χ g*χ h) ∧
 ∀ Y:E,‖Y‖≤q^(-(s:ℝ)) →
   χ (u Y)=ψ (π^(-(k:ℤ))*ℓ Y) ∧
   ψ (π^(-(k:ℤ))*f Y)=ψ (π^(-(k:ℤ))*f 0)*χ (u Y)) ∧
(∀ (F G:Type) [NontriviallyNormedField F] [Group G]
 (π:F) (q:ℝ) (ψ:F → ℂ) (U V:Subgroup G)
 (i t r:G) (v:F → G) (χ:G → ℂ) (ζ:F) (b:ℤ) (k s c:ℕ),
 1<q → ‖π‖=q⁻¹ →
 (∀ x:F,x≠0 → ∃ n:ℤ,‖x‖=q^(n:ℝ)) →
 ψ 0=1 → (∀ x y,ψ (x+y)=ψ x*ψ y) →
 (∀ x,‖x‖≤1 → ψ x=1) → (∃ x,‖x‖≤q ∧ ψ x≠1) →
 (∀ x:F,‖x‖≤q^(-(c:ℝ)) → ‖π^(-b)*x‖≤q^(-(c:ℝ)) →
   t⁻¹*v x*t=v (π^(-b)*x)) →
 (∀ x:F,‖x‖≤q^(-(c:ℝ)) → r⁻¹*v x*r∈U) →
 (∀ x:F,‖x‖≤q^(-((s+c:ℕ):ℝ)) → i*v x*i⁻¹∈V) →
 (∀ x:F,‖x‖≤q^(-((s+c:ℕ):ℝ)) →
   χ (i*v x*i⁻¹)=ψ (π^(-(k:ℤ))*ζ*x)) →
 (∀ g∈V,(i*t*r)⁻¹*g*(i*t*r)∈U → χ g=1) →
 (∀ x:F,‖x‖≤q^(-((max (s:ℤ) b+(c:ℤ)):ℝ)) →
   i*v x*i⁻¹∈V ∧ (i*t*r)⁻¹*(i*v x*i⁻¹)*(i*t*r)∈U ∧
   ψ (π^(-(k:ℤ))*ζ*x)=1) ∧
 ‖ζ‖≤q^(((max (s:ℤ) b+(c:ℤ)-(k:ℤ)):ℤ):ℝ)) ∧
(∀ (F:Type) [NontriviallyNormedField F] (d r:ℕ) (β:Fin r → Fin d → ℤ)
 (π:F) (q:ℝ) (c C:ℕ) (K:Set (Fin r → F)),
 1<q → IsCompact K →
 let N:={z:Fin r → F | ∃ η:Fin d → ℤ,
   ∀ i,z i≠0 → 0<∑ j,(-β i j)*η j}
 Disjoint K N →
 let bound:=fun (k:ℕ) (lam:Fin d → ℤ) i =>
   q^(-(k:ℝ)+max (((k+1)/2+c:ℕ):ℝ) ((∑ j,β i j*lam j:ℤ):ℝ)+(C:ℝ))
 (∃ k₀:ℕ,∀ k≥k₀,∀ z∈K,∀ lam:Fin d → ℤ,∃ i,bound k lam i<‖z i‖) ∧
 ∀ (T:Submodule ℂ (LocallyConstant (Fin r → F) ℂ))
   (W:T →ₗ[ℂ] ℂ) (a:LocallyConstant (Fin r → F) ℂ)
   (ψ:F → ℂ) (phase:ℕ → (Fin r → F) → T)
   (I:Type) (parts:ℕ → Finset I) (term:ℕ → I → (Fin r → F) → T)
   (freq:ℕ → I → (Fin r → F) → (Fin r → F)) (L:Set (Fin r → F)),
 (∀ f,f∈T ↔ HasCompactSupport (f:(Fin r → F) → ℂ)) →
 HasCompactSupport (a:(Fin r → F) → ℂ) →
 (∀ k z X,(phase k z).val X=a X*ψ (π^(-(k:ℤ))*(∑ i,z i*X i))) →
 (∀ k z,phase k z=∑ i∈parts k,term k i z) →
 (∀ k i z,i∈parts k → z∈L → freq k i z∈K) →
 (∀ k i z,i∈parts k → z∈L → W (term k i z)≠0 →
   ∃ lam:Fin d → ℤ,∀ j,‖freq k i z j‖≤bound k lam j) →
 ∃ k₀:ℕ,∀ k≥k₀,∀ z∈L,
   (∀ i∈parts k,W (term k i z)=0) ∧ W (phase k z)=0))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro F E G _ _ _ _ _ _ _ _ _ _ π q ψ u prod inv C hq hp h0 ha ht _ hu hs hm hi
    have hq0 : 0 < q := by linarith
    refine ⟨C, ?_⟩
    intro k ℓ f hl hf s
    let R := q ^ (-(s : ℝ))
    let A := q ^ (C : ℝ)
    have hr : 0 < R := Real.rpow_pos_of_pos hq0 _
    have hA : 1 ≤ A := Real.one_le_rpow hq.le (by positivity)
    have hr1 : R ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq.le (by simp)
    have hcs : (C : ℝ) ≤ s := by exact_mod_cast (show C ≤ s by unfold s; omega)
    have hks : (k : ℝ) + C + C ≤ s + (s : ℝ) := by
      exact_mod_cast (show k + C + C ≤ s + s by unfold s; omega)
    have hsmall : A * R * R ≤ R := by
      unfold A R
      rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]
      exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
    have hscale : ‖π ^ (-(k : ℤ))‖ = q ^ (k : ℝ) := by
      rw [norm_zpow, hp, inv_zpow, zpow_neg, inv_inv, zpow_natCast, Real.rpow_natCast]
    have phaseEq (a b : F) (h : ‖a - b‖ ≤ A * (A * R * R)) :
        ψ (π ^ (-(k : ℤ)) * a) = ψ (π ^ (-(k : ℤ)) * b) := by
      have he : ‖π ^ (-(k : ℤ)) * (a - b)‖ ≤ 1 := by
        rw [norm_mul, hscale]
        refine (mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos hq0 _).le).trans ?_
        unfold A R
        repeat rw [← Real.rpow_add hq0]
        exact Real.rpow_le_one_of_one_le_of_nonpos hq.le (by linarith)
      conv_lhs => rw [show a = b + (a - b) by ring, mul_add, ha, ht _ he, mul_one]
    let B := {x : E | ‖x‖ ≤ R}
    have hb : B = Metric.closedBall (0:E) R := by
      ext x
      simp [B, Metric.mem_closedBall]
    have src : B ⊆ u.source := by
      intro x hx
      apply hs
      simpa [Metric.mem_closedBall] using (show ‖x‖ ≤ R from hx).trans hr1
    have hz : (0:E) ∈ B := by simpa [B] using hr.le
    have err (x y : E) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
        ‖prod x y - x - y‖ ≤ A * R * R := by
      refine (hm x y (hx.trans hr1) (hy.trans hr1)).2.trans ?_
      change A * ‖x‖ * ‖y‖ ≤ _
      gcongr
    have addB (x y : E) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) : ‖x+y‖ ≤ R :=
      (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
    have closed (x y : E) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) : prod x y ∈ B := by
      have h := addB _ _ ((err x y hx hy).trans hsmall) (addB x y hx hy)
      rwa [show prod x y - x - y + (x+y) = prod x y by abel] at h
    let H : Subgroup G := {
      carrier := u '' B
      one_mem' := ⟨0, hz, hu⟩
      mul_mem' := by
        rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
        exact ⟨_, closed x y hx hy, (hm x y (le_trans hx hr1) (le_trans hy hr1)).1⟩
      inv_mem' := by
        rintro _ ⟨x,hx,rfl⟩
        change ‖x‖ ≤ R at hx
        obtain ⟨he,hd⟩ := hi x (hx.trans hr1)
        refine ⟨inv x, ?_, he⟩
        have hd' : ‖inv x + x‖ ≤ A * R * R := by
          apply hd.trans
          rw [sq, ← mul_assoc]
          unfold A
          gcongr
        have h := addB _ (-x) (hd'.trans hsmall) (by simpa using hx)
        simpa [B] using h }
    let χ := fun g => ψ (π ^ (-(k : ℤ)) * ℓ (u.symm g))
    have evalχ (x : E) (hx : x ∈ B) : χ (u x) = ψ (π ^ (-(k : ℤ)) * ℓ x) := by
      unfold χ
      rw [u.left_inv (src hx)]
    let := FiniteDimensional.proper F E
    refine ⟨H, χ, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · change IsCompact (u '' B)
      apply IsCompact.image_of_continuousOn _ (u.continuousOn.mono src)
      rw [hb]
      exact isCompact_closedBall _ _
    · apply u.isOpen_image_of_subset_source _ src
      rw [hb]
      exact IsUltrametricDist.isOpen_closedBall _ hr.ne'
    · simpa [hu, h0] using evalχ 0 hz
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      rw [← (hm x y (le_trans hx hr1) (le_trans hy hr1)).1,
        evalχ _ (closed x y hx hy), evalχ _ hx, evalχ _ hy, ← ha, ← mul_add]
      apply phaseEq
      rw [← sub_sub, ← map_sub, ← map_sub]
      exact (ℓ.le_opNorm _).trans (mul_le_mul hl (err x y hx hy) (norm_nonneg _) (by positivity))
    · intro x hx
      refine ⟨evalχ x hx, ?_⟩
      rw [evalχ x hx, ← ha, ← mul_add]
      apply phaseEq
      rw [← sub_sub]
      apply (hf x (hx.trans hr1)).trans
      apply le_trans _ (le_mul_of_one_le_left (by positivity) hA)
      rw [sq, ← mul_assoc]
      unfold A
      gcongr
  · intro F G _ _ π q ψ U V i t r v χ ζ b k s c hq hp hv _ _ _ hw ht hr hi hc hHC
    have hq0 : 0 < q := by linarith
    have scale (m : ℤ) : ‖π ^ (-m)‖ = q ^ (m : ℝ) := by
      rw [norm_zpow, hp, inv_zpow, zpow_neg, inv_inv, Real.rpow_intCast]
    let D : ℤ := max (s:ℤ) b + c
    have ds : (s:ℤ) + c ≤ D := by unfold D; omega
    have db : b + c ≤ D := by unfold D; omega
    have small (x : F) (hx : ‖x‖ ≤ q ^ (-(D:ℝ))) :
        i*v x*i⁻¹∈V ∧ (i*t*r)⁻¹*(i*v x*i⁻¹)*(i*t*r)∈U ∧
        ψ (π^(-(k:ℤ))*ζ*x)=1 := by
      have hsc : ‖x‖ ≤ q ^ (-((s+c:ℕ):ℝ)) := by
        apply hx.trans
        apply Real.rpow_le_rpow_of_exponent_le hq.le
        exact neg_le_neg (by exact_mod_cast ds)
      have hxc : ‖x‖ ≤ q ^ (-(c:ℝ)) := by
        apply hsc.trans
        exact Real.rpow_le_rpow_of_exponent_le hq.le (by push_cast; linarith)
      have htx : ‖π ^ (-b) * x‖ ≤ q ^ (-(c:ℝ)) := by
        rw [norm_mul, scale]
        apply (mul_le_mul_of_nonneg_left hx (Real.rpow_pos_of_pos hq0 _).le).trans
        rw [← Real.rpow_add hq0]
        apply Real.rpow_le_rpow_of_exponent_le hq.le
        have : (b:ℝ) + c ≤ D := by exact_mod_cast db
        linarith
      have hU : (i*t*r)⁻¹*(i*v x*i⁻¹)*(i*t*r)∈U := by
        rw [show (i*t*r)⁻¹*(i*v x*i⁻¹)*(i*t*r) = r⁻¹*(t⁻¹*v x*t)*r by group,
          ht x hxc htx]
        exact hr _ htx
      exact ⟨hi x hsc, hU, (hc x hsc).symm.trans (hHC _ (hi x hsc) hU)⟩
    refine ⟨by simpa only [D, Int.cast_add] using small, ?_⟩
    by_contra! bad
    let a := π ^ (-(k:ℤ)) * ζ
    have big : q ^ (D:ℝ) < ‖a‖ := by
      unfold a
      rw [norm_mul, scale]
      change q ^ ((D - (k:ℤ) : ℤ):ℝ) < ‖ζ‖ at bad
      rw [Int.cast_sub, Real.rpow_sub hq0] at bad
      rw [mul_comm]
      exact (div_lt_iff₀ (Real.rpow_pos_of_pos hq0 _)).mp bad
    have an : a ≠ 0 := norm_pos_iff.mp ((Real.rpow_pos_of_pos hq0 _).trans big)
    obtain ⟨n, hn⟩ := hv a an
    rw [hn] at big
    have dn : D < n := by
      by_contra! h
      exact big.not_ge (Real.rpow_le_rpow_of_exponent_le hq.le (by exact_mod_cast h))
    obtain ⟨y,hy,hy'⟩ := hw
    apply hy'
    have hxy : ‖y / a‖ ≤ q ^ (-(D:ℝ)) := by
      rw [norm_div, hn, div_le_iff₀ (Real.rpow_pos_of_pos hq0 _), ← Real.rpow_add hq0]
      apply hy.trans
      have h : (D:ℝ) + 1 ≤ n := by exact_mod_cast (show D + 1 ≤ n by omega)
      exact Real.self_le_rpow_of_one_le hq.le (by linarith)
    have e : ψ (a * (y / a)) = 1 := (small _ hxy).2.2
    rwa [mul_div_cancel₀ _ an] at e
  · intro F _ d r β π q c C K hq hK N hdis bound
    have hq0 : 0 < q := by linarith
    have uniform : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ z ∈ K, ∀ lam : Fin d → ℤ,
        ∃ i, bound k lam i < ‖z i‖ := by
      refine hK.induction_on (p := fun S => ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ z ∈ S,
        ∀ lam : Fin d → ℤ, ∃ i, bound k lam i < ‖z i‖) ?_ ?_ ?_ ?_
      · exact ⟨0, fun _ _ _ hz => False.elim hz⟩
      · rintro S T hst ⟨n,hn⟩
        exact ⟨n, fun k hk z hz => hn k hk z (hst hz)⟩
      · rintro S T ⟨m,hm⟩ ⟨n,hn⟩
        refine ⟨max m n, ?_⟩
        intro k hk z hz
        rcases hz with h | h
        · exact hm k (le_trans (le_max_left _ _) hk) z h
        · exact hn k (le_trans (le_max_right _ _) hk) z h
      intro x hx
      have ev : ∀ᶠ n : ℕ in Filter.atTop, ∀ i, x i ≠ 0 → q ^ (-(n:ℝ)) < ‖x i‖ := by
        apply Filter.eventually_all.mpr
        intro i
        by_cases hi : x i = 0
        · exact Filter.Eventually.of_forall (by simp [hi])
        obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hi) (inv_lt_one_of_one_lt₀ hq)
        filter_upwards [Filter.eventually_ge_atTop m] with n hn _
        have h : q ^ (-(m:ℝ)) < ‖x i‖ := by
          rwa [Real.rpow_neg hq0.le, Real.rpow_natCast, ← inv_pow]
        exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hq.le
          (neg_le_neg (by exact_mod_cast hn))) h
      obtain ⟨n,hn⟩ := ev.exists
      let S := {z : Fin r → F | ∀ i, x i ≠ 0 → q ^ (-(n:ℝ)) < ‖z i‖}
      have hS : S ∈ nhdsWithin x K := by
        apply mem_nhdsWithin_of_mem_nhds
        change ∀ᶠ z in nhds x, ∀ i, x i ≠ 0 → q ^ (-(n:ℝ)) < ‖z i‖
        apply Filter.eventually_all.mpr
        intro i
        by_cases hi : x i = 0
        · exact Filter.Eventually.of_forall (by simp [hi])
        have hcont : Continuous (fun z : Fin r → F => ‖z i‖) := (continuous_apply i).norm
        filter_upwards [hcont.continuousAt.eventually (Ioi_mem_nhds (hn i hi))] with z hz _
        exact hz
      refine ⟨S,hS,2*(n+c+C)+2,?_⟩
      intro k hk z hz lam
      have witness : ∃ i, x i ≠ 0 ∧ (∑ j, β i j * lam j) ≤ 0 := by
        by_contra! h
        apply Set.disjoint_left.mp hdis hx
        refine ⟨-lam, ?_⟩
        intro i hi
        simpa using h i hi
      obtain ⟨i,hi,hb⟩ := witness
      refine ⟨i, lt_of_le_of_lt ?_ (hz i hi)⟩
      unfold bound
      apply Real.rpow_le_rpow_of_exponent_le hq.le
      have hβ : ((∑ j, β i j * lam j : ℤ):ℝ) ≤ 0 := by exact_mod_cast hb
      have hhalf : (((k+1)/2+c : ℕ):ℝ) + C + n ≤ k := by
        exact_mod_cast (show (k+1)/2+c+C+n ≤ k by omega)
      rw [max_eq_left (hβ.trans (by positivity))]
      linarith
    refine ⟨uniform, ?_⟩
    intro T W a ψ phase I parts term freq L _ _ _ decomp mem necessary
    obtain ⟨n,hn⟩ := uniform
    refine ⟨n, ?_⟩
    intro k hk z hz
    have vanish : ∀ i ∈ parts k, W (term k i z) = 0 := by
      intro i hi
      by_contra h
      obtain ⟨lam,hl⟩ := necessary k i z hi hz h
      obtain ⟨j,hj⟩ := hn k hk _ (mem k i z hi hz) lam
      exact hj.not_ge (hl j)
    refine ⟨vanish, ?_⟩
    rw [decomp, map_sum]
    exact Finset.sum_eq_zero vanish
