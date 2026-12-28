import Mathlib

namespace RayComp

private theorem unitContract {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
    {a : ℕ} (D : Matrix (Fin a) (Fin a) F) (hD : ∀ i j, ‖D i j‖ ≤ 1)
    (v : Fin a → F) : ‖D.mulVec v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2
  intro i
  change ‖∑ j, D i j * v j‖ ≤ ‖v‖
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty ⟨i, Finset.mem_univ i⟩
  intro j _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hD i j)).trans (norm_le_pi_norm v j)

private theorem coordNorm {F : Type*} [NontriviallyNormedField F]
    {a : ℕ} (v : Fin a → F) : ‖fun i => ‖v i‖‖ = ‖v‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    simpa only [norm_norm] using norm_le_pi_norm v i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    simpa only [norm_norm] using norm_le_pi_norm (fun j => ‖v j‖) i

private def spread {a : ℕ} (v : Fin a → ℝ) := ∑ i, ∑ l, (v i - v l)^2

private theorem spread_perm {a : ℕ} (q : Equiv.Perm (Fin a)) (v : Fin a → ℝ) :
    spread (fun i => v (q i)) = spread v := by
  unfold spread
  refine Eq.trans ?_ (Equiv.sum_comp q (fun i => ∑ l, (v i - v l)^2))
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp q (fun l => (v (q i) - v l)^2)

private theorem rayDistance {X : Type*} [MetricSpace X] {a : ℕ}
    (f : (Fin a → ℝ) → X)
    (h : ∀ y z, dist (f y) (f z)^2 = ∑ i, ∑ l, ((y i-y l)-(z i-z l))^2)
    (y z : Fin a → ℝ) (s : ℝ) (hs : 0 ≤ s) :
    dist (f (fun i => s*y i)) (f (fun i => s*z i)) =
      s*Real.sqrt (spread (fun i => y i-z i)) := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg hs (Real.sqrt_nonneg _))).mp
  unfold spread
  rw [h, mul_pow, Real.sq_sqrt (by positivity), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem raySpeed {X : Type*} [MetricSpace X] {a : ℕ}
    (f : (Fin a → ℝ) → X)
    (h : ∀ y z, dist (f y) (f z)^2 = ∑ i, ∑ l, ((y i-y l)-(z i-z l))^2)
    (y : Fin a → ℝ) (s : ℝ) (hs : 0 ≤ s) :
    dist (f (fun _ => 0)) (f (fun i => s*y i)) =
      s*dist (f (fun _ => 0)) (f (fun i => 1*y i)) := by
  have h1 := rayDistance f h (fun _ => 0) y 1 zero_le_one
  have h2 := rayDistance f h (fun _ => 0) y s hs
  simp only [mul_zero] at h1 h2
  rw [h2, h1, one_mul]

private theorem rayConvex {X : Type*} [MetricSpace X] {a : ℕ}
    (f : (Fin a → ℝ) → X)
    (h : ∀ (y z : Fin a → ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ q : X,
      dist (f (fun i => (1-t)*y i+t*z i)) q^2 ≤
        (1-t)*dist (f y) q^2+t*dist (f z) q^2-t*(1-t)*dist (f y) (f z)^2)
    (y : Fin a → ℝ) (s t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (z : X) :
    dist (f (fun i => t*s*y i)) z^2 ≤
      (1-t)*dist (f (fun _ => 0)) z^2 + t*dist (f (fun i => s*y i)) z^2 -
        t*(1-t)*dist (f (fun _ => 0)) (f (fun i => s*y i))^2 := by
  simpa only [mul_zero, zero_add, mul_assoc] using
    h (fun _ => 0) (fun i => s*y i) t ht ht' z

theorem geo : ∀ (F X : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
 [MetricSpace X] (a : ℕ) (π : F), 0 < ‖π‖ → ‖π‖ < 1 →
 let M := Matrix (Fin a) (Fin a) F
 let normAt := fun (A:Mˣ) (y:Fin a → ℝ) (v:Fin a → F) =>
   ‖fun i => ‖((↑A⁻¹:M).mulVec v) i‖*‖π‖^(y i)‖
 ∀ (P:Mˣ → (Fin a → ℝ) → X) (ball:X → Set M) (κ:ℝ), 0<κ →
 (∀ (A:Mˣ) (y z:Fin a → ℝ),
   dist (P A y) (P A z)^2=∑ i,∑ l, ((y i-y l)-(z i-z l))^2) →
 (∀ (A:Mˣ) (y z:Fin a → ℝ) (t:ℝ), 0≤t → t≤1 → ∀ q:X,
   dist (P A (fun i => (1-t)*y i+t*z i)) q^2≤
     (1-t)*dist (P A y) q^2+t*dist (P A z) q^2-t*(1-t)*dist (P A y) (P A z)^2) →
 (∀ (A B:Mˣ) (y z:Fin a → ℝ) (c:ℝ), 1≤c →
   (∀ v, normAt A y v≤c*normAt B z v ∧ normAt B z v≤c*normAt A y v) →
   dist (P A y) (P B z)≤κ*Real.log c) →
 (∀ (O:X) (A B:ℝ → X),
 A 0=O → B 0=O →
 (∀ s:ℝ, 0≤ s → dist O (A s)=s*dist O (A 1) ∧ dist O (B s)=s*dist O (B 1)) →
 (∀ s t:ℝ, 0≤ s → 0≤t → t≤1 → ∀ z:X,
   dist (A (t*s)) z^2≤(1-t)*dist O z^2+t*dist (A s) z^2-t*(1-t)*dist O (A s)^2) →
 (∀ s t:ℝ, 0≤ s → 0≤t → t≤1 → ∀ z:X,
   dist (B (t*s)) z^2≤(1-t)*dist O z^2+t*dist (B s) z^2-t*(1-t)*dist O (B s)^2) →
 ∀ s:ℝ, 1≤ s → dist (A 1) (B 1)≤dist (A s) (B s)/s) →
 (∀ (O:X) (A B:ℕ → ℝ → X)
 (d e:ℕ → Fin a → ℝ),
 let sq := fun v:Fin a → ℝ => ∑ i,∑ l,(v i-v l)^2
 (∀ j, dist O (A j 1)^2=sq (d j)) →
 (∀ j, ∀ s:ℝ, 1≤ s → dist (A j 1) (B j 1)≤dist (A j s) (B j s)/s) →
 (∀ j, ∃ C:ℝ, ∀ s:ℝ, 1≤ s →
   dist (A j s) (B j s)≤ s*Real.sqrt (sq (fun i => d j i-e j i))+C) →
 (∃ C:ℝ, ∀ j, sq (e j)≤C) →
 Filter.Tendsto (fun j => ∑ i,∑ l,(d j i-d j l)*(e j i-e j l)) Filter.atTop Filter.atTop →
 (∀ j, dist (A j 1) (B j 1)^2≤ sq (fun i => d j i-e j i)) ∧
 ∃ J:ℕ, ∀ j≥J, dist (A j 1) (B j 1)^2<dist (A j 1) O^2) →
 (∀ (A B:Mˣ) (w z:Fin a → ℤ),
 (∀ k:ℤ, Submodule.span F {v | ∃ i,k≤w i ∧ v=fun l => (A:M) l i}=
   Submodule.span F {v | ∃ i,k≤z i ∧ v=fun l => (B:M) l i}) →
 ∃ D:ℝ, ∀ s:ℝ, 0≤ s →
   dist (P A (fun i => s*(w i:ℝ))) (P B (fun i => s*(z i:ℝ)))≤D) →
 ∀ (A C : Mˣ) (w u : Fin a → ℤ) (q : Equiv.Perm (Fin a)) (lam : ℕ → Fin a → ℤ),
 (∀ i j, ‖(A:M) i j‖ ≤ 1 ∧ ‖(↑A⁻¹:M) i j‖ ≤ 1) →
 (∀ k, Submodule.span F {v | ∃ i,k≤w i ∧ v=fun l => (A:M) l i}=
   Submodule.span F {v | ∃ i,k≤u i ∧ v=fun l => (C:M) l i}) →
 (∀ j k, Submodule.span F {v | ∃ i, k≤lam j i ∧ v=Pi.single i (1:F)}=
   Submodule.span F {v | ∃ i,k≤lam j (q i) ∧ v=fun l => (C:M) l i}) →
 Filter.Tendsto (fun j => ∑ i,∑ l, ((lam j (q i):ℝ)-lam j (q l))*((u i:ℝ)-u l)) Filter.atTop Filter.atTop →
 ∃ j, dist (P 1 (fun i => (lam j i:ℝ))) (P A (fun i => (w i:ℝ)))^2 <
   dist (P 1 (fun i => (lam j i:ℝ))) (P 1 (fun _ => 0))^2 := by
  classical
  intro F X _ _ _ a π _ _ M normAt P _ κ _ hiso hconv hnorm hray hlimit hcomp
    A C w u q lam hA hw hlam hlim
  have hn (v : Fin a → F) : normAt A (fun _ => 0) v = normAt 1 (fun _ => 0) v := by
    have hv : ‖(↑A⁻¹ : M).mulVec v‖ = ‖v‖ := by
      apply le_antisymm (unitContract _ (fun i j => (hA i j).2) v)
      have h := unitContract (↑A : M) (fun i j => (hA i j).1) ((↑A⁻¹ : M).mulVec v)
      rwa [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at h
    simp only [normAt, Real.rpow_zero, mul_one, inv_one, Units.val_one,
      Matrix.one_mulVec, coordNorm, hv]
  have hO : P A (fun _ => 0) = P 1 (fun _ => 0) := by
    have h := hnorm A 1 (fun _ => 0) (fun _ => 0) 1 le_rfl (by
      intro v
      rw [hn, one_mul]
      exact ⟨le_rfl, le_rfl⟩)
    simpa using h
  let O := P 1 (fun _ => 0)
  let L (j : ℕ) (i : Fin a) : ℝ := lam j i
  let W (i : Fin a) : ℝ := w i
  let d (j : ℕ) (i : Fin a) := L j (q i)
  let e (_ : ℕ) (i : Fin a) : ℝ := u i
  let R (j : ℕ) (s : ℝ) := P 1 (fun i => s * L j i)
  let S (_ : ℕ) (s : ℝ) := P A (fun i => s * W i)
  have hsq (j : ℕ) : dist O (R j 1)^2 = spread (d j) := by
    change dist (P 1 (fun _ => 0)) (P 1 (fun i => 1 * L j i))^2 =
      spread (fun i => L j (q i))
    rw [spread_perm, dist_comm, hiso]
    simp only [one_mul, sub_zero, spread]
  have hscale (j : ℕ) : ∀ s : ℝ, 1 ≤ s →
      dist (R j 1) (S j 1) ≤ dist (R j s) (S j s)/s := by
    apply hray O (R j) (S j)
    · simp only [R, zero_mul, O]
    · simp only [S, zero_mul, O, hO]
    · intro s hs
      refine ⟨raySpeed (P 1) (hiso 1) (L j) s hs, ?_⟩
      unfold O
      rw [← hO]
      exact raySpeed (P A) (hiso A) W s hs
    · intro s t _ ht ht' z
      exact rayConvex (P 1) (hconv 1) (L j) s t ht ht' z
    · intro s t _ ht ht' z
      unfold O
      rw [← hO]
      exact rayConvex (P A) (hconv A) W s t ht ht' z
  obtain ⟨D, hD⟩ := hcomp A C w u hw
  have hupper (j : ℕ) : ∃ K : ℝ, ∀ s : ℝ, 1 ≤ s →
      dist (R j s) (S j s) ≤ s * Real.sqrt (spread (fun i => d j i - e j i)) + K := by
    obtain ⟨E, hE⟩ := hcomp 1 C (lam j) (fun i => lam j (q i)) (by
      intro k
      have hcol : ∀ i : Fin a, (fun l => ((↑(1 : Mˣ) : M) l i)) = Pi.single i (1 : F) := by
        intro i
        funext l
        simp only [Units.val_one, Pi.single_apply]
        exact Matrix.one_apply
      simp only [hcol]
      exact hlam j k)
    refine ⟨E + D, ?_⟩
    intro s hs
    have hs0 := zero_le_one.trans hs
    have hleft : dist (R j s) (P C (fun i => s * d j i)) ≤ E := hE s hs0
    have hright : dist (P C (fun i => s * e j i)) (S j s) ≤ D := by
      rw [dist_comm]
      exact hD s hs0
    refine (dist_triangle4 _ (P C (fun i => s * d j i)) (P C (fun i => s * e j i)) _).trans ?_
    rw [rayDistance (P C) (hiso C) (d j) (e j) s hs0]
    linarith only [hleft, hright]
  obtain ⟨J, hJ⟩ := (hlimit O R S d e hsq hscale hupper
    ⟨spread (e 0), fun _ => le_rfl⟩ hlim).2
  refine ⟨J, ?_⟩
  simpa only [R, S, L, W, O, one_mul] using hJ J le_rfl

end RayComp
