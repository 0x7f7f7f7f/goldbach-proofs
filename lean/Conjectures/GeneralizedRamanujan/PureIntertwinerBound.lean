import Mathlib
import Conjectures.GeneralizedRamanujan.PureZeroTransport

open ResearchSupport.Defs.Ramanujan.Integration ResearchSupport.Defs.Ramanujan.C3

noncomputable section
open scoped Matrix

def pibG (z : ℂˣ) (c : ℂ) : SL :=
  ⟨!![(z : ℂ), 0; c, (z : ℂ)⁻¹], by simp [Matrix.det_fin_two, z.ne_zero]⟩

lemma pibG_zero (z : ℂˣ) : pibG z 0 = diagonal z := by
  change _ = Matrix.SpecialLinearGroup.diag2 (z : ℂ) z.ne_zero
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pibG,Matrix.SpecialLinearGroup.diag2_coe,Matrix.diagonal_apply]

def pibEntry (z c : ℂ) (i : Coord) : ℂ :=
  !![z,-c⁻¹;c,0] i.1 i.2

lemma pibG_move (z : ℂˣ) (c : ℂ) (hc : c ≠ 0) :
    entries (pibG z c * upper (-(z:ℂ)⁻¹ * c⁻¹)) = pibEntry z c := by
  funext i
  obtain ⟨i,j⟩ := i
  change ((pibG z c).val * (upper (-(z:ℂ)⁻¹ * c⁻¹)).val) i j = pibEntry z c (i,j)
  fin_cases i <;> fin_cases j <;>
    simp [entries,pibG,upper,Matrix.SpecialLinearGroup.transvection_coe,Matrix.mul_apply,
      Fin.sum_univ_two,Matrix.single_apply,Matrix.one_apply,pibEntry] <;>
    field_simp <;> ring

lemma pibEval (p : Poly) : ∃ d : ℕ, ∀ z : ℂˣ, ∃ f : Polynomial ℂ, f.natDegree ≤ d ∧
    ∀ c : ℂ, f.eval c = MvPolynomial.eval (entries (pibG z c)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0,fun _ => ⟨Polynomial.C a,by simp,fun _ => by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨d,hd⟩ := hp
    obtain ⟨e,he⟩ := hq
    refine ⟨max d e, fun z => ?_⟩
    obtain ⟨f,hf,ef⟩ := hd z
    obtain ⟨g,hg,eg⟩ := he z
    exact ⟨f + g, Polynomial.natDegree_add_le _ _ |>.trans (max_le_max hf hg),
      fun c => by rw [Polynomial.eval_add,ef,eg,map_add]⟩
  | mul_X p i hp =>
    obtain ⟨d,hd⟩ := hp
    refine ⟨d+1, fun z => ?_⟩
    obtain ⟨f,hf,ef⟩ := hd z
    let g : Polynomial ℂ := if i = (1,0) then Polynomial.X
      else Polynomial.C (entries (pibG z 0) i)
    have hg : g.natDegree ≤ 1 := by unfold g; split <;> simp
    have eg (c : ℂ) : g.eval c = entries (pibG z c) i := by
      unfold g
      obtain ⟨i,j⟩ := i
      fin_cases i <;> fin_cases j <;> simp [entries,pibG]
    exact ⟨f * g,Polynomial.natDegree_mul_le.trans (Nat.add_le_add hf hg),
      fun c => by rw [Polynomial.eval_mul,ef,eg,map_mul,MvPolynomial.eval_X]⟩

lemma pibCompact (p : Poly) (h : ∀ g : SL, ∀ t : ℂ,
    MvPolynomial.eval (entries (g * upper t)) p = MvPolynomial.eval (entries g) p) :
    ∃ C : ℝ, ∀ z : ℂˣ, ‖(z:ℂ)‖ ≤ 1 →
      ‖MvPolynomial.eval (entries (diagonal z)) p‖ ≤ C := by
  obtain ⟨d,hd⟩ := pibEval p
  let s := Finset.range (d+1)
  let u : ℕ → ℂ := fun i => (i:ℂ)+1
  have hu : Set.InjOn u s := by
    intro i _ j _ h
    exact Nat.cast_injective (add_right_cancel h : (i:ℂ) = j)
  let F : ℂ → ℂ := fun z => ∑ i ∈ s, MvPolynomial.eval (pibEntry z (u i)) p *
    (Lagrange.basis s u i).eval 0
  have hf : Continuous F := by
    apply continuous_finsetSum
    intro i _
    apply Continuous.mul _ continuous_const
    apply (MvPolynomial.continuous_eval p).comp
    apply continuous_pi
    rintro ⟨j,k⟩
    fin_cases j <;> fin_cases k <;> simp [pibEntry] <;> fun_prop
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C,fun z hz => ?_⟩
  obtain ⟨f,hf',ef⟩ := hd z
  have hdeg : f.degree < ↑s.card := by
    apply lt_of_le_of_lt Polynomial.degree_le_natDegree
    have hh : f.natDegree < s.card := by simpa [s] using Nat.lt_succ_of_le hf'
    exact_mod_cast hh
  have eq : MvPolynomial.eval (entries (diagonal z)) p = F z := by
    rw [← pibG_zero, ← ef, Lagrange.eq_interpolate hu hdeg, Lagrange.interpolate_apply,
      Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro i _
    have hi : u i ≠ 0 := by unfold u; exact_mod_cast Nat.succ_ne_zero i
    rw [Polynomial.eval_mul,Polynomial.eval_C, ef, ← h _ (-(z:ℂ)⁻¹ * (u i)⁻¹),pibG_move z _ hi]
  rw [eq]
  exact hC _ (by simpa using hz)

end

section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  [Module.Finite ℂ V] {D : WeilFrame W} {B : DualFrame W V} {P Q : LocalWD D B}
  {φ ψ : W × SL →* B.G} {X : Module.End ℂ V}

lemma pibUpper (hp : Completes P φ) (hq : Completes Q ψ) (hX : Q.N * X = X * P.N) (t : ℂ) :
    (ψ (1,upper t)).val.val * X = X * (φ (1,upper t)).val.val := by
  obtain ⟨_, n, _, hn, hp'⟩ := hp.1
  obtain ⟨_, m, _, hm, hq'⟩ := hq.1
  have he : SemiconjBy X P.N Q.N := hX.symm
  have hp0 : P.N ^ (n+m) = 0 := pow_eq_zero_of_le (by omega : n ≤ n+m) hn
  have hq0 : Q.N ^ (n+m) = 0 := pow_eq_zero_of_le (by omega : m ≤ n+m) hm
  change wdValue ψ (1,upper t) * X = X * wdValue φ (1,upper t)
  rw [hq', hp', ← expTruncated Q.N m hm t, ← expTruncated P.N n hn t,
    expTruncated Q.N (n+m) hq0 t, expTruncated P.N (n+m) hp0 t]
  unfold truncated
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc, mul_smul_comm, (he.pow_right i).eq]

lemma pibPower {a : ℂ} (h : (Q.r D.frob).val.val * X = a • (X * (P.r D.frob).val.val)) (n : ℕ) :
    (Q.r (D.frob^n)).val.val * X * (P.r ((D.frob^n)⁻¹)).val.val = a^n • X := by
  have he : SemiconjBy X (a • (P.r D.frob).val.val) (Q.r D.frob).val.val := by
    exact (mul_smul_comm a X (P.r D.frob).val.val).trans h.symm
  have hh := (he.pow_right n).eq.symm
  rw [smul_pow, mul_smul_comm] at hh
  rw [map_inv, map_pow, map_pow]
  change (Q.r D.frob).val.val ^ n * X * (((P.r D.frob).val ^ n)⁻¹).val = _
  rw [hh, smul_mul_assoc, mul_assoc]
  change a ^ n • (X * (((P.r D.frob).val ^ n).val * (((P.r D.frob).val ^ n)⁻¹).val)) = _
  rw [Units.mul_inv, mul_one]


end

section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  [Module.Finite ℂ V] {B : DualFrame W V} {φ ψ : W × SL →* B.G}

lemma pibPair (u : ℕ → V) (f : ℕ → (V →ₗ[ℂ] ℂ))
    (hu : ∀ l : V →ₗ[ℂ] ℂ, ∃ C : ℝ, ∀ n, ‖l (u n)‖ ≤ C)
    (hf : ∀ v : V, ∃ C : ℝ, ∀ n, ‖f n v‖ ≤ C) :
    ∃ C : ℝ, ∀ n, ‖f n (u n)‖ ≤ C := by
  classical
  let b := Module.finBasis ℂ V
  choose A hA using fun i => hu (b.coord i)
  choose D hD using fun i => hf (b i)
  refine ⟨∑ i, A i * D i, fun n => ?_⟩
  have he : u n = ∑ i, b.coord i (u n) • b i := (b.sum_repr (u n)).symm
  rw [he, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [map_smul, smul_eq_mul, norm_mul]
  exact mul_le_mul (hA i n) (hD i n) (norm_nonneg _) ((norm_nonneg _).trans (hA i n))

lemma pibBound (hp : BoundedWeil (B:=B) φ) (hq : BoundedWeil (B:=B) ψ)
    (Y : ℕ → Module.End ℂ V) (hy : ∀ v : V, ∀ l : V →ₗ[ℂ] ℂ, ∃ C : ℝ, ∀ n, ‖l (Y n v)‖ ≤ C)
    (w : ℕ → W) (v : V) (l : V →ₗ[ℂ] ℂ) :
    ∃ C : ℝ, ∀ n, ‖l ((ψ (w n,1)).val.val (Y n ((φ ((w n)⁻¹,1)).val.val v)))‖ ≤ C := by
  refine pibPair (fun n => Y n ((φ ((w n)⁻¹,1)).val.val v))
    (fun n => l.comp (ψ (w n,1)).val.val) ?_ ?_
  · intro d
    refine pibPair (fun n => (φ ((w n)⁻¹,1)).val.val v) (fun n => d.comp (Y n)) ?_
      (fun x => hy x d)
    intro g
    obtain ⟨C,hC⟩ := hp v g
    exact ⟨C, fun n => hC (w n)⁻¹⟩
  · intro x
    obtain ⟨C,hC⟩ := hq x l
    exact ⟨C, fun n => hC (w n)⟩

end




section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  [Module.Finite ℂ V] {D : WeilFrame W} {B : DualFrame W V} {P Q : LocalWD D B}
  {φ ψ : W × SL →* B.G}

lemma pibPoly (hp : Completes P φ) (hq : Completes Q ψ) (X : Module.End ℂ V)
    (v : V) (l : V →ₗ[ℂ] ℂ) :
    ∃ p : Poly, ∀ g : SL, l ((ψ (1,g)).val.val (X ((φ (1,g⁻¹)).val.val v))) =
      MvPolynomial.eval (entries g) p := by
  classical
  let f : Coord → Poly := fun ij =>
    if ij.1 = ij.2 then MvPolynomial.X (1-ij.1,1-ij.2) else -MvPolynomial.X ij
  have he (g : SL) : (fun i => MvPolynomial.eval (entries g) (f i)) = entries g⁻¹ := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [f,entries]
  have hi (p : Poly) (g : SL) : MvPolynomial.eval (entries g) (MvPolynomial.bind₁ f p) =
      MvPolynomial.eval (entries g⁻¹) p := by
    rw [← he]
    exact MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℂ) (entries g) f p
  let b := Module.finBasis ℂ V
  choose p hp' using fun i => hp.2.2 v (b.coord i)
  choose q hq' using fun i => hq.2.2 (X (b i)) l
  refine ⟨∑ i, MvPolynomial.bind₁ f (p i) * q i,fun g => ?_⟩
  rw [← b.sum_repr ((φ (1,g⁻¹)).val.val v)]
  simp only [map_sum,map_smul,smul_eq_mul,map_mul,hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg₂ (· * ·) (hp' i g⁻¹) (hq' i g)


end

section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  [Module.Finite ℂ V] {D : WeilFrame W} {B : DualFrame W V} {P Q : LocalWD D B}
  {φ ψ : W × SL →* B.G} {X : Module.End ℂ V}

lemma pibFixed (hp : Completes P φ) (hq : Completes Q ψ) (hX : Q.N * X = X * P.N)
    (g : SL) (t : ℂ) :
    (ψ (1,g * upper t)).val.val * X * (φ (1,(g * upper t)⁻¹)).val.val =
    (ψ (1,g)).val.val * X * (φ (1,g⁻¹)).val.val := by
  have h1 : ((1:W),g * upper t) = (1,g) * (1,upper t) := by simp
  have h2 : ((1:W),(g * upper t)⁻¹) = ((1,upper t) : W × SL)⁻¹ * (1,g⁻¹) := by simp
  rw [h1,h2,map_mul,map_mul,map_inv]
  change (ψ (1,g)).val.val * (ψ (1,upper t)).val.val * X *
    (((φ (1,upper t)).val⁻¹).val * (φ (1,g⁻¹)).val.val) = _
  rw [mul_assoc _ _ X,pibUpper hp hq hX t]
  simp only [mul_assoc]
  rw [← mul_assoc (φ (1,upper t)).val.val,Units.mul_inv,one_mul]

lemma pibFact (hp : Completes P φ) (hq : Completes Q ψ) (w : W) (X : Module.End ℂ V) :
    (ψ (w,1)).val.val * ((ψ (1,diagonal (D.half w))).val.val * X *
    (φ (1,(diagonal (D.half w))⁻¹)).val.val) * (φ (w⁻¹,1)).val.val =
    (Q.r w).val.val * X * (P.r w⁻¹).val.val := by
  have h1 : ψ (w,1) * ψ (1,diagonal (D.half w)) = Q.r w := by
    rw [← map_mul,← hq.1.1 w]
    simp
  have h2 : φ (1,(diagonal (D.half w))⁻¹) * φ (w⁻¹,1) = P.r w⁻¹ := by
    rw [← map_mul,← hp.1.1 (w⁻¹),map_inv,map_inv]
    simp
  rw [← h1,← h2]
  change _ = ((ψ (w,1)).val.val * (ψ (1,diagonal (D.half w))).val.val) * X *
    ((φ (1,(diagonal (D.half w))⁻¹)).val.val * (φ (w⁻¹,1)).val.val)
  simp only [mul_assoc]

end

set_option maxHeartbeats 400000 in
theorem Conjectures.GeneralizedRamanujan.PureIntertwinerBound : (by
  classical
  exact ∀ (W V : Type) [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (D : ResearchSupport.Defs.Ramanujan.C3.WeilFrame W) (B : ResearchSupport.Defs.Ramanujan.C3.DualFrame W V)
    (P Q : ResearchSupport.Defs.Ramanujan.C3.LocalWD D B), ResearchSupport.Defs.Ramanujan.C3.PureZero P → ResearchSupport.Defs.Ramanujan.C3.PureZero Q →
    ∀ (X : Module.End ℂ V) (a : ℂ), X ≠ 0 → Q.N * X = X * P.N →
      (Q.r D.frob).val.val * X = a • (X * (P.r D.frob).val.val) → ‖a‖ ≤ 1) := by
  classical
  intro W V _ _ _ _ _ D B P Q hp hq X a hX hN ha
  obtain ⟨φ,hp,hφ⟩ := hp
  obtain ⟨ψ,hq,hψ⟩ := hq
  let w := fun n : ℕ => D.frob ^ n
  let g := fun n => diagonal (D.half (w n))
  let Y := fun n => (ψ (1,g n)).val.val * X * (φ (1,(g n)⁻¹)).val.val
  have hz (n : ℕ) : ‖(D.half (w n):ℂ)‖ ≤ 1 := by
    have hc : ‖(D.half D.frob : ℂ)^2‖ < 1 :=
      halfNorm_contracts D.degree D.q (by exact_mod_cast D.q_gt) D.frob D.degree_frob
    rw [norm_pow] at hc
    unfold w
    rw [map_pow,Units.val_pow_eq_pow_val,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (by nlinarith)
  have hy : ∀ v : V, ∀ l : V →ₗ[ℂ] ℂ, ∃ C : ℝ, ∀ n, ‖l (Y n v)‖ ≤ C := by
    intro v l
    obtain ⟨p,he⟩ := pibPoly hp hq X v l
    have hi : ∀ s : SL, ∀ t : ℂ, MvPolynomial.eval (entries (s * upper t)) p =
        MvPolynomial.eval (entries s) p := by
      intro s t
      rw [← he,← he]
      exact congrArg (fun A : Module.End ℂ V => l (A v)) (pibFixed hp hq hN s t)
    obtain ⟨C,hC⟩ := pibCompact p hi
    refine ⟨C,fun n => ?_⟩
    have hh := hC (D.half (w n)) (hz n)
    rw [← he] at hh
    exact hh
  obtain ⟨v,hv⟩ : ∃ v, X v ≠ 0 := by
    by_contra! h
    exact hX (LinearMap.ext h)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  obtain ⟨C,hC⟩ := pibBound hφ hψ Y hy w v l
  by_contra! h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C h
  have hk : ‖l (((ψ (w n,1)).val.val * Y n * (φ ((w n)⁻¹,1)).val.val) v)‖ ≤ C := hC n
  unfold Y g at hk
  rw [pibFact hp hq,show w n = D.frob ^ n from rfl,pibPower (P:=P) (Q:=Q) ha,
    LinearMap.smul_apply,map_smul,smul_eq_mul,hl,mul_one,norm_pow] at hk
  exact hn.not_ge hk

