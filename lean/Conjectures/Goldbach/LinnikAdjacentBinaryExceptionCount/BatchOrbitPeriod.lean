import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitAction
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Fourier.AddCircle

section FileOrbitPeriod

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


lemma orbit_zero {α : Type} (f : α → ℂ) (hf : Summable f) (R : ℤ → α → α)
    (hid : ∀ x, R 0 x = x) (hadd : ∀ j k x, R j (R k x) = R (j+k) x)
    (hinj : ∀ x, Function.Injective (fun j => R j x))
    (hz : ∀ x, ∑' j, f (R j x) = 0) : ∑' x, f x = 0 := by
  let P := fun x => Set.range (fun j => R j x)
  have hr (x : α) (j : ℤ) : P (R j x) = P x := by
    ext y
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨k+j,(hadd k j x).symm⟩
    · rintro ⟨k,rfl⟩
      exact ⟨k-j,by simp [hadd]⟩
  rw [← (hf.hasSum.tsum_fiberwise P).tsum_eq]
  refine (tsum_congr (g := fun _ => (0:ℂ)) ?_).trans tsum_zero
  intro S
  by_cases h : Nonempty (P ⁻¹' {S})
  · obtain ⟨⟨x,hx⟩⟩ := h
    change P x = S at hx
    subst S
    let r : ℤ → P ⁻¹' {P x} := fun j => ⟨R j x,hr x j⟩
    have hb : Function.Bijective r := by
      refine ⟨fun j k e => hinj x (congrArg Subtype.val e),?_⟩
      rintro ⟨y,hy⟩
      change P y = P x at hy
      have he : y ∈ P x := hy ▸ (show y ∈ P y from ⟨0,hid y⟩)
      obtain ⟨j,hj⟩ := he
      exact ⟨j,Subtype.ext hj⟩
    rw [← Equiv.tsum_eq (Equiv.ofBijective r hb)]
    exact hz x
  · have : IsEmpty (P ⁻¹' {S}) := not_nonempty_iff.mp h
    exact tsum_empty

lemma move_inj : Function.Injective move := by
  intro u v h
  exact congrArg (fun M : Node => M 0 1) h

def periodAt (t : ℝ) (f : Signal) (x : Space) := ∑' j : ℤ, f (act (move (j*t)) x)

def period := periodAt 1

variable {p q : ℕ} {f g : Signal} {W : Node}


lemma fold_vanish (hf : Seed f) {t : ℝ} (ht : t ≠ 0)
    (hW : ∀ j : ℤ, ∃ U : Frame, lower q U ∧ move (j*t) * W = W * embed U)
    (hz : periodAt t f = 0) : fold q (pull W f) = 0 := by
  choose U hU he using hW
  have eqv (j : ℤ) (A : Frame) : W * embed (U j * A) = move (j*t) * (W * embed A) := by
    rw [map_mul, ← mul_assoc, ← he, mul_assoc]
  funext x
  apply orbit_zero (fun A => foldTerm q (pull W f) A x)
    ((hf.pull _).fold_summable q x) (fun j A => U j * A)
  · intro A
    apply embed_inj
    apply mul_left_cancel (a := W)
    rw [eqv]; simp
  · intro j k A
    apply embed_inj
    apply mul_left_cancel (a := W)
    rw [eqv, eqv, eqv, Int.cast_add, add_mul, move_add, mul_assoc]
  · intro A j k h
    have h' := congrArg (fun B => W * embed B) h
    simp only [eqv] at h'
    exact Int.cast_injective (α := ℝ)
      (mul_right_cancel₀ ht (move_inj (mul_right_cancel h')))
  · intro A
    have hd (j) : lower q (U j * A) ↔ lower q A :=
      ⟨fun h => by simpa using lower_mul ((lower_inv _ _).mpr (hU j)) h, lower_mul (hU j)⟩
    by_cases ha : lower q A
    · have hh (j) : (q:ℤ) ∣ (U j*A) 1 0 := (hd j).mpr ha
      simp only [foldTerm, hh, ite_true, pull, ← act_mul, eqv]
      have hz' := congrFun hz (act (W * embed A) x)
      simpa only [periodAt, Pi.zero_apply, ← act_mul] using hz'
    · have hh (j) : ¬(q:ℤ) ∣ (U j*A) 1 0 := mt (hd j).mp ha
      simp only [foldTerm,ite_eq_right (hh _),tsum_zero]

lemma period_sum (hf : Seed f) (x : Space) :
    Summable (fun j : ℤ => f (act (move (j*1)) x)) := by
  have hi : Function.Injective shift := by
    intro j k h
    exact Int.cast_injective (α := ℝ)
      (move_inj (by rw [← shift_eq j, ← shift_eq k,h]))
  simpa [Function.comp_def, foldTerm,shift_eq] using (hf.fold_summable 1 x).comp_injective hi

lemma fold_by_period (q : ℕ) (hf : Seed f) (hg : Seed g)
    (he : period f = period g) : fold q f = fold q g := by
  have hz : periodAt 1 (f-g) = 0 := by
    funext x
    have hv : periodAt 1 f x = periodAt 1 g x := congrFun he x
    rw [periodAt, Pi.zero_apply]
    simp only [Pi.sub_apply, (period_sum hf x).tsum_sub (period_sum hg x)]
    exact sub_eq_zero.mpr hv
  have hc : fold q (pull 1 (f-g)) = 0 :=
    fold_vanish (hf.sub hg) one_ne_zero
      (fun j => ⟨shift j,move_lower _ _, by simp [shift_eq]⟩) hz
  rw [pull_one] at hc
  have h' := fold_add q (hf.sub hg) hg
  rwa [sub_add_cancel,hc,zero_add] at h'

def Clean (p : ℕ) (f : Signal) := periodAt (p:ℝ)⁻¹ f = 0

lemma Pivot.fractional (h : Pivot p (p*q) W) (j : ℤ) :
    ∃ U : Frame, lower q U ∧ move (j*(p:ℝ)⁻¹) * W = W * embed U := by
  obtain ⟨a,b,c,d,M⟩ := h
  have h0 : (p:ℝ) ≠ 0 := by exact_mod_cast M.pos
  have hv : Mark (move (j*(p:ℝ)⁻¹) * W) p
      (p*a + j*(q*c)) (b+j*d) ((↑(p*q:ℕ):ℤ)*c) (p*d) := by
    refine ⟨M.pos,?_,?_,?_,?_⟩
    · simp only [SpecialLinearGroup.coe_mul,Matrix.mul_apply, Fin.sum_univ_two]
      change Real.sqrt p * (1 * W 0 0 + j*(p:ℝ)⁻¹ * W 1 0) = _
      rw [one_mul,mul_add,M.aa,mul_left_comm,M.ac]
      push_cast
      field_simp
    · simp only [SpecialLinearGroup.coe_mul,Matrix.mul_apply, Fin.sum_univ_two]
      change Real.sqrt p * (1 * W 0 1 + j*(p:ℝ)⁻¹ * W 1 1) = _
      rw [one_mul,mul_add,M.ab,mul_left_comm,M.ad]
      push_cast
      field_simp
    · simpa [move,Matrix.mul_apply,Fin.sum_univ_two] using M.ac
    · simpa [move,Matrix.mul_apply,Fin.sum_univ_two] using M.ad
  have hm : Mark (W⁻¹ * (move (j*(p:ℝ)⁻¹) * W)) (p*p)
      (p*((p:ℤ)*d*a + d*j*(q*c)-b*q*c)) (p*(d*j*d))
      (p*((q:ℤ)*(-c*j*(q*c)))) (p*(-(q:ℤ)*c*(b+j*d)+a*p*d)) := by
    convert M.inv.mul hv using 1 <;> push_cast <;> ring
  obtain ⟨U,hu,he⟩ := hm.reduce.integral (dvd_mul_right _ _)
  exact ⟨U,hu,by rw [← he, mul_inv_cancel_left]⟩

lemma Pivot.clean (h : Pivot p (p*q) W) (hf : Seed f) (hc : Clean p f) :
    fold q (pull W f) = 0 := by
  have hp : p ≠ 0 := by obtain ⟨_,_,_,_,M⟩ := h; exact M.pos
  exact fold_vanish hf (inv_ne_zero (by exact_mod_cast hp)) h.fractional hc

lemma Pivot.trace_clean [Fact p.Prime] (h : Pivot p (p*q) W) (hpq : p.Coprime q)
    {K : Option (ZMod p) → Frame} (hk : Reps p q K)
    (hf : Seed f) (hc : Clean p f) : traceAt K (pull W (fold (p*q) f)) = 0 := by
  rw [← h.fold_eq (dvd_mul_right _ _), hk.trace hpq (hf.pull _), h.clean hf hc]

end
end AdjacentPair.Projective

end FileOrbitPeriod

section FileOrbitNatural

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {p q D S : ℕ} {f g : Signal} {W : Node}

def coeffAt (q k : ℕ) := (rel 1 q / rel 1 k) * (μ : ArithmeticFunction ℝ) (q/k)

lemma component_expand (hd : D ≠ 0) (hq : q ≠ 0) (h : D.Coprime q) :
    component D q = ∑ k ∈ q.divisors, coeffAt q k • tag (D*k) := by
  funext m
  rw [component, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => lifted D m a * (μ : ArithmeticFunction ℝ) b),
    mul_sum, Finset.sum_apply]
  refine sum_congr rfl fun k hk => ?_
  have hdv := Nat.dvd_of_mem_divisors hk
  have hk' := (Nat.pos_of_mem_divisors hk).ne'
  rw [lifted_eq, rel_free hd hq h, rel_free hd hk' (h.of_dvd_right hdv)]
  simp only [hit, coeffAt, Pi.smul_apply, smul_eq_mul, tag]
  ring

def natural (q : ℕ) := probe (component 1 q)

lemma probe_expansion (hd : D ≠ 0) (hq : q ≠ 0) (h : D.Coprime q) (hf : Seed f) :
    probe (component D q) f =
      ∑ k ∈ q.divisors, (coeffAt q k : ℂ) • fold (D*k) f := by
  funext x
  rw [component_expand hd hq h, probe_sum _ _ hf]
  simp only [probe_smul, tag_probe, Finset.sum_apply, Pi.smul_apply, Complex.real_smul,
    smul_eq_mul]

lemma natural_eq (hq : q ≠ 0) (hf : Seed f) :
    natural q f = ∑ k ∈ q.divisors, (coeffAt q k : ℂ) • fold k f := by
  simpa only [one_mul,natural] using probe_expansion one_ne_zero hq (Nat.coprime_one_left _) hf

lemma probe_diff (w v : ℕ → ℝ) (hf : Seed f) :
    probe (w-v) f = probe w f - probe v f := by
  funext x
  have ht (A) : f (act (embed A) x) ≠ 0 → A ∈ visit hf x := (mem_visit hf).mpr
  simp only [Pi.sub_apply, fun b => probe_finite b f x ht, sub_smul, sum_sub_distrib]

lemma natural_step (hp : p.Prime) (hq : q ≠ 0) (h : p.Coprime q) (hf : Seed f) :
    natural (p*q) f =
      probe (component p q) f - (rel 1 p : ℂ) • natural q f := by
  have he : component 1 (p*q) = component p q - rel 1 p • component 1 q := by
    funext m
    have h' := component_step 1 m hp 0
    rw [pow_zero, pow_one, mul_one] at h'
    rw [component_mul one_ne_zero hp.ne_zero hq h m,h',sub_mul,Pi.sub_apply,
      component_free hp.ne_zero hq h,Pi.smul_apply,smul_eq_mul]
    simp [hit]
  funext x
  simp only [natural,he,probe_diff _ _ hf,Pi.sub_apply,probe_smul,Pi.smul_apply,
    Complex.real_smul, smul_eq_mul]


section Prime
variable [Fact p.Prime] {K : Option (ZMod p) → Frame}

lemma natural_trace (h : Reps p q K) (hq : q ≠ 0) (hpq : p.Coprime q)
    (hf : Seed f) : traceAt K (natural (p*q) f) = 0 := by
  have hp : p.Prime := Fact.out
  have hv : traceAt K (probe (component p q) f) = natural q f := by
    rw [probe_expansion hp.ne_zero hq hpq hf, traceAt_sum, natural_eq hq hf]
    refine sum_congr rfl fun k hk => ?_
    have hdv := Nat.dvd_of_mem_divisors hk
    rw [traceAt_smul, (h.lower_level hdv).trace (hpq.of_dvd_right hdv) hf]
  have hx : traceAt K (natural q f) = ((p:ℂ)+1) • natural q f := by
    rw [natural_eq hq hf, traceAt_sum, smul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [traceAt_smul, (h.lower_level (Nat.dvd_of_mem_divisors hk)).fixed, smul_comm]
  rw [natural_step hp hq hpq hf, traceAt_sub, hv, traceAt_smul, hx, smul_smul,
    rel_prime hp, ite_eq_right hp.not_dvd_one]
  have hh : (p:ℂ)+1 ≠ 0 := by exact_mod_cast (by positivity : p+1 ≠ 0)
  simp [hh]

lemma natural_pivot (h : Pivot p (p*q) W) (a : Bezout p q) (hq : q ≠ 0)
    (hpq : p.Coprime q) (hf : Seed f) (hc : Clean p f) :
    traceAt (reps a) (pull W (natural (p*q) f)) =
      (↑(-rel 1 p):ℂ) • natural q (hecke p f) := by
  have hp : p.Prime := Fact.out
  have hv : traceAt (reps a) (pull W (probe (component p q) f)) = 0 := by
    rw [probe_expansion hp.ne_zero hq hpq hf, pull_sum, traceAt_sum]
    refine sum_eq_zero fun k hk => ?_
    have hdv := Nat.dvd_of_mem_divisors hk
    rw [pull_smul, traceAt_smul, (h.weaken (Nat.mul_dvd_mul_left p hdv)).trace_clean
      (hpq.of_dvd_right hdv) ((reps_ok hpq a).lower_level hdv) hf hc, smul_zero]
  have hx : traceAt (reps a) (pull W (natural q f)) = natural q (hecke p f) := by
    rw [natural_eq hq hf, pull_sum, traceAt_sum, natural_eq hq (hf.hecke _)]
    refine sum_congr rfl fun k hk => ?_
    rw [pull_smul, traceAt_smul, h.hecke_trace hpq (Nat.dvd_of_mem_divisors hk) a hf]
  rw [natural_step hp hq hpq hf, pull_sub,traceAt_sub,hv,pull_smul,traceAt_smul,hx,
    zero_sub,Complex.ofReal_neg,neg_smul]

end Prime

def Realized (S : ℕ) (V : Signal) := ∃ g : Signal, Seed g ∧ fold S g = V

lemma realized_mul (hs : Squarefree (D*q)) (hf : Seed f) : Realized (D*q) (fold q f) := by
  induction D using induction_on_primes with
  | zero => simp at hs
  | one => exact ⟨f,hf,by rw [one_mul]⟩
  | prime_mul p a hp ih =>
    rw [mul_assoc] at hs ⊢
    obtain ⟨h,-,hs⟩ := Nat.squarefree_mul_iff.mp hs
    obtain ⟨g,hg,he⟩ := ih hs
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨_,hg.oldAt (reps (bezout h)),((reps_ok h _).old h hg).trans he⟩

lemma realized_natural (hs : Squarefree S) (hf : Seed f) : Realized S (natural S f) := by
  have ht : ∀ k ∈ S.divisors, ∃ g, Seed g ∧ fold S g = fold k f := by
    intro k hk
    obtain ⟨d,hd⟩ := Nat.dvd_of_mem_divisors hk
    rw [hd, mul_comm] at hs ⊢
    exact realized_mul hs hf
  choose! G hG hE using ht
  refine ⟨∑ k ∈ S.divisors, (coeffAt S k : ℂ) • G k,seed_sum _ (fun k hk => (hG k hk).smul _),?_⟩
  rw [fold_sum _ _ (fun k => (coeffAt S k : ℂ) • G k) (fun k hk => (hG k hk).smul _),
    natural_eq hs.ne_zero hf]
  exact sum_congr rfl fun k hk => by rw [fold_smul,hE k hk]

lemma layer_le_form (hs : S ≠ 0) (hf : Seed f) :
    form (component 1 S) f f ≤ form (tag S) f f := by
  have h := single_le_sum (s := S.divisors)
    (f := fun k => rel (1*k) (S/k) * form (component 1 k) f f)
    (fun k _ => mul_nonneg ((rel_ratio _).nn _) (form_layer_nn hf one_ne_zero _))
    (Nat.mem_divisors_self S hs)
  rwa [← form_reconstruct hs hf hf,one_mul,Nat.div_self (Nat.pos_of_ne_zero hs),
    rel_one,one_mul] at h

lemma realized_form (h : fold S g = natural S f) (u : Signal) :
    form (tag S) u g = form (component 1 S) u f := by
  rw [tag_form,h]
  rfl

lemma realized_norm (hs : S ≠ 0) (hf : Seed f) (hg : Seed g) (h : fold S g = natural S f) :
    form (tag S) g g ≤ form (component 1 S) f f := by
  have hh := form_cauchy hg hf _ (fun _ h' => form_layer_nn h' one_ne_zero S)
  rw [← realized_form h] at hh
  have h₀ := form_class_nn hg hs
  have h₁ := form_layer_nn hf one_ne_zero S
  have h₂ := mul_le_mul_of_nonneg_right (layer_le_form hs hg) h₁
  nlinarith


end
end AdjacentPair.Projective

end FileOrbitNatural

section FileOrbitDescend

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


variable {p q D E S T a : ℕ} {f g : Signal} {W V : Node}

/-- The indicated part of a seed after a change of cusp.
This definition is independent of the representative for the cusp. -/
def AtCusp (S : ℕ) (W : Node) (f g : Signal) := fold S g = pull W (natural S f)

lemma AtCusp.change (h : AtCusp S W f g) (hs : Squarefree S) (hf : Seed f)
    (hw : Pivot D S W) (hv : Pivot D S V) (hd : D ∣ S) : AtCusp S V f g := by
  obtain ⟨z,_,he⟩ := realized_natural hs hf
  unfold AtCusp at *
  rw [h, ← he, hw.pull_eq hv hd]

lemma AtCusp.undo (h : AtCusp S (W*V) f g) (hv : Pivot E S V) (he : E ∣ S) :
    AtCusp S W f (pull V⁻¹ g) := by
  unfold AtCusp at *
  rw [hv.inv.fold_eq he, h, ← pull_mul, mul_inv_cancel_right]

lemma AtCusp.norm (h : AtCusp S W f g) (hs : S ≠ 0) (hf : Seed f) (hg : Seed g)
    (hw : Pivot D S W) (hd : D ∣ S) : form (tag S) g g ≤ form (component 1 S) f f := by
  have hh : fold S (pull W⁻¹ g) = natural S f := by
    rw [hw.inv.fold_eq hd,h, ← pull_mul, mul_inv_cancel,pull_one]
  rw [← hw.inv.isometry hd]
  exact realized_norm hs hf (hg.pull _) hh

lemma fold_zero_below (hs : Squarefree (a*T)) (hf : Seed f) (he : fold (a*T) f = 0) :
    fold T f = 0 := by
  induction a using induction_on_primes with
  | zero => simp at hs
  | one => simpa using he
  | prime_mul p a hp ih =>
    rw [mul_assoc] at hs he
    obtain ⟨hc,-,hs⟩ := Nat.squarefree_mul_iff.mp hs
    have : Fact p.Prime := ⟨hp⟩
    apply ih hs
    rw [← (reps_ok hc (bezout hc)).trace hc hf, he]
    simp [traceAt,show ∀ A, pull A 0 = 0 from fun _ => rfl]

section Prime
variable [Fact p.Prime]

lemma AtCusp.kill (h : AtCusp (p*q) W f g) (hs : Squarefree (p*q)) (hf : Seed f)
    (hg : Seed g) (hw : Pivot D (p*q) W) (hd : D ∣ q) : fold q g = 0 := by
  obtain ⟨hpq,-,hq⟩ := Nat.squarefree_mul_iff.mp hs
  have hd' := dvd_mul_of_dvd_right hd p
  have hh : fold (p*q) (pull W⁻¹ g) = natural (p*q) f := by
    rw [hw.inv.fold_eq hd',h, ← pull_mul, mul_inv_cancel,pull_one]
  have h' := (reps_ok hpq (bezout hpq)).trace hpq (hg.pull W⁻¹)
  rw [hh, natural_trace (reps_ok hpq _) hq.ne_zero hpq hf,
    (hw.inv.weaken (dvd_mul_left q p)).fold_eq hd] at h'
  simpa only [← pull_mul, inv_mul_cancel, pull_one,
    show pull W 0 = 0 from rfl] using (congrArg (pull W) h'.symm)


lemma AtCusp.next (h : AtCusp (p*q) W f g) (hs : Squarefree (p*q)) (hf : Seed f)
    (hg : Seed g) (hw : Pivot (p*E) (p*q) W) (he : E ∣ q) (hc : Clean p f) :
    ∃ V : Node, Pivot E q V ∧ ∃ u, Seed u ∧ AtCusp q V (hecke p f) u ∧
      g = (↑(-rel 1 p):ℂ) • u := by
  obtain ⟨hpq,-,hq⟩ := Nat.squarefree_mul_iff.mp hs
  have hp : p.Prime := Fact.out
  obtain ⟨B,hB⟩ := pivot_exists hp.ne_zero hpq
  have hE := dvd_mul_of_dvd_right he p
  have h' : ∃ V : Node, Pivot E (p*q) V := by
    obtain ⟨b,hb⟩ := exists_eq_mul_right_of_dvd hE
    rw [hb] at hs ⊢
    obtain ⟨he',hs',-⟩ := Nat.squarefree_mul_iff.mp hs
    exact pivot_exists hs'.ne_zero he'
  obtain ⟨V,hv⟩ := h'
  have hv' := hv.weaken (dvd_mul_left q p)
  have hde := Nat.mul_dvd_mul_left p he
  have hh := (h.change hs hf hw (hB.mul hv hde) hde).undo hv hE
  have hk := (reps_ok hpq (bezout hpq)).trace hpq (hg.pull V⁻¹)
  unfold AtCusp at hh
  rw [hh, natural_pivot hB _ hq.ne_zero hpq hf hc, hv'.inv.fold_eq he] at hk
  let r := (↑(-rel 1 p) : ℂ)
  have hr : r ≠ 0 := by
    unfold r
    exact_mod_cast neg_ne_zero.mpr (rel_pos 1 hp.ne_zero).ne'
  refine ⟨V,hv', r⁻¹ • g,hg.smul _,?_,(smul_inv_smul₀ hr g).symm⟩
  have heq := congrArg (pull V) hk
  rw [← pull_mul,inv_mul_cancel,pull_one,pull_smul] at heq
  change fold q (r⁻¹ • g) = _
  rw [fold_smul, ← heq]
  exact inv_smul_smul₀ hr _

end Prime


def gain (a : ℕ) : ℝ := 4 ^ a.primeFactors.card / Real.sqrt a

lemma gain_nn (a : ℕ) : 0 ≤ gain a := by unfold gain; positivity
@[simp] lemma gain_one : gain 1 = 1 := by simp [gain]

lemma gain_mul (hp : p.Prime) (ha : a ≠ 0) (h : p.Coprime a) :
    gain (p*a) = gain p * gain a := by
  unfold gain
  rw [Nat.primeFactors_mul hp.ne_zero ha,card_union_of_disjoint h.disjoint_primeFactors,
    pow_add, Nat.cast_mul, Real.sqrt_mul (by positivity),div_mul_div_comm]

lemma gain_prime (hp : p.Prime) : gain p = 4 / Real.sqrt p := by simp [gain,hp.primeFactors]

lemma tag_scaled (q : ℕ) (hg : Seed g) (c : ℝ) :
    form (tag q) ((c:ℂ) • g) ((c:ℂ) • g) = c^2 * form (tag q) g g := by
  rw [form_smul, form_swap hg (hg.smul _), form_smul, sq, mul_assoc]

structure Cycle (G : ℕ → Signal → Prop) : Prop where
  seed : ∀ {a f}, G a f → Seed f
  clean : ∀ {a p f}, p.Prime → G (p*a) f → Clean p f
  stable : ∀ {a p f} [Fact p.Prime], p.Coprime a → G (p*a) f → G a (hecke p f)
  bound : ∀ {a p q f} [Fact p.Prime], p.Coprime a → p.Coprime q → q ≠ 0 → G (p*a) f →
    rel 1 p ^ 2 * form (tag q) (hecke p f) (hecke p f) ≤ gain p * form (tag q) f f

theorem Cycle.descend {G : ℕ → Signal → Prop} (H : Cycle G) (h : AtCusp (a*T) W f g)
    (hs : Squarefree (a*T)) (hf : G a f) (hg : Seed g) (hw : Pivot D (a*T) W)
    (hd : D ∣ a*T) :
    fold T g = 0 ∨ (a ∣ D ∧ form (tag T) g g ≤ gain a * form (tag T) f f) := by
  induction a using induction_on_primes generalizing f g W D with
  | zero => simp at hs
  | one =>
    rw [one_mul] at hs h hw hd
    refine Or.inr ⟨one_dvd _,?_⟩
    rw [gain_one,one_mul]
    exact (h.norm hs.ne_zero (H.seed hf) hg hw hd).trans (layer_le_form hs.ne_zero (H.seed hf))
  | prime_mul p a hp ih =>
    rw [mul_assoc] at hs h hw hd
    obtain ⟨hpq,-,hq⟩ := Nat.squarefree_mul_iff.mp hs
    obtain ⟨-,ha,ht⟩ := Nat.squarefree_mul_iff.mp hq
    have : Fact p.Prime := ⟨hp⟩
    by_cases hd' : p ∣ D
    · obtain ⟨E,rfl⟩ := hd'
      have he := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
      obtain ⟨V,hv,u,hu,hu',rfl⟩ := h.next hs (H.seed hf) hg hw he (H.clean hp hf)
      have hpa := hpq.of_dvd_right (dvd_mul_right _ _)
      rcases ih hu' hq (H.stable hpa hf) hu hv he with hz|⟨hdv,hle⟩
      · left
        rw [fold_smul,hz,smul_zero]
      refine Or.inr ⟨Nat.mul_dvd_mul_left _ hdv,?_⟩
      rw [tag_scaled T hu,neg_sq,gain_mul hp ha.ne_zero hpa]
      have hb := H.bound hpa (hpq.of_dvd_right (dvd_mul_left _ _)) ht.ne_zero hf
      apply (mul_le_mul_of_nonneg_left hle (sq_nonneg _)).trans
      rw [mul_left_comm, mul_comm (gain p), mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (gain_nn _)
    left
    have hdp := (hp.coprime_iff_not_dvd.mpr hd').symm
    exact fold_zero_below hq hg (h.kill hs (H.seed hf) hg hw (hdp.dvd_of_dvd_mul_left hd))

theorem Cycle.layer {G : ℕ → Signal → Prop} (H : Cycle G) (h : AtCusp (a*T) W f g)
    (hs : Squarefree (a*T)) (hf : G a f) (hg : Seed g) (hw : Pivot D (a*T) W)
    (hd : D ∣ a*T) :
    form (component 1 T) g g ≤ if a ∣ D then gain a * form (tag T) f f else 0 := by
  have ht := (Nat.squarefree_mul_iff.mp hs).2.2.ne_zero
  apply (layer_le_form ht hg).trans
  rcases H.descend h hs hf hg hw hd with hz | ⟨hd',hle⟩
  · have hz' : form (tag T) g g = 0 := by simp [tag_form,hz]
    rw [hz']
    split
    · exact mul_nonneg (gain_nn _) (form_class_nn (H.seed hf) ht)
    exact le_rfl
  rwa [ite_eq_left hd']


theorem pivot_expansion (hs : Squarefree S) (hf : Seed f) (hg : Seed g)
    (hw : Pivot D S W) (hd : D ∣ S) :
    ∃ u : Signal, Seed u ∧ AtCusp S W f u ∧
      form (component 1 S) f g =
        ∑ T ∈ S.divisors, rel T (S/T) * form (component 1 T) u (pull W g) := by
  obtain ⟨v,hv,he⟩ := realized_natural hs hf
  refine ⟨pull W v,hv.pull _,by rw [AtCusp,hw.fold_eq hd,he],?_⟩
  have hx := form_reconstruct (D := 1) hs.ne_zero (hv.pull W) (hg.pull W)
  simp only [one_mul] at hx
  rw [← hx, hw.isometry hd, form_swap hv hg, realized_form he, form_swap hg hf]


end
end AdjacentPair.Projective

end FileOrbitDescend

section FileOrbitStretch

namespace AdjacentPair.Projective

open Finset Filter
open Matrix hiding mul_inv_rev
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


variable {p q a : ℕ} {f g : Signal}

lemma stretch_mul (a b : ℕ) [NeZero a] [NeZero b] :
    stretch (a*b) = stretch a * stretch b := by
  apply (stretch_mark (a*b)).unique
  simpa using (stretch_mark a).mul (stretch_mark b)

@[simp] lemma stretch_one : stretch 1 = 1 := by
  apply (stretch_mark 1).unique
  simpa using mark_embed 1

lemma stretch_move (a : ℕ) [NeZero a] (t : ℝ) :
    stretch a * move t = move (a*t) * stretch a := by
  have h := stretch_mark a
  have hz := NeZero.ne a
  have ha : 0 < Real.sqrt a := by positivity
  apply Subtype.ext
  ext i j
  apply mul_left_cancel₀ ha.ne'
  fin_cases i <;> fin_cases j <;>
    simp [move, Matrix.mul_apply, Fin.sum_univ_two,mul_add,h.aa,h.ab,h.ac,h.ad,
      mul_left_comm (Real.sqrt a) (_ * _ : ℝ), ← mul_assoc (Real.sqrt a)]

lemma stretch_inv_move (a : ℕ) [NeZero a] (t : ℝ) :
    (stretch a)⁻¹ * move t = move (t*(a:ℝ)⁻¹) * (stretch a)⁻¹ := by
  have hz := NeZero.ne a
  have ha : (a:ℝ) ≠ 0 := by positivity
  apply mul_left_cancel (a := stretch a)
  rw [mul_inv_cancel_left, ← mul_assoc, stretch_move,
    show (a:ℝ)*(t*(a:ℝ)⁻¹) = t by field_simp, mul_inv_cancel_right]

def rise (p : ℕ) [NeZero p] (f : Signal) : Signal :=
  ∑ j : ZMod p, pull (triangular p (some j))⁻¹ f

lemma Seed.rise (hf : Seed f) (p : ℕ) [NeZero p] : Seed (Projective.rise p f) :=
  seed_sum _ (fun _ _ => hf.pull _)

lemma hecke_eq (p : ℕ) [NeZero p] (f : Signal) :
    hecke p f = pull (stretch p)⁻¹ f + rise p f := by
  rw [hecke,Fintype.sum_option]
  rfl

lemma period_down (p : ℕ) [NeZero p] (f : Signal) :
    period (pull (stretch p)⁻¹ f) = pull (stretch p)⁻¹ (periodAt (p:ℝ)⁻¹ f) := by
  funext x
  simp only [period, periodAt, pull, mul_one, ← act_mul, stretch_inv_move]


lemma residue_bijective (p : ℕ) [NeZero p] :
    Function.Bijective (fun t : ZMod p × ℤ => (p:ℤ)*t.2-t.1.val) := by
  have h (j : ZMod p) (k : ℤ) : (((p:ℤ)*k-j.val:ℤ) : ZMod p) = -j := by simp
  have hz := NeZero.ne p
  have hp : (p:ℤ) ≠ 0 := by positivity
  constructor
  · rintro ⟨j,k⟩ ⟨i,m⟩ e
    change (p:ℤ)*k-j.val = (p:ℤ)*m-i.val at e
    have hj : j = i := by
      apply neg_injective
      rw [← h j k,e,h i m]
    subst i
    exact Prod.ext rfl (mul_left_cancel₀ hp (sub_left_inj.mp e))
  · intro n
    let j : ZMod p := -(n:ZMod p)
    have hd : (p:ℤ) ∣ n+j.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [j]
    obtain ⟨m,hm⟩ := hd
    exact ⟨(j,m),sub_eq_iff_eq_add.mpr hm.symm⟩

lemma residue_sum (p : ℕ) [NeZero p] (F : ℤ → ℂ) (hF : Summable F) :
    ∑' n, F n = ∑ j : ZMod p, ∑' k : ℤ, F (p*k-j.val) := by
  let e := Equiv.ofBijective _ (residue_bijective p)
  have ht := hF.comp_injective e.injective
  rw [← Equiv.tsum_eq e]
  exact ht.tsum_prod.trans (tsum_fintype _)

lemma period_rise (p : ℕ) [NeZero p] (hf : Seed f) :
    period (rise p f) = pull (stretch p) (period f) := by
  funext x
  have hu (j : ZMod p) : Summable
      (fun k : ℤ => pull (triangular p (some j))⁻¹ f (act (move (k*1)) x)) :=
    period_sum (hf.pull _) x
  change (∑' k : ℤ, (∑ j : ZMod p, pull (triangular p (some j))⁻¹ f) (act (move (k*1)) x)) =
    period f (act (stretch p) x)
  simp only [Finset.sum_apply]
  rw [Summable.tsum_finsetSum (fun j _ => hu j),period,periodAt,
    residue_sum p _ (period_sum hf _)]
  apply sum_congr rfl
  intro j _
  apply tsum_congr
  intro k
  simp only [triangular, mul_inv_rev,move_inv,inv_inv,pull, ← act_mul,
    mul_one,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  rw [mul_assoc, stretch_move, ← mul_assoc, ← move_add,sub_eq_add_neg,add_comm]

lemma period_add (hf : Seed f) (hg : Seed g) : period (f+g) = period f + period g := by
  funext x
  exact (period_sum hf x).tsum_add (period_sum hg x)

lemma clean_period (p : ℕ) [NeZero p] (hf : Seed f) (x : Space) :
    periodAt (p:ℝ)⁻¹ f x = ∑ j : ZMod p, period f (act (move (-(j.val:ℝ)/p)) x) := by
  have ht : Summable (fun k : ℤ => f (act (move (k*(p:ℝ)⁻¹)) x)) := by
    have h := period_sum (hf.pull (stretch p)⁻¹) (act (stretch p) x)
    simpa only [pull, mul_one, ← act_mul, ← mul_assoc,stretch_inv_move,
      inv_mul_cancel_right] using h
  rw [periodAt,residue_sum p _ ht]
  apply sum_congr rfl
  intro j _
  apply tsum_congr
  intro k
  simp only [← act_mul, ← move_add,mul_one,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  have hz := NeZero.ne p
  congr 3
  field_simp
  ring

lemma period_hecke (p : ℕ) [NeZero p] (hf : Seed f) (hc : Clean p f) :
    period (hecke p f) = pull (stretch p) (period f) := by
  rw [hecke_eq,period_add (hf.pull _) (hf.rise _),period_rise p hf,period_down,hc,
    show pull (stretch p)⁻¹ 0 = 0 from rfl,zero_add]

lemma fold_down_rise (p : ℕ) [NeZero p] (q : ℕ) (hf : Seed f) :
    fold q (pull (stretch p)⁻¹ (rise p f)) = (p:ℂ) • fold q f := by
  rw [rise,pull_sum,fold_sum _ _ (fun j =>
      pull (stretch p)⁻¹ (pull (triangular p (some j))⁻¹ f))
      (fun _ _ => (hf.pull _).pull _)]
  have he (j : ZMod p) :
      fold q (pull (stretch p)⁻¹ (pull (triangular p (some j))⁻¹ f)) = fold q f := by
    rw [← pull_mul,triangular,mul_inv_rev,inv_inv,mul_inv_cancel_right,move_inv,
      ← Int.cast_natCast, ← Int.cast_neg, ← shift_eq,fold_left f (move_lower _ _)]
  simp only [he, sum_const, card_univ, ZMod.card, Nat.cast_smul_eq_nsmul]

def rising (p : ℕ) [NeZero p] (f : Signal) : ℕ → Signal
  | 0 => f
  | k+1 => rise p (rising p f k)

lemma Seed.rising (hf : Seed f) (p : ℕ) [NeZero p] (k : ℕ) :
    Seed (Projective.rising p f k) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact ih.rise _

lemma period_rising (p : ℕ) [NeZero p] (hf : Seed f) (k : ℕ) :
    period (rising p f k) = pull (stretch (p^k)) (period f) := by
  induction k with
  | zero => simp [rising]
  | succ k ih =>
    rw [rising,period_rise p (hf.rising p k),ih, ← pull_mul, ← stretch_mul]
    simp only [pow_succ]

lemma hecke_first (p : ℕ) [NeZero p] (hf : Seed f) (hc : Clean p f)
    (q : ℕ) (g : Signal) :
    form (tag q) g (hecke p (rising p f 0)) = form (tag q) g (rising p f 1) := by
  have he : period (hecke p f) = period (rise p f) :=
    (period_hecke p hf hc).trans (period_rise p hf).symm
  exact form_right (fold_by_period q (hf.hecke _) (hf.rise _) he) g

lemma hecke_next (p : ℕ) [NeZero p] (hf : Seed f) (hg : Seed g) (q k : ℕ) :
    form (tag q) g (hecke p (rising p f (k+1))) =
      (p:ℝ) * form (tag q) g (rising p f k) + form (tag q) g (rising p f (k+2)) := by
  let F := rising p f k
  have hF : Seed F := hf.rising _ _
  have he : fold q (hecke p (rise p F)) =
      fold q ((↑(p:ℝ):ℂ) • F + rise p (rise p F)) := by
    rw [hecke_eq, fold_add q ((hF.rise _).pull _) ((hF.rise _).rise _),
      fold_add q (hF.smul _) ((hF.rise _).rise _), fold_down_rise p q hF,fold_smul,
      Complex.ofReal_natCast]
  rw [show rising p f (k+1) = rise p F from rfl,form_right he,
    form_swap hg ((hF.smul _).add ((hF.rise _).rise _)),
    form_add (hF.smul _) ((hF.rise _).rise _) hg,form_smul,
    form_swap hF hg,form_swap ((hF.rise _).rise _) hg]
  rfl


end
end AdjacentPair.Projective

end FileOrbitStretch

section FileOrbitMoment

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


lemma log_bound (S : ℕ → ℝ) (h0 : 0 ≤ S 0) (hl : ∀ n, S (n+1)^2 ≤ S n * S (n+2))
    {B C : ℝ} (hb : 0 < B) (hu : ∀ n, S n ≤ C * B^n) :
    S 1 ≤ B * S 0 := by
  by_contra! h
  have hs : 0 < S 0 := by
    rcases h0.eq_or_lt with he | he
    · have hz := hl 0
      rw [← he,zero_mul] at hz
      norm_num at hz
      nlinarith
    exact he
  let r := S 1 / S 0
  have hr : B < r := (lt_div_iff₀ hs).mpr h
  have hp := hb.trans hr
  have hd (n : ℕ) : 0 < S n ∧ r * S n ≤ S (n+1) := by
    induction n with
    | zero => exact ⟨hs, (div_mul_cancel₀ _ hs.ne').le⟩
    | succ n ih =>
      have ht := (mul_pos hp ih.1).trans_le ih.2
      refine ⟨ht,le_of_mul_le_mul_left ?_ ih.1⟩
      calc
        _ = r * S n * S (n+1) := by ring
        _ ≤ S (n+1)^2 := by rw [sq]; gcongr; exact ih.2
        _ ≤ _ := hl n
  have hlow (n : ℕ) : S 0 * r^n ≤ S n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_left_comm]
      exact (mul_le_mul_of_nonneg_left ih hp.le).trans (hd n).2
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C / S 0) ((one_lt_div hb).mpr hr)
  rw [div_pow, div_lt_div_iff₀ hs (pow_pos hb n)] at hn
  linarith [hlow n,hu n]

variable {p q : ℕ} {f : Signal} {C A : ℝ}

def motion (p : ℕ) [NeZero p] (f : Signal) : ℕ → Signal
  | 0 => f
  | n+1 => hecke p (motion p f n)

lemma Seed.motion (hf : Seed f) (p : ℕ) [NeZero p] (k : ℕ) :
    Seed (Projective.motion p f k) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact ih.hecke _

lemma motion_succ [NeZero p] (f : Signal) (n : ℕ) :
    motion p f (n+1) = hecke p (motion p f n) := rfl

section Prime
variable [Fact p.Prime]

lemma motion_slide (hf : Seed f) (hpq : p.Coprime q) (n k : ℕ) :
    form (tag q) (motion p f n) (motion p f k) =
      form (tag q) (motion p f (n+k)) f := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [motion_succ f k,hecke_adj hpq (hf.motion _ _) (hf.motion _ _)]
    change form (tag q) (motion p f (n+1)) (motion p f k) = _
    rw [ih,show n+1+k=n+k.succ by omega]
end Prime


section Prime
variable [Fact p.Prime]

lemma motion_growth (hf : Seed f) (hpq : p.Coprime q) (hc : Clean p f)
    (ha : 0 < A) (hp : (p:ℝ) ≤ A^2) (hC : 0 ≤ C)
    (hv : ∀ k, |form (tag q) f (rising p f k)| ≤ C * A^k) (n k : ℕ) :
    |form (tag q) (motion p f n) (rising p f k)| ≤ C * (2*A)^n * A^k := by
  induction n generalizing k with
  | zero => simpa [motion] using hv k
  | succ n ih =>
    rw [motion_succ f n,← hecke_adj hpq (hf.rising _ _) (hf.motion _ _)]
    cases k with
    | zero =>
      rw [hecke_first p hf hc, pow_zero, mul_one, pow_succ]
      apply (ih 1).trans
      rw [pow_one,← mul_assoc]
      gcongr
      linarith
    | succ k =>
      rw [hecke_next p hf (hf.motion _ _) q k]
      apply (abs_add_le _ _).trans
      rw [abs_mul, Nat.abs_cast]
      apply (add_le_add (mul_le_mul hp (ih k) (abs_nonneg _) (sq_nonneg _)) (ih (k+2))).trans
      exact le_of_eq (by rw [pow_succ,pow_add,pow_succ];ring)

lemma motion_bound (hf : Seed f) (hpq : p.Coprime q) (hq : q ≠ 0) (hc : Clean p f)
    (ha : 0 < A) (hp : (p:ℝ) ≤ A^2) (hC : 0 ≤ C)
    (hv : ∀ k, |form (tag q) f (rising p f k)| ≤ C * A^k) :
    form (tag q) (hecke p f) (hecke p f) ≤ (2*A)^2 * form (tag q) f f := by
  let S := fun n => form (tag q) (motion p f n) (motion p f n)
  have hl (n) : S (n+1)^2 ≤ S n * S (n+2) := by
    have h := form_cauchy (hf.motion p n) (hf.motion p (n+2)) (tag q)
      (fun _ hh => form_class_nn hh hq)
    have he : S (n+1) = form (tag q) (motion p f n) (motion p f (n+2)) := by
      unfold S
      rw [motion_slide hf hpq,motion_slide hf hpq,show n+1+(n+1)=n+(n+2) by omega]
    rw [he]
    exact h
  have hu (n) : S n ≤ C * ((2*A)^2)^n := by
    have hh := motion_growth hf hpq hc ha hp hC hv (n+n) 0
    rw [rising, pow_zero,mul_one] at hh
    rw [← pow_mul, two_mul n,show S n = _ from motion_slide hf hpq n n]
    exact (le_abs_self _).trans hh
  exact log_bound S (form_class_nn hf hq) hl (by positivity) hu

end Prime

open scoped Topology

def SmallMoments (p q : ℕ) [NeZero p] (f : Signal) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
   |form (tag q) f (rising p f k)| ≤ C * (↑(p^k:ℕ):ℝ)^(3/4 + ε)

theorem SmallMoments.bound [Fact p.Prime] (hv : SmallMoments p q f) (hf : Seed f)
    (hpq : p.Coprime q) (hq : q ≠ 0) (hc : Clean p f) :
    rel 1 p ^ 2 * form (tag q) (hecke p f) (hecke p f) ≤ gain p * form (tag q) f f := by
  have hp : p.Prime := Fact.out
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  have hp0 : 0 < (p:ℝ) := zero_lt_one.trans_le hp'
  have he (ε : ℝ) (hε : 0 < ε) :
      form (tag q) (hecke p f) (hecke p f) ≤
        (2 * (p:ℝ)^(3/4+ε))^2 * form (tag q) f f := by
    obtain ⟨C,hC,ht⟩ := hv ε hε
    refine motion_bound hf hpq hq hc (by positivity) ?_ hC (fun k => ?_)
    · rw [← Real.rpow_mul_natCast hp0.le]
      exact Real.self_le_rpow_of_one_le hp' (by norm_num; linarith)
    · rw [← Real.rpow_mul_natCast hp0.le,mul_comm _ (k:ℝ),Real.rpow_natCast_mul hp0.le,
        ← Nat.cast_pow]
      exact ht k
  have hc' : Continuous (fun ε : ℝ => (2 * (p:ℝ) ^ (3/4+ε))^2 * form (tag q) f f) :=
    by fun_prop
  have hb := ge_of_tendsto (hc'.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    (eventually_mem_nhdsWithin.mono (fun ε hε => he ε hε))
  simp only [add_zero] at hb
  apply (mul_le_mul_of_nonneg_left hb (sq_nonneg (rel 1 p))).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (form_class_nn hf hq)
  rw [gain_prime hp,rel_prime hp,ite_eq_right hp.not_dvd_one,mul_pow,
    ← Real.rpow_mul_natCast hp0.le, inv_pow,inv_mul_le_iff₀ (by positivity),
    ← mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc,Real.sqrt_eq_rpow,
    ← Real.rpow_add hp0]
  norm_num
  nlinarith

end
end AdjacentPair.Projective

end FileOrbitMoment

section FileOrbitCell

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


/-! Decomposition of the nonzero lower-left entries into units and
two independent horizontal translates. We use c = -A₁₀. -/

variable {c : ℤ}

def levelOf (A : Frame) : ℤ := - A 1 0
abbrev Fibre (c : ℤ) := {A : Frame // levelOf A = c}
abbrev UnitAt (c : ℤ) := (ZMod c.natAbs)ˣ

def den (u : UnitAt c) : ℤ := (u : ZMod c.natAbs).val

@[simp] lemma cast_den (hc : c ≠ 0) (u : UnitAt c) :
    (den u : ZMod c.natAbs) = u := by
  have : NeZero c.natAbs := ⟨by omega⟩
  simp [den]

lemma cast_diff (c a b : ℤ) : (a : ZMod c.natAbs) = b ↔ c ∣ a-b := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.natCast_natAbs, abs_dvd]

lemma cast_lift (hc : c ≠ 0) (u : UnitAt c) (k : ℤ) :
    (↑(den u + c*k : ℤ) : ZMod c.natAbs) = u := by
  rw [← cast_den hc u,cast_diff,add_sub_cancel_left]
  exact dvd_mul_right _ _

lemma cell_det (hc : c ≠ 0) (u : UnitAt c) (j k : ℤ) :
    c ∣ 1 - (den u⁻¹ + c*(-k)) * (den u + c*j) := by
  rw [← cast_diff]
  simp only [Int.cast_one,Int.cast_mul,Int.cast_add,Int.cast_neg]
  have h := cast_lift hc u⁻¹ (-k)
  have h' := cast_lift hc u j
  push_cast at h h'
  rw [h,h',Units.inv_mul]

def makeFrame (a d : ℤ) (h : c ∣ 1 - a*d) : Frame :=
  frameOf a ((1-a*d)/c) (-c) d (by
    have hh := Int.ediv_mul_cancel h
    linarith)

def cell (hc : c ≠ 0) (u : UnitAt c) (j k : ℤ) : Frame :=
  makeFrame _ _ (cell_det hc u j k)

lemma cell_level (hc : c ≠ 0) (u : UnitAt c) (j k : ℤ) :
    levelOf (cell hc u j k) = c := neg_neg c

def makeCell (hc : c ≠ 0) (v : UnitAt c × ℤ × ℤ) : Fibre c :=
  ⟨cell hc v.1 v.2.1 v.2.2,cell_level hc _ _ _⟩

lemma cell_inj (hc : c ≠ 0) : Function.Injective (makeCell hc) := by
  rintro ⟨u,j,k⟩ ⟨v,m,n⟩ h
  have e₁ : den u + c*j = den v + c*m := congrArg (fun x : Fibre c => x.val 1 1) h
  have e₂ : den u⁻¹ + c*(-k) = den v⁻¹ + c*(-n) := congrArg (fun x : Fibre c => x.val 0 0) h
  have huv : u = v := Units.ext (by rw [← cast_lift hc u j, e₁, cast_lift hc])
  subst v
  have hj : j=m := mul_left_cancel₀ hc (add_left_cancel e₁)
  have hk : k=n := neg_injective (mul_left_cancel₀ hc (add_left_cancel e₂))
  rw [hj,hk]


lemma frame_ext {A B : Frame} (ha : A 0 0 = B 0 0) (hc : A 1 0 = B 1 0)
    (hd : A 1 1 = B 1 1) (hne : A 1 0 ≠ 0) : A = B := by
  have hb : A 0 1 = B 0 1 := by
    apply mul_right_cancel₀ hne
    have ht := det_frame B
    rw [← ha,← hc,← hd] at ht
    linarith [det_frame A]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha,hb,hc,hd]

lemma cell_surj (hc : c ≠ 0) : Function.Surjective (makeCell hc) := by
  rintro ⟨A,hA⟩
  have he₀ : A 1 0 = -c := neg_eq_iff_eq_neg.mp hA
  have h : (A 0 0:ZMod c.natAbs) * (A 1 1) = 1 := by
    rw [← Int.cast_mul, ← Int.cast_one (R := ZMod c.natAbs),cast_diff]
    have ht := det_frame A
    rw [he₀] at ht
    exact ⟨-A 0 1,by linarith⟩
  let u : UnitAt c := ⟨A 1 1,A 0 0,(mul_comm _ _).trans h,h⟩
  have h₁ : c ∣ A 1 1 - den u := (cast_diff _ _ _).mp (cast_den hc u).symm
  have h₂ : c ∣ A 0 0 - den u⁻¹ := (cast_diff _ _ _).mp (cast_den hc u⁻¹).symm
  obtain ⟨j,hj⟩ := h₁
  obtain ⟨k,hk⟩ := h₂
  refine ⟨(u,j,-k),Subtype.ext (frame_ext ?_ ?_ ?_ ?_)⟩
  · change den u⁻¹ + c* - -k = _
    linarith
  · exact he₀.symm
  · change den u + c*j = _
    linarith
  · exact neg_ne_zero.mpr hc

def cellEquiv (hc : c ≠ 0) : UnitAt c × ℤ × ℤ ≃ Fibre c :=
  Equiv.ofBijective _ ⟨cell_inj hc,cell_surj hc⟩

def flipAt (c : ℤ) (hc : c ≠ 0) : Node :=
  SpecialLinearGroup.mk !![0,(c:ℝ)⁻¹;-(c:ℝ),0] (by
    have h : (c:ℝ) ≠ 0 := by exact_mod_cast hc
    simp [Matrix.det_fin_two,h])

def fracAt (u : UnitAt c) : ℝ := (den u:ℝ)/c

lemma cell_factor (hc : c ≠ 0) (u : UnitAt c) (j k : ℤ) :
    embed (cell hc u j k) * move (j + fracAt u) =
      move (k - fracAt u⁻¹) * flipAt c hc := by
  let A := cell hc u j k
  have h₀ : A 0 0 = den u⁻¹ + c*(-k) := rfl
  have h₁ : A 1 0 = -c := rfl
  have h₂ : A 1 1 = den u + c*j := rfl
  have h : (c:ℝ) ≠ 0 := by exact_mod_cast hc
  have ht : ((den u⁻¹:ℝ) + c*(-k)) * (den u + (c:ℝ)*j) - (A 0 1:ℝ) * (-c) = 1 := by
    have hd := det_frame A
    rw [h₀,h₁,h₂] at hd
    exact_mod_cast hd
  change embed A * _ = _
  apply Subtype.ext
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, move, flipAt, fracAt, h₀,h₁,h₂] <;>
    field_simp <;> linarith


end
end AdjacentPair.Projective

end FileOrbitCell

section FileOrbitUnfold

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory

variable {p q : ℕ} {c : ℤ} {f g : Signal}

def pairing (q : ℕ) (f g : Signal) := ∫ x, f x * fold q (fun y => star (g y)) x

lemma fold_star (q : ℕ) (g : Signal) (x : Space) :
    fold q (fun y => star (g y)) x = star (fold q g x) := by
  rw [fold,fold,tsum_star]
  apply tsum_congr
  intro A
  unfold foldTerm
  split <;> simp

lemma form_eq_re (q : ℕ) (hf : Seed f) (hg : Seed g) :
    form (tag q) f g = (pairing q f g).re := by
  rw [tag_form,pairing]
  simp only [fold_star]
  exact integral_re (hf.mul_mild (hg.fold_mild q).conj).integrable

def meet (f g : Signal) (A : Frame) (x : Space) := f x * star (g (act (embed A) x))

def entry (f g : Signal) (A : Frame) := ∫ x, meet f g A x

def groupSum (c : ℤ) (f g : Signal) := ∑' A : Fibre c, entry f g A.val

lemma meet_seed (hf : Seed f) (hg : Seed g) (A : Frame) :
    Seed (meet f g A) := hf.mul (hg.pull _).conj

lemma finite_meet (hf : Seed f) (hg : Seed g) :
    (Function.support (meet f g)).Finite := by
  obtain ⟨B,hb,ht⟩ := hf.box
  obtain ⟨T,hu⟩ := hg.overlap B (zero_le_one.trans hb)
  apply T.finite_toSet.subset
  intro A hA
  by_contra ha
  apply hA
  funext x
  by_cases hx : f x = 0
  · simp [meet,hx]
  have hz := not_ne_iff.mp (mt (hu x (ht x hx).2.1 A) ha)
  simp [meet,hz]

lemma entry_summable (hf : Seed f) (hg : Seed g) : Summable (entry f g) := by
  apply summable_of_hasFiniteSupport
  apply (finite_meet hf hg).subset
  intro A hA h
  exact hA (by simp [entry,show meet f g A = 0 from h])

lemma pairing_equation (hf : Seed f) (hg : Seed g) (q : ℕ) :
    pairing q f g = ∑' c : ℤ, if (q:ℤ) ∣ c then groupSum c f g else 0 := by
  let F (A : Frame) := if (q:ℤ) ∣ levelOf A then entry f g A else 0
  have hs : Summable F := by
    refine ((entry_summable hf hg).indicator {A | (q:ℤ) ∣ levelOf A}).congr ?_
    intro A
    by_cases h : (q:ℤ) ∣ levelOf A <;> simp [F,Set.indicator,h]
  have he : pairing q f g = ∑' A, F A := by
    rw [pairing,hf.expand hg.conj]
    apply tsum_congr
    intro A
    by_cases h : (q:ℤ) ∣ A 1 0
    · simp [F,entry,meet,levelOf,foldTerm,h]
    simp [F,levelOf,foldTerm,h]
  rw [he, ← (hs.hasSum.tsum_fiberwise levelOf).tsum_eq]
  apply tsum_congr
  intro c
  change (∑' A : Fibre c, F A.val) = _
  have hh (A : Fibre c) : levelOf A.val = c := A.property
  by_cases h : (q:ℤ) ∣ c <;> simp [F,hh,h,groupSum]


def sheet (hc : c ≠ 0) (u : UnitAt c) (f g : Signal) (jk : ℤ × ℤ) (x : Space) : ℂ :=
  meet f g (cell hc u jk.1 jk.2) (act (move (jk.1 + fracAt u)) x)

lemma finite_sheet (hc : c ≠ 0) (u : UnitAt c) (hf : Seed f) (hg : Seed g) :
    (Function.support (sheet hc u f g)).Finite := by
  let t : ℤ × ℤ → Frame := fun z => cell hc u z.1 z.2
  have hi : Function.Injective t := by
    intro a b h
    have he : makeCell hc (u,a) = makeCell hc (u,b) := Subtype.ext h
    exact congrArg Prod.snd (cell_inj hc he)
  apply ((finite_meet hf hg).preimage hi.injOn).subset
  intro a h h'
  have hz : meet f g (cell hc u a.1 a.2) = 0 := h'
  exact h (by funext x; simp [sheet,hz])

def panel (hc : c ≠ 0) (u : UnitAt c) (f g : Signal) (x : Space) :=
  period f (act (move (fracAt u)) x) *
    star (period g (act (move (-fracAt u⁻¹)) (act (flipAt c hc) x)))

lemma sheet_panel (hc : c ≠ 0) (u : UnitAt c) (hf : Seed f) (hg : Seed g) (x : Space) :
    panel hc u f g x = ∑' z, sheet hc u f g z x := by
  have ht : Summable (fun z => sheet hc u f g z x) := by
    apply summable_of_hasFiniteSupport
    apply (finite_sheet hc u hf hg).subset
    intro z h h'
    exact h (congrFun (show sheet hc u f g z = 0 from h') x)
  rw [ht.tsum_prod,panel,period,periodAt,periodAt,← tsum_mul_right]
  apply tsum_congr
  intro j
  rw [tsum_star,← tsum_mul_left]
  apply tsum_congr
  intro k
  simp only [sheet,meet,mul_one, ← act_mul, cell_factor, ← move_add,sub_eq_add_neg,← mul_assoc]

lemma integral_panel (hc : c ≠ 0) (u : UnitAt c) (hf : Seed f) (hg : Seed g) :
    Seed (panel hc u f g) ∧
    (∫ x, panel hc u f g x) =
      ∑' z : ℤ × ℤ, entry f g (cell hc u z.1 z.2) := by
  let T := (finite_sheet hc u hf hg).toFinset
  have ht (z : ℤ × ℤ) (hz : z ∉ T) : sheet hc u f g z = 0 :=
    not_ne_iff.mp (mt (Set.Finite.mem_toFinset (a := z) (finite_sheet hc u hf hg)).mpr hz)
  have hseed (z) : Seed (sheet hc u f g z) :=
    (meet_seed hf hg _).pull _
  have hpanel : panel hc u f g = ∑ z ∈ T, sheet hc u f g z := by
    funext x
    rw [sheet_panel hc u hf hg,Finset.sum_apply]
    exact tsum_eq_sum (fun z hz => congrFun (ht z hz) x)
  have he (z : ℤ × ℤ) : (∫ x, sheet hc u f g z x) = entry f g (cell hc u z.1 z.2) :=
    integral_act (move (z.1+fracAt u)) _
  rw [hpanel]
  refine ⟨seed_sum T (fun z _ => hseed z),?_⟩
  simp only [Finset.sum_apply]
  rw [integral_finsetSum T (fun z _ => (hseed z).integrable)]
  simp_rw [← he]
  exact (tsum_eq_sum (s := T) (fun z hz => by simp [ht z hz])).symm

theorem group_eq [NeZero c.natAbs] (hc : c ≠ 0) (hf : Seed f) (hg : Seed g) :
    groupSum c f g = ∑ u : UnitAt c, ∫ x, panel hc u f g x := by
  let r := fun z => (cellEquiv hc z).val
  have ht := (entry_summable hf hg).comp_injective
    (show Function.Injective r from Subtype.val_injective.comp (cellEquiv hc).injective)
  unfold groupSum
  rw [← Equiv.tsum_eq (cellEquiv hc)]
  apply ht.tsum_prod.trans
  rw [tsum_fintype]
  exact sum_congr rfl fun u _ => (integral_panel hc u hf hg).2.symm

def Narrow (f : Signal) := ∀ x, f x ≠ 0 → Strip x

lemma group_zero (hf : Narrow f) (hg : Narrow g) :
    groupSum 0 f g = ∫ x, f x * star (g x) := by
  let I : Fibre 0 := ⟨1,by simp [levelOf]⟩
  rw [groupSum,tsum_eq_single I]
  · simp [I,entry,meet]
  intro A ha
  have h : meet f g A.val = 0 := by
    funext x
    by_cases hx : f x = 0
    · simp [meet,hx]
    by_cases hy : g (act (embed A.val) x) = 0
    · simp [meet,hy]
    exact (ha (Subtype.ext (strip_faithful (hf _ hx) (hg _ hy)
      (neg_eq_zero.mp A.property)))).elim
  simp [entry,h]

end
end AdjacentPair.Projective

end FileOrbitUnfold

section FileOrbitTone

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open scoped Real
open MeasureTheory

def wave (t : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * t)

lemma wave_fourier (n : ℤ) (t : ℝ) :
    wave (n*t) = fourier n (t : AddCircle (1:ℝ)) := by
  rw [fourier_coe_apply, wave]
  push_cast
  congr 1
  ring

@[simp] lemma wave_zero : wave 0 = 1 := by simp [wave]
lemma wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  rw [wave,wave,wave,Complex.ofReal_add,mul_add,Complex.exp_add]

@[simp] lemma wave_star (x : ℝ) : star (wave x) = wave (-x) := by
  rw [wave,wave,Complex.star_def,← Complex.exp_conj]
  push_cast
  simp [map_ofNat]

@[simp] lemma wave_norm (t : ℝ) : ‖wave t‖ = 1 := by
  have he := wave_fourier 1 t
  rw [Int.cast_one,one_mul] at he
  rw [he,fourier_apply,Circle.norm_coe]

lemma wave_continuous : Continuous wave := by unfold wave; fun_prop

lemma wave_residue (q : ℕ) [NeZero q] (a : ℤ) :
    wave (a/(q:ℝ)) = ZMod.stdAddChar (a : ZMod q) := by
  rw [wave,ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

@[simp] lemma wave_int (n : ℤ) : wave n = 1 := by
  simpa [show (n:ZMod 1) = 0 from Subsingleton.elim _ _, AddChar.map_zero_eq_one] using wave_residue 1 n

def Tone (n : ℤ) (f : Signal) :=
  ∀ t x, period f (act (move t) x) = wave (n*t) * period f x

variable {p q : ℕ} {m n c : ℤ} {f g : Signal}

lemma Tone.rising (h : Tone n f) (hf : Seed f) (p : ℕ) [NeZero p] (k : ℕ) :
    Tone (n*(p^k:ℕ)) (rising p f k) := by
  intro t x
  rw [period_rising p hf, pull, pull, ← act_mul, stretch_move,act_mul,h]
  push_cast
  rw [mul_assoc]

lemma Tone.hecke (h : Tone n f) (hf : Seed f) [NeZero p] (hc : Clean p f) :
    Tone (n*(p:ℤ)) (hecke p f) := by
  intro t x
  rw [period_hecke p hf hc,pull,pull, ← act_mul,stretch_move,act_mul,h]
  push_cast
  rw [mul_assoc]


lemma Tone.clean [NeZero p] (h : Tone n f) (hf : Seed f) (hn : ¬(p:ℤ) ∣ n) :
    Clean p f := by
  have hne : -(n:ZMod p) ≠ 0 := by
    rw [Ne,neg_eq_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hn
  have hz : (∑ j : ZMod p, ZMod.stdAddChar (-(n:ZMod p)*j)) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hne)
  have he (j : ZMod p) : wave (n*(-(j.val:ℝ)/p)) = ZMod.stdAddChar (-(n:ZMod p)*j) := by
    rw [show (n:ℝ)*(-(j.val:ℝ)/p) = (↑(-n*j.val:ℤ):ℝ) / p by push_cast; ring,
      wave_residue]
    simp
  funext x
  rw [clean_period p hf]
  simp only [h _ _,he, ← sum_mul,hz,zero_mul,Pi.zero_apply]

def kl (q : ℕ) (m n : ℤ) : ℂ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    ∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((m:ZMod q)*(u:ZMod q) + (n:ZMod q)*(↑u⁻¹:ZMod q))

lemma kl_units (q : ℕ) [NeZero q] (m n : ℤ) : kl q m n =
    ∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((m:ZMod q)*(u:ZMod q) + (n:ZMod q)*(↑u⁻¹:ZMod q)) := by
  rw [kl,dite_eq_right (NeZero.ne q)]

def arch (hc : c ≠ 0) (f g : Signal) (x : Space) :=
  period f x * star (period g (act (flipAt c hc) x))

lemma panel_tone (hc : c ≠ 0) (u : UnitAt c) (hm : Tone m f) (hn : Tone n g)
    (x : Space) : panel hc u f g x =
      wave (m*fracAt u + n*fracAt u⁻¹) * arch hc f g x := by
  rw [panel,hm,hn,star_mul,wave_star,mul_neg,neg_neg,wave_add,arch]
  ring

lemma panel_phase [NeZero c.natAbs] (hc : c ≠ 0) (u : UnitAt c) (m n : ℤ) :
    wave (m*fracAt u + n*fracAt u⁻¹) = ZMod.stdAddChar
      ((↑(c.sign*m : ℤ) : ZMod c.natAbs)*(u:ZMod c.natAbs) +
       (↑(c.sign*n : ℤ) : ZMod c.natAbs)*(↑u⁻¹:ZMod c.natAbs)) := by
  have hc' : (c:ℝ) ≠ 0 := by exact_mod_cast hc
  have ha : (c.natAbs:ℝ) ≠ 0 := by exact_mod_cast (show c.natAbs ≠ 0 by omega)
  have he : (c.natAbs:ℝ) = (c:ℝ)*c.sign := by
    rw [← Int.cast_mul, Int.mul_sign_self, Int.cast_natCast]
  have ht : m*fracAt u + n*fracAt u⁻¹ =
      (↑((c.sign*m)*den u+(c.sign*n)*den u⁻¹ : ℤ):ℝ)/c.natAbs := by
    unfold fracAt
    push_cast
    field_simp
    rw [he]
    ring
  rw [ht,wave_residue]
  simp [cast_den hc]

theorem group_tone (hc : c ≠ 0) (hf : Seed f) (hg : Seed g) (hm : Tone m f)
    (hn : Tone n g) :
    groupSum c f g =
      kl c.natAbs (c.sign*m) (c.sign*n) * ∫ x, arch hc f g x := by
  have : NeZero c.natAbs := ⟨by omega⟩
  rw [group_eq hc hf hg,kl_units,sum_mul]
  exact sum_congr rfl fun u _ => by
    simp_rw [panel_tone hc u hm hn,panel_phase hc,integral_const_mul]

lemma arch_seed (hc : c ≠ 0) (hf : Seed f) (hg : Seed g) (hm : Tone m f)
    (hn : Tone n g) : Seed (arch hc f g) := by
  let a : ℂ := wave (m*fracAt (c := c) 1 + n*fracAt (c := c) 1⁻¹)
  have ha : a ≠ 0 := norm_ne_zero_iff.mp (by simp [a])
  have hh : (a⁻¹ • panel hc 1 f g) = arch hc f g := by
    funext x
    rw [Pi.smul_apply,smul_eq_mul,panel_tone hc 1 hm hn]
    exact inv_mul_cancel_left₀ ha _
  rw [← hh]
  exact (integral_panel hc _ hf hg).1.smul _

end
end AdjacentPair.Projective

end FileOrbitTone

section FileOrbitVolume

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def points (a b : ℝ) : Col := ![a,b]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma integral_col {g : Col → E} (hg : Integrable g) :
    (∫ y, g y) = ∫ a : ℝ, ∫ b : ℝ, g (points a b) := by
  have h := (volume_preserving_finTwoArrow ℝ).symm
  rw [← h.integral_comp' g]
  exact integral_prod _ (h.integrable_comp_of_integrable hg)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma integral_col' {g : Col → E} (hg : Integrable g) :
    (∫ y, g y) = ∫ b : ℝ, ∫ a : ℝ, g (points a b) := by
  have h := (volume_preserving_finTwoArrow ℝ).symm
  rw [← h.integral_comp' g]
  exact integral_prod_symm _ (h.integrable_comp_of_integrable hg)

omit [NormedSpace ℝ E] in
lemma Seed.inner {f : Space → E} (hf : Seed f) (x : Col) :
    Integrable (fun y => f (x,y)) := by
  obtain ⟨B,hb,ht⟩ := hf.box
  let u : Col := fun _ => B
  have hm : Measurable (fun y => f (x,y)) := hf.meas.comp (measurable_const.prodMk measurable_id)
  have hv (y : Col) : ‖f (x,y)‖ ≤ B := by
    by_cases h : f (x,y) = 0
    · rw [h,norm_zero]; linarith
    exact (ht _ h).2.2
  have hs : Function.support (fun y => f (x,y)) ⊆ Set.Icc (-u) u := by
    intro y hy
    exact ⟨fun i => (abs_le.mp ((ht _ hy).2.1 i).2).1,
      fun i => (abs_le.mp ((ht _ hy).2.1 i).2).2⟩
  exact (integrableOn_iff_integrable_of_support_subset hs).mp
    (Measure.integrableOn_of_bounded isCompact_Icc.measure_lt_top.ne
      hm.aestronglyMeasurable (Eventually.of_forall hv))

lemma Seed.coordinates {f : Space → E} (hf : Seed f) :
    (∫ x, f x) = ∫ a : ℝ, ∫ b : ℝ, ∫ d : ℝ, ∫ c : ℝ, f (points a b,points c d) := by
  rw [show (volume : Measure Space) = (volume : Measure Col).prod volume from rfl,
    integral_prod _ hf.integrable,
    integral_col hf.integrable.integral_prod_left]
  simp_rw [fun x => integral_col' (hf.inner x)]


omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma centered {F : ℝ → E} (a : ℝ) {r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (h : ∀ x, F x ≠ 0 → |x-a| ≤ r ∧ ‖F x‖ ≤ M) :
    ‖∫ x, F x‖ ≤ M * (2*r) := by
  let s := Set.Icc (a-r) (a+r)
  have hs (x : ℝ) (hx : F x ≠ 0) : x ∈ s := by
    obtain ⟨hl,hu⟩ := abs_le.mp (h x hx).1
    exact ⟨by linarith,by linarith⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => not_ne_iff.mp (mt (hs x) hx))]
  have he : volume.real s = 2*r := by
    unfold s
    rw [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [← he]
  apply norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
  intro x _
  by_cases hx : F x = 0
  · rwa [hx,norm_zero]
  exact (h x hx).2

lemma Seed.envelope {f : Space → E} (hf : Seed f)
    {A B C D M : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hM : 0 ≤ M)
    (h : ∀ x, f x ≠ 0 → |x.1 0| ≤ A ∧ |x.1 1| ≤ B ∧
      |x.2 0 - x.1 0 * x.2 1 / x.1 1| ≤ C ∧ |x.2 1| ≤ D ∧ ‖f x‖ ≤ M) :
    ‖∫ x, f x‖ ≤ M * (2*C) * (2*D) * (2*B) * (2*A) := by
  rw [hf.coordinates]
  apply centered 0 ha (by positivity)
  intro a ha'
  rw [sub_zero]
  constructor
  · obtain ⟨b,hb'⟩ := exists_ne_zero_of_integral_ne_zero ha'
    obtain ⟨d,hd'⟩ := exists_ne_zero_of_integral_ne_zero hb'
    obtain ⟨c,hc'⟩ := exists_ne_zero_of_integral_ne_zero hd'
    exact (h _ hc').1
  apply centered 0 hb (by positivity)
  intro b hb'
  rw [sub_zero]
  constructor
  · obtain ⟨d,hd'⟩ := exists_ne_zero_of_integral_ne_zero hb'
    obtain ⟨c,hc'⟩ := exists_ne_zero_of_integral_ne_zero hd'
    exact (h _ hc').2.1
  apply centered 0 hd (by positivity)
  intro d hd'
  rw [sub_zero]
  constructor
  · obtain ⟨c,hc'⟩ := exists_ne_zero_of_integral_ne_zero hd'
    exact (h _ hc').2.2.2.1
  apply centered (a*d/b) hc hM
  intro c hc'
  exact ⟨(h _ hc').2.2.1,(h _ hc').2.2.2.2⟩

end
end AdjacentPair.Projective

end FileOrbitVolume

section FileOrbitRange

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory

variable {r s B M N : ℝ} {p q : ℕ} {m n c : ℤ} {f g : Signal}

structure Shell (f : Signal) (r B M : ℝ) : Prop where
  scale : 0 < r
  width : 1 ≤ B
  amp : 0 ≤ M
  bound : ∀ x, period f x ≠ 0 →
    1 ≤ area x ∧ area x ≤ B ∧ r/B ≤ x.1 1 ∧ x.1 1 ≤ r*B ∧
      |x.2 1| ≤ r*B ∧ ‖period f x‖ ≤ M

lemma Shell.mono (h : Shell f r B M) {C : ℝ} (hbc : B ≤ C) : Shell f r C M := by
  have hb := zero_lt_one.trans_le h.width
  have hr := h.scale
  refine ⟨hr,h.width.trans hbc,h.amp,?_⟩
  intro x hx
  obtain ⟨hh,hu,hl,hv,hw,ht⟩ := h.bound x hx
  have h' := mul_le_mul_of_nonneg_left hbc hr.le
  exact ⟨hh,hu.trans hbc,(by gcongr : r/C ≤ r/B).trans hl, hv.trans h',hw.trans h',ht⟩

lemma stretch_bottom (p : ℕ) [NeZero p] (x : Space) :
    (act (stretch p) x).1 1 = x.1 1 / Real.sqrt p ∧
    (act (stretch p) x).2 1 = x.2 1 / Real.sqrt p := by
  have hm := stretch_mark p
  have hp := hm.pos
  have hs : 0 < Real.sqrt p := by positivity
  constructor <;> rw [eq_div_iff hs.ne',mul_comm] <;>
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_add,
      ← mul_assoc (Real.sqrt p),hm.ac,hm.ad]

lemma Shell.dilate (h : Shell f r B M) (p : ℕ) [NeZero p]
    (he : period g = pull (stretch p) (period f)) : Shell g (r*Real.sqrt p) B M := by
  have hp := NeZero.ne p
  have hs : 0 < Real.sqrt p := by positivity
  refine ⟨mul_pos h.scale hs,h.width,h.amp,?_⟩
  intro x hx
  rw [he,pull] at hx ⊢
  obtain ⟨hh,hu,hl,hv,hw,ht⟩ := h.bound _ hx
  rw [area_act] at hh hu
  rw [(stretch_bottom p x).1] at hl hv
  rw [(stretch_bottom p x).2,abs_div,abs_of_pos hs] at hw
  rw [mul_div_right_comm,mul_right_comm r]
  exact ⟨hh,hu,(le_div_iff₀ hs).mp hl,(div_le_iff₀ hs).mp hv,(div_le_iff₀ hs).mp hw,ht⟩

lemma flip_bottom (hc : c ≠ 0) (x : Space) :
    (act (flipAt c hc) x).1 1 = -(c:ℝ)*x.1 0 ∧
    (act (flipAt c hc) x).2 1 = -(c:ℝ)*x.2 0 := by
  simp [flipAt,Matrix.mulVec,dotProduct,Fin.sum_univ_two]


lemma Shell.limits (h : Shell f r B M) {x : Space} (hx : period f x ≠ 0) :
    1 ≤ area x ∧ |x.1 1| ≤ r*B ∧ |x.2 1| ≤ r*B ∧
      |x.2 0 - x.1 0 * x.2 1 / x.1 1| ≤ B^2/r ∧ ‖period f x‖ ≤ M := by
  obtain ⟨ha,hb,hl,hu,hd,ht⟩ := h.bound x hx
  have hr := h.scale
  have hB := zero_lt_one.trans_le h.width
  have hi : 0 < x.1 1 := lt_of_lt_of_le (by positivity) hl
  refine ⟨ha,by rwa [abs_of_pos hi],hd,?_,ht⟩
  rw [abs_sub_comm, div_sub' hi.ne']
  have he : x.1 0 * x.2 1 - x.1 1 * x.2 0 = area x := by unfold area; ring
  rw [he,abs_div,abs_of_pos hi,abs_of_pos (zero_lt_one.trans_le ha)]
  apply (show area x / x.1 1 ≤ B / (r/B) by gcongr).trans
  exact le_of_eq (by field_simp)

lemma arch_ne {hc : c ≠ 0} {x : Space} (h : arch hc f g x ≠ 0) :
    period f x ≠ 0 ∧ period g (act (flipAt c hc) x) ≠ 0 := by
  simpa [arch] using h

lemma Shell.modulus (h : Shell f r B M) (k : Shell g s B N)
    {hc : c ≠ 0} {x : Space} (hx : arch hc f g x ≠ 0) :
    |(c:ℝ)| ≤ 2*B^2*r*s := by
  obtain ⟨hx₁,hx₂⟩ := arch_ne hx
  obtain ⟨ha,hu,hv,-⟩ := h.limits hx₁
  obtain ⟨-,hw,hz,-⟩ := k.limits hx₂
  have he : (c:ℝ)*area x =
      x.1 1 * (act (flipAt c hc) x).2 1 - x.2 1 * (act (flipAt c hc) x).1 1 := by
    rw [(flip_bottom hc x).1,(flip_bottom hc x).2,area]
    ring
  calc
    |(c:ℝ)| ≤ |(c:ℝ)*area x| := by
      rw [abs_mul,abs_of_pos (zero_lt_one.trans_le ha)]
      exact le_mul_of_one_le_right (abs_nonneg _) ha
    _ ≤ _ := by
      rw [he]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul]
      apply (add_le_add (mul_le_mul hu hz (abs_nonneg _) ((abs_nonneg _).trans hu))
        (mul_le_mul hv hw (abs_nonneg _) ((abs_nonneg _).trans hv))).trans
      exact le_of_eq (by ring)


lemma Shell.arch_bound (h : Shell f r B M) (k : Shell g s B N)
    (hc : c ≠ 0) (ha : Seed (arch hc f g)) :
    ‖∫ x, arch hc f g x‖ ≤ (16 * B^5 * M * N * r * s) / |(c:ℝ)| := by
  have hr := h.scale
  have hs := k.scale
  have hB := zero_lt_one.trans_le h.width
  have hC : 0 < |(c:ℝ)| := abs_pos.mpr (by exact_mod_cast hc)
  have ht (x) (hx : arch hc f g x ≠ 0) :
      |x.1 0| ≤ s*B/|(c:ℝ)| ∧ |x.1 1| ≤ r*B ∧
      |x.2 0 - x.1 0 * x.2 1 / x.1 1| ≤ B^2/r ∧ |x.2 1| ≤ r*B ∧
      ‖arch hc f g x‖ ≤ M*N := by
    obtain ⟨hx₁,hx₂⟩ := arch_ne hx
    obtain ⟨-,hu,hv,hd,ht⟩ := h.limits hx₁
    obtain ⟨-,hw,-,-,hz⟩ := k.limits hx₂
    rw [(flip_bottom hc x).1,abs_mul,abs_neg,mul_comm] at hw
    refine ⟨(le_div_iff₀ hC).mpr hw,hu,hd,hv,?_⟩
    rw [arch,norm_mul,norm_star]
    exact mul_le_mul ht hz (norm_nonneg _) h.amp
  apply (ha.envelope (by positivity) (by positivity) (by positivity)
    (by positivity) (mul_nonneg h.amp k.amp) ht).trans
  exact le_of_eq (by field_simp; ring)

lemma Shell.zero_high (h : Shell f r B M) (k : Shell g s B N)
    (hf : Seed f) (hg : Seed g) (hm : Tone m f) (hn : Tone n g)
    (hlarge : 2*B^2*r*s < |(c:ℝ)|) : groupSum c f g = 0 := by
  have hr := h.scale
  have hs := k.scale
  have hc : c ≠ 0 := by
    intro he
    rw [he, Int.cast_zero,abs_zero] at hlarge
    exact hlarge.not_ge (by positivity)
  have he : arch hc f g = 0 := by
    funext x
    exact not_ne_iff.mp fun hx => hlarge.not_ge (h.modulus k hx)
  simp [group_tone hc hf hg hm hn,he]

end
end AdjacentPair.Projective

end FileOrbitRange

section FileOrbitDiagonal

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory

variable {f g : Signal} {B M N r s : ℝ}

def reflect : Frame := frameOf (-1) 0 0 (-1) (by norm_num)

@[simp] lemma reflect_lower : lower 0 reflect := dvd_zero _

def atZero (v : Bool × ℤ) : GroupAt 0 :=
  ⟨shift v.2 * (if v.1 then reflect else 1),
    lower_mul (move_lower _ _) (by split; exact reflect_lower; exact lower_one _)⟩

lemma zero_inj : Function.Injective atZero := by
  rintro ⟨b,j⟩ ⟨b',k⟩ h
  have h₀ := congrArg (fun A : GroupAt 0 => A.val 0 0) h
  have h₁ := congrArg (fun A : GroupAt 0 => A.val 0 1) h
  cases b <;> cases b' <;>
    simp [atZero,shift,reflect,frameOf,Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁ ⊢
  all_goals assumption

lemma zero_surj : Function.Surjective atZero := by
  rintro ⟨A,hA⟩
  have hc : A 1 0 = 0 := by simpa [lower] using hA
  have hd := det_frame A
  rw [hc,mul_zero,sub_zero] at hd
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hd with h|h
  · have he : A 1 1 = 1 := by simpa [h] using hd
    refine ⟨(false,A 0 1),Subtype.ext (Subtype.ext ?_)⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [atZero,shift,frameOf,h,hc,he]
  · have he : A 1 1 = -1 := by simpa [h,neg_eq_iff_eq_neg] using hd
    refine ⟨(true,-A 0 1),Subtype.ext (Subtype.ext ?_)⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [atZero,shift,reflect,frameOf,Matrix.mul_apply,Fin.sum_univ_two,h,hc,he]

lemma period_zero (hg : Seed g) (x : Space) :
    fold 0 g x = period g x + period g (act (embed reflect) x) := by
  let e := Equiv.ofBijective _ (show Function.Bijective atZero from ⟨zero_inj,zero_surj⟩)
  let r := fun z => (e z).val
  have ht : Summable (fun z => g (act (embed (r z)) x)) := by
    have hi : Function.Injective r := Subtype.val_injective.comp e.injective
    simpa only [Function.comp_def,foldTerm,Nat.cast_one,one_dvd,ite_true]
      using (hg.fold_summable 1 x).comp_injective hi
  rw [fold_group, ← Equiv.tsum_eq e]
  apply ht.tsum_prod.trans
  rw [tsum_fintype,Fintype.sum_bool,add_comm]
  simp only [r,e,Equiv.ofBijective_apply,atZero,Bool.false_eq_true,ite_false,ite_true,
    mul_one,map_mul,shift_eq,act_mul,period,periodAt]

lemma Shell.period_bound (h : Shell f r B M) (x : Space) : ‖period f x‖ ≤ M := by
  by_cases hx : period f x = 0
  · rw [hx,norm_zero]
    exact h.amp
  exact (h.bound x hx).2.2.2.2.2

lemma Shell.zero_bound (h : Shell g s B N) (hf : Seed f) (hg : Seed g) :
    ‖groupSum 0 f g‖ ≤ (∫ x, ‖f x‖) * (2*N) := by
  have he : pairing 0 f g = groupSum 0 f g := by
    rw [pairing_equation hf hg,tsum_eq_single 0]
    · simp
    intro c hc
    simp [hc]
  rw [← he,pairing,← integral_mul_const]
  apply norm_integral_le_of_norm_le (hf.norm.integrable.mul_const (2*N))
  apply Eventually.of_forall
  intro x
  rw [norm_mul,fold_star,norm_star,period_zero hg,two_mul]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (h.period_bound _) (h.period_bound _))) (norm_nonneg _)


end
end AdjacentPair.Projective

end FileOrbitDiagonal
