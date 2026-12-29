import Mathlib

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv:2612.0205v1, Theorem 39.14(3), pp. 2227 and 2229–2231.

   The fibre is treated by the two unit charts, induction by two and
   the height bound on the coefficient equations. For returning paths,
   a Stop records the ordinary determinant-one frame, the local
   infinitesimal term, the time and the stationary weight. Distances
   are measured in pairs of ordinary tree edges. The third-leg bounds
   use the perimeter of a closed walk through three vertices. A maximal
   entry of the relative frame reads the diagonal coefficient along
   the two-endpoint segment. The upper bound uses the two opposite
   rays, rounding their depths down for the parity correction.

   The pole-frame and height lemmas reuse our local work on part (2).
   This file only imports Mathlib. -/

namespace RibbonProof

private lemma integralDim {R S : Type} [CommRing R] [Nontrivial R] [CommRing S] [IsDomain S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
    intro P Q h
    exact (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp
      (Ideal.IsIntegral.under_lt_under (R := R) ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr h))
  · change Order.krullDim (PrimeSpectrum R) ≤ Order.krullDim (PrimeSpectrum S)
    rw [Order.krullDim_eq_iSup_length,Order.krullDim_eq_iSup_length]
    apply WithBot.coe_le_coe.mpr
    apply iSup_le
    intro l
    have hker : RingHom.ker (algebraMap R S) ≤ l.head.asIdeal := by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
      exact bot_le
    obtain ⟨P,hP,h⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain l.head.asIdeal hker
    have lo : P.LiesOver l.head.asIdeal := ⟨h.symm⟩
    obtain ⟨L,eq,_⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    exact le_iSup_of_le L (by rw [eq])

private lemma chartDimUpper {k T S : Type} [Field k] [Fintype T] [CommRing S] [IsDomain S]
    [Algebra k S] [Algebra.FiniteType k S] (F : S →ₐ[k] MvPolynomial T k)
    (hi : Function.Injective F) : ringKrullDim S ≤ (Fintype.card T : WithBot ENat) := by
  obtain ⟨n,g,hg,hint⟩ := exists_integral_inj_algHom_of_fg k S
  have h := trdeg_le_of_injective (F.comp g) (hi.comp hg)
  rw [MvPolynomial.trdeg_of_isDomain,MvPolynomial.trdeg_of_isDomain,Cardinal.mk_fin,
    Cardinal.mk_fintype] at h
  have hn : n ≤ Fintype.card T := by simpa using h
  let _ : Algebra (MvPolynomial (Fin n) k) S := g.toRingHom.toAlgebra
  have _ : Algebra.IsIntegral (MvPolynomial (Fin n) k) S := ⟨hint⟩
  rw [integralDim (R := MvPolynomial (Fin n) k) (S := S) hg,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add,Nat.card_fin]
  exact_mod_cast hn
end RibbonProof

namespace RibbonProof
open MvPolynomial
variable {k T : Type} [Field k] [Fintype T]
private lemma evalHeight (z : T → k) :
    (Fintype.card T : ℕ) ≤ (RingHom.ker (eval z)).height := by
  classical
  let F (s : Finset T) : MvPolynomial T k →ₐ[k] MvPolynomial T k :=
    aeval (fun t => if t ∈ s then C (z t) else X t)
  have step (s : Finset T) (t : T) (ht : t ∉ s) :
      RingHom.ker (F s) < RingHom.ker (F (insert t s)) := by
    have h : (F (insert t s)).comp (F s) = F (insert t s) := by
      ext i
      by_cases hi : i ∈ s <;> simp [F,hi]
    constructor
    · intro p hp
      rw [RingHom.mem_ker,← h,AlgHom.comp_apply,RingHom.mem_ker.mp hp,map_zero]
    · intro he
      have ht' : X t - C (z t) ∈ RingHom.ker (F (insert t s)) := by
        simp [RingHom.mem_ker,F]
      have hne := he ht'
      simp [RingHom.mem_ker,F,ht] at hne
      have hh := congrArg (eval (fun _ => z t + 1)) hne
      simp at hh
  have hl (s : Finset T) : (s.card : ENat) ≤ (RingHom.ker (F s)).height := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert t s ht ih =>
      rw [Finset.card_insert_of_notMem ht,Nat.cast_add,Nat.cast_one]
      have : (RingHom.ker (F s)).IsPrime := RingHom.ker_isPrime _
      have : (RingHom.ker (F (insert t s))).IsPrime := RingHom.ker_isPrime _
      exact (add_le_add_left ih _).trans (Ideal.height_add_one_le_of_lt_of_isPrime (step s t ht))
  have hf : F Finset.univ = (IsScalarTower.toAlgHom k k (MvPolynomial T k)).comp (aeval z) := by
    ext i
    simp [F]
  have hker : RingHom.ker (F Finset.univ) ≤ RingHom.ker (eval z) := by
    intro p hp
    rw [RingHom.mem_ker,hf,AlgHom.comp_apply,aeval_eq_eval] at hp
    exact (injective_iff_map_eq_zero (algebraMap k (MvPolynomial T k))).mp (C_injective T k) _ hp
  simpa using (hl Finset.univ).trans (Ideal.height_mono hker)

private lemma equationHeight {J : Type} [Fintype J] (eqs : J → MvPolynomial T k)
    (z : T → k) (hz : ∀ j, eval z (eqs j) = 0) :
    (↑((Fintype.card T : ℕ) : ENat) : WithBot ENat) ≤
      ringKrullDim (MvPolynomial T k ⧸ Ideal.span (Set.range eqs)) +
        (↑((Fintype.card J : ℕ) : ENat) : WithBot ENat) := by
  have sub : Set.range eqs ⊆ (RingHom.ker (eval z) : Set (MvPolynomial T k)) := by
    rintro _ ⟨i,rfl⟩; exact hz i
  apply le_trans (WithBot.coe_le_coe.mpr (evalHeight z))
  have : (RingHom.ker (eval z)).IsPrime := RingHom.ker_isPrime _
  apply le_trans (Ideal.height_le_ringKrullDim_quotient_add_encard _ sub)
  apply add_le_add le_rfl
  exact WithBot.coe_le_coe.mpr (by simpa using Set.encard_image_le (f := eqs) (s := Set.univ))
end RibbonProof

namespace RibbonProof
open MvPolynomial
private lemma recoverDim {A B : Type} [CommRing A] [CommRing B]
    (g : A →+* B) (I : Ideal A) (J : Ideal B)
    (van : ∀ p ∈ I, g p ∈ J.radical)
    (recover : ∀ b : B, ∃ a c : A, b*g c - g a ∈ J.radical ∧
      ∀ P : Ideal B, P.IsPrime → J ≤ P → g c ∉ P) :
    ringKrullDim (B ⧸ J) ≤ ringKrullDim (A ⧸ I) := by
  let pull (Q : PrimeSpectrum (B ⧸ J)) := Ideal.comap (Ideal.Quotient.mk J) Q.asIdeal
  have above (Q) : J ≤ pull Q := fun x hx => by
    unfold pull
    rw [Ideal.mem_comap,Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Ideal.zero_mem _
  have rad (Q) : J.radical ≤ pull Q :=
    (Ideal.radical_mono (above Q)).trans
      (Ideal.IsPrime.isRadical (inferInstance : (pull Q).IsPrime)).radical.le
  have left (Q) : I ≤ Ideal.comap g (pull Q) := fun x hx => rad Q (van x hx)
  let F (Q : PrimeSpectrum (B ⧸ J)) : PrimeSpectrum (A ⧸ I) :=
    ⟨Ideal.map (Ideal.Quotient.mk I) (Ideal.comap g (pull Q)),
      Ideal.isPrime_map_quotientMk_of_isPrime (left Q)⟩
  apply Order.krullDim_le_of_strictMono F
  intro P Q h
  constructor
  · exact Ideal.map_mono (Ideal.comap_mono (Ideal.comap_mono h.le))
  intro he
  have hr : Ideal.comap g (pull Q) ≤ Ideal.comap g (pull P) := by
    have hm := Ideal.comap_mono (f := Ideal.Quotient.mk I)
      (show (F Q).asIdeal ≤ (F P).asIdeal from he)
    have hcm (W) : Ideal.comap (Ideal.Quotient.mk I) (F W).asIdeal = Ideal.comap g (pull W) := by
      change Ideal.comap _ (Ideal.map _ _) = _
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,show Ideal.comap (Ideal.Quotient.mk I) ⊥ = I from Ideal.mk_ker,
        sup_eq_left.mpr (left W)]
    rwa [hcm,hcm] at hm
  apply h.not_ge
  intro y hy
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a,c,hb,hc⟩ := recover b
  have hh (W) : b*g c - g a ∈ pull W := rad W hb
  have ha : g a ∈ pull Q := by
    have hm := (pull Q).mul_mem_right (g c) (show b ∈ pull Q from hy)
    simpa using (pull Q).sub_mem hm (hh Q)
  have hap : g a ∈ pull P := hr ha
  have hb' : b*g c ∈ pull P := by simpa using (pull P).add_mem (hh P) hap
  exact (Ideal.IsPrime.mem_or_mem (inferInstance : (pull P).IsPrime) hb').resolve_right
    (hc (pull P) inferInstance (above P))
end RibbonProof

namespace RibbonProof
open MvPolynomial
variable {k T U : Type} [Field k] [IsAlgClosed k] [Finite T]
private lemma extensionBound (F : U → MvPolynomial T k) (I : Ideal (MvPolynomial U k))
    (J : Ideal (MvPolynomial T k))
    (van : ∀ p ∈ I, ∀ z ∈ zeroLocus k J, eval (fun i => eval z (F i)) p = 0)
    (readout : ∀ t : T, ∃ a c : MvPolynomial U k, ∀ z ∈ zeroLocus k J,
      z t * eval (fun i => eval z (F i)) c = eval (fun i => eval z (F i)) a ∧
        eval (fun i => eval z (F i)) c ≠ 0) :
    ringKrullDim (MvPolynomial T k ⧸ J) ≤ ringKrullDim (MvPolynomial U k ⧸ I) := by
  let g := aeval (R:=k) F
  have he (z : T → k) (p : MvPolynomial U k) : eval z (g p) = eval (fun i => eval z (F i)) p := by
    have h : (aeval z).comp g = aeval (fun i => eval z (F i)) := by
      ext i; simp [g,aeval_eq_eval]
    simpa only [AlgHom.comp_apply,aeval_eq_eval] using DFunLike.congr_fun h p
  apply recoverDim g.toRingHom I J
  · intro p hp
    rw [← vanishingIdeal_zeroLocus_eq_radical (K:=k) J]
    intro z hz
    rw [aeval_eq_eval]
    exact (he z p).trans (van p hp z hz)
  intro b
  have all (u : MvPolynomial T k) : ∃ a c : MvPolynomial U k, ∀ z ∈ zeroLocus k J,
      eval z u * eval z (g c) = eval z (g a) ∧ eval z (g c) ≠ 0 := by
    induction u using MvPolynomial.induction_on with
    | C r => exact ⟨C r,1,fun _ _ => by simp [g]⟩
    | add p q hp hq =>
      obtain ⟨a,c,hc⟩ := hp
      obtain ⟨b,d,hd⟩ := hq
      refine ⟨a*d+b*c,c*d,fun z hz => ?_⟩
      simp only [map_add,map_mul]
      obtain ⟨ha,hc⟩ := hc z hz
      obtain ⟨hb,hd⟩ := hd z hz
      exact ⟨by rw [← ha,← hb];ring,mul_ne_zero hc hd⟩
    | mul_X p t hp =>
      obtain ⟨a,c,hc⟩ := hp
      obtain ⟨b,d,hd⟩ := readout t
      refine ⟨a*b,c*d,fun z hz => ?_⟩
      simp only [map_mul,eval_X]
      obtain ⟨ha,hc⟩ := hc z hz
      obtain ⟨hb,hd⟩ := hd z hz
      rw [← he] at hd
      rw [← he,← he] at hb
      exact ⟨by rw [← ha,← hb];ring,mul_ne_zero hc hd⟩
  obtain ⟨a,c,hc⟩ := all b
  refine ⟨a,c,?_,?_⟩
  · rw [← vanishingIdeal_zeroLocus_eq_radical (K:=k) J]
    intro z hz
    rw [aeval_eq_eval,map_sub,map_mul]
    exact sub_eq_zero.mpr (hc z hz).1
  intro P hP hJ hin
  obtain ⟨M,hM,hPM⟩ := Ideal.exists_le_maximal P hP.ne_top
  obtain ⟨z,rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hM
  have hz : z ∈ zeroLocus k J := fun p hp => (hJ.trans hPM hp) z (Set.mem_singleton _)
  apply (hc z hz).2
  rw [← aeval_eq_eval]
  exact hPM hin z (Set.mem_singleton _)
end RibbonProof

namespace RibbonProof
open MvPolynomial
variable {k T U D : Type} [Field k] [IsAlgClosed k] [Fintype T] [Fintype D]
private lemma openDim (F : U → MvPolynomial T k) (I : Ideal (MvPolynomial U k))
    (eqs : D → MvPolynomial T k) (f : MvPolynomial U k)
    (point : ∃ z : T → k, (∀ d, eval z (eqs d) = 0) ∧ eval (fun i => eval z (F i)) f ≠ 0)
    (van : ∀ p ∈ I, ∀ z : T → k, (∀ d, eval z (eqs d) = 0) →
      eval (fun i => eval z (F i)) f ≠ 0 → eval (fun i => eval z (F i)) p = 0)
    (readout : ∀ t : T, ∃ a c : MvPolynomial U k, ∀ z : T → k,
      (∀ d, eval z (eqs d) = 0) → eval (fun i => eval z (F i)) f ≠ 0 →
      z t * eval (fun i => eval z (F i)) c = eval (fun i => eval z (F i)) a ∧
        eval (fun i => eval z (F i)) c ≠ 0) :
    (↑((Fintype.card T+1 : ℕ) : ENat) : WithBot ENat) ≤
      ringKrullDim (MvPolynomial U k ⧸ I) + (↑((Fintype.card D+1 : ℕ) : ENat) : WithBot ENat) := by
  let H (i : U) := rename (some : T → Option T) (F i)
  let g := aeval (R := k) H
  let rel (d : Option D) : MvPolynomial (Option T) k :=
    d.elim (X none * g f - 1) (fun t => rename some (eqs t))
  let J := Ideal.span (Set.range rel)
  have he (z : Option T → k) : eval z (g f) = eval (fun i => eval (z ∘ some) (F i)) f := by
    have h : (aeval z).comp g = aeval (fun i => eval (z ∘ some) (F i)) := by
      ext i; simp [g,H,aeval_eq_eval,eval_rename]
    simpa only [AlgHom.comp_apply,aeval_eq_eval] using DFunLike.congr_fun h f
  have hh (z : Option T → k) (hz : z ∈ zeroLocus k J) :
      (∀ d, eval (z ∘ some) (eqs d) = 0) ∧
      z none * eval (fun i => eval (z ∘ some) (F i)) f = 1 := by
    have h (d) : eval z (rel d) = 0 := by
      rw [← aeval_eq_eval]
      exact hz _ (Ideal.subset_span (Set.mem_range_self d))
    exact ⟨fun d => by simpa [rel,eval_rename] using h (some d),
      by simpa [rel,he,sub_eq_zero] using h none⟩
  obtain ⟨z,hz,hn⟩ := point
  let y : Option T → k := fun i => i.elim (eval (fun j => eval z (F j)) f)⁻¹ z
  have hy : y ∘ some = z := rfl
  have hrel (i) : eval y (rel i) = 0 := by
    cases i
    · simp only [rel,Option.elim_none,map_sub,map_mul,eval_X,he,hy,map_one]
      exact sub_eq_zero.mpr (inv_mul_cancel₀ hn)
    · simp [rel,eval_rename,hy,hz]
  rw [← Fintype.card_option,← Fintype.card_option]
  apply (equationHeight rel y hrel).trans
  apply add_le_add _ le_rfl
  apply extensionBound H I J
  · intro p hp w hw
    obtain ⟨hw1,hw2⟩ := hh w hw
    simp only [H,eval_rename]
    exact van p hp _ hw1 (right_ne_zero_of_mul_eq_one hw2)
  · rintro (_|t)
    · refine ⟨1,f,fun w hw => ?_⟩
      have h := (hh w hw).2
      simp only [H,eval_rename,map_one]
      exact ⟨h,right_ne_zero_of_mul_eq_one h⟩
    · obtain ⟨a,c,h⟩ := readout t
      refine ⟨a,c,fun w hw => ?_⟩
      simp only [H,eval_rename]
      exact h _ (hh w hw).1 (right_ne_zero_of_mul_eq_one (hh w hw).2)
end RibbonProof

namespace RibbonProof
open MvPolynomial
variable {k U : Type} [Field k] [Finite U]
private lemma separate (V J : Ideal (MvPolynomial U k)) (hj : J ∈ V.minimalPrimes)
    (pivot : MvPolynomial U k) (hp : pivot ∉ J) :
    ∃ f : MvPolynomial U k, f ∉ V ∧ ∀ z : U → k, (∀ u ∈ V, eval z u = 0) →
      eval z f ≠ 0 → eval z pivot ≠ 0 ∧ ∀ p ∈ J, eval z p = 0 := by
  have hcolon : V.colon ({1} : Set (MvPolynomial U k)) = V := by
    ext p; simp [Submodule.mem_colon_singleton]
  obtain ⟨x,hx⟩ := Submodule.exists_eq_colon_of_mem_minimalPrimes
    (show J ∈ (V.colon ({1} : Set (MvPolynomial U k))).minimalPrimes by rwa [hcolon])
  refine ⟨pivot*x,fun h => hp (by rw [hx]; exact Submodule.mem_colon_singleton.mpr h),?_⟩
  intro z hz he
  rw [map_mul] at he
  refine ⟨left_ne_zero_of_mul he,fun p h => ?_⟩
  rw [hx,Submodule.mem_colon_singleton] at h
  have e := hz _ h
  rw [smul_eq_mul,map_mul] at e
  exact (mul_eq_zero.mp e).resolve_right (right_ne_zero_of_mul he)
end RibbonProof

namespace RibbonProof
open PowerSeries
variable {R S k : Type} [CommRing R] [CommRing S] [Field k] {m : ℕ}
abbrev V (m : ℕ) := Fin 3 × Fin m
abbrev D (m : ℕ) := Fin 2 × Fin m
noncomputable def cut (m : ℕ) (A : Fin 3 → PowerSeries R) (i : V m) :=
  coeff i.2.rev.val (A i.1)
noncomputable def series (v : Fin m → R) : PowerSeries R :=
  PowerSeries.mk fun i => if hi : i < m then v (Fin.rev ⟨i,hi⟩) else 0
noncomputable def readV (z : V m → R) (i : Fin 3) := series (fun j => z (i,j))
lemma cutRead (z : V m → R) : cut m (readV z) = z := by
  funext i
  rw [cut,readV,series,coeff_mk,dite_eq_left i.2.rev.isLt,Fin.rev_rev]
lemma mapRead (f : R →+* S) (z : V m → R) (i : Fin 3) :
    PowerSeries.map f (readV z i) = readV (f ∘ z) i := by
  ext l
  simp [readV,series,coeff_map,coeff_mk]
  split <;> simp
lemma lowEq (m : ℕ) (u v : PowerSeries R) : X^m ∣ u-v ↔
    ∀ j : Fin m, coeff j.rev.val u = coeff j.rev.val v := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h j; exact sub_eq_zero.mp (by rw [← map_sub]; exact h _ j.rev.isLt)
  · intro h i hi
    rw [map_sub]
    simpa using sub_eq_zero.mpr (h (Fin.rev ⟨i,hi⟩))
noncomputable def formV (A : Fin 3 → PowerSeries R) := A 0 ^ 2 + A 1 * A 2
def locus (z : V m → R) := (X : PowerSeries R)^m ∣ formV (readV z)
lemma locusCut (m : ℕ) (A : Fin 3 → PowerSeries R) :
    locus (cut m A) ↔ X^m ∣ formV A := by
  let B := readV (cut m A)
  have h (i) : X^m ∣ B i - A i := by
    rw [lowEq]
    intro j
    exact congrFun (cutRead (cut m A)) (i,j)
  have he : X^m ∣ formV B - formV A := by
    rw [show formV B - formV A = (B 0-A 0)*(B 0+A 0)+(B 1-A 1)*B 2+A 1*(B 2-A 2) by
      unfold formV; ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (h 0) _) (dvd_mul_of_dvd_left (h 1) _))
      (dvd_mul_of_dvd_right (h 2) _)
  change X^m ∣ formV B ↔ _
  exact ⟨fun h => by simpa using dvd_sub h he,fun h => by simpa using dvd_add he h⟩
noncomputable def equations (k : Type) [Field k] (m : ℕ) (i : Fin m) : MvPolynomial (V m) k :=
  coeff i.val (formV (readV MvPolynomial.X))
lemma locusEq (z : V m → k) : locus z ↔ ∀ i, MvPolynomial.eval z (equations k m i) = 0 := by
  have e (i : Fin m) : MvPolynomial.eval z (equations k m i) = coeff i.val (formV (readV z)) := by
    rw [equations,← coeff_map,formV,map_add,map_pow,map_mul,mapRead,mapRead,mapRead,
      show (MvPolynomial.eval z) ∘ MvPolynomial.X = z from funext (fun i => MvPolynomial.eval_X i)]
    rfl
  simp only [locus,X_pow_dvd_iff,e]
  exact ⟨fun h i => h _ i.isLt,fun h i hi => h ⟨i,hi⟩⟩
end RibbonProof

namespace RibbonProof
open PowerSeries
variable {R S k : Type} [CommRing R] [CommRing S] [Field k] {m : ℕ}
noncomputable def triple (flip : Bool) (b u : PowerSeries R) : Fin 3 → PowerSeries R :=
  ![b*u, if flip then -(b*u*u) else b, if flip then b else -(b*u*u)]
noncomputable def pairSeries (p : D m → R) (i : Fin 2) := series (fun j => p (i,j))
noncomputable def param (flip : Bool) (p : D m → R) :=
  cut m (triple flip (pairSeries p 0) (pairSeries p 1))
noncomputable def polyParam (k : Type) [Field k] (m : ℕ) (flip : Bool) :
    V m → MvPolynomial (D m) k := param flip MvPolynomial.X
lemma chartEval (flip : Bool) (p : D m → k) :
    (fun i => MvPolynomial.eval p (polyParam k m flip i)) = param flip p := by
  have h (i) : PowerSeries.map (MvPolynomial.eval p)
      (pairSeries (MvPolynomial.X (σ:=D m)) i) = pairSeries p i := by
    ext n
    simp [pairSeries,series,coeff_map,coeff_mk]
    split <;> simp
  funext i
  rcases i with ⟨j,r⟩
  rw [polyParam,param,cut,← coeff_map]
  fin_cases j <;> cases flip <;> simp [param,cut,triple,h]
lemma paramLocus (flip : Bool) (p : D m → k) : locus (param flip p) := by
  rw [param,locusCut]
  have h : formV (triple flip (pairSeries p 0) (pairSeries p 1)) = 0 := by
    cases flip <;> simp [formV,triple] <;> ring
  rw [h];exact dvd_zero _
lemma paramOfSeries (flip : Bool) (m : ℕ) (b u : PowerSeries k) :
    ∃ p : D m → k, param flip p = cut m (triple flip b u) := by
  let p : D m → k := fun i => coeff i.2.rev.val (if i.1 = 0 then b else u)
  let B := pairSeries p 0
  let U := pairSeries p 1
  have eq (i : Fin 2) (j : Fin m) : coeff j.rev.val (pairSeries p i) = p (i,j) := by
    rw [pairSeries,series,coeff_mk,dite_eq_left j.rev.isLt,Fin.rev_rev]
  have hb : X^m ∣ B-b := (lowEq _ _ _).mpr (fun j => eq 0 j)
  have hu : X^m ∣ U-u := (lowEq _ _ _).mpr (fun j => eq 1 j)
  have ht : X^m ∣ B*U-b*u := by
    rw [show B*U-b*u=(B-b)*U+b*(U-u) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_right hu _)
  have hc : X^m ∣ -(B*U*U)- -(b*u*u) := by
    rw [show -(B*U*U)- -(b*u*u) = -((B*U-b*u)*U+b*u*(U-u)) by ring]
    exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left ht _) (dvd_mul_of_dvd_right hu _))
  refine ⟨p,funext ?_⟩
  rintro ⟨i,j⟩
  apply (lowEq m (triple flip B U i) (triple flip b u i)).mp _ j
  fin_cases i <;> cases flip <;> first | exact ht | exact hb | exact hc
end RibbonProof

namespace RibbonProof
open PowerSeries
variable {k : Type} [Field k] {m : ℕ}
lemma solveUnit (flip : Bool) (z : V m → k) (hz : locus z)
    (h : IsUnit (readV z (if flip then 2 else 1))) : ∃ p : D m → k, z = param flip p := by
  let b := readV z (if flip then 2 else 1)
  let c := readV z (if flip then 1 else 2)
  obtain ⟨v,hv⟩ := h.exists_right_inv
  let u := readV z 0 * v
  have e : b*u = readV z 0 := by
    rw [show b*u = b*v*readV z 0 by unfold u;ring,show b*v=1 from hv,one_mul]
  have form : X^m ∣ (b*u)^2 + b*c := by
    rw [e]
    cases flip <;> simp only [b,c,ite_false,ite_true,Bool.false_eq_true]
    · exact hz
    · rw [mul_comm]; exact hz
  have hc : X^m ∣ c- -(b*u*u) := by
    rw [show c- -(b*u*u) = (b*v)*(c- -(b*u*u)) by rw [show b*v=1 from hv,one_mul]]
    rw [show b*v*(c- -(b*u*u)) = v*((b*u)^2+b*c) by ring]
    exact dvd_mul_of_dvd_right form _
  obtain ⟨p,hp⟩ := paramOfSeries flip m b u
  refine ⟨p,?_⟩
  rw [hp]
  conv_lhs => rw [← cutRead z]
  funext i
  rcases i with ⟨i,j⟩
  have h0 := (lowEq _ _ _).mp hc j
  have h1 := congrArg (coeff j.rev.val) e.symm
  fin_cases i <;> cases flip <;> first | exact h1 | exact h0 | rfl

def unitAt (z : V m → k) (i : Fin 3) := IsUnit (readV z i)
lemma unitCoord (z : V m → k) (i : Fin 3) (hm : 0 < m) :
    unitAt z i ↔ z (i,(⟨0,hm⟩ : Fin m).rev) ≠ 0 := by
  rw [unitAt,isUnit_iff_constantCoeff,isUnit_iff_ne_zero,← coeff_zero_eq_constantCoeff_apply,
    readV,series,coeff_mk,dite_eq_left hm]
lemma paramUnit (p : D m → k) (hm : 0 < m)
    (hb : p (0,(⟨0,hm⟩ : Fin m).rev) ≠ 0) : unitAt (param false p) 1 := by
  rw [unitCoord _ _ hm,param,cut,Fin.rev_rev]
  change coeff 0 (pairSeries p 0) ≠ 0
  rw [pairSeries,series,coeff_mk,dite_eq_left hm]
  exact hb
lemma paramOverlap (p : D m → k) (hm : 0 < m)
    (hb : p (0,(⟨0,hm⟩ : Fin m).rev) ≠ 0)
    (hu : p (1,(⟨0,hm⟩ : Fin m).rev) ≠ 0) : unitAt (param true p) 1 := by
  rw [unitCoord _ _ hm,param,cut,Fin.rev_rev]
  change coeff 0 (-(pairSeries p 0 * pairSeries p 1 * pairSeries p 1)) ≠ 0
  have h (i) : constantCoeff (pairSeries p i) = p (i,(⟨0,hm⟩ : Fin m).rev) := by
    rw [← coeff_zero_eq_constantCoeff_apply,pairSeries,series,coeff_mk,dite_eq_left hm]
  rw [coeff_zero_eq_constantCoeff_apply,map_neg,map_mul,map_mul,h,h]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hb hu) hu)
end RibbonProof

namespace RibbonProof
open MvPolynomial
variable {k I T : Type} [Field k]
noncomputable def idealOf (P : (I → k) → Prop) : Ideal (MvPolynomial I k) :=
  ⨅ z : {z // P z}, RingHom.ker (eval z.val)
lemma memOf (P : (I → k) → Prop) (f) : f ∈ idealOf P ↔ ∀ z, P z → eval z f = 0 := by
  simp only [idealOf,Ideal.mem_iInf,RingHom.mem_ker,Subtype.forall]
noncomputable def imageI (F : I → MvPolynomial T k) : Ideal (MvPolynomial I k) :=
  RingHom.ker (aeval (R:=k) F)
lemma memImage [Infinite k] (F : I → MvPolynomial T k) (f) :
    f ∈ imageI F ↔ ∀ z : T → k, eval (fun i => eval z (F i)) f = 0 := by
  have he (z : T → k) : eval z (aeval F f) = eval (fun i => eval z (F i)) f := by
    have h : (aeval z).comp (aeval (R:=k) F) = aeval (fun i => eval z (F i)) := by
      ext i; simp [aeval_eq_eval]
    simpa only [AlgHom.comp_apply,aeval_eq_eval] using DFunLike.congr_fun h f
  rw [imageI,RingHom.mem_ker]
  simp only [← he]
  exact ⟨fun h z => by rw [h,map_zero],fun h => MvPolynomial.funext (fun z => by rw [h,map_zero])⟩

variable {m : ℕ}
noncomputable def mainI (k : Type) [Field k] (m : ℕ) := imageI (polyParam k m false)
lemma memMain [Infinite k] (f : MvPolynomial (V m) k) :
    f ∈ mainI k m ↔ ∀ p, eval (param false p) f = 0 := by
  simp only [mainI,memImage,chartEval]
lemma densePair [Infinite k] (F : I → MvPolynomial T k) (i j : T)
    (f : MvPolynomial I k)
    (h : ∀ p : T → k, p i ≠ 0 → p j ≠ 0 → eval (fun l => eval p (F l)) f = 0) :
    f ∈ imageI F := by
  have he (p : T → k) : (aeval p).comp (aeval (R:=k) F) = aeval (fun l => eval p (F l)) := by
    ext l; simp [aeval_eq_eval]
  have e : X i*X j*aeval F f = 0 := by
    apply MvPolynomial.funext
    intro p
    rw [map_mul,map_mul,eval_X,eval_X,map_zero]
    by_cases hi : p i = 0
    · simp [hi]
    by_cases hj : p j = 0
    · simp [hj]
    have hh := DFunLike.congr_fun (he p) f
    simp only [AlgHom.comp_apply,aeval_eq_eval,h p hi hj] at hh
    rw [hh,mul_zero]
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
end RibbonProof

namespace RibbonProof
open MvPolynomial
variable {k : Type} [Field k] [Infinite k] {m : ℕ}
lemma openSubset (hm : 0 < m) (f : MvPolynomial (V m) k) (hf : f ∈ mainI k m)
    (z : V m → k) (hz : locus z) (hu : unitAt z 1 ∨ unitAt z 2) : eval z f = 0 := by
  have h (v : V m → k) (hv : locus v) (hu : unitAt v 1) : eval v f = 0 := by
    obtain ⟨p,rfl⟩ := solveUnit false v hv hu
    exact (memMain f).mp hf p
  rcases hu with hb|hc
  · exact h z hz hb
  obtain ⟨p,rfl⟩ := solveUnit true z hz hc
  have hh : f ∈ imageI (polyParam k m true) := by
    apply densePair _ (0,(⟨0,hm⟩ : Fin m).rev) (1,(⟨0,hm⟩ : Fin m).rev)
    intro q h0 h1
    rw [chartEval]
    exact h _ (paramLocus _ q) (paramOverlap q hm h0 h1)
  simpa only [chartEval] using (memImage _ _).mp hh p
lemma reachDense (hm : 0 < m) (P : (V m → k) → Prop)
    (hP : ∀ z, locus z → unitAt z 1 → P z) : idealOf P ≤ mainI k m := by
  intro f hf
  apply densePair _ (0,(⟨0,hm⟩ : Fin m).rev) (0,(⟨0,hm⟩ : Fin m).rev)
  intro q h0 h1
  rw [chartEval]
  exact (memOf _ _).mp hf _ (hP _ (paramLocus _ _) (paramUnit q hm h0))
end RibbonProof

namespace RibbonProof
open PowerSeries
variable {k R S : Type} [CommRing R] [CommRing S] [Field k] {m : ℕ}
noncomputable def pushZ (z : V m → R) (a : Fin 3 → R) :=
  cut (m+2) fun i => X * readV z i + X^(m+1)*C (a i)
lemma pushMap (f : R →+* S) (z : V m → R) (a : Fin 3 → R) :
    f ∘ pushZ z a = pushZ (f ∘ z) (f ∘ a) := by
  funext i
  rw [Function.comp_apply,pushZ,cut,← coeff_map,map_add,map_mul,map_mul,map_X,
    map_pow,map_X,mapRead,map_C]
  rfl
lemma pushCut (m : ℕ) (A : Fin 3 → PowerSeries k) :
    pushZ (cut m A) (fun i => coeff m (A i)) = cut (m+2) (fun i => X * A i) := by
  funext i
  let l := i.2.rev.val
  have hl : l < m+2 := i.2.rev.isLt
  have hh (n : ℕ) (hn : n < m) : coeff n (readV (cut m A) i.1) = coeff n (A i.1) := by
    rw [readV,series,coeff_mk,dite_eq_left hn,cut,Fin.rev_rev]
  have hs (f : PowerSeries k) : coeff i.2.rev.val (X*f) =
      if 1 ≤ i.2.rev.val then coeff (i.2.rev.val-1) f else 0 := by
    simpa using coeff_X_pow_mul' f 1 i.2.rev.val
  rw [pushZ,cut,cut,map_add,coeff_X_pow_mul',hs,hs]
  by_cases he : i.2.rev.val = m+1
  · rw [he]
    simp [readV,series,coeff_mk]
  · have hi : i.2.rev.val < m+1 := by change i.2.rev.val < m+2 at hl;omega
    rw [ite_eq_right (not_le.mpr hi),add_zero]
    split
    · exact hh _ (by omega)
    · rfl

lemma splitLocus {r : ℕ} (hr : 0 < r) (z : V r → k) (hz : locus z)
    (h1 : ¬unitAt z 1) (h2 : ¬unitAt z 2) :
    ∃ A : Fin 3 → PowerSeries k, readV z = fun i => X*A i := by
  have e (i : Fin 3) (hi : ¬unitAt z i) : constantCoeff (readV z i) = 0 := by
    simpa [unitAt,isUnit_iff_constantCoeff,isUnit_iff_ne_zero] using hi
  have h : X ∣ formV (readV z) := dvd_trans (dvd_pow_self _ (Nat.ne_of_gt hr)) hz
  have he := X_dvd_iff.mp h
  simp [formV,e 1 h1] at he
  have h0 (i : Fin 3) : X ∣ readV z i := by
    rw [X_dvd_iff]
    fin_cases i
    · exact he
    · exact e 1 h1
    · exact e 2 h2
  choose A ha using h0
  exact ⟨A,funext ha⟩
lemma shiftedLocus (z : V (m+2) → k) (hz : locus z)
    (h1 : ¬unitAt z 1) (h2 : ¬unitAt z 2) :
    ∃ v : V m → k, locus v ∧ ∃ a, pushZ v a = z := by
  obtain ⟨A,hA⟩ := splitLocus (by omega) z hz h1 h2
  refine ⟨cut m A,?_,fun i => coeff m (A i),?_⟩
  · rw [locusCut]
    unfold locus at hz
    rw [hA,show formV (fun i => X*A i) = X^2 * formV A by unfold formV;ring,
      Nat.add_comm,pow_add] at hz
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp hz
  · rw [pushCut,← hA,cutRead]
end RibbonProof

namespace RibbonProof
open MvPolynomial
variable {k : Type} [Field k] [Infinite k] {m : ℕ}
noncomputable def lowerParam (k : Type) [Field k] (m : ℕ) :
    V (m+2) → MvPolynomial (D m ⊕ Fin 3) k :=
  pushZ (fun i => rename Sum.inl (polyParam k m false i)) (fun j => X (Sum.inr j))
lemma lowerVan (ind : idealOf (locus (m:=m) (R:=k)) = mainI k m)
    (z : V (m+2) → k) (hz : locus z) (h1 : ¬unitAt z 1) (h2 : ¬unitAt z 2)
    (f : MvPolynomial (V (m+2)) k) (hf : f ∈ imageI (lowerParam k m)) :
    eval z f = 0 := by
  obtain ⟨v,hv,a,rfl⟩ := shiftedLocus z hz h1 h2
  let G := pushZ (X (R:=k) (σ:=V m)) (fun i => C (a i))
  have eg (u : V m → k) : eval u (aeval G f) = eval (pushZ u a) f := by
    have h : (aeval u).comp (aeval (R:=k) G) = aeval (pushZ u a) := by
      have he : eval u ∘ G = pushZ u a := by
        unfold G
        rw [pushMap]
        simp [Function.comp_def]
      ext i
      simp only [AlgHom.comp_apply,aeval_X,aeval_eq_eval]
      exact congrFun he i
    simpa only [AlgHom.comp_apply,aeval_eq_eval] using DFunLike.congr_fun h f
  rw [← eg]
  suffices aeval G f ∈ idealOf (locus (m:=m) (R:=k)) from (memOf _ _).mp this _ hv
  rw [ind,memMain]
  intro p
  rw [eg]
  let w := Sum.elim p a
  have he : eval w ∘ lowerParam k m = pushZ (param false p) a := by
    rw [lowerParam,pushMap]
    congr 1
    · funext i
      rw [Function.comp_apply,eval_rename]
      exact congrFun (chartEval false p) i
    · funext i;rw [Function.comp_apply,eval_X];rfl
  rw [← he]
  exact (memImage _ _).mp hf w
end RibbonProof

namespace RibbonProof
open MvPolynomial
variable {k T U : Type} [Field k] [Fintype T] [Fintype U]
noncomputable def kd (I : Ideal (MvPolynomial U k)) := ringKrullDim (MvPolynomial U k ⧸ I)
lemma chartUpper (F : U → MvPolynomial T k) (J : Ideal (MvPolynomial U k))
    (he : imageI F ≤ J) :
    kd J ≤ (↑((Fintype.card T : ℕ) : ENat) : WithBot ENat) := by
  let g := aeval (R:=k) F
  let I := imageI F
  have hp : I.IsPrime := RingHom.ker_isPrime g
  let f := Ideal.Quotient.liftₐ I g (fun p h => h)
  have hi : Function.Injective f := by
    intro x y h
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq.mpr
    change g (p-q) = 0
    exact (map_sub g p q).trans (sub_eq_zero.mpr h)
  apply (ringKrullDim_le_of_surjective (Ideal.Quotient.factor he)
    (Ideal.Quotient.factor_surjective he)).trans
  simpa only [WithBot.coe_natCast] using chartDimUpper f hi

variable {m : ℕ}
lemma minLower [IsAlgClosed k] (J : Ideal (MvPolynomial (V m) k))
    (hj : J ∈ (idealOf locus).minimalPrimes) :
    (↑((2*m : ℕ) : ENat) : WithBot ENat) ≤ kd J := by
  classical
  have hp := hj.1.1
  obtain ⟨f,hf,hsep⟩ := separate _ J hj 1 hp.one_notMem
  rw [memOf] at hf
  push Not at hf
  obtain ⟨z,hz,hn⟩ := hf
  have h := openDim (X (R:=k) (σ:=V m)) J (equations k m) f
  simp only [eval_X] at h
  have he := h ⟨z,(locusEq z).mp hz,hn⟩
    (fun p h w hw hne => (hsep w (fun q hq => (memOf _ _).mp hq w ((locusEq w).mpr hw)) hne).2 p h)
    (fun t => ⟨X t,1,fun _ _ _ => by simp⟩)
  rw [show Fintype.card (V m) = 3*m by simp [V],Fintype.card_fin] at he
  change _ ≤ kd J + _ at he
  generalize kd J = d at he ⊢
  induction d using WithBot.recBotCoe with
  | bot =>
    change (↑((3*m+1 : ℕ) : ENat) : WithBot ENat) ≤ ⊥ at he
    exact (not_le.mpr (WithBot.bot_lt_coe _) he).elim
  | coe d =>
    rw [← WithBot.coe_add,WithBot.coe_le_coe] at he
    rw [WithBot.coe_le_coe]
    induction d using ENat.recTopCoe with
    | top => exact le_top
    | coe d => norm_cast at he ⊢;omega
end RibbonProof

namespace RibbonProof
open MvPolynomial
variable {k : Type} [Field k] [IsAlgClosed k] {m : ℕ}
lemma locusMain (k : Type) [Field k] [IsAlgClosed k] (m : ℕ) :
    idealOf (locus (m:=m) (R:=k)) = mainI k m := by
  classical
  induction m using Nat.strong_induction_on with
  | ind m ih =>
  apply le_antisymm
  · intro f hf
    exact (memMain _).mpr (fun p => (memOf _ _).mp hf _ (paramLocus _ _))
  let V0 := idealOf (locus (m:=m) (R:=k))
  have rad : V0.IsRadical := by
    apply Ideal.isRadical_iInf
    intro i
    exact (RingHom.ker_isPrime _).isRadical
  have hs : sInf V0.minimalPrimes = V0 := Ideal.sInf_minimalPrimes.trans rad.radical
  change mainI k m ≤ V0
  rw [← hs]
  apply le_sInf
  intro J hj
  have hdim := minLower J hj
  have hp := hj.1.1
  have exclude {T : Type} [Fintype T] (hm : 0 < m) (F : V m → MvPolynomial T k)
      (hc : Fintype.card T < 2*m)
      (hF : ∀ z, locus z → ¬unitAt z 1 → ¬unitAt z 2 →
        ∀ f ∈ imageI F, eval z f = 0) : mainI k m ≤ J := by
    have he : mainI k m ⊓ imageI F ≤ J := by
      apply le_trans _ hj.1.2
      intro f hf
      rw [show V0 = idealOf locus from rfl,memOf]
      intro z hz
      by_cases hu : unitAt z 1 ∨ unitAt z 2
      · exact openSubset hm f hf.1 z hz hu
      push Not at hu
      exact hF z hz hu.1 hu.2 f hf.2
    rcases hp.inf_le.mp he with h|h
    · exact h
    · have le := hdim.trans (chartUpper F J h)
      norm_cast at le
      omega
  cases m with
  | zero =>
    intro f hf
    apply hj.1.2
    rw [memOf]
    intro z _
    have he : z = param false (fun _ : D 0 => (0:k)) := by
      funext i;exact Fin.elim0 i.2
    rw [he]
    exact (memMain f).mp hf _
  | succ r =>
    cases r with
    | zero =>
      apply exclude (by omega) (fun _ => (0:MvPolynomial Empty k)) (by simp)
      intro z hz h1 h2 f hf
      obtain ⟨A,hA⟩ := splitLocus (by omega) z hz h1 h2
      let p : Empty → k := fun _ => 0
      have he : z = fun _ => eval p (0:MvPolynomial Empty k) := by
        conv_lhs => rw [← cutRead z,hA]
        funext i
        rw [cut,show i.2.rev.val = 0 from Nat.eq_zero_of_le_zero (by have := i.2.rev.isLt;omega),
          PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,PowerSeries.constantCoeff_X,zero_mul,map_zero]
      rw [he]
      exact (memImage _ _).mp hf p
    | succ r =>
      apply exclude (by omega) (lowerParam k r) (by simp [D];omega)
      exact lowerVan (ih r (by omega))
end RibbonProof

namespace RibbonProof
open MvPolynomial
variable {k : Type} [Field k] [IsAlgClosed k] {m : ℕ}
lemma closure (hm : 0 < m) (P : (V m → k) → Prop)
    (h : ∀ z, P z → locus z) (g : ∀ z, locus z → unitAt z 1 → P z) :
    let I := idealOf P
    I.IsPrime ∧ kd I = (↑((2*m : ℕ) : ENat) : WithBot ENat) ∧
      ∀ z : V m → k, ((∀ f ∈ I, eval z f = 0) ↔ locus z) := by
  have he : idealOf P = idealOf (locus (R:=k) (m:=m)) := by
    apply le_antisymm
    · rw [locusMain]
      exact reachDense hm P g
    · intro f hf
      exact (memOf _ f).mpr (fun z hz => (memOf _ f).mp hf _ (h z hz))
  dsimp only
  rw [he]
  have hp : (idealOf (locus (R:=k) (m:=m))).IsPrime := by
    rw [locusMain];exact RingHom.ker_isPrime _
  refine ⟨hp,le_antisymm ?_ (minLower _ ⟨⟨hp,le_rfl⟩,fun _ h _ => h.2⟩),?_⟩
  · rw [locusMain]
    simpa [D] using chartUpper (polyParam k m false) (mainI k m) le_rfl
  · intro z
    constructor
    · intro hz
      rw [locusEq]
      exact fun i => hz _ ((memOf _ _).mpr (fun u hu => (locusEq u).mp hu i))
    · exact fun hz f hf => (memOf _ _).mp hf z hz
end RibbonProof

namespace RibbonProof
open PowerSeries
structure Uniform {K : Type} [Field K] (s : K) (O : Subring K) : Prop where
  nz : s ≠ 0
  mem : s ∈ O
  cover : ∀ x : K, ∃ n : ℕ, s^n*x ∈ O
  unit : ∀ u ∈ O, (¬∃ v ∈ O, u = s*v) → u⁻¹ ∈ O
namespace Uniform
variable {K : Type} [Field K] {s : K} {O : Subring K} (L : Uniform s O)
def At (_ : Uniform s O) (n : ℕ) (x : K) : Prop := s^n*x ∈ O
noncomputable def p (_ : Uniform s O) (x : K) : ℕ := sInf {n : ℕ | s^n*x ∈ O}
variable {n m : ℕ} {x y : K}
lemma mono (h : L.At n x) (hn : n ≤ m) : L.At m x := by
  change s^m*x ∈ O
  rw [← Nat.sub_add_cancel hn,pow_add,mul_assoc]
  exact O.mul_mem (O.pow_mem L.mem _) h
lemma le : L.p x ≤ n ↔ L.At n x := by
  have ex : {r : ℕ | s^r*x ∈ O}.Nonempty := L.cover x
  exact ⟨fun h => L.mono (show L.At (L.p x) x from Nat.sInf_mem ex) h,fun h => Nat.sInf_le h⟩
lemma atP (x : K) : L.At (L.p x) x := L.le.mp le_rfl
lemma at0 : L.At 0 x ↔ x ∈ O := by simp [At]
lemma zero (n : ℕ) : L.At n 0 := L.mono (L.at0.mpr O.zero_mem) (Nat.zero_le n)
lemma one (n : ℕ) : L.At n 1 := L.mono (L.at0.mpr O.one_mem) (Nat.zero_le n)
lemma add (h : L.At n x) (g : L.At n y) : L.At n (x+y) := by
  unfold At;rw [mul_add];exact O.add_mem h g
lemma sub (h : L.At n x) (g : L.At n y) : L.At n (x-y) := by
  unfold At;rw [mul_sub];exact O.sub_mem h g
lemma neg (h : L.At n x) : L.At n (-x) := by
  unfold At;rw [mul_neg];exact O.neg_mem h
lemma mul (h : L.At n x) (g : L.At m y) : L.At (n+m) (x*y) := by
  unfold At;rw [pow_add,mul_mul_mul_comm];exact O.mul_mem h g
lemma mul' (h : L.At n x) (g : L.At m y) {d} (hl : n+m ≤ d) : L.At d (x*y) :=
  L.mono (L.mul h g) hl
lemma nonzero (h : 0 < L.p x) : x ≠ 0 := by
  rintro rfl
  exact (not_le_of_gt h) (L.le.mpr (L.zero _))
lemma recInv (h : 0 < L.p x) : (s^(L.p x)*x)⁻¹ ∈ O := by
  apply L.unit _ (L.atP x)
  rintro ⟨v,hv,he⟩
  have e : s^(L.p x-1)*x = v := by
    apply mul_left_cancel₀ L.nz
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel h,he]
  have hh : L.At (L.p x-1) x := by unfold At;rw [e];exact hv
  have := L.le.mpr hh
  omega
lemma cancel (h : 0 < L.p x) (g : L.At (L.p x + n) (x*y)) : L.At n y := by
  have he : s^n*y = (s^(L.p x)*x)⁻¹*(s^(L.p x+n)*(x*y)) := by
    rw [pow_add,show s^L.p x*s^n*(x*y)=s^L.p x*x*(s^n*y) by ring,
      inv_mul_cancel_left₀ (mul_ne_zero (pow_ne_zero _ L.nz) (L.nonzero h))]
  unfold At;rw [he];exact O.mul_mem (L.recInv h) g
lemma ratio (h : 0 < L.p x) (g : L.At (L.p x+n) y) : L.At n (y/x) :=
  L.cancel h (by rwa [mul_div_cancel₀ _ (L.nonzero h)])
end Uniform

variable {k : Type} [Field k]
abbrev KF (k : Type) [Field k] := FractionRing (PowerSeries k)
noncomputable abbrev incK (k : Type) [Field k] := algebraMap (PowerSeries k) (KF k)
noncomputable abbrev unif (k : Type) [Field k] := incK k X
noncomputable abbrev ints (k : Type) [Field k] := (incK k).range
lemma injK (k : Type) [Field k] : Function.Injective (incK k) :=
  IsFractionRing.injective (PowerSeries k) _
lemma base (k : Type) [Field k] : Uniform (unif k) (ints k) := by
  refine ⟨(map_ne_zero_iff _ (injK k)).mpr X_ne_zero,⟨X,rfl⟩,?_,?_⟩
  · intro x
    obtain ⟨a,b,hbn,hx⟩ := IsFractionRing.div_surjective (PowerSeries k) x
    have hb : b ≠ 0 := nonZeroDivisors.ne_zero hbn
    refine ⟨b.order.toNat,a*Inv_divided_by_X_pow_order hb,?_⟩
    change incK k _ = incK k X ^ _ * x
    rw [← hx,← map_pow]
    apply mul_right_cancel₀ ((map_ne_zero_iff _ (injK k)).mpr hb)
    rw [mul_assoc,div_mul_cancel₀ _ ((map_ne_zero_iff _ (injK k)).mpr hb),← map_mul,← map_mul]
    congr 1
    conv_lhs => rhs;rw [← X_pow_order_mul_divXPowOrder (f:=b)]
    rw [show a * Inv_divided_by_X_pow_order hb * (X^b.order.toNat * b.divXPowOrder) =
      X^b.order.toNat*a*(Inv_divided_by_X_pow_order hb*b.divXPowOrder) by ring,
      Inv_divided_by_X_pow_order_leftInv,mul_one]
  · rintro _ ⟨a,rfl⟩ hh
    have hu : IsUnit a := by
      rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero]
      intro h
      obtain ⟨v,hv⟩ := X_dvd_iff.mpr h
      exact hh ⟨incK k v,⟨v,rfl⟩,by rw [hv,map_mul]⟩
    obtain ⟨b,hb⟩ := hu.exists_right_inv
    exact ⟨b,eq_inv_of_mul_eq_one_right (by rw [← map_mul,hb,map_one])⟩
end RibbonProof


open PowerSeries in
private lemma outerUnit {k K : Type} [Field k] [Field K]
    (inc : PowerSeries k →+* K) (hs : inc X ≠ 0) (m : ℕ) (x : K)
    (hm : m ≠ 0) (hx : inc X ^ m * x ∈ Set.range inc)
    (ht : inc X ^ (m-1) * x ∉ Set.range inc) :
    ∃ a : PowerSeries k, inc a = inc X ^ m * x ∧ IsUnit a := by
  obtain ⟨a,ha⟩ := hx
  refine ⟨a,ha,isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ?_)⟩
  intro h
  obtain ⟨b,hb⟩ := X_dvd_iff.mpr h
  apply ht
  refine ⟨b,mul_left_cancel₀ hs ?_⟩
  rw [← map_mul,← hb,ha,← mul_assoc,← pow_succ',Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm)]

open TrivSqZeroExt in
private lemma dualReciprocal {R K : Type} [CommRing R] [Field K]
    (inc : R →+* K) (x : DualNumber K) (a b : R)
    (ha : inc a = fst x) (hb : inc b = snd x) (h : IsUnit a) :
    ∃ y : DualNumber K, fst y ∈ Set.range inc ∧ snd y ∈ Set.range inc ∧ x*y = 1 := by
  obtain ⟨d,hd⟩ := h.exists_right_inv
  have h1 : fst x * inc d = 1 := by rw [← ha,← map_mul,hd,map_one]
  refine ⟨⟨inc d,inc (-b*d^2)⟩,⟨d,rfl⟩,⟨-b*d^2,rfl⟩,?_⟩
  apply TrivSqZeroExt.ext
  · exact h1
  · change fst x * inc (-b*d^2) + snd x * inc d = 0
    rw [map_mul,map_neg,map_pow,hb]
    calc
      _ = snd x * inc d * (1 - fst x * inc d) := by ring
      _ = 0 := by rw [h1,sub_self,mul_zero]

private lemma diagonalChart {R : Type} [CommRing R] (a b c d t z : R)
    (h : a*d-b*c=t^2) (hz : a*z=1) :
    (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) R) =
      !![a,0;c,z] * !![1,0;0,t^2] * !![1,z*b;0,1] := by
  have hd : d = c*(z*b)+z*t^2 := by
    calc
      d = (a*z)*d := by rw [hz,one_mul]
      _ = c*(z*b)+z*t^2 := by rw [← h]; ring
  have hab : a*(z*b) = b := by rw [← mul_assoc,hz,one_mul]
  rw [Matrix.mul_fin_two,Matrix.mul_fin_two]
  simp [hab,← hd]


namespace RibbonProof
variable {R : Type} [CommRing R] (O : Subring R)
abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R
def integral (A : Mat R) := ∀ i j, A i j ∈ O
def frame (A : Mat R) := A.det = 1 ∧ integral O A

lemma imul {A B : Mat R} (a : integral O A) (b : integral O B) : integral O (A*B) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact O.add_mem (O.mul_mem (a _ _) (b _ _)) (O.mul_mem (a _ _) (b _ _))

lemma fmul {A B : Mat R} (a : frame O A) (b : frame O B) : frame O (A*B) :=
  ⟨by rw [Matrix.det_mul,a.1,b.1,one_mul],imul O a.2 b.2⟩

lemma inverseFrame {A : Mat R} (a : frame O A) : frame O A.adjugate := by
  refine ⟨by rw [Matrix.det_adjugate,a.1,one_pow],?_⟩
  intro i j
  rw [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact a.2 1 1
  · exact O.neg_mem (a.2 0 1)
  · exact O.neg_mem (a.2 1 0)
  · exact a.2 0 0

lemma movePivot (A : Mat R) (i j : Fin 2) :
    ∃ P Q : Mat R, frame O P ∧ frame O Q ∧ (P*A*Q) 0 0 = A i j := by
  let u : Mat R := !![0,1;-1,0]
  let v : Mat R := !![0,-1;1,0]
  have e : frame O (1 : Mat R) := by
    refine ⟨Matrix.det_one,?_⟩
    intro r c
    by_cases h : r=c <;> simp [Matrix.one_apply,h]
  have hu : frame O u := by
    refine ⟨by simp [u,Matrix.det_fin_two],?_⟩
    intro r c
    fin_cases r <;> fin_cases c <;> simp [u]
  have hv : frame O v := by
    refine ⟨by simp [v,Matrix.det_fin_two],?_⟩
    intro r c
    fin_cases r <;> fin_cases c <;> simp [v]
  fin_cases i <;> fin_cases j
  · exact ⟨1,1,e,e,by simp⟩
  · exact ⟨1,v,e,hv,by simp [v,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]⟩
  · exact ⟨u,1,hu,e,by simp [u,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]⟩
  · exact ⟨u,v,hu,hv,by simp [u,v,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]⟩

lemma outerFrame (A : Mat R) (t : R) (det : A.det = t^2) (ha : integral O A)
    (i j : Fin 2) (z : R) (hz : z ∈ O) (hu : A i j * z = 1) :
    ∃ L N : Mat R, frame O L ∧ frame O N ∧ A = L * !![1,0;0,t^2] * N := by
  obtain ⟨P,Q,hP,hQ,h⟩ := movePivot O A i j
  let X := P*A*Q
  have hx : integral O X := imul O (imul O hP.2 ha) hQ.2
  have detx : X 0 0 * X 1 1 - X 0 1 * X 1 0 = t^2 := by
    rw [← Matrix.det_fin_two]
    simp [X,Matrix.det_mul,hP.1,hQ.1,det]
  have inv : X 0 0 * z = 1 := by change (P*A*Q) 0 0 * z = 1; rw [h,hu]
  let L : Mat R := !![X 0 0,0;X 1 0,z]
  let N : Mat R := !![1,z*X 0 1;0,1]
  have hl : frame O L := by
    refine ⟨by simp [L,Matrix.det_fin_two,inv],?_⟩
    intro r c
    fin_cases r <;> fin_cases c <;> simp [L,hx 0 0,hx 1 0,hz]
  have hn : frame O N := by
    refine ⟨by simp [N,Matrix.det_fin_two],?_⟩
    intro r c
    fin_cases r <;> fin_cases c <;> simp [N,O.mul_mem hz (hx 0 1)]
  have eq : X = L * !![1,0;0,t^2] * N := by
    refine Eq.trans ?_ (diagonalChart _ _ _ _ _ _ detx inv)
    ext r c
    fin_cases r <;> fin_cases c <;> rfl
  refine ⟨P.adjugate * L,N * Q.adjugate,fmul O (inverseFrame O hP) hl,
    fmul O hn (inverseFrame O hQ),?_⟩
  have h1 := congrArg (fun Y : Mat R => P.adjugate * Y * Q.adjugate) eq
  simp only [X,← mul_assoc,Matrix.adjugate_mul,hP.1,one_smul,one_mul] at h1
  rw [mul_assoc A,Matrix.mul_adjugate,hQ.1,one_smul,mul_one] at h1
  simpa only [mul_assoc] using h1
end RibbonProof

namespace RibbonProof
variable {K : Type} [Field K] {s : K} {O : Subring K}
lemma adj_one {A : Mat K} (h : A.det = 1) : A.adjugate * A = 1 := by
  rw [Matrix.adjugate_mul,h,one_smul]
lemma one_adj {A : Mat K} (h : A.det = 1) : A * A.adjugate = 1 := by
  rw [Matrix.mul_adjugate,h,one_smul]
lemma det_adj {A : Mat K} (h : A.det = 1) : A.adjugate.det = 1 := by
  rw [Matrix.det_adjugate,h,one_pow]
namespace Uniform
variable (L : Uniform s O) {A B : Mat K} {n m : ℕ}
def M (n : ℕ) (A : Mat K) := ∀ i j, L.At n (A i j)
noncomputable def radius (A : Mat K) :=
  max (max (L.p (A 0 0)) (L.p (A 0 1))) (max (L.p (A 1 0)) (L.p (A 1 1)))
lemma mLe : L.radius A ≤ n ↔ L.M n A := by
  simp only [radius,max_le_iff,L.le]
  constructor
  · rintro ⟨⟨h0,h1⟩,h2,h3⟩ i j
    fin_cases i <;> fin_cases j <;> assumption
  · exact fun h => ⟨⟨h _ _,h _ _⟩,h _ _,h _ _⟩
lemma rad (A : Mat K) : L.M (L.radius A) A := L.mLe.mp le_rfl
lemma radiusEntry (A : Mat K) : ∃ i j, L.p (A i j) = L.radius A := by
  unfold radius
  rcases max_choice (max (L.p (A 0 0)) (L.p (A 0 1))) (max (L.p (A 1 0)) (L.p (A 1 1))) with h|h <;> rw [h]
  · rcases max_choice (L.p (A 0 0)) (L.p (A 0 1)) with e|e
    · exact ⟨0,0,e.symm⟩
    · exact ⟨0,1,e.symm⟩
  · rcases max_choice (L.p (A 1 0)) (L.p (A 1 1)) with e|e
    · exact ⟨1,0,e.symm⟩
    · exact ⟨1,1,e.symm⟩
lemma mMono (h : L.M n A) (hl : n ≤ m) : L.M m A := fun i j => L.mono (h i j) hl
lemma mZero (n : ℕ) : L.M n 0 := fun _ _ => L.zero n
lemma mOne (n : ℕ) : L.M n 1 := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact L.one n
  · exact L.zero n
lemma mAdd (h : L.M n A) (g : L.M n B) : L.M n (A+B) :=
  fun i j => L.add (h i j) (g i j)
lemma mAdj (h : L.M n A) : L.M n A.adjugate := by
  intro i j
  rw [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact h 1 1
  · exact L.neg (h 0 1)
  · exact L.neg (h 1 0)
  · exact h 0 0
lemma mMul (h : L.M n A) (g : L.M m B) : L.M (n+m) (A*B) := by
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  exact L.add (L.mul (h _ _) (g _ _)) (L.mul (h _ _) (g _ _))
lemma mMul' (h : L.M n A) (g : L.M m B) {d} (hl : n+m ≤ d) : L.M d (A*B) :=
  L.mMono (L.mMul h g) hl
lemma mDet (h : L.M n A) : L.At (n+n) A.det := by
  rw [Matrix.det_fin_two]
  exact L.sub (L.mul (h _ _) (h _ _)) (L.mul (h _ _) (h _ _))
noncomputable def dist (A B : Mat K) := L.radius (A.adjugate*B)
lemma sym (A B : Mat K) : L.dist A B = L.dist B A := by
  have h (A B : Mat K) : L.dist A B ≤ L.dist B A := by
    apply L.mLe.mpr
    have e := L.mAdj (L.rad (B.adjugate*A))
    rw [Matrix.adjugate_mul_distrib,Matrix.adjugate_adjugate B (by simp)] at e
    simpa [Mat,dist] using e
  exact le_antisymm (h A B) (h B A)
end Uniform
end RibbonProof

namespace RibbonProof
open TrivSqZeroExt
variable {K : Type} [Field K]
abbrev DM (K : Type) := Mat (DualNumber K)
noncomputable def ordinary (g : DM K) : Mat K := Matrix.of fun i j => fst (g i j)
noncomputable def ribbon (g : DM K) : Mat K := Matrix.of fun i j => snd (g i j)
noncomputable def liftM (g : Mat K) : DM K := (inlHom K K).mapMatrix g
noncomputable def pureZ (Z : Mat K) : DM K :=
  1 + Matrix.of fun i j => inr (Z i j)
lemma dExt {A B : DM K} (h : ordinary A = ordinary B) (g : ribbon A = ribbon B) : A = B :=
  Matrix.ext fun i j => TrivSqZeroExt.ext (congrFun (congrFun h i) j) (congrFun (congrFun g i) j)
@[simp] lemma ordLift (g : Mat K) : ordinary (liftM g) = g := rfl
@[simp] lemma ribLift (g : Mat K) : ribbon (liftM g) = 0 := rfl
@[simp] lemma ordZ (Z : Mat K) : ordinary (pureZ Z) = 1 := by
  ext i j
  simp [ordinary,pureZ,Matrix.one_apply,apply_ite fst]
@[simp] lemma ribZ (Z : Mat K) : ribbon (pureZ Z) = Z := by
  ext i j
  simp [ribbon,pureZ,Matrix.one_apply,apply_ite snd]
@[simp] lemma liftOne : liftM (1 : Mat K) = 1 := map_one _
@[simp] lemma liftMul (g h : Mat K) : liftM (g*h) = liftM g * liftM h := map_mul _ _ _
@[simp] lemma liftDet (g : Mat K) : (liftM g).det = inlHom K K g.det :=
  (RingHom.map_det _ _).symm
@[simp] lemma z0 : pureZ (0 : Mat K) = 1 := by simp [pureZ];rfl
@[simp] lemma ordMul (g h : DM K) : ordinary (g*h) = ordinary g * ordinary h := by
  ext i j
  rw [ordinary,Matrix.of_apply,Matrix.mul_apply,Fin.sum_univ_two,fst_add,fst_mul,fst_mul,
    Matrix.mul_apply,Fin.sum_univ_two]
  rfl
@[simp] lemma ribMul (g h : DM K) : ribbon (g*h) = ordinary g * ribbon h + ribbon g * ordinary h := by
  ext i j
  rw [ribbon,Matrix.of_apply,Matrix.mul_apply,Fin.sum_univ_two,snd_add,DualNumber.snd_mul,
    DualNumber.snd_mul]
  simp [Matrix.mul_apply,Fin.sum_univ_two,ribbon,ordinary];ring
lemma zAdd (Z W : Mat K) : pureZ (Z+W) = pureZ Z * pureZ W := by
  apply dExt <;> simp [add_comm]
lemma transport (g Z : Mat K) (hd : g.det=1) :
    liftM g * pureZ Z = pureZ (g*Z*g.adjugate) * liftM g := by
  apply dExt <;> simp [mul_assoc,adj_one hd]
lemma fstDet (g : DM K) : (ordinary g).det = fst g.det := by
  rw [Matrix.det_fin_two,Matrix.det_fin_two,fst_sub,fst_mul,fst_mul];rfl
lemma decompose (g : DM K) (hd : g.det=1) :
    g = pureZ (ribbon g*(ordinary g).adjugate)*liftM (ordinary g) := by
  have h : (ordinary g).det = 1 := by rw [fstDet,hd];rfl
  apply dExt <;> simp [mul_assoc,adj_one h]
lemma zDet (Z : Mat K) : (pureZ Z).det = 1 ↔ Z 0 0 + Z 1 1 = 0 := by
  have h : (pureZ Z).det = (⟨1,Z 0 0 + Z 1 1⟩ : DualNumber K) := by
    rw [Matrix.det_fin_two]
    apply TrivSqZeroExt.ext
    · rw [fst_sub,fst_mul,fst_mul];simp [pureZ]
    · rw [snd_sub,DualNumber.snd_mul,DualNumber.snd_mul];simp [pureZ,add_comm]
  rw [h]
  exact ⟨fun e => congrArg snd e,fun e => TrivSqZeroExt.ext rfl e⟩
end RibbonProof

namespace RibbonProof
variable {K : Type} [Field K] {s : K} {O : Subring K}
structure Stop (K : Type) [Field K] where
  g : Mat K
  u : Mat K
  t : ℕ
  w : ℕ
noncomputable def Stop.z (a : Stop K) := a.g*a.u*a.g.adjugate
noncomputable def residue (l : List (Stop K)) := (l.map Stop.z).sum
namespace Uniform
variable (L : Uniform s O)
def valid (a : Stop K) := a.g.det = 1 ∧ a.w ≤ 1 ∧ L.M a.w a.u ∧
  a.u 0 0 + a.u 1 1 = 0 ∧ L.M a.t a.g
def apart (a b : Stop K) := a = b ∨
  a.t + a.w + L.dist a.g b.g ≤ b.t ∨ b.t + b.w + L.dist b.g a.g ≤ a.t
structure Path (n : ℕ) (G : Mat K) (l : List (Stop K)) : Prop where
  det : G.det = 1
  start : L.M n G
  good : ∀ a ∈ l, L.valid a
  sep : ∀ a ∈ l, ∀ b ∈ l, L.apart a b
  finish : ∀ a ∈ l, a.t + a.w + L.dist a.g G ≤ n
def Walk (n : ℕ) (H : DM K) : Prop :=
  ∀ m G l, L.Path m G l →
  ∃ G' l', L.Path (m+n) G' l' ∧
    pureZ (residue l)*liftM G*H = pureZ (residue l')*liftM G'
lemma walkMul {n m : ℕ} {A B : DM K} (h : L.Walk n A) (g : L.Walk m B) :
    L.Walk (n+m) (A*B) := by
  intro r P l hp
  obtain ⟨Q,u,hq,eq⟩ := h r P l hp
  obtain ⟨R,v,hr,er⟩ := g _ Q u hq
  exact ⟨R,v,by rw [← Nat.add_assoc];exact hr,by rw [← mul_assoc,eq,er]⟩

lemma move {n : ℕ} {A : Mat K} (hd : A.det=1) (hm : L.M n A) : L.Walk n (liftM A) := by
  intro m G l hp
  refine ⟨G*A,l,⟨by rw [Matrix.det_mul,hp.det,hd,one_mul],L.mMul hp.start hm,
    hp.good,hp.sep,?_⟩,by rw [liftMul,mul_assoc]⟩
  intro a ha
  have h : L.dist a.g (G*A) ≤ L.dist a.g G + n := by
    unfold dist
    rw [← mul_assoc]
    exact L.mLe.mpr (L.mMul (L.rad _) hm)
  have := hp.finish a ha
  omega
lemma stationary {w : ℕ} (hw : w ≤ 1) {U : Mat K} (ht : U 0 0 + U 1 1 = 0)
    (hu : L.M w U) : L.Walk w (pureZ U) := by
  intro m G l hp
  let a : Stop K := ⟨G,U,m,w⟩
  have he : L.dist G G = 0 := Nat.eq_zero_of_le_zero (L.mLe.mpr (by rw [adj_one hp.det];exact L.mOne _))
  refine ⟨G,a::l,⟨hp.det,L.mMono hp.start (by omega),?_,?_,?_⟩,?_⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl|h
    · exact ⟨hp.det,hw,hu,ht,hp.start⟩
    · exact hp.good _ h
  · intro b hb c hc
    rcases List.mem_cons.mp hb with rfl|h <;> rcases List.mem_cons.mp hc with rfl|g
    · exact .inl rfl
    · exact .inr (.inr (hp.finish _ g))
    · exact .inr (.inl (hp.finish _ h))
    · exact hp.sep _ h _ g
  · intro b hb
    rcases List.mem_cons.mp hb with rfl|h
    · change m+w+L.dist G G ≤ m+w
      rw [he,Nat.add_zero]
    · exact (hp.finish _ h).trans (by omega)
  · have er : residue (a::l) = residue l + G*U*G.adjugate := by
      simp only [residue,List.map_cons,List.sum_cons,add_comm,Stop.z,a]
    rw [er,zAdd,mul_assoc,transport _ _ hp.det,← mul_assoc]
end Uniform
end RibbonProof

namespace RibbonProof
open TrivSqZeroExt
variable {K : Type} [Field K] {s : K} {O : Subring K}
def dO (O : Subring K) : Subring (DualNumber K) := {
  carrier := {x | fst x ∈ O ∧ snd x ∈ O}
  zero_mem' := ⟨O.zero_mem,O.zero_mem⟩
  one_mem' := ⟨O.one_mem,O.zero_mem⟩, add_mem' := fun hx hy =>
    ⟨O.add_mem hx.1 hy.1,O.add_mem hx.2 hy.2⟩
  neg_mem' := fun hx => ⟨O.neg_mem hx.1,O.neg_mem hx.2⟩
  mul_mem' := fun hx hy => ⟨O.mul_mem hx.1 hy.1,
    O.add_mem (O.mul_mem hx.1 hy.2) (O.mul_mem hx.2 hy.1)⟩ }
namespace Uniform
variable (L : Uniform s O) {n : ℕ} {A B : DM K}
def bound (n : ℕ) (A : DM K) := A.det = 1 ∧
  ∀ i j, L.At n (fst (A i j)) ∧ L.At n (snd (A i j))
def chain (n : ℕ) (g : DM K) :=
  ∃ (A : Fin n → DM K) (B : DM K), (∀ i, L.bound 1 (A i)) ∧ L.bound 0 B ∧
    (List.ofFn A).prod = g*B
lemma bound0 : L.bound 0 A ↔ frame (dO O) A := by
  simp only [bound,L.at0]
  rfl
lemma dualStationary (hn : n ≤ 1) (ha : L.bound n A) (hg : L.M 0 (ordinary A)) :
    L.Walk n A := by
  have hd : (ordinary A).det = 1 := by rw [fstDet,ha.1];rfl
  have hu : L.M n (ribbon A * (ordinary A).adjugate) :=
    L.mMul' (A:=ribbon A) (fun i j => (ha.2 i j).2) (L.mAdj hg) (by omega)
  have he := congrArg Matrix.det (decompose A ha.1)
  rw [ha.1,Matrix.det_mul,liftDet,hd,map_one,mul_one] at he
  have h := L.walkMul (L.stationary hn ((zDet _).mp he.symm) hu) (L.move hd hg)
  rw [Nat.add_zero,← decompose A ha.1] at h
  exact h
lemma dualFrame (h : frame (dO O) A) : L.Walk 0 A := by
  have hb := L.bound0.mpr h
  exact L.dualStationary (by omega) hb (fun i j => (hb.2 i j).1)
lemma dualUnit (x : DualNumber K) (hx : L.At 1 (fst x)) (hy : L.At 1 (snd x))
    (hn : ¬ L.At 0 (fst x)) :
    ∃ z ∈ dO O, inlHom K K s * x * z = 1 := by
  let a := s*fst x
  let b := s*snd x
  have ha : a ∈ O := by simpa [At,a] using hx
  have hb : b ∈ O := by simpa [At,b] using hy
  have h0 : fst x ∉ O := fun h => hn (L.at0.mpr h)
  have hu : a⁻¹ ∈ O := by
    apply L.unit a ha
    rintro ⟨v,hv,he⟩
    exact h0 ((mul_left_cancel₀ L.nz he).symm ▸ hv)
  have h1 : a*a⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_ne_zero L.nz (fun h => h0 (h.symm ▸ O.zero_mem)))
  refine ⟨⟨a⁻¹,-b*(a⁻¹)^2⟩,⟨hu,O.mul_mem (O.neg_mem hb) (O.pow_mem hu _)⟩,?_⟩
  apply TrivSqZeroExt.ext
  · exact h1
  · change a*(-b*(a⁻¹)^2)+(b+0*fst x)*a⁻¹=0
    calc
      _ = b*a⁻¹*(1-a*a⁻¹) := by ring
      _ = 0 := by rw [h1];ring
end Uniform
end RibbonProof

namespace RibbonProof
open TrivSqZeroExt
variable {K : Type} [Field K] {s : K} {O : Subring K}
namespace Uniform
variable (L : Uniform s O) {n : ℕ} {A B : DM K}
lemma stepWalk (ha : L.bound 1 A) : L.Walk 1 A := by
  by_cases hg : L.M 0 (ordinary A)
  · exact L.dualStationary le_rfl ha hg
  unfold M at hg
  push Not at hg
  obtain ⟨i,j,hn⟩ := hg
  let t := inlHom K K s
  have hdet : (t • A).det = t^2 := by rw [Matrix.det_smul,ha.1,mul_one,Fintype.card_fin]
  have hA : integral (dO O) (t • A) := by
    intro a b
    have h := ha.2 a b
    change s * fst (A a b) ∈ O ∧ s * snd (A a b) + 0*fst (A a b) ∈ O
    simpa [At] using h
  obtain ⟨z,hz,hu⟩ := L.dualUnit _ (ha.2 i j).1 (ha.2 i j).2 hn
  obtain ⟨P,Q,hp,hq,he⟩ := outerFrame (dO O) (t • A) t hdet hA i j z hz hu
  let D : Mat K := !![s⁻¹,0;0,s]
  have hd : D.det=1 := by simp [D,Matrix.det_fin_two,L.nz]
  have hm : L.M 1 D := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [D,At,L.nz,O.mul_mem L.mem L.mem]
  have hs : t • liftM D = !![1,0;0,t^2] := by
    ext a b : 1
    fin_cases a <;> fin_cases b <;>
      simp [liftM,D,smul_eq_mul,t,← map_mul,← map_pow,L.nz,pow_two]
    change inlHom K K s * inlHom K K s⁻¹ = 1
    rw [← map_mul,mul_inv_cancel₀ L.nz,map_one]
  have h' : A = P * liftM D * Q := by
    rw [← hs] at he
    have hh : P * (t • liftM D) * Q = t • (P*liftM D*Q) := by
      ext a b : 1
      simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul]
      ring
    rw [hh] at he
    have inv : inlHom K K s⁻¹ * t = 1 := by
      unfold t;rw [← map_mul,inv_mul_cancel₀ L.nz,map_one]
    have e := congrArg (fun g : DM K => (inlHom K K s⁻¹) • g) he
    simpa only [smul_smul,inv,one_smul] using e
  rw [h']
  exact L.walkMul (L.walkMul (L.dualFrame hp) (L.move hd hm)) (L.dualFrame hq)
lemma wordWalk (A : Fin n → DM K) (ha : ∀ i, L.bound 1 (A i)) :
    L.Walk n (List.ofFn A).prod := by
  induction n with
  | zero =>
    rw [List.ofFn_zero,List.prod_nil,← liftOne]
    exact L.move Matrix.det_one (L.mOne _)
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons]
    have h := L.walkMul (L.stepWalk (ha 0)) (ih _ (fun i => ha i.succ))
    rw [Nat.add_comm] at h
    exact h
lemma inverseB (A : DM K) (h : frame (dO O) A) : frame (dO O) A.adjugate :=
  inverseFrame (dO O) h
lemma reduceTail {H B P : DM K} (he : P = H*B) (hB : B.det=1) (h : L.Walk n P)
    (g : L.Walk 0 B.adjugate) : L.Walk n H := by
  have hh := L.walkMul h g
  have eq : P * B.adjugate = H := by rw [he,mul_assoc,Matrix.mul_adjugate,hB,one_smul,mul_one]
  rw [eq] at hh
  exact hh
lemma unpackChain (Z : Mat K) (h : L.chain n (pureZ Z)) : L.Walk n (pureZ Z) := by
  obtain ⟨A,B,ha,hb,he⟩ := h
  have hb' : frame (dO O) B := L.bound0.mp hb
  have hB : L.Walk 0 B.adjugate := L.dualFrame (inverseB B hb')
  exact L.reduceTail he hb.1 (L.wordWalk A ha) hB
lemma walkResult {H : DM K} (w : L.Walk n H) :
    ∃ G l, L.Path n G l ∧ H = pureZ (residue l)*liftM G := by
  have ht : L.Path 0 1 [] := ⟨Matrix.det_one,L.mOne _,by simp,by simp,by simp⟩
  obtain ⟨G,l,hp,eq⟩ := w 0 1 [] ht
  rw [Nat.zero_add] at hp
  rw [show residue ([] : List (Stop K)) = 0 from rfl,z0,liftOne,one_mul,one_mul] at eq
  exact ⟨G,l,hp,eq⟩
lemma closedWalk (Z : Mat K) (h : L.chain n (pureZ Z)) :
    ∃ l, L.Path n 1 l ∧ residue l = Z := by
  obtain ⟨G,l,hp,eq⟩ := L.walkResult (L.unpackChain Z h)
  have e := congrArg ordinary eq
  rw [ordZ,ordMul,ordZ,ordLift,one_mul] at e
  rw [← e,liftOne,mul_one] at eq
  rw [← e] at hp
  have he := congrArg ribbon eq
  rw [ribZ,ribZ] at he
  exact ⟨l,hp,he.symm⟩
end Uniform
end RibbonProof

namespace RibbonProof
variable {K : Type} [Field K] {s : K} {O : Subring K}
noncomputable def tr2 (A : Mat K) := A 0 0 + A 1 1
lemma trSwap (A B : Mat K) : tr2 (A*B) = tr2 (B*A) := by
  simp [tr2,Matrix.mul_apply,Fin.sum_univ_two];ring
lemma detAdd (A B : Mat K) : (A+B).det = A.det + B.det + tr2 (A.adjugate*B) := by
  simp [tr2,Matrix.adjugate_fin_two,Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_two];ring
namespace Uniform
variable (L : Uniform s O) {n : ℕ}
lemma stopDet (a : Stop K) (ha : L.valid a) (hn : 2 ≤ n) : L.At n a.z.det := by
  rw [Stop.z,Matrix.det_mul,Matrix.det_mul,det_adj ha.1,ha.1,one_mul,mul_one]
  exact L.mono (L.mDet ha.2.2.1) (by have := ha.2.1;omega)
lemma stopCross (a b : Stop K) (ha : L.valid a) (hb : L.valid b)
    (hr : 2*L.dist a.g b.g + a.w+b.w ≤ n) :
    L.At n (tr2 (a.z.adjugate*b.z)) := by
  have he : a.g.adjugate.adjugate = a.g := by
    rw [Matrix.adjugate_adjugate a.g (by simp)]
    simp
  have eq : tr2 (a.z.adjugate*b.z) =
      tr2 (a.u.adjugate*(a.g.adjugate*b.g)*b.u*(b.g.adjugate*a.g)) := by
    rw [Stop.z,Stop.z,Matrix.adjugate_mul_distrib,Matrix.adjugate_mul_distrib,he]
    simp only [mul_assoc]
    rw [trSwap a.g]
    simp only [mul_assoc]
  rw [eq]
  have hm : L.M n (a.u.adjugate*(a.g.adjugate*b.g)*b.u*(b.g.adjugate*a.g)) :=
    L.mMul' (L.mMul (L.mMul (L.mAdj ha.2.2.1) (L.rad _)) hb.2.2.1) (L.rad _)
      (by change a.w + L.dist a.g b.g + b.w + L.dist b.g a.g ≤ n
          rw [L.sym b.g a.g];omega)
  exact L.add (hm _ _) (hm _ _)
lemma detResidue (l : List (Stop K)) (hn : 2 ≤ n) (hv : ∀ a ∈ l, L.valid a)
    (hb : ∀ a ∈ l, ∀ b ∈ l, 2*L.dist a.g b.g+a.w+b.w ≤ n) :
    L.At n (residue l).det := by
  induction l with
  | nil => simpa [residue,Mat] using L.zero n
  | cons a l ih =>
    have he : residue (a::l) = a.z + residue l := by simp only [residue,List.map_cons,List.sum_cons]
    rw [he,detAdd]
    have ha := hv a (by simp)
    refine L.add (L.add (L.stopDet _ ha hn)
      (ih (fun b h => hv b (by simp [h])) (fun b h c g => hb b (by simp [h]) c (by simp [g])))) ?_
    have cr (q : List (Stop K)) (hq : q ⊆ l) : L.At n (tr2 (a.z.adjugate*residue q)) := by
      induction q with
      | nil => simpa [residue,tr2] using L.zero n
      | cons b q ih =>
        have h : b ∈ l := hq (by simp)
        have h' : tr2 (a.z.adjugate * residue (b::q)) =
            tr2 (a.z.adjugate*b.z) + tr2 (a.z.adjugate*residue q) := by
          simp [residue,tr2,mul_add];ring
        rw [h']
        exact L.add (L.stopCross a b ha (hv b (by simp [h])) (hb a (by simp) b (by simp [h])))
          (ih (fun _ hg => hq (List.mem_cons_of_mem _ hg)))
    exact cr l (List.Subset.refl _)
end Uniform
end RibbonProof

namespace RibbonProof.Uniform
variable {K : Type} [Field K] {s : K} {O : Subring K} (L : Uniform s O)
variable {n : ℕ} {l : List (Stop K)}
lemma selfDist {g : Mat K} (hd : g.det=1) : L.dist g g = 0 :=
  Nat.eq_zero_of_le_zero (L.mLe.mpr (by rw [adj_one hd];exact L.mOne _))
lemma origin (g : Mat K) : L.dist g 1 = L.radius g := by
  rw [L.sym,dist,Matrix.adjugate_one,one_mul]
lemma ahead (h : L.Path n 1 l) {a b : Stop K} (ha : a ∈ l) (hb : b ∈ l) :
    L.radius a.g + b.w + L.radius b.g + a.w + L.dist a.g b.g ≤ n
      ∨ a.t + a.w + L.dist a.g b.g > b.t := by
  have h1 := L.mLe.mpr (h.good _ ha).2.2.2.2
  have h2 := h.finish b hb
  rw [L.origin] at h2
  omega
lemma across (h : L.Path n 1 l) {a b : Stop K} (ha : a ∈ l) (hb : b ∈ l)
    (hab : a ≠ b) :
    L.dist a.g b.g + a.w + b.w + L.radius a.g + L.radius b.g ≤ n := by
  have h1 := L.mLe.mpr (h.good _ ha).2.2.2.2
  have h2 := L.mLe.mpr (h.good _ hb).2.2.2.2
  have h3 := h.finish a ha
  have h4 := h.finish b hb
  rw [L.origin] at h3 h4
  have h5 := (h.sep a ha b hb).resolve_left hab
  rw [L.sym b.g a.g] at h5
  omega
lemma radSum (a b : Mat K) : L.dist a b ≤ L.radius a + L.radius b :=
  L.mLe.mpr (L.mMul (L.mAdj (L.rad _)) (L.rad _))
lemma pairCost (h : L.Path n 1 l) (hn : 2 ≤ n) (a : Stop K) (ha : a ∈ l)
    (b : Stop K) (hb : b ∈ l) : 2*L.dist a.g b.g+a.w+b.w ≤ n := by
  by_cases he : a=b
  · subst b
    rw [L.selfDist (h.good _ ha).1]
    have := (h.good _ ha).2.1
    omega
  have := L.across h ha hb he
  have := L.radSum a.g b.g
  omega
lemma around (h : L.Path n 1 l) {a b : Stop K} (ha : a ∈ l) (hb : b ∈ l) :
    L.dist b.g a.g + b.t+b.w ≤ n + a.t := by
  have h1 := L.mLe.mpr (h.good _ ha).2.2.2.2
  have h2 := h.finish b hb
  rw [L.origin] at h2
  have := L.radSum b.g a.g
  omega
lemma triangleCost (h : L.Path n 1 l) {a b c : Stop K} (ha : a ∈ l) (hb : b ∈ l)
    (hc : c ∈ l) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    L.dist a.g b.g + L.dist a.g c.g + L.dist c.g b.g + a.w+b.w+c.w ≤ n := by
  have h1 := (h.sep a ha b hb).resolve_left hab
  have h2 := (h.sep a ha c hc).resolve_left hac
  have h3 := (h.sep b hb c hc).resolve_left hbc
  have ab := L.around h ha hb
  have ba := L.around h hb ha
  have ac := L.around h ha hc
  have ca := L.around h hc ha
  have bc := L.around h hb hc
  have cb := L.around h hc hb
  rw [L.sym b.g a.g] at ab h1
  rw [L.sym c.g a.g] at ac h2
  rw [L.sym b.g c.g] at cb h3
  omega
end RibbonProof.Uniform

namespace RibbonProof.Uniform
variable {K : Type} [Field K] {s : K} {O : Subring K} (L : Uniform s O)
variable {n r h : ℕ} {l : List (Stop K)}
lemma residueBound (hp : L.Path n 1 l) : L.M n (residue l) := by
  have he (a : Stop K) (ha : a ∈ l) : L.M n a.z := by
    have v := hp.good a ha
    have hf := hp.finish a ha
    rw [L.origin] at hf
    exact L.mMul' (L.mMul v.2.2.2.2 v.2.2.1) (L.mAdj (L.rad _)) hf
  clear hp
  induction l with
  | nil => exact L.mZero _
  | cons a l ih =>
    rw [residue,List.map_cons,List.sum_cons]
    exact L.mAdd (he a (by simp)) (ih (fun b h => he b (by simp [h])))
lemma largePair (hp : L.Path n 1 l) (hr : 2 ≤ r) (he : L.p (residue l).det = 2*r) :
    ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ 2*r ≤ 2*L.dist a.g b.g+a.w+b.w := by
  by_contra! hn
  have hdet : L.At (2*r-1) (residue l).det := by
    apply L.detResidue l (by omega) hp.good
    intro a ha b hb
    by_cases h : a=b
    · subst b
      rw [L.selfDist (hp.good a ha).1]
      have := (hp.good a ha).2.1
      omega
    · have := hn a ha b hb h
      omega
  have := L.le.mpr hdet
  omega
lemma branchBound (hp : L.Path n 1 l) (hr : 2 ≤ r) (hn : n+h < 3*r)
    {a b : Stop K} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b)
    (hd : 2*r ≤ 2*L.dist a.g b.g+a.w+b.w) :
    L.M (L.dist a.g b.g + (r-1)) (a.g.adjugate * residue l * b.g) := by
  have he (c : Stop K) (hc : c ∈ l) :
      L.M (L.dist a.g b.g + (r-1)) (a.g.adjugate*c.z*b.g) := by
    have cost : L.dist a.g c.g + c.w + L.dist c.g b.g ≤ L.dist a.g b.g + (r-1) := by
      have hw := (hp.good _ hc).2.1
      by_cases hac : a=c
      · subst c; rw [L.selfDist (hp.good _ ha).1];omega
      by_cases hbc : b=c
      · subst c; rw [L.selfDist (hp.good _ hb).1];omega
      have := L.triangleCost hp ha hb hc hab hac hbc
      omega
    rw [Stop.z,← mul_assoc,← mul_assoc,mul_assoc _ c.g.adjugate b.g]
    exact L.mMul' (L.mMul (L.rad _) (hp.good _ hc).2.2.1) (L.rad _) cost
  suffices ∀ q : List (Stop K), q ⊆ l →
      L.M (L.dist a.g b.g + (r-1)) (a.g.adjugate * residue q * b.g) from this l (List.Subset.refl _)
  intro q
  induction q with
  | nil => intro; rw [show residue ([] : List (Stop K)) = 0 from rfl,mul_zero,zero_mul];exact L.mZero _
  | cons c q ih =>
    intro hq
    rw [residue,List.map_cons,List.sum_cons,mul_add,add_mul]
    exact L.mAdd (he c (hq (by simp))) (ih (fun _ hg => hq (List.mem_cons_of_mem _ hg)))
end RibbonProof.Uniform

namespace RibbonProof
variable {K : Type} [Field K] {s : K} {O : Subring K}
noncomputable def tripleZ (t b c : K) : Mat K := !![t,b;c,t]
namespace Uniform
variable (L : Uniform s O) {l : List (Stop K)} {n r h : ℕ}
lemma offCost (hp : L.Path n 1 l) (hr : 2 ≤ r) (hd : L.p (residue l).det = 2*r)
    (t : K) (ht : L.p t = r) (W : Mat K) (hw : L.M h W)
    (he : residue l = t • (1 : Mat K) + W) : 3*r-h ≤ n := by
  by_contra! hn
  obtain ⟨a,ha,b,hb,hab,hd⟩ := L.largePair hp hr hd
  have hc := L.across hp ha hb hab
  have hw' : L.M (L.dist a.g b.g + (r-1)) (a.g.adjugate*W*b.g) :=
    L.mMul' (L.mMul (L.mAdj (L.rad _)) hw) (L.rad _) (by omega)
  have hz := L.branchBound hp hr (by omega : n+h < 3*r) ha hb hab hd
  rw [he,mul_add,add_mul,Matrix.mul_smul,mul_one,Matrix.smul_mul] at hz
  obtain ⟨i,j,hij⟩ := L.radiusEntry (a.g.adjugate*b.g)
  have H := L.sub (hz i j) (hw' i j)
  rw [Matrix.add_apply,add_sub_cancel_right,Matrix.smul_apply,smul_eq_mul,mul_comm] at H
  have hx : 0 < L.dist a.g b.g := by
    have := (hp.good _ ha).2.1
    have := (hp.good _ hb).2.1
    omega
  change L.p ((a.g.adjugate*b.g) i j) = L.dist a.g b.g at hij
  rw [← hij] at H hx
  have := L.le.mpr (L.cancel hx H)
  omega

lemma determinantJump {t b c : K} (ht : L.p t = r) (hb : L.p b < r) (hc : L.p c < r) :
    L.p (tripleZ t b c).det = 2*r := by
  have he : (tripleZ t b c).det = t*t-b*c := by simp [tripleZ,Matrix.det_fin_two]
  rw [he]
  apply le_antisymm (L.le.mpr (L.sub (L.mul' (L.atP _) (L.atP _) (by omega))
    (L.mul' (L.atP _) (L.atP _) (by omega))))
  by_contra! hn
  have hh := L.add (L.le.mp (show L.p (t*t-b*c) ≤ L.p t+(r-1) by omega))
    (L.mul' (L.atP b) (L.atP c) (by omega))
  rw [sub_add_cancel] at hh
  have := L.le.mpr (L.cancel (by omega : 0 < L.p t) hh)
  omega

noncomputable def bigN (t b c : K) := max (L.p t) (max (L.p b) (L.p c))
noncomputable def cost (t b c : K) :=
  let n := L.bigN t b c
  let h := max (L.p b) (L.p c)
  if n ≤ 1 then n else if h = n then max n (L.p (t^2+b*c)) else 3*n-h
lemma lower [CharP K 2] (t b c : K) (hc : L.chain n (pureZ (tripleZ t b c))) :
    L.cost t b c ≤ n := by
  obtain ⟨l,hp,he⟩ := L.closedWalk _ hc
  have hm := L.residueBound hp
  rw [he] at hm
  have ht : L.p t ≤ n := L.le.mpr (hm 0 0)
  have hb : L.p b ≤ n := L.le.mpr (hm 0 1)
  have hc' : L.p c ≤ n := L.le.mpr (hm 1 0)
  have h : L.bigN t b c ≤ n := max_le ht (max_le hb hc')
  unfold cost
  dsimp only
  split
  · exact h
  split
  · have hn : 2 ≤ n := by omega
    have hd := L.detResidue l hn hp.good (L.pairCost hp hn)
    rw [he,tripleZ,Matrix.det_fin_two] at hd
    change L.At n (t*t-b*c) at hd
    rw [sub_eq_add_neg,CharTwo.neg_eq,← pow_two] at hd
    exact max_le h (L.le.mpr hd)
  · unfold bigN at *
    have e : max (L.p b) (L.p c) < L.p t := by omega
    rw [max_eq_left e.le]
    refine L.offCost hp (by omega) ?_ t rfl (tripleZ 0 b c) ?_ ?_
    · rw [he];exact L.determinantJump rfl (lt_of_le_of_lt (le_max_left _ _) e)
        (lt_of_le_of_lt (le_max_right _ _) e)
    · intro i j
      fin_cases i <;> fin_cases j
      · exact L.zero _
      · exact L.le.mp (le_max_left _ _)
      · exact L.le.mp (le_max_right _ _)
      · exact L.zero _
    · rw [he]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [tripleZ,Matrix.one_apply]
end Uniform
end RibbonProof

namespace RibbonProof
open PowerSeries
variable {k : Type} [Field k] {m : ℕ}
noncomputable def coeffs (z : V m → k) (i : Fin 3) :=
  ∑ j : Fin m, incK k (C (z (i,j))) / (unif k) ^ (j.val + 1)
lemma coeffsScale (z : V m → k) (i : Fin 3) :
    (unif k)^m * coeffs z i = incK k (readV z i) := by
  have he : readV z i = ∑ j : Fin m, C (z (i,j)) * X^j.rev.val := by
    ext n
    rw [map_sum]
    by_cases hn : n < m
    · let a : Fin m := ⟨n,hn⟩
      rw [Finset.sum_eq_single a.rev]
      · rw [Fin.rev_rev,readV,series,coeff_mk,dite_eq_left hn,coeff_C_mul_X_pow]
        simp [a]
      · intro b _ hb
        have he : b.rev.val ≠ n := by
          intro h
          have hh : b.rev = a := Fin.ext h
          exact hb (by rw [← hh,Fin.rev_rev])
        rw [coeff_C_mul_X_pow];simp only [ite_eq_right (Ne.symm he),ite_eq_right he]
      · simp
    · rw [readV,series,coeff_mk,dite_eq_right hn]
      symm
      apply Finset.sum_eq_zero
      intro b _
      have h : b.rev.val ≠ n := by have := b.rev.isLt;omega
      rw [coeff_C_mul_X_pow];simp only [ite_eq_right (Ne.symm h),ite_eq_right h]
  rw [he,map_sum,coeffs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_pow]
  have hs : unif k ^ (j.val+1) ≠ 0 := pow_ne_zero _ (base k).nz
  change _ = incK k (C _) * (unif k)^j.rev.val
  apply mul_right_cancel₀ hs
  rw [mul_assoc,div_mul_cancel₀ _ hs,mul_assoc,← pow_add,show j.rev.val+(j.val+1) = m by
    simp [Fin.rev],mul_comm]
lemma pCoeffs (z : V m → k) (i : Fin 3) : (base k).p (coeffs z i) ≤ m :=
  (base k).le.mpr ⟨readV z i,(coeffsScale z i).symm⟩
lemma pUnit (z : V m → k) (i : Fin 3) (hu : unitAt z i) (hm : 0 < m) :
    (base k).p (coeffs z i) = m := by
  apply le_antisymm (pCoeffs _ _)
  by_contra! h
  obtain ⟨a,ha⟩ := (base k).le.mp (show (base k).p (coeffs z i) ≤ m-1 by omega)
  have he : X ∣ readV z i := by
    refine ⟨a,injK k ?_⟩
    rw [← coeffsScale,map_mul,ha]
    change _ = unif k * (unif k ^ (m-1) * _)
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hm]
  exact (isUnit_iff_constantCoeff.mp hu).ne_zero (X_dvd_iff.mp he)
lemma pDet (z : V m → k) :
    (base k).p (coeffs z 0 ^ 2 + coeffs z 1 * coeffs z 2) ≤ m ↔ locus z := by
  let x := coeffs z 0 ^ 2 + coeffs z 1 * coeffs z 2
  have he : incK k (formV (readV z)) = unif k ^ m * (unif k ^ m*x) := by
    rw [formV,map_add,map_pow,map_mul,← coeffsScale,← coeffsScale,← coeffsScale]
    unfold x;ring
  rw [(base k).le]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,injK k ?_⟩
    rw [he,map_mul,map_pow,ha]
  · rintro ⟨a,ha⟩
    refine ⟨a,mul_left_cancel₀ (pow_ne_zero m (base k).nz) ?_⟩
    rw [ha,map_mul,map_pow] at he
    exact he
end RibbonProof

namespace RibbonProof
variable {R : Type} [CommRing R] (O : Subring R)

lemma pathFromChart (s u : R) (su : s*u=1) (hs : s ∈ O)
    (m : ℕ) (hm : m ≠ 0) (g L N : Mat R) (hl : frame O L) (hn : frame O N)
    (eq : s^m • g = L * !![1,0;0,(s^m)^2] * N) :
    ∃ (A : Fin m → Mat R) (B : Mat R),
      (∀ j, (A j).det = 1 ∧ integral O (s • A j)) ∧ frame O B ∧
      (List.ofFn A).prod = g * B := by
  let D : Mat R := !![u,0;0,s]
  have hD : D.det = 1 := by simp [D,Matrix.det_fin_two,mul_comm u s,su]
  have hdi : integral O (s • D) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [D,smul_eq_mul,su,O.mul_mem hs hs]
  have dp (n : ℕ) : D^n = !![u^n,0;0,s^n] := by
    induction n with
    | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
    | succ n ih =>
      rw [pow_succ,ih]
      simp [D,Matrix.mul_fin_two,pow_succ]
  have ds : s^m • D^m = !![1,0;0,(s^m)^2] := by
    rw [dp]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [smul_eq_mul,← mul_pow,su,pow_two]
  have form : g = L * D^m * N := by
    rw [← ds,mul_smul_comm,smul_mul_assoc] at eq
    have h := congrArg (fun X : Mat R => u^m • X) eq
    simpa only [smul_smul,← mul_pow,mul_comm u s,su,one_pow,one_smul] using h
  have endeq : g * N.adjugate = L * D^m := by
    rw [form,mul_assoc,Matrix.mul_adjugate,hn.1,one_smul,mul_one]
  cases m with
  | zero => exact (hm rfl).elim
  | succ n =>
    let A : Fin (n+1) → Mat R := Fin.cons (L*D) (fun _ => D)
    refine ⟨A,N.adjugate,?_,inverseFrame O hn,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero =>
        change (L*D).det = 1 ∧ integral O (s • (L*D))
        rw [Matrix.det_mul,hl.1,hD,one_mul,← mul_smul_comm]
        exact ⟨rfl,imul O hl.2 hdi⟩
      | succ j => exact ⟨hD,hdi⟩
    · rw [endeq,List.ofFn_succ,List.prod_cons,pow_succ',← mul_assoc]
      simp [A,List.ofFn_const]
end RibbonProof

namespace RibbonProof.Uniform
variable {K : Type} [Field K] {s : K} {O : Subring K} (L : Uniform s O)
inductive Steps : ℕ → DM K → Prop where
  | zero {G} : L.bound 0 G → Steps 0 G
  | cons {A G n} : L.bound 1 A → Steps n G → Steps (n+1) (A*G)

variable {A B G : DM K} {n m : ℕ}
lemma bMul {n m} (ha : L.bound n A) (hb : L.bound m B) : L.bound (n+m) (A*B) := by
  refine ⟨by rw [Matrix.det_mul,ha.1,hb.1,one_mul],?_⟩
  have h1 : L.M n (ordinary A) := fun i j => (ha.2 i j).1
  have h2 : L.M n (ribbon A) := fun i j => (ha.2 i j).2
  have g1 : L.M m (ordinary B) := fun i j => (hb.2 i j).1
  have g2 : L.M m (ribbon B) := fun i j => (hb.2 i j).2
  have hf := L.mMul h1 g1
  have hg := L.mAdd (L.mMul h1 g2) (L.mMul h2 g1)
  rw [← ordMul] at hf
  rw [← ribMul] at hg
  exact fun i j => ⟨hf i j,hg i j⟩
lemma bLift (P : Mat K) (hd : P.det=1) (h : L.M n P) : L.bound n (liftM P) :=
  ⟨by rw [liftDet,hd,map_one],fun i j => ⟨h i j,L.zero _⟩⟩
lemma bOne (n : ℕ) : L.bound n 1 := by
  rw [← liftOne]
  exact L.bLift 1 Matrix.det_one (L.mOne _)
lemma stepsOne (ha : L.bound 1 A) : L.Steps 1 A := by
  simpa only [mul_one] using Steps.cons ha (Steps.zero (L.bOne 0))
lemma preStep (ha : L.bound 0 A) (hg : L.Steps n G) : L.Steps n (A*G) := by
  cases hg with
  | zero h => exact .zero (L.bMul ha h)
  | cons h hx => rw [← mul_assoc];exact .cons (L.bMul ha h) hx
lemma stepsMul (ha : L.Steps n A) (hb : L.Steps m B) : L.Steps (n+m) (A*B) := by
  induction ha with
  | zero h => rw [Nat.zero_add];exact L.preStep h hb
  | @cons x g l h _ ih =>
    rw [mul_assoc,Nat.succ_add]
    exact .cons h ih
lemma stepsMono (ha : L.Steps n A) (hn : n ≤ m) : L.Steps m A := by
  induction m,hn using Nat.le_induction with
  | base => exact ha
  | succ k _ ih => simpa only [one_mul] using Steps.cons (L.bOne 1) ih
lemma finishSteps (ha : L.Steps n A) : L.chain n A := by
  induction ha with
  | @zero g hg =>
    refine ⟨Fin.elim0,g.adjugate,fun i => Fin.elim0 i,L.bound0.mpr (inverseB g (L.bound0.mp hg)),?_⟩
    rw [List.ofFn_zero,List.prod_nil,Matrix.mul_adjugate,hg.1,one_smul]
  | @cons x g l hx hg ih =>
    obtain ⟨u,b,hu,hb,he⟩ := ih
    refine ⟨Fin.cons x u,b,?_,hb,?_⟩
    · intro i;refine Fin.cases ?_ (fun j => ?_) i
      · exact hx
      · simpa using hu j
    · rw [List.ofFn_succ,List.prod_cons,Fin.cons_zero]
      simp only [Fin.cons_succ,he,mul_assoc]
lemma ofChain (ha : L.chain n A) : L.Steps n A := by
  obtain ⟨v,b,hv,hb,he⟩ := ha
  have h : L.Steps n ((List.ofFn v).prod*b.adjugate) := by
    clear he
    induction n with
    | zero =>
      rw [List.ofFn_zero,List.prod_nil,one_mul]
      exact .zero (L.bound0.mpr (inverseB b (L.bound0.mp hb)))
    | succ n ih =>
      rw [List.ofFn_succ,List.prod_cons,mul_assoc]
      exact .cons (hv 0) (ih _ (fun i => hv i.succ))
  rw [he,mul_assoc,Matrix.mul_adjugate,hb.1,one_smul,mul_one] at h
  exact h
end RibbonProof.Uniform

namespace RibbonProof.Uniform
variable {K : Type} [Field K] {s : K} {O : Subring K} (L : Uniform s O) {n : ℕ}
lemma travel (A : Mat K) (hd : A.det=1) (ha : L.M n A) : L.Steps n (liftM A) := by
  apply L.stepsMono _ (L.mLe.mpr ha)
  let m := L.radius A
  change L.Steps m _
  by_cases hm : m=0
  · rw [hm]
    exact .zero (L.bLift A hd (by rw [← hm];exact L.rad A))
  obtain ⟨i,j,h⟩ := L.radiusEntry A
  have hp : 0 < L.p (A i j) := by rw [h];exact Nat.pos_of_ne_zero hm
  have he : (s^m • A).det = (s^m)^2 := by rw [Matrix.det_smul,hd,mul_one,Fintype.card_fin]
  have hi : integral O (s^m • A) := fun i j => L.rad A i j
  have hz : (s^m*A i j)⁻¹ ∈ O := by
    have := L.recInv hp
    rw [h] at this
    exact this
  have inv : (s^m • A) i j * (s^m*A i j)⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero m L.nz) (L.nonzero hp))
  obtain ⟨P,Q,hp,hq,hA⟩ := outerFrame O _ _ he hi i j _ hz inv
  obtain ⟨v,B,hv,hB,hvB⟩ := pathFromChart O s s⁻¹ (mul_inv_cancel₀ L.nz) L.mem m hm A P Q hp hq hA
  apply L.ofChain
  refine ⟨fun i => liftM (v i),liftM B,fun i => L.bLift _ (hv i).1 ?_,
    L.bLift _ hB.1 (fun a b => L.at0.mpr (hB.2 a b)),?_⟩
  · intro a b
    unfold At
    rw [pow_one]
    exact (hv i).2 a b
  · let f : Mat K →+* DM K := (TrivSqZeroExt.inlHom K K).mapMatrix
    have eq := congrArg f hvB
    rw [map_mul,map_list_prod,List.map_ofFn] at eq
    exact eq
lemma deliver (Z : Mat K) (hz : Z 0 0 + Z 1 1=0) (hn : n ≤ 1) (h : L.M n Z) :
    L.Steps n (pureZ Z) := by
  have hb : L.bound n (pureZ Z) := by
    refine ⟨(zDet Z).mpr hz,?_⟩
    have ho : L.M n (ordinary (pureZ Z)) := by rw [ordZ];exact L.mOne _
    have hr : L.M n (ribbon (pureZ Z)) := by rw [ribZ];exact h
    exact fun i j => ⟨ho i j,hr i j⟩
  rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
  · exact .zero hb
  · exact L.stepsOne hb
lemma visit {a b c i j : ℕ} (P Q X Y : Mat K) (hp : P.det=1) (hq : Q.det=1)
    (hp0 : L.M a P) (hq0 : L.M c Q) (hmid : L.M b (P.adjugate*Q))
    (hx : L.Steps i (pureZ X)) (hy : L.Steps j (pureZ Y)) :
    L.Steps (a+i+b+j+c) (pureZ (P*X*P.adjugate + Q*Y*Q.adjugate)) := by
  have m := L.travel _ (show (P.adjugate*Q).det=1 by rw [Matrix.det_mul,det_adj hp,hq,one_mul]) hmid
  have w := L.stepsMul (L.stepsMul (L.stepsMul (L.stepsMul (L.travel _ hp hp0) hx) m) hy)
    (L.travel _ (det_adj hq) (L.mAdj hq0))
  rw [transport P X hp,mul_assoc _ (liftM P),← liftMul,← mul_assoc P,one_adj hp,one_mul,
    mul_assoc _ (liftM Q),transport Q Y hq,mul_assoc _ _ (liftM Q.adjugate),
    mul_assoc _ (liftM Q),← liftMul,one_adj hq,liftOne,mul_one,← zAdd] at w
  exact w
end RibbonProof.Uniform

namespace RibbonProof
variable {K : Type} [Field K]
noncomputable def leftRay (d u a : K) : Mat K := !![d/a,0;u/a,a/d]
noncomputable def rightRay (d u c : K) : Mat K := !![c,0;u*c/d,1/c]
lemma leftDet {d u a : K} (hd : d ≠ 0) (ha : a ≠ 0) : (leftRay d u a).det = 1 := by
  simp [leftRay,Matrix.det_fin_two];field_simp
lemma rightDet {d u c : K} (hc : c ≠ 0) : (rightRay d u c).det = 1 := by
  simp [rightRay,Matrix.det_fin_two,hc]
lemma rayLeg {d u a c : K} (hd : d ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0) :
    (leftRay d u a).adjugate * rightRay d u c = !![a*c/d,0;0,1/(a*c/d)] := by
  simp [leftRay,rightRay,Matrix.adjugate_fin_two,Matrix.mul_fin_two]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring
lemma raySum [CharP K 2] {d a c : K} (t b f : K)
    (hd : d ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0) (hb : b ≠ 0) :
    let u := -(d*t/b)
    let P := leftRay d u a
    let Q := rightRay d u c
    let X := tripleZ 0 (b*a^2/d^2) 0
    let Y := tripleZ 0 0 ((t^2+b*f)/b*c^2)
    P*X*P.adjugate + Q*Y*Q.adjugate = tripleZ t b f := by
  intro u P Q X Y
  have ht : -t = t := CharTwo.neg_eq _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P,Q,X,Y,leftRay,rightRay,tripleZ,u,Matrix.mul_apply,Matrix.adjugate_fin_two,
      Fin.sum_univ_two] <;> field_simp <;> try ring
  all_goals first | exact ht | rw [CharTwo.neg_eq]
end RibbonProof

namespace RibbonProof.Uniform
variable {K : Type} [Field K] {s : K} {O : Subring K} (L : Uniform s O)
variable {δ a c q : ℕ}
include L
lemma divPow (δ n : ℕ) (h : δ ≤ n) : s^n / s^δ ∈ O := by
  rw [← Nat.sub_add_cancel h,pow_add,mul_div_cancel_right₀ _ (pow_ne_zero _ L.nz)]
  exact O.pow_mem L.mem _
lemma leftBound (u : K) (hu : u ∈ O) (h : δ ≤ 2*a) :
    L.M a (leftRay (s^δ) u (s^a)) := by
  intro i j
  have hn := pow_ne_zero a L.nz
  fin_cases i <;> fin_cases j
  · change s^a*(s^δ/s^a) ∈ O
    rw [mul_div_cancel₀ _ hn];exact O.pow_mem L.mem _
  · exact L.zero _
  · change s^a*(u/s^a) ∈ O
    rw [mul_div_cancel₀ _ hn];exact hu
  · change s^a*(s^a/s^δ) ∈ O
    rw [← mul_div_assoc,← pow_add,← two_mul];exact L.divPow _ _ h
lemma rightBound (u : K) (hu : u ∈ O) (h : δ ≤ 2*c) :
    L.M c (rightRay (s^δ) u (s^c)) := by
  intro i j
  have hn := pow_ne_zero c L.nz
  fin_cases i <;> fin_cases j
  · exact O.mul_mem (O.pow_mem L.mem _) (O.pow_mem L.mem _)
  · exact L.zero _
  · change s^c*(u*s^c/s^δ) ∈ O
    rw [show s^c*(u*s^c/s^δ)=u*(s^(2*c)/s^δ) by rw [two_mul,pow_add];ring]
    exact O.mul_mem hu (L.divPow _ _ h)
  · change s^c*(1/s^c) ∈ O
    rw [mul_div_cancel₀ _ hn];exact O.one_mem
lemma midBound (u : K) (h : δ ≤ a+c) :
    L.M (a+c-δ) ((leftRay (s^δ) u (s^a)).adjugate*rightRay (s^δ) u (s^c)) := by
  rw [rayLeg (pow_ne_zero _ L.nz) (pow_ne_zero _ L.nz) (pow_ne_zero _ L.nz)]
  have he : s^a*s^c/s^δ = s^(a+c-δ) := by
    rw [← pow_add,div_eq_iff (pow_ne_zero _ L.nz),← pow_add,Nat.sub_add_cancel h]
  rw [he]
  intro i j
  fin_cases i <;> fin_cases j
  · exact O.mul_mem (O.pow_mem L.mem _) (O.pow_mem L.mem _)
  · exact L.zero _
  · exact L.zero _
  · change s^(a+c-δ)*(1/s^(a+c-δ)) ∈ O
    rw [mul_div_cancel₀ _ (pow_ne_zero _ L.nz)];exact O.one_mem
lemma scaledRatio {b t : K} (hb : b ≠ 0) (hin : (s^q*b)⁻¹ ∈ O)
    (h : L.At (q+δ) t) : s^δ*t/b ∈ O := by
  have he : s^δ*t/b = s^(q+δ)*t*(s^q*b)⁻¹ := by
    rw [pow_add];have := L.nz;field_simp
  rw [he]
  exact O.mul_mem h hin
end RibbonProof.Uniform

namespace RibbonProof.Uniform
variable {K : Type} [Field K] [CharP K 2] {s : K} {O : Subring K} (L : Uniform s O)
lemma twoRay (t b f : K) (q δ r : ℕ) (hr : δ ≤ r)
    (ht : L.At (q+δ) t) (hb : b ≠ 0) (hbt : L.At q b) (hin : (s^q*b)⁻¹ ∈ O)
    (hd : L.At (q+(δ+r)) (t^2+b*f)) :
    L.Steps (q+2*δ+r) (pureZ (tripleZ t b f)) := by
  let a := (q+2*δ)/2
  let i := (q+2*δ) % 2
  let c := (δ+r)/2
  let j := (δ+r) % 2
  have ha : 2*a+i=q+2*δ := by unfold a i;omega
  have hc : 2*c+j=δ+r := by unfold c j;omega
  have hi : i ≤ 1 := by unfold i;omega
  have hj : j ≤ 1 := by unfold j;omega
  let u := -(s^δ*t/b)
  let x := b*(s^a)^2/(s^δ)^2
  let y := (t^2+b*f)/b*(s^c)^2
  have hu : u ∈ O := O.neg_mem (L.scaledRatio hb hin ht)
  have hx : L.At i x := by
    have he : s^i*x = s^q*b := by
      unfold x
      rw [← mul_div_assoc,div_eq_iff (pow_ne_zero _ (pow_ne_zero _ L.nz)),
        ← pow_mul,← pow_mul]
      rw [show s^i*(b*s^(a*2)) = s^(i+a*2)*b by rw [pow_add];ring,
        show i+a*2=q+δ*2 by omega,pow_add]
      ring
    unfold At;rw [he];exact hbt
  have hy : L.At j y := by
    have he : s^j*y = s^(δ+r)*(t^2+b*f)/b := by
      unfold y
      rw [← pow_mul,← hc,Nat.mul_comm 2 c,pow_add]
      ring
    unfold At;rw [he];exact L.scaledRatio hb hin hd
  have hX : L.Steps i (pureZ (tripleZ 0 x 0)) := by
    apply L.deliver _ (by simp [tripleZ]) hi
    intro l p
    fin_cases l <;> fin_cases p <;> first | exact hx | exact L.zero _
  have hY : L.Steps j (pureZ (tripleZ 0 0 y)) := by
    apply L.deliver _ (by simp [tripleZ]) hj
    intro l p
    fin_cases l <;> fin_cases p <;> first | exact hy | exact L.zero _
  have ds := pow_ne_zero δ L.nz
  have as' := pow_ne_zero a L.nz
  have cs := pow_ne_zero c L.nz
  have e := L.visit _ _ _ _ (leftDet ds as') (rightDet cs)
    (L.leftBound u hu (by omega : δ ≤ 2*a)) (L.rightBound u hu (by omega : δ ≤ 2*c))
    (L.midBound u (by omega)) hX hY
  rw [show a+i+(a+c-δ)+j+c=q+2*δ+r by omega] at e
  rw [← raySum t b f ds as' cs hb]
  exact e
end RibbonProof.Uniform

namespace RibbonProof.Uniform
variable {K : Type} [Field K] [CharP K 2] {s : K} {O : Subring K} (L : Uniform s O)
lemma singleCost (t b f : K) (h : L.bigN t b f ≤ 1) :
    L.Steps (L.cost t b f) (pureZ (tripleZ t b f)) := by
  rw [cost,ite_eq_left h]
  apply L.deliver _ (by simp [tripleZ,CharTwo.add_self_eq_zero]) h
  intro i j
  apply L.le.mp
  fin_cases i <;> fin_cases j <;> simp [bigN,tripleZ]
lemma orderedCost (t b f : K) (hbf : L.p f ≤ L.p b) :
    L.Steps (L.cost t b f) (pureZ (tripleZ t b f)) := by
  by_cases h : L.bigN t b f ≤ 1
  · exact L.singleCost _ _ _ h
  let n := L.bigN t b f
  have hn : n = max (L.p t) (L.p b) := by unfold n bigN;rw [max_eq_left hbf]
  have hc : L.cost t b f = if L.p b = n then max n (L.p (t^2+b*f)) else 3*n-L.p b := by
    unfold cost;dsimp only;rw [ite_eq_right h,max_eq_left hbf]
  change ¬n ≤ 1 at h
  rw [hc]
  by_cases he : L.p b=n
  · rw [ite_eq_left he]
    have hb : 0 < L.p b := by omega
    let d := L.p (t^2+b*f)
    have hx := L.twoRay t b f (L.p b) 0 (d-n) (Nat.zero_le _)
      (L.le.mp (by omega)) (L.nonzero hb) (L.atP b) (L.recInv hb)
      (L.le.mp (show d ≤ _ by omega))
    rw [show L.p b +2*0+(d-n)=max n (L.p (t^2+b*f)) by change _ = max n d;omega] at hx
    exact hx
  rw [ite_eq_right he]
  have ht : L.p t = n := by omega
  have det (B : K) (hb : L.p B ≤ n) :
      L.At (n+n) (t^2+B*f) := by
    rw [pow_two]
    exact L.add (L.mul (L.le.mp ht.le) (L.le.mp ht.le))
      (L.mul (L.le.mp hb) (L.le.mp (by omega)))
  by_cases hz : L.p b = 0
  · have hb : L.At 0 b := L.le.mp hz.le
    have h1 : L.p 1 ≤ n := L.le.mpr (L.one _)
    have hU := L.twoRay t 1 f 0 n n le_rfl (L.le.mp (by omega)) one_ne_zero (L.one _)
      (by simp) (by rw [Nat.zero_add];exact det 1 h1)
    have hD : L.Steps 0 (pureZ (tripleZ 0 (b-1) 0)) := by
      apply L.deliver _ (by simp [tripleZ]) (by omega)
      intro i j
      fin_cases i <;> fin_cases j <;> first | exact L.sub hb (L.one _) | exact L.zero _
    have hx := L.stepsMul hU hD
    have hu : tripleZ t 1 f + tripleZ 0 (b-1) 0 = tripleZ t b f := by
      ext i j;fin_cases i <;> fin_cases j <;> simp [tripleZ]
    rw [← zAdd,hu,show 0+2*n+n+0=3*n-L.p b by omega] at hx
    exact hx
  have hb : 0 < L.p b := by omega
  have hx := L.twoRay t b f (L.p b) (n-L.p b) n (by omega)
    (L.le.mp (by omega)) (L.nonzero hb) (L.atP b) (L.recInv hb)
    (by rw [show L.p b+(n-L.p b+n)=n+n by omega];exact det b (by omega))
  rw [show L.p b+2*(n-L.p b)+n=3*n-L.p b by omega] at hx
  exact hx
end RibbonProof.Uniform

namespace RibbonProof.Uniform
variable {K : Type} [Field K] [CharP K 2] {s : K} {O : Subring K} (L : Uniform s O)
lemma upper (t b c : K) : L.Steps (L.cost t b c) (pureZ (tripleZ t b c)) := by
  rcases le_total (L.p c) (L.p b) with h | h
  · exact L.orderedCost _ _ _ h
  have he : L.cost t b c = L.cost t c b := by
    simp only [cost,bigN,max_comm (L.p b) (L.p c),mul_comm b c]
    rfl
  let g : Mat K := !![0,1;1,0]
  have hd : g.det=1 := by simp [g,Matrix.det_fin_two,CharTwo.neg_eq]
  have hi : L.M 0 g := by
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact L.one _ | exact L.zero _
  have move := L.travel g hd hi
  have hg : g*g = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  have hx := L.stepsMul (L.stepsMul move (L.orderedCost t c b h)) move
  have hz : g*tripleZ t c b*g.adjugate = tripleZ t b c := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g,tripleZ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.adjugate_fin_two,CharTwo.neg_eq]
  rw [transport _ _ hd,hz,mul_assoc,← liftMul,hg,liftOne,mul_one,Nat.zero_add,Nat.add_zero] at hx
  rw [he]
  exact hx
lemma costIff (t b c : K) (n : ℕ) :
    L.chain n (pureZ (tripleZ t b c)) ↔ L.cost t b c ≤ n :=
  ⟨L.lower t b c,fun h => L.finishSteps (L.stepsMono (L.upper t b c) h)⟩
end RibbonProof.Uniform

namespace RibbonProof
variable {k : Type} [Field k] {m : ℕ}
lemma detSmall {K : Type} [Field K] {s : K} {O : Subring K} (L : Uniform s O)
    (t b c : K) (hm : 2 ≤ m) (h : L.cost t b c ≤ m) :
    L.p (t^2+b*c) ≤ m := by
  have hd : L.p (t^2+b*c) ≤ L.bigN t b c + L.bigN t b c := by
    rw [pow_two,L.le]
    unfold Uniform.bigN
    apply L.add
    · exact L.mul (L.le.mp (le_max_left _ _)) (L.le.mp (le_max_left _ _))
    · exact L.mul (L.le.mp ((le_max_left _ _).trans (le_max_right _ _)))
        (L.le.mp ((le_max_right _ _).trans (le_max_right _ _)))
  unfold Uniform.cost at h
  have hx : max (L.p b) (L.p c) ≤ L.bigN t b c := le_max_right _ _
  dsimp only at h
  split_ifs at h <;> omega
noncomputable def endpoint (z : V m → k) :=
  pureZ (tripleZ (coeffs z 0) (coeffs z 1) (coeffs z 2))
lemma exactLocus [CharP (KF k) 2] (z : V m → k) (hm : 2 ≤ m) :
    (base k).chain m (endpoint z) → locus z := by
  intro h
  rw [← pDet]
  exact detSmall (base k) _ _ _ hm (((base k).costIff _ _ _ _).mp h)
lemma exactUnit [CharP (KF k) 2] (z : V m → k) (hm : 2 ≤ m) (h : locus z)
    (hu : unitAt z 1) : (base k).chain m (endpoint z) := by
  rw [endpoint,(base k).costIff,Uniform.cost,Uniform.bigN,pUnit z 1 hu (by omega),
    max_eq_left (pCoeffs z 2),max_eq_right (pCoeffs z 0)]
  have hd := (pDet z).mpr h
  simp [max_eq_left hd]
lemma endpointEq (z : V m → k) : (1:DM (KF k)) +
    Matrix.of (fun (i j : Fin 2) =>
      TrivSqZeroExt.inr (coeffs z (if i = j then 0 else if i = 0 then 1 else 2))) =
    endpoint z := by
  unfold endpoint pureZ
  congr 1
  ext i j : 1
  fin_cases i <;> fin_cases j <;> rfl
end RibbonProof

theorem Conjectures.LanglandsBridges.RibbonReturnShortestChain : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2],
      let K := FractionRing (PowerSeries k)
      let inc := algebraMap (PowerSeries k) K
      let s := inc PowerSeries.X
      let pole := fun x : K => sInf {r : ℕ | s ^ r * x ∈ Set.range inc}
      let bounded := fun (r : ℕ) (A : Matrix (Fin 2) (Fin 2) (DualNumber K)) =>
        A.det = 1 ∧ ∀ i j : Fin 2,
          s ^ r * TrivSqZeroExt.fst (A i j) ∈ Set.range inc ∧
          s ^ r * TrivSqZeroExt.snd (A i j) ∈ Set.range inc
      ∀ m : ℕ,
        let V := Fin 3 × Fin m
        let entry := fun (z : V → k) (i : Fin 3) =>
          ∑ j : Fin m, inc (PowerSeries.C (z (i,j))) / s ^ (j.val + 1)
        let n := fun z => max (pole (entry z 0)) (max (pole (entry z 1)) (pole (entry z 2)))
        let h := fun z => max (pole (entry z 1)) (pole (entry z 2))
        let d := fun z => pole (entry z 0 ^ 2 + entry z 1 * entry z 2)
        let E := fun z =>
          (1 : Matrix (Fin 2) (Fin 2) (DualNumber K)) +
            Matrix.of (fun (i j : Fin 2) =>
              TrivSqZeroExt.inr (entry z (if i = j then 0 else if i = 0 then 1 else 2)))
        let reaches := fun (z : V → k) (l : ℕ) =>
          ∃ (A : Fin l → Matrix (Fin 2) (Fin 2) (DualNumber K))
            (B : Matrix (Fin 2) (Fin 2) (DualNumber K)),
            (∀ i, bounded 1 (A i)) ∧ bounded 0 B ∧
              (List.ofFn A).prod = E z * B
        let I : Ideal (MvPolynomial V k) :=
          ⨅ z : {z : V → k // reaches z m}, RingHom.ker (MvPolynomial.eval z.val)
        (∀ (z : V → k) (l : ℕ),
          (reaches z l ↔
            (if n z ≤ 1 then n z else if h z = n z then max (n z) (d z)
             else 3 * n z - h z) ≤ l)) ∧
        (2 ≤ m →
          I.IsPrime ∧
          ringKrullDim (MvPolynomial V k ⧸ I) = (↑((2 * m : ℕ) : ENat) : WithBot ENat) ∧
          ∀ z : V → k, ((∀ f ∈ I, MvPolynomial.eval z f = 0) ↔ d z ≤ m))) := by
  classical
  intro k _ _ _ K inc s pole bounded m V entry n h d E reaches I
  letI : CharP (RibbonProof.KF k) 2 := by
    let f : k →+* RibbonProof.KF k := (RibbonProof.incK k).comp PowerSeries.C
    have hf : Function.Injective f := (RibbonProof.injK k).comp PowerSeries.C_injective
    exact ⟨fun x => by rw [← CharP.cast_eq_zero_iff k 2 x, ← map_natCast f x,
      map_eq_zero_iff f hf]⟩
  have e (z : V → k) : E z = RibbonProof.endpoint z := RibbonProof.endpointEq z
  have eq (z : V → k) (l : ℕ) : reaches z l ↔
      (RibbonProof.base k).chain l (RibbonProof.endpoint z) := by
    rw [← e];rfl
  constructor
  · intro z l
    rw [eq]
    exact (RibbonProof.base k).costIff (entry z 0) (entry z 1) (entry z 2) l
  · intro hm
    have hh := RibbonProof.closure (show 0 < m by omega) (fun z : V → k => reaches z m)
      (fun z hz => RibbonProof.exactLocus z hm ((eq z m).mp hz))
      (fun z hz hu => (eq z m).mpr (RibbonProof.exactUnit z hm hz hu))
    exact ⟨hh.1,hh.2.1,fun z => (hh.2.2 z).trans (RibbonProof.pDet z).symm⟩
