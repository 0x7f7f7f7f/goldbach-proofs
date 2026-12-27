import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.LabelsCM
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.ThreeLevels

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from ThreeLevels in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-!
Cardinality and sensitivity budgets for the local matrix theorem.
We use the modulus count in Seven.Part006 (@zhengjieji, Apache-2.0).
-/

namespace NineCM.Low
open Finset Real Seven Cubic81.Small Cubic81.Creation NineCM.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {P H Γ : Type*} (F : P → Type*) [Fintype P] [∀ p, AddCommGroup (F p)]
  [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
  {j : ℕ} {L a S K D : ℝ}

structure Auxiliary (L a S : ℝ) (j : ℕ) : Prop where
  band : Cubic81.Creation.Band F L j
  scale : NineCM.Fock.Scale F L a S (sieveSaving (sieveB F)) (sievePenalty (sieveB F) j)
  mass : 0 < sieveB F

variable (h : Auxiliary F L a S j)
include h

omit [∀ p, AddCommGroup (F p)] [∀ p, Nontrivial (F p)] in
theorem Auxiliary.log_one : 1 ≤ log L := by
  rw [le_log_iff_exp_le (Band.pos F h.band)]
  linarith only [h.band.large,Real.exp_one_lt_d9]

omit [∀ p, AddCommGroup (F p)] [∀ p, Nontrivial (F p)] in
theorem Auxiliary.one : 1 ≤ S := by linarith [Auxiliary.log_one F h,h.scale.small]

omit [∀ p, AddCommGroup (F p)] [∀ p, Nontrivial (F p)] in
theorem Auxiliary.work : S ≤ (j:ℝ)*S :=
  le_mul_of_one_le_left (zero_le_one.trans (Auxiliary.one F h))
    (by exact_mod_cast h.band.length)

omit [∀ p, AddCommGroup (F p)] [∀ p, Nontrivial (F p)] in
theorem Auxiliary.lower (p : P) : 1 ≤ charge F p := by
  linarith [Auxiliary.log_one F h,(h.scale.charges p).1]

omit [∀ p, Nontrivial (F p)] in
theorem Auxiliary.factor (p : P) : (Fintype.card (F p):ℝ) ≤ exp S := by
  rw [← charge_eq F p]
  exact exp_le_exp.mpr (h.scale.charges p).2

theorem Auxiliary.vertices : (Fintype.card P:ℝ) ≤ exp (2*S) := by
  apply (moduli_count F (fun p => (h.scale.charges p).2)).trans
  have hh : sieveB F ≤ exp S := by
    apply h.band.mass.trans
    exact (log_le_iff_le_exp (Band.pos F h.band)).mp
      (by linarith [Auxiliary.log_one F h,h.scale.small])
  rw [two_mul,exp_add]
  exact mul_le_mul_of_nonneg_left hh (exp_pos _).le

theorem Auxiliary.labels : (Fintype.card (SieveLabel F):ℝ) ≤ exp (3*S) := by
  rw [Fintype.card_sigma,Nat.cast_sum]
  have hh (p : P) : (Fintype.card {χ : AddChar (F p) ℂ // χ ≠ 0}:ℝ) ≤ exp S := by
    rw [sieve_card]
    exact (sub_le_self _ zero_le_one).trans (Auxiliary.factor F h p)
  apply (sum_le_sum fun p _ => hh p).trans
  rw [sum_const,card_univ,nsmul_eq_mul,show 3*S=2*S+S by ring,exp_add]
  exact mul_le_mul_of_nonneg_right (Auxiliary.vertices F h) (exp_pos _).le

theorem Auxiliary.labels_add : (Fintype.card (SieveLabel F):ℝ)+1 ≤ exp (4*S) := by
  have hs := Auxiliary.one F h
  have ha : 1 ≤ exp (3*S) := one_le_exp_iff.mpr (by linarith)
  have hb : 2 ≤ exp S := by linarith [Real.add_one_le_exp S]
  rw [show 4*S=3*S+S by ring,exp_add]
  nlinarith only [ha,hb,Auxiliary.labels F h]

theorem Auxiliary.paths (p : P) :
    ((Fintype.card (SieveLabel F):ℝ)+1)^j * (Fintype.card (F p):ℝ) ≤ exp (5*j*S) := by
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) (Auxiliary.labels_add F h) j)
    (Auxiliary.factor F h p) (by positivity) (by positivity)).trans
  rw [←exp_nat_mul,←exp_add,exp_le_exp]
  linarith only [Auxiliary.work F h]

omit [∀ p, AddCommGroup (F p)] [∀ p, Nontrivial (F p)] in
theorem Auxiliary.delta_size :
    2/delta L j ≤ exp (2*j*S) := by
  have hL := Band.pos F h.band
  have hs : 40 * log L ≤ S := by linarith [Auxiliary.log_one F h,h.scale.small]
  have ha : 2 ≤ exp (j*S) := by
    linarith [Real.add_one_le_exp (j*S),Auxiliary.work F h,Auxiliary.one F h]
  rw [delta,depth,div_inv_eq_mul,show 2*(j:ℝ)*S = j*S + j*S by ring,exp_add]
  apply mul_le_mul ha _ (by positivity) (exp_pos _).le
  rw [← log_le_iff_le_exp (by positivity),log_pow,log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg j : 0 ≤ (j:ℝ))]

theorem Auxiliary.rare [AddCommGroup Γ] [Fintype Γ] [Fintype H] [DecidableEq H]
    (q : ∀ p, Γ →+ F p) {T : Cubic81.Small.Symbol Γ H} (hT : ∀ ξ, UnitCap (T ξ))
    (ht : (𝔼 ξ, T ξ ^ 2) ≤ exp (-4000*j*S) • (1 : Mat H)) (p : P) :
    ‖𝔼 ξ, fibreMask F q j (delta L j) T p ξ ^ 4‖ ≤ exp (-50*S) := by
  apply (fibreMask_rare F q j (Band.d_pos F h.band) hT (exp_pos _).le ht p).trans
  apply (mul_le_mul (Auxiliary.delta_size F h) (mul_le_mul_of_nonneg_right
    (Auxiliary.paths F h p) (exp_pos (-4000*j*S)).le) (by positivity) (exp_pos _).le).trans
  rw [←exp_add,←exp_add,exp_le_exp]
  linarith only [Auxiliary.work F h,Auxiliary.one F h]


theorem Auxiliary.ball [AddCommGroup Γ] (q : ∀ p, Γ →+ F p) (p : P) :
    ((ballLine F q j p).card:ℝ) ≤ exp (5*j*S) := by
  apply le_trans _ (Auxiliary.paths F h p)
  exact_mod_cast ballLine_size F q j p

variable [Fintype H] [DecidableEq H] {N : ℕ} [NeZero N] (q : ∀ p, Grid N →+ F p)

theorem Auxiliary.symbols {T : Cubic81.Small.Symbol (Grid N) H} (ht : ∀ ξ, UnitCap (T ξ))
    (hthin : Thin F q T (sieveB F * (4*delta L j)))
    (htiny : (𝔼 ξ, T ξ ^ 2) ≤ exp (-4000*j*S) • (1 : Mat H))
    (hdim : (Fintype.card H:ℝ) ≤ exp (a/1000))
    (hH : (Fintype.card H:ℝ) ≤ K) (hk : exp (5*j*S) ≤ K)
    {n : ℕ} (hstep : ∀ i, Growth (NineCM.Fock.step N i) K D n T)
    (hr : K^((n+1)*2+3)*D ≤ exp (a/1000)/N) :
    NineCM.Fock.Symbols F q a S (sieveSaving (sieveB F)) (sievePenalty (sieveB F) j)
      T (fibreMask F q j (delta L j) T) := by
  have hd := Band.d_pos F h.band
  have he : 2/delta L j ≤ K :=
    (Auxiliary.delta_size F h).trans ((exp_le_exp.mpr
      (by linarith only [Auxiliary.work F h,Auxiliary.one F h] : 2*(j:ℝ)*S ≤ 5*j*S)).trans hk)
  refine ⟨hdim,fun ξ => ⟨(ht ξ).nn,(ht ξ).le⟩,
    fun p ξ => ⟨(fibreMask_cap F q _ _ T p ξ).nn,(fibreMask_cap F q _ _ T p ξ).le⟩,
    fibreMask_fixed F q _ _ T,Auxiliary.rare F h q ht htiny,?_,?_,?_⟩
  · exact Band.lower F h.band q (by linarith [h.scale.last,h.scale.large])
      (Auxiliary.lower F h) ht hthin le_rfl
  · intro ξ i
    exact (((hstep i).up (by omega : n ≤ (n+1)*2+3)).change ξ).trans hr
  · intro p ξ i
    have hb := (Auxiliary.ball F h q p).trans hk
    exact ((Growth.fibre F q (hstep i) ht hH hd he p hb).change ξ).trans hr

end
end NineCM.Low

end

section

/-!
Selection for a pair of bands at one threshold. The output is valid on
all subsets of the selected vertices. The common vertex set for several
thresholds can therefore be taken after these selections.
-/

namespace NineCM.Low
open Finset Real Seven Cubic81.Small Cubic81.Creation NineCM.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {P Q H : Type*} (F : P → Type*) [Fintype P] [∀ p, AddCommGroup (F p)]
  [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
  (G : Q → Type*) [Fintype Q] [∀ p, AddCommGroup (G p)]
  [∀ p, Fintype (G p)] [∀ p, Nontrivial (G p)]
  [Fintype H] [DecidableEq H] {N : ℕ} [NeZero N]
  (q : ∀ p, Grid N →+ F p) (q' : ∀ p, Grid N →+ G p)
  {j n : ℕ} {L a S R K D : ℝ} {B C : Finset H}
  {E T : Cubic81.Small.Symbol (Grid N) H}

def discarded (d : ℝ) (E T : Cubic81.Small.Symbol (Grid N) H) :=
  released univ (fun v => -sieveLift F q v) d E (smix F q T)

structure Pair (L a S R : ℝ) (j : ℕ) (C : Finset H)
    (E T : Cubic81.Small.Symbol (Grid N) H) : Prop where
  first : NineCM.Fock.Symbols F q a S (sieveSaving (sieveB F)) (sievePenalty (sieveB F) j)
    (firstBand F q (delta L j) E T) (fibreMask F q j (delta L j) (firstBand F q (delta L j) E T))
  second : NineCM.Fock.Symbols G q' a R (sieveSaving (sieveB G)) (sievePenalty (sieveB G) j)
    (secondBand F q C (delta L j) E T)
      (fibreMask G q' j (delta L j) (secondBand F q C (delta L j) E T))

variable (hf : Auxiliary F L a S j) (hg : Auxiliary G L a R j)
include hf

omit [NeZero N] in
theorem first_thin (he : ∀ ξ, UnitCap (E ξ)) (ht : ∀ ξ, E ξ ^ 2 ≤ T ξ) :
    Thin F q (firstBand F q (delta L j) E T) (sieveB F * (4*delta L j)) :=
  primary_thin F q hf.mass (Band.d_pos F hf.band) he (smix_order F q ht)

include hg

omit [∀ p, Nontrivial (F p)] [NeZero N] in
theorem second_thin (C : Finset H) (T : Cubic81.Small.Symbol (Grid N) H)
    (he : ∀ ξ, UnitCap (E ξ))
    (h : ∀ p ξ, line G q' p (E^2) ξ ≤ delta L j • (1 : Mat H)) :
    Thin G q' (secondBand F q C (delta L j) E T) (sieveB G * (4*delta L j)) := by
  have hd := Band.d_pos F hf.band
  intro ξ
  apply (secondary_thin G q' (fun v => -sieveLift F q v) C (delta L j) he hd.le h
    (S:=smix F q T) (L:=univ) ξ).trans
  exact smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hd])
    hg.mass.le) zero_le_one

theorem pair_symbols
    (he : ∀ ξ, UnitCap (E ξ)) (ht : ∀ ξ, E ξ ^ 2 ≤ T ξ)
    (h₁ : (𝔼 ξ, E ξ ^ 2) ≤ exp (-4000*j*S) • (1 : Mat H))
    (h₂ : (𝔼 ξ, gate (Grid N) C ξ * discarded F q (delta L j) E T ξ * gate (Grid N) C ξ) ≤
      exp (-4000*j*R) • (1 : Mat H))
    (hl : ∀ p ξ, line G q' p (E^2) ξ ≤ delta L j • (1 : Mat H))
    (hdim : (Fintype.card H:ℝ) ≤ exp (a/1000)) (hH : (Fintype.card H:ℝ) ≤ K)
    (hk : exp (5*j*S) ≤ K) (hk' : exp (5*j*R) ≤ K)
    (hstep : ∀ i, Growth (NineCM.Fock.step N i) K D n (firstBand F q (delta L j) E T) ∧
      Growth (NineCM.Fock.step N i) K D n (secondBand F q C (delta L j) E T))
    (hr : K^((n+1)*2+3)*D ≤ exp (a/1000)/N) :
    Pair F G q q' L a S R j C E T := by
  let p := fun v => -sieveLift F q v
  have hm₁ := primary_mean univ p (delta L j) he (smix F q T) h₁
  have hm₂ := secondary_mean C univ p (delta L j) he (smix F q T) h₂
  exact ⟨Auxiliary.symbols F hf q (primary_cap univ p _ he _) (first_thin F q hf he ht)
      hm₁ hdim hH hk (fun i => (hstep i).1) hr,
    Auxiliary.symbols G hg q' (secondary_cap C univ p _ he _) (second_thin F G q q' hf hg C T he hl)
      hm₂ hdim hH hk' (fun i => (hstep i).2) hr⟩

omit hg [∀ p, Nontrivial (F p)] in
theorem discarded_mean {r : ℕ} {b : ℝ}
    (he : ∀ ξ, UnitCap (E ξ)) (ht : ∀ ξ, E ξ ^ 2 ≤ T ξ)
    (hb : 0 ≤ b) (hs : (𝔼 ξ, smix F q T ξ ^ r) ≤ b • (1 : Mat H)) :
    diagMean (discarded F q (delta L j) E T) ≤
      releasedCost (Fintype.card (SieveLabel F)) r (delta L j) b := by
  have hp : ∀ ξ, 0 ≤ T ξ := fun ξ => (he ξ).sq_nn.trans (ht ξ)
  have hh := released_mean univ (fun v => -sieveLift F q v) (Band.d_pos F hf.band) hb he
    (smix_pos F q hp) hs
  rwa [card_univ] at hh

variable [AddCommGroup H] {τ : AddChar H ℂ → Freq N}
omit hf hg [∀ p, Nontrivial (F p)] in
theorem discarded_select {b : ℝ} (he : ∀ ξ, UnitCap (E ξ)) (ht : ∀ ξ, E ξ ^ 2 ≤ T ξ)
    (hE : Covariant τ E) (hT : Covariant τ T)
    (hh : diagMean (discarded F q (delta L j) E T) ≤ exp (-4000*j*R)*b)
    (B : Finset H) :
    ∃ C ⊆ B, ((B \ C).card:ℝ) ≤ b*Fintype.card H ∧
      ∀ C' ⊆ C, (𝔼 ξ, gate (Grid N) C' ξ * discarded F q (delta L j) E T ξ * gate (Grid N) C' ξ) ≤
        exp (-4000*j*R) • (1 : Mat H) := by
  let A := discarded F q (delta L j) E T
  have hp : ∀ ξ, 0 ≤ T ξ := fun ξ => (he ξ).sq_nn.trans (ht ξ)
  have ha : Covariant τ A := released_covariant _ _ _ he (smix_pos F q hp) hE (hT.mix _ _ _)
  have hc : ∀ ξ, 0 ≤ A ξ := fun ξ => (released_cap _ _ _ he _ ξ).nn
  let D := deleted A (exp (-4000*j*R))
  refine ⟨B \ D,sdiff_subset,?_,?_⟩
  · have hu : B \ (B \ D) ⊆ D := by
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      exact of_not_not fun hx => h₂ (mem_sdiff.mpr ⟨h₁,hx⟩)
    exact (Nat.cast_le.mpr (card_le_card hu)).trans (deleted_bound A (exp_pos _) hh)
  · intro C' hC'
    exact ha.selected hc (exp_pos _).le fun x hx => (mem_sdiff.mp (hC' hx)).2


end
end NineCM.Low

end

section

/-!
Admitting both masks at a fixed threshold. The short test is used on
individual lines and in the long mixed moment, the tall test is used
only for the principal Haar estimate.
-/

namespace NineCM.Low
open Finset Real Seven Cubic81.Small Cubic81.Creation NineCM.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {P Q H : Type*} (F : P → Type*) [Fintype P] [∀ p, AddCommGroup (F p)]
  [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
  (G : Q → Type*) [Fintype Q] [∀ p, AddCommGroup (G p)]
  [∀ p, Fintype (G p)] [∀ p, Nontrivial (G p)]
  [Fintype H] [DecidableEq H] {N : ℕ} [NeZero N]
  (q : ∀ p, Grid N →+ F p) (q' : ∀ p, Grid N →+ G p)
  {j n : ℕ} {L a S R K D : ℝ} {B C : Finset H}
  {E T : Cubic81.Small.Symbol (Grid N) H}

variable [AddCommGroup H] {U : Type*} [Fintype U] [Nonempty U]
  (X : Steps (Grid N) H U) {α : ℝ} {M : Test}
  {τ : AddChar H ℂ → Freq N}

omit [Nonempty U] in
theorem detect_mean {d : ℝ} (hs : X.Symmetric) (hR : 0 < M.R)
    (hJ : 0 < M.J) (hv : 0 < M.v) (hd : MeanCap (X.test α M B) d) :
    (𝔼 ξ, X.detect α B M.R M.v ξ ^ 2) ≤ d • (1 : Mat H) :=
  square_order hd (fun _ => UnitCap.spect _ _) (X.detect_square hs B α hR hJ hv M.k)

theorem label_expansion (hf : Auxiliary F L a S j) (hk : exp (5*j*S) ≤ K) :
    (Fintype.card (SieveLabel F):ℝ) ≤ K :=
  (Auxiliary.labels F hf).trans ((exp_le_exp.mpr
    (by linarith only [Auxiliary.work F hf,Auxiliary.one F hf] : 3*S ≤ 5*j*S)).trans hk)

omit [∀ p, AddCommGroup (F p)] [∀ p, Nontrivial (F p)] in
theorem mask_expansion (hf : Auxiliary F L a S j) (hk : exp (5*j*S) ≤ K) :
    2/delta L j ≤ K :=
  (Auxiliary.delta_size F hf).trans ((exp_le_exp.mpr
    (by linarith only [Auxiliary.work F hf,Auxiliary.one F hf] : 2*(j:ℝ)*S ≤ 5*j*S)).trans hk)

structure Frame (X : Steps (Grid N) H U) (α K D a : ℝ) (M : Test) : Prop where
  symmetry : X.Symmetric
  nonneg : 0 ≤ α
  positive : 0 < M.J
  test : M.Limited K
  limited : ∀ i, X.Limited (NineCM.Fock.step N i) K D α
  dimension : (Fintype.card H:ℝ) ≤ exp (a/1000)
  step : K^M.maskDegree * D ≤ exp (a/1000)/N

def Clear (q' : ∀ p, Grid N →+ G p) (X : Steps (Grid N) H U) (l : ℕ) :=
  ∀ p, ∀ n ≤ l, ∀ w : Fin n → U, X.freq (X.total w) ≠ 0 →
    q' p (X.freq (X.total w)) ≠ 0

theorem layer_select {b : ℝ} (hf : Auxiliary F L a S j) (hg : Auxiliary G L a R j)
    (hk : exp (5*j*S) ≤ K) (hk' : exp (5*j*R) ≤ K)
    (hX : Frame X α K D a M) (hτ : X.Compatible τ)
    (hc : Clear G q' X M.len)
    (h₀ : MeanCap (X.test α M B) (delta L j))
    (h₁ : (𝔼 ξ, X.detect α B M.R M.v ξ ^ 2) ≤ exp (-4000*j*S) • (1 : Mat H))
    (h₂ : diagMean (discarded F q (delta L j) (X.detect α B M.R M.v) (X.test α M B)) ≤
      exp (-4000*j*R)*b) :
    ∃ C ⊆ B, ((B \ C).card:ℝ) ≤ b*Fintype.card H ∧
      ∀ C' ⊆ C, Pair F G q q' L a S R j C' (X.detect α B M.R M.v) (X.test α M B) := by
  let E := X.detect α B M.R M.v
  let T := X.test α M B
  have hd := Band.d_pos F hf.band
  have hR : 0 < M.R := by linarith [hX.test.radius]
  have he : ∀ ξ, UnitCap (E ξ) := fun _ => UnitCap.spect _ _
  have ht : ∀ ξ, E ξ ^ 2 ≤ T ξ :=
    X.detect_square hX.symmetry B α hR hX.positive hX.test.pos M.k
  have hl (p : Q) (ξ : Freq N) :
      line G q' p (E^2) ξ ≤ delta L j • (1 : Mat H) :=
    X.line_cap G q' hX.nonneg p (hc p) hX.symmetry hR hX.positive hX.test.pos h₀ ξ
  obtain ⟨C,hC,hc',hmean⟩ := discarded_select F q he ht
    (X.detect_covariant hτ hX.symmetry _ _ _ _) (X.positive_covariant hτ _ _ _ _ _ _) h₂ B
  refine ⟨C,hC,hc',?_⟩
  intro C' hC'
  exact pair_symbols F G q q' hf hg he ht h₁ (hmean C' hC') hl hX.dimension
    (hX.limited 0).dimension hk hk'
    (fun i => X.limited_bands F q (hX.limited i) hX.symmetry hX.test hX.positive hf.mass
      (label_expansion F hf hk) hd (mask_expansion F hf hk) B C') hX.step


end
end NineCM.Low

end

section

/-!
Bounds for both terms of the symbol partition. The mixed moment uses
only the short test. Positivity gives the matrix inequalities for
the full characters and for every restricted set of safe vertices.
-/

namespace NineCM.Low
open Finset Real Seven Cubic81.Small Cubic81.Creation NineCM.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section

section scalar
variable {j k n u : ℕ} {L B W S R : ℝ}

def grain (k : ℕ) := exp (-10000*k)

theorem grain_pos (k : ℕ) : 0 < grain k := exp_pos _

theorem grain_mask (hk : 1 ≤ (k:ℝ)) (hL : 0 < L) (ht : (j:ℝ)*log L ≤ 3*k) :
    grain k ≤ delta L j ∧ 2/delta L j ≤ exp (200*k) := by
  have he : delta L j = exp (-(40*(j:ℝ)*log L)) := by
    rw [delta,depth,exp_neg,mul_assoc,show (40:ℝ) = ((40:ℕ):ℝ) by simp,
      exp_nat_mul,exp_nat_mul,exp_log hL]
  rw [he,div_eq_mul_inv,exp_neg,inv_inv]
  constructor
  · rw [← exp_neg,grain,exp_le_exp]
    linarith
  · apply (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by linarith [exp_one_gt_d9])
      (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith

theorem mix_factor (hL : 1 ≤ L) (hB : 1 ≤ B)
    (hW : W = 2*exp (-((j:ℝ)^22))) :
    (L^2*W + W*B)/B ≤ exp (2+2*log L-(j:ℝ)^22) := by
  have hp : 0 < L := by linarith
  have hp' : 0 < W := hW.symm ▸ (by positivity : 0 < 2*exp (-((j:ℝ)^22)))
  calc
    _ = L^2*W/B + W := by rw [add_div,mul_div_cancel_right₀ _ (by linarith : B ≠ 0)]
    _ ≤ L^2*W+L^2*W := add_le_add (div_le_self (by positivity) hB)
        (le_mul_of_one_le_left hp'.le (one_le_pow₀ hL))
    _ = 4 * exp (2*log L) * exp (-((j:ℝ)^22)) := by
      rw [hW,show (2:ℝ)*log L = ((2:ℕ):ℝ)*log L by norm_num,exp_nat_mul,exp_log hp]
      ring
    _ ≤ _ := by
      rw [sub_eq_add_neg,exp_add,exp_add]
      gcongr
      rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
      nlinarith [exp_one_gt_d9]

theorem mix_term (hL : 1 ≤ L) (hB : 1 ≤ B)
    (hW : W = 2*exp (-((j:ℝ)^22))) (hk : 1 ≤ (k:ℝ)) (hjk : k = j^21)
    (ht : (j:ℝ)*log L ≤ 3*k) (hj : 10020 + 115 * log j ≤ (j:ℝ))
    (hw : 0 ≤ W) {c : ℝ} (hc : c ≤ (j:ℝ)^(115*k)) :
    (L^2*W + W*B)/B * c ≤ grain k := by
  have hj' : 1 ≤ (j:ℝ) := by
    by_contra! h
    have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast h : j < 1))
    norm_num [this,hjk] at hk
  have hjp : 0 < (j:ℝ) := by linarith
  have hl : log L ≤ 3*k :=
    (le_mul_of_one_le_left (log_nonneg hL) hj').trans ht
  have hpow : (j:ℝ)^22 = (k:ℝ)*j := by rw [hjk,Nat.cast_pow,pow_succ]
  have h := mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ (k:ℝ))
  have hbn : 0 ≤ B := by linarith
  apply (mul_le_mul_of_nonneg_left hc (by positivity :
    0 ≤ (L^2*W+W*B)/B)).trans
  apply (mul_le_mul_of_nonneg_right (mix_factor hL hB hW) (by positivity :
    0 ≤ (j:ℝ)^(115*k))).trans
  have hev : (j:ℝ)^(115*k) = exp (((115*k:ℕ):ℝ)*log j) := by rw [exp_nat_mul,exp_log hjp]
  rw [hev,← exp_add,grain,exp_le_exp,hpow]
  push_cast
  linarith only [h,hk,hl]

theorem grain_pow (hk : 1 ≤ (k:ℝ)) {c : ℝ} (h : 0 ≤ c)
    (hc : c ≤ grain k) :
    (grain k + c)^n ≤ exp (-9000*k*n) := by
  have h₀ := (grain_pos k).le
  have ht : grain k+c ≤ exp (-9000*k) := by
    calc
      _ ≤ 2*grain k := by linarith
      _ ≤ exp 1 * grain k := by gcongr; linarith [exp_one_gt_d9]
      _ ≤ _ := by rw [grain,← exp_add,exp_le_exp]; linarith
  rw [mul_comm _ (n:ℝ),exp_nat_mul]
  exact pow_le_pow_left₀ (add_nonneg h₀ h) ht _

theorem waste (hk : 1 ≤ (k:ℝ)) (hn : 1 ≤ (n:ℝ)) (hL : 0 < L)
    (ht : (j:ℝ)*log L ≤ 3*k) (hS : S ≤ (k:ℝ)*n)
    (hR : (j:ℝ)*R = (k:ℝ)*n) (hu : (u:ℝ) ≤ exp (3*S)) :
    releasedCost u n (delta L j) (exp (-9000*k*n)) ≤ exp (-4000*j*R)*exp (-(k:ℝ)) := by
  have hd := (grain_mask hk hL ht).2
  have hd' : 0 < delta L j := by unfold delta depth; positivity
  have hm : (k:ℝ) ≤ (k:ℝ)*n := le_mul_of_one_le_right (by positivity) hn
  apply le_trans (b:=exp (200*k)*(exp (3*S)*(exp (200*k)^n*exp (-9000*k*n))))
  · unfold releasedCost
    gcongr
  rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add, ← exp_add,exp_le_exp]
  linarith only [hS,hR,hm,hk]


end scalar

variable {P Q H : Type*} (F : P → Type*) [Fintype P] [∀ p, AddCommGroup (F p)]
  [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
  (G : Q → Type*) [Fintype Q] [∀ p, AddCommGroup (G p)]
  [∀ p, Fintype (G p)] [∀ p, Nontrivial (G p)]
  [Fintype H] [DecidableEq H] {N : ℕ} [NeZero N]
  (q : ∀ p, Grid N →+ F p) (q' : ∀ p, Grid N →+ G p)
  {j n : ℕ} {L a S R K D : ℝ} {B C : Finset H}
  {E T : Cubic81.Small.Symbol (Grid N) H}

variable [AddCommGroup H] {U : Type*} [Fintype U] [Nonempty U]
  (X : Steps (Grid N) H U) {α : ℝ} {M M' : Test}
  {τ : AddChar H ℂ → Freq N} {l s h : ℕ} {t : ℝ}

def Rare (q : ∀ p, Grid N →+ F p) (X : Steps (Grid N) H U) (l : ℕ) (L : ℝ) :=
  ∀ n ≤ l, ∀ w : Fin n → U, X.freq (X.total w) ≠ 0 →
    ((sieveBad F q (X.freq (X.total w))).card:ℝ) ≤ L^2

theorem mixed_nn (M : Test) (d n : ℕ) (α : ℝ) : 0 ≤ M.mixedCost d α n := by
  unfold Test.mixedCost cost
  exact sum_nonneg fun i _ =>
    mul_nonneg (weight_nn _ _ M.radius M.level i) (pow_nonneg (M.rate_nn _ _ _) _)

theorem smix_power (hf : Auxiliary F L a S j)
    (hX : Frame X α K D a M)
    (hw : X.NoWrap l) (hW : Cubic81.Word.Window t h X.val) (hg : Cubic81.Word.scaleGood t h)
    (hb : Cubic81.Word.Budget l h s (Fintype.card U)) (hT : M.len*n ≤ l)
    (hr : Rare F q X M.len L) (hb' : 1 ≤ sieveB F)
    (hu : ∀ p, sieveW F p ≤ 2*exp (-((j:ℝ)^22)))
    (hjk : M.k = j^21) (ht : (j:ℝ)*log L ≤ 3*M.k)
    (hj : 10020 + 115*log j ≤ (j:ℝ))
    (hc : M.mixedCost (Fintype.card U) α n ≤ (j:ℝ)^(115*M.k))
    (h₀ : MeanCap (X.test α M B) (grain M.k)) :
    (𝔼 ξ, smix F q (X.test α M B) ξ ^ n) ≤ exp (-9000*M.k*n) • (1 : Mat H) := by
  let W := 2*exp (-((j:ℝ)^22))
  have hR : 0 < M.R := by linarith [hX.test.radius]
  have hp : 0 ≤ W := by unfold W; positivity
  have hk : 1 ≤ (M.k:ℝ) := by exact_mod_cast M.pos
  have hm := hf.mass
  have hh := X.smix_cap F q hX.nonneg hw hW hg hb hT hX.symmetry hR hX.positive
    hX.test.pos (grain_pos M.k).le h₀ hm hp (sq_nonneg L) hu hr
  apply hh.trans
  apply smul_le_smul_of_nonneg_right _ zero_le_one
  exact grain_pow hk (mul_nonneg (by positivity) (mixed_nn M _ _ _))
    (mix_term (Band.one F hf.band) hb' rfl hk hjk ht hj hp hc)

theorem get_pair (hf : Auxiliary F L a S j) (hg : Auxiliary G L a R j)
    (hk : exp (5*j*S) ≤ K) (hk' : exp (5*j*R) ≤ K)
    (hX : Frame X α K D a M) (hτ : X.Compatible τ)
    (hw : X.NoWrap l) (hW : Cubic81.Word.Window t h X.val) (hg' : Cubic81.Word.scaleGood t h)
    (hb : Cubic81.Word.Budget l h s (Fintype.card U)) (hT : M.len*n ≤ l)
    (hr : Rare F q X M.len L) (hc' : Clear G q' X M.len)
    (hb' : 1 ≤ sieveB F) (hu : ∀ p, sieveW F p ≤ 2*exp (-((j:ℝ)^22)))
    (hjk : M.k = j^21) (ht : (j:ℝ)*log L ≤ 3*M.k)
    (hj : 10020 + 115*log j ≤ (j:ℝ))
    (hn : 1 ≤ n) (hS : S ≤ (M.k:ℝ)*n) (hR : (j:ℝ)*R = (M.k:ℝ)*n)
    (hh : (j:ℝ)*S = (M'.k:ℝ))
    (hv : M'.v = M.v) (hr' : M'.R = M.R) (hJ : 0 < M'.J)
    (hc : M.mixedCost (Fintype.card U) α n ≤ (j:ℝ)^(115*M.k))
    (h₀ : MeanCap (X.test α M B) (grain M.k))
    (h₁ : MeanCap (X.test α M' B) (grain M'.k)) :
    ∃ C ⊆ B, ((B \ C).card:ℝ) ≤ exp (-(M.k:ℝ))*Fintype.card H ∧
      ∀ C' ⊆ C, Pair F G q q' L a S R j C' (X.detect α B M.R M.v) (X.test α M B) := by
  have hk₀ : 1 ≤ (M.k:ℝ) := by exact_mod_cast M.pos
  have hL := Band.pos F hf.band
  have hr₀ : 0 < M.R := by linarith [hX.test.radius]
  refine layer_select F G q q' X hf hg hk hk' hX hτ hc'
    (h₀.mono (grain_mask hk₀ hL ht).1) ?_ ?_
  · rw [← hr',← hv]
    apply detect_mean X hX.symmetry (hr' ▸ hr₀) hJ (hv ▸ hX.test.pos)
    apply h₁.mono
    rw [grain,exp_le_exp]
    linarith only [hh,Nat.cast_nonneg (α:=ℝ) M'.k]
  · have hz := smix_power F q X hf hX hw hW hg' hb hT hr hb' hu hjk ht hj hc h₀
    apply (discarded_mean F q hf (fun _ => UnitCap.spect _ _)
      (X.detect_square hX.symmetry B α hr₀ hX.positive hX.test.pos M.k)
      (exp_pos _).le hz).trans
    exact waste hk₀ (by exact_mod_cast hn) hL ht hS hR (Auxiliary.labels F hf)

end
end NineCM.Low

end
