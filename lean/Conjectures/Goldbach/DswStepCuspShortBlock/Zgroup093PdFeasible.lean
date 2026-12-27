import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup092PdControl

section zPdFeasible

/-! Sufficient analytic conditions on an affine phase and on an auxiliary logarithmic phase. -/
open FullMoment
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
namespace DSWBlock.Phase.Germ
variable [BasePrime] {k d : ℕ} {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
open DSWBlock.Phase.Grid DSWBlock.Phase.Forms
variable {hd : 0 < d} {ρ : Radius} {a : A → FF pz d 1} {W : A → Index I}
    {s : ℕ → ℤ} {h : I} {n c : ℕ} {z : K}

structure AffineData (a : A → FF pz d 1) (W : A → Index I) (n c : ℕ) where
  x : A → K
  e : Order I
  r : Radii Unit I
  close : ∀ l, ‖lift pz d 1 (a l)-x l‖ < 1
  card : Fintype.card I = n+2
  even : Even n
  speed : Speed r a x W
  outer : Outer r
  vanish : Vanishing x W r ∅ e n
  test : Detect e (conn x W r ∅) n c

structure LogData (a : A → FF pz d 1) (W : A → Index I) (h : I) where
  x : A → K
  e : Order I
  r : Radii Bool I
  close : ∀ l, ‖lift pz d 1 (a l)-x l‖ < 1
  odd : Odd (Fintype.card I)
  speed : Speed r a x W
  vanish : Vanishing x W r {h} e (Fintype.card I)

variable (R : Realization hd a W ρ)

theorem AffineData.count (D : AffineData a W n c)
    (hn : near ρ (fun j => lift pz d 1 (a j)) D.x W)
    (ht : IntegerTrace (twisted a W ∅) s) (M : Model s)
    (S : Finset K) (hz : ∀ z ∈ S, z ≠ 0)
    (hw : ∀ z ∈ S, ¬DirWitness (R.op ∅ univ) (deriv ρ ∅ (Realization.liftA a) W) z) :
    ∑ z ∈ S, (M.mult z).toNat ≤ c := by
  have he : ∑ z ∈ S, (M.mult z).toNat =
      ∑ z ∈ S, (wedgeWeight (R.conjugated ∅ hn) z).toNat :=
    sum_congr rfl fun z h => congrArg Int.toNat (M.mult_unique (R.standard hn ht) (hz z h))
  rw [he]
  exact count_high (R.conjugated_compatible ∅ hn D.e) (R.conjugated_gains ∅ hn)
    (R.conjugated_nuclear ∅ hn) (speed_affine R hn D.speed) D.outer D.card D.even
    D.vanish D.test S hz (fun z hz' h => hw z hz' ((six_dirs R ∅ hn D.card).mp h))

end DSWBlock.Phase.Germ

end

end zPdFeasible

section zPdLogBound

/-! A growth estimate on auxiliary sums bounds every logarithmic top witness. -/
open FullMoment
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
namespace DSWBlock.Phase.Germ
variable [BasePrime] {k d : ℕ} {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
open DSWBlock.Phase.Grid DSWBlock.Phase.Forms
variable {hd : 0 < d} {ρ : Radius} {a : A → FF pz d 1} {W : A → Index I}
    {s : ℕ → ℤ} {h : I} {n c : ℕ} {z : K}

variable (R : Realization hd a W ρ) (D : LogData a W h)
    (hn : near ρ (fun j => lift pz d 1 (a j)) D.x W)
    (ht : IntegerTrace (fun j => -logTwisted a W ∅ h j) s)

include D in
lemma LogData.hit (hz : z ≠ 0) :
    0 ≤ (R.logarithmic hn ht).mult z ∧
    (DirWitness (R.logOp ∅ h univ)
       (fun i => Realization.logDir h i (deriv ρ ∅ (Realization.liftA a) W i)) z →
       0 < (R.logarithmic hn ht).mult z) := by
  obtain ⟨m,hm⟩ : ∃ m, Fintype.card I=m+1 := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨h⟩).ne'
  have H := spectral_sign_grid (R.logConjugated_compatible ∅ h hn (notMem_empty _) D.e)
    (R.logConjugated_gains ∅ h hn) (R.logConjugated_nuclear ∅ h hn) hz hm
    (speed_log R hn D.speed h) (by rw [←hm];exact D.vanish)
  rw [←hm,D.odd.neg_one_pow,neg_one_mul] at H
  rw [log_mult]
  exact ⟨H.1,fun hw => H.2 ((log_dirs R ∅ h hn hm (notMem_empty _)).mpr hw)⟩

include hn ht in
theorem LogData.bound {B : ℝ} (hB : 0 < B) (hg : Growth s B) (hz : z ≠ 0)
    (hw : DirWitness (R.logOp ∅ h univ)
       (fun i => Realization.logDir h i (deriv ρ ∅ (Realization.liftA a) W i)) z) :
    ‖arch (z⁻¹)‖ ≤ B :=
  (R.logarithmic hn ht).positive_bound hB hg (fun _ hv => (LogData.hit R D hn ht hv).1)
    hz ((LogData.hit R D hn ht hz).2 hw)

end DSWBlock.Phase.Germ

end

end zPdLogBound

section zPdPairRadius

/-! One radius for both phases. The continuity argument is adapted from Gauge by @zhengjieji (Apache-2.0). -/
open FullMoment
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
namespace DSWBlock.Phase.Germ
variable [BasePrime] {k d : ℕ} {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
open DSWBlock.Phase.Grid DSWBlock.Phase.Forms
variable {hd : 0 < d} {ρ : Radius} {a : A → FF pz d 1} {W : A → Index I}
    {s : ℕ → ℤ} {h : I} {n c : ℕ} {z : K}

open Filter Topology
theorem realization_often (hd : 0 < d) (a : A → FF pz d 1) (W : A → Index I)
    (b : A → K) (hb : ∀ j, ‖lift pz d 1 (a j) - b j‖ < 1) :
    ∀ᶠ x : ℝ in 𝓝[>] 1, ∀ h : 1<x,
      Nonempty (Realization hd a W ⟨x,h⟩) ∧ near ⟨x,h⟩ (fun j => lift pz d 1 (a j)) b W := by
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 1, ∀ j, t ^ (pz * total (W j)) < maxDist pz ∧
      ‖lift pz d 1 (a j) - b j‖ * t ^ (pz * total (W j)) < 1 := by
    refine eventually_all.mpr fun j => ?_
    have h₁ : Continuous fun t : ℝ => t ^ (pz * total (W j)) := by fun_prop
    have h₂ : Continuous fun t : ℝ => ‖lift pz d 1 (a j) - b j‖ * t ^ (pz * total (W j)) :=
      continuous_const.mul h₁
    exact (h₁.continuousWithinAt.eventually (gt_mem_nhds (by simpa using high pz))).and
      (h₂.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hb j)))
  filter_upwards [hh] with x hx hr
  let r : Radius := ⟨x,hr⟩
  have hg : ∀ j, good pz r (total (W j)) := fun j => (hx j).1
  obtain ⟨e,he,hc⟩ := all_comm (podd : Odd pz) hd a hg
  exact ⟨⟨e,hg,he,hc⟩,fun j => (hx j).2⟩

structure Auxiliary (a : A → FF pz d 1) (W : A → Index I) (k : ℕ) (D : ℝ) where
  Y : Type
  [finite : Fintype Y]
  b : Y → FF pz d 1
  V : Y → Index (Fin k × I)
  analytic : LogData (joinCoeff k a b) (joinIndex W V) none
  t : ℕ → ℤ
  trace : IntegerTrace (fun j => -logTwisted (joinCoeff k a b) (joinIndex W V) ∅ none j) t
  growth : Growth t D

instance {D : ℝ} (T : Auxiliary a W k D) : Fintype T.Y := T.finite

theorem matched (hd : 0 < d) (P : AffineData a W n c) {D : ℝ} (Q : Auxiliary a W k D) :
    ∃ r : Radius, Nonempty (Realization hd a W r) ∧
      near r (Realization.liftA a) P.x W ∧
      Nonempty (Realization hd (joinCoeff k a Q.b) (joinIndex W Q.V) r) ∧
      near r (Realization.liftA (joinCoeff k a Q.b)) Q.analytic.x (joinIndex W Q.V) := by
  have h := (realization_often hd a W P.x P.close).and
    (realization_often hd (joinCoeff k a Q.b) (joinIndex W Q.V) _ Q.analytic.close)
  obtain ⟨x,⟨h₁,h₂⟩,hx⟩ := (h.and (show ∀ᶠ x : ℝ in 𝓝[>] 1, 1<x from self_mem_nhdsWithin)).exists
  exact ⟨⟨x,hx⟩,(h₁ hx).1,(h₁ hx).2,h₂ hx⟩

end DSWBlock.Phase.Germ

end

end zPdPairRadius

section zPdTensorCount

/-! Large spectral points are detected exclusively by the first surviving degree. -/
open FullMoment
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
namespace DSWBlock.Phase.Germ
variable [BasePrime] {k d : ℕ} {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
open DSWBlock.Phase.Grid DSWBlock.Phase.Forms
variable {hd : 0 < d} {ρ : Radius} {a : A → FF pz d 1} {W : A → Index I}
    {s : ℕ → ℤ} {h : I} {n c : ℕ} {z : K}

theorem tensor_count (hd : 0 < d) (P : AffineData a W n c)
    (ht : IntegerTrace (twisted a W ∅) s) (M : Model s)
    {D : ℝ} (hD : 0 < D) (Q : Auxiliary a W k D)
    (S : Finset K) (hz : ∀ z ∈ S, z ≠ 0)
    (hb : ∀ z ∈ S, D < ‖arch (z⁻¹)‖^k) : ∑ z ∈ S, (M.mult z).toNat ≤ c := by
  obtain ⟨r,⟨R⟩,hn,⟨Z⟩,hn'⟩ := matched hd P Q
  refine AffineData.count R P hn ht M S hz (fun z hz' hw => ?_)
  have hh := LogData.bound Z Q.analytic hn' Q.trace hD Q.growth (pow_ne_zero k (hz z hz'))
    (tensor_witness R Z hw)
  rw [←inv_pow,map_pow,norm_pow] at hh
  exact (hb z hz').not_ge hh

open Filter
omit [BasePrime] in
lemma dominates {α : Type} (S : Finset α) {g : α → ℝ} {D B : ℝ} (hD : 0 < D)
    (hg : ∀ z ∈ S, D < g z) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ z ∈ S, D^k * B < (g z)^k := by
  have h (z : α) (hz : z ∈ S) : ∀ᶠ k : ℕ in atTop, D^k*B < (g z)^k := by
    have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hD).mpr (hg z hz))
    filter_upwards [ht.eventually (eventually_gt_atTop B)] with k hk
    rwa [div_pow,lt_div_iff₀ (pow_pos hD _),mul_comm B] at hk
  exact ((eventually_ge_atTop 1).and ((eventually_all_finset S).mpr h)).exists

theorem large_count (hd : 0 < d) (P : AffineData a W n c)
    (ht : IntegerTrace (twisted a W ∅) s) (M : Model s)
    {D B : ℝ} (hD : 0 < D) (hB : 0 < B)
    (H : ∀ k : ℕ, 1 ≤ k → Nonempty (Auxiliary a W k (D^k*B)))
    (S : Finset K) (hz : ∀ z ∈ S, z ≠ 0) (hb : ∀ z ∈ S, D < ‖arch (z⁻¹)‖) :
    ∑ z ∈ S, (M.mult z).toNat ≤ c := by
  obtain ⟨k,hk,h⟩ := dominates (B:=B) (g:=fun z => ‖arch (z⁻¹)‖) S hD hb
  obtain ⟨Q⟩ := H k hk
  exact tensor_count hd P ht M (mul_pos (pow_pos hD _) hB) Q S hz h

end DSWBlock.Phase.Germ

end

end zPdTensorCount
