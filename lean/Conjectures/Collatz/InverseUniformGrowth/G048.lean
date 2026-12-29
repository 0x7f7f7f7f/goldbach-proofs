import Conjectures.Collatz.InverseUniformGrowth.G059
section
 


noncomputable section

namespace Ternary

open Finset Real

variable {ι : Type*} [Fintype ι] {a b : ι → ℝ} {q : ℝ}

private theorem sum_div_const (c : ℝ) (f : ι → ℝ) :
    (∑ i, f i) / c = ∑ i, f i / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

 
def moment (q : ℝ) (a : ι → ℝ) : ℝ := ∑ i, a i ^ q

 
def tilt (q : ℝ) (a : ι → ℝ) (i : ι) : ℝ := a i ^ q / moment q a

theorem moment_pos (ha : Law a) (q : ℝ) : 0 < moment q a := by
  obtain ⟨i,hi⟩ := ha.exists_pos
  exact sum_pos' (fun j _ => rpow_nonneg (ha.nonneg j) _)
    ⟨i,mem_univ _, rpow_pos_of_pos hi _⟩

theorem Law.tilt (ha : Law a) (q : ℝ) : Law (Ternary.tilt q a) where
  nonneg i := div_nonneg (rpow_nonneg (ha.nonneg i) _) (moment_pos ha q).le
  total := by
    simp only [Ternary.tilt, ← sum_div_const]
    exact div_self (moment_pos ha q).ne'

theorem tilt_pos (ha : Law a) (q : ℝ) {i : ι} (hi : 0 < a i) :
    0 < tilt q a i := div_pos (rpow_pos_of_pos hi _) (moment_pos ha q)

theorem log_tilt (ha : Law a) (q : ℝ) {i : ι} (hi : 0 < a i) :
    log (tilt q a i) = q * log (a i) - log (moment q a) := by
  rw [tilt, Real.log_div (rpow_pos_of_pos hi q).ne' (moment_pos ha q).ne',
      Real.log_rpow hi]

 
theorem score_identity (ha : Law a) (hb : Law b) (hs : Dominated b a) (q : ℝ) :
    ent b + q * (∑ i, b i * log (a i)) = log (moment q a) - kl b (tilt q a) := by
  have key : kl b (tilt q a) =
      ∑ i, (b i * log (b i) - q * (b i * log (a i)) + b i * log (moment q a)) := by
    apply sum_congr rfl
    intro i _
    rcases (hb.nonneg i).eq_or_lt with h | h
    · simp [← h]
    rw [log_tilt ha q (hs i h)]
    ring
  rw [key, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      ← sum_mul, hb.total, one_mul, ent]
  ring

theorem score_le (ha : Law a) (hb : Law b) (hs : Dominated b a) (q : ℝ) :
    ent b + q * (∑ i, b i * log (a i)) ≤ log (moment q a) := by
  rw [score_identity ha hb hs]
  exact sub_le_self _ (kl_bounds hb (ha.tilt q) (fun i h => tilt_pos ha q (hs i h))).1

theorem score_le_ent (ha : Law a) (hb : Law b) (hs : Dominated b a) (hq : 0 ≤ q) :
    ent b + q * (∑ i, b i * log (a i)) ≤ -(q - 1) * ent b := by
  have hh := (kl_bounds hb ha hs).1
  simp only [kl, mul_sub, sum_sub_distrib] at hh
  unfold ent
  linarith only [mul_nonneg hq hh]

variable {G : Type*} [Fintype G] [AddCommGroup G]

 
def shear (Q : G × G → ℝ) (z : G × G) : ℝ := Q (z.1 - z.2, z.2)

 
def convolve (a b : G → ℝ) : G → ℝ := left (shear (independent a b))

 
theorem shear_sum (Q : G × G → ℝ) (f : G × G → ℝ) :
    ∑ z, shear Q z * f z = ∑ z : G × G, Q z * f (z.1 + z.2, z.2) := by
  let e : G × G ≃ G × G :=
    { toFun := fun p => (p.1 - p.2, p.2)
      invFun := fun p => (p.1 + p.2, p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  exact Fintype.sum_equiv e _ _ (by intro p; simp [e, shear])

theorem shear_right (Q : G × G → ℝ) : right (shear Q) = right Q := by
  funext y
  simpa [right, shear, sub_eq_add_neg] using
    (Equiv.sum_comp (Equiv.addRight (-y)) (fun x => Q (x,y)))

theorem shear_total (Q : G × G → ℝ) : ∑ z, shear Q z = ∑ z, Q z := by
  simpa using shear_sum Q (fun _ => 1)

theorem Law.shear {Q : G × G → ℝ} (hQ : Law Q) : Law (Ternary.shear Q) where
  nonneg _ := hQ.nonneg _
  total := (shear_total Q).trans hQ.total

theorem Law.convolve {a b : G → ℝ} (ha : Law a) (hb : Law b) :
    Law (Ternary.convolve a b) := (ha.independent hb).shear.left

 
def gibbs (q : ℝ) (a b : G → ℝ) (v : G × G) : ℝ :=
  a v.1 * b v.2 * convolve a b (v.1 + v.2) ^ (q - 1) / moment q (convolve a b)

section
variable {a b : G → ℝ}

 
theorem gibbs_sum (ha : Law a) (hb : Law b) (hq : 1 < q) :
    left (shear (gibbs q a b)) = tilt q (convolve a b) := by
  funext z
  let c := convolve a b
  have hc := ha.convolve hb
  have hz : c z * c z ^ (q - 1) = c z ^ q := by
    rcases (hc.nonneg z).eq_or_lt with h | h
    · change 0 = c z at h
      rw [← h, zero_mul, Real.zero_rpow (by linarith : q ≠ 0)]
    · rw [Real.rpow_sub_one h.ne', mul_div_cancel₀ _ h.ne']
  simp only [left, shear, gibbs, tilt, sub_add_cancel, ← sum_div_const, ← sum_mul]
  exact congrArg (fun x => x / moment q c) hz

theorem gibbs_law (ha : Law a) (hb : Law b) (hq : 1 < q) :
    Law (gibbs q a b) where
  nonneg v := div_nonneg
    (mul_nonneg (mul_nonneg (ha.nonneg _) (hb.nonneg _))
      (rpow_nonneg ((ha.convolve hb).nonneg _) _)) (moment_pos (ha.convolve hb) q).le
  total := by
    rw [← shear_total, Fintype.sum_prod_type]
    change ∑ z, left (shear (gibbs q a b)) z = 1
    rw [gibbs_sum ha hb hq]
    exact ((ha.convolve hb).tilt q).total

private theorem gibbs_inputs (ha : Law a) (hb : Law b) (hq : 1 < q)
    (x y : G) (h : 0 < gibbs q a b (x,y)) :
    0 < a x ∧ 0 < b y ∧ 0 < convolve a b (x+y) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases (ha.nonneg x).eq_or_lt with z | z
    · simp [gibbs, ← z] at h
    exact z
  · rcases (hb.nonneg y).eq_or_lt with z | z
    · simp [gibbs, ← z] at h
    exact z
  · rcases ((ha.convolve hb).nonneg (x+y)).eq_or_lt with z | z
    · simp [gibbs, ← z, Real.zero_rpow (sub_pos.mpr hq).ne'] at h
    exact z

theorem gibbs_support (ha : Law a) (hb : Law b) (_hq : 1 < q) :
    Dominated (left (gibbs q a b)) (tilt q a) ∧ Dominated (right (gibbs q a b)) b := by
  constructor
  · intro x hx
    apply tilt_pos ha
    rcases (ha.nonneg x).eq_or_lt with ha' | ha'
    · simp [left, gibbs, ← ha'] at hx
    exact ha'
  · intro y hy
    rcases (hb.nonneg y).eq_or_lt with hb' | hb'
    · simp [right, gibbs, ← hb'] at hy
    exact hb'

end

section
variable {a b : G → ℝ}

private theorem gibbs_log_point (ha : Law a) (hb : Law b) (hq : 1 < q)
    (x y : G) (h : 0 < gibbs q a b (x,y)) :
    log (moment q a / moment q (convolve a b)) =
    (log (left (gibbs q a b) x) - log (tilt q a x)) +
    q * (log (right (gibbs q a b) y) - log (b y)) +
    (log (gibbs q a b (x,y)) -
      log (independent (left (gibbs q a b)) (right (gibbs q a b)) (x,y))) +
    (q-1) * (log (shear (gibbs q a b) (x+y,y)) -
      log (independent (left (shear (gibbs q a b))) (right (shear (gibbs q a b))) (x+y,y))) := by
  obtain ⟨hx,hy,hc⟩ := gibbs_inputs ha hb hq x y h
  have hQ := gibbs_law ha hb hq
  have hL := left_pos hQ h
  have hR := right_pos hQ h
  have hS := tilt_pos (ha.convolve hb) q hc
  have hW : log (gibbs q a b (x,y)) =
      log (a x) + log (b y) + (q-1) * log (convolve a b (x+y))
        - log (moment q (convolve a b)) := by
    change log (a x * b y * convolve a b (x+y) ^ (q-1) / moment q (convolve a b)) = _
    rw [Real.log_div (mul_pos (mul_pos hx hy) (rpow_pos_of_pos hc _)).ne'
      (moment_pos (ha.convolve hb) _).ne',
      Real.log_mul (mul_pos hx hy).ne' (rpow_pos_of_pos hc _).ne',
      Real.log_mul hx.ne' hy.ne', Real.log_rpow hc]
  rw [gibbs_sum ha hb hq, shear_right]
  simp only [independent, Real.log_mul hL.ne' hR.ne', Real.log_mul hS.ne' hR.ne',
    Real.log_div (moment_pos ha q).ne' (moment_pos (ha.convolve hb) q).ne',
    log_tilt ha q hx, log_tilt (ha.convolve hb) q hc, shear, add_sub_cancel_right, hW]
  ring


 
theorem gibbs_identity (ha : Law a) (hb : Law b) (hq : 1 < q) :
    log (moment q a / moment q (convolve a b)) =
      kl (left (gibbs q a b)) (tilt q a) + q * kl (right (gibbs q a b)) b +
      mi (gibbs q a b) + (q-1) * mi (shear (gibbs q a b)) := by
  let J := gibbs q a b
  let L x := log (left J x) - log (tilt q a x)
  let R y := log (right J y) - log (b y)
  let I (P : G × G → ℝ) (z : G × G) :=
    log (P z) - log (independent (left P) (right P) z)
  let c := log (moment q a / moment q (convolve a b))
  have hJ : Law J := gibbs_law ha hb hq
  have hpt (z : G × G) :
      J z * c = J z * L z.1 + q * (J z * R z.2) + J z * I J z +
        (q-1) * (J z * I (shear J) (z.1+z.2,z.2)) := by
    rcases (hJ.nonneg z).eq_or_lt with hz | hz
    · simp only [← hz, zero_mul, mul_zero, zero_add]
    obtain ⟨x,y⟩ := z
    have hh : c = L x + q * R y + I J (x,y) + (q-1) * I (shear J) (x+y,y) :=
      gibbs_log_point ha hb hq x y hz
    rw [hh]
    dsimp only
    ring
  have hsum := Finset.sum_congr (s₁ := univ) rfl (fun z _ => hpt z)
  rw [← sum_mul, hJ.total, one_mul, sum_add_distrib, sum_add_distrib,
    sum_add_distrib, ← mul_sum, ← mul_sum, sum_left J L, sum_right J R,
    ← shear_sum J (I (shear J))] at hsum
  exact hsum

 
theorem gibbs_identity_base (ha : Law a) (hb : Law b) (hq : 1 < q)
    {p : ℝ} (hp : 1 < p) :
    log (moment q a / moment q (convolve a b)) / log p =
      kl (left (gibbs q a b)) (tilt q a) / log p +
      q * (kl (right (gibbs q a b)) b / log p) +
      mi (gibbs q a b) / log p + (q-1) * (mi (shear (gibbs q a b)) / log p) := by
  rw [gibbs_identity ha hb hq]
  have hl := (Real.log_pos hp).ne'
  field_simp

 
theorem gibbs_nonneg (ha : Law a) (hb : Law b) (hq : 1 < q) :
    0 ≤ log (moment q a / moment q (convolve a b)) := by
  have hJ := gibbs_law ha hb hq
  obtain ⟨hl,hr⟩ := gibbs_support ha hb hq
  rw [gibbs_identity ha hb hq]
  exact add_nonneg (add_nonneg (add_nonneg (kl_bounds hJ.left (ha.tilt q) hl).1
    (mul_nonneg (by linarith) (kl_bounds hJ.right hb hr).1)) (mi_nonneg hJ))
    (mul_nonneg (by linarith) (mi_nonneg hJ.shear))

end

end Ternary
end
end

section
 


noncomputable section

namespace Ternary
open Finset Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

 
def push [DecidableEq κ] (f : ι → κ) (a : ι → ℝ) (j : κ) : ℝ :=
  ∑ i, if f i = j then a i else 0

theorem Law.push [DecidableEq κ] {a : ι → ℝ} (ha : Law a) (f : ι → κ) :
    Law (Ternary.push f a) where
  nonneg j := by
    apply sum_nonneg
    intro i _
    split
    · exact ha.nonneg i
    · exact le_rfl
  total := by
    unfold Ternary.push
    rw [sum_comm]
    simpa using ha.total

theorem exists_distinct_of_ent_pos [DecidableEq κ] {a : ι → ℝ} (ha : Law a)
    {f : ι → κ} (h : 0 < ent (push f a)) :
    ∃ u v, 0 < a u ∧ 0 < a v ∧ f u ≠ f v := by
  obtain ⟨u,hu⟩ := ha.exists_pos
  by_contra hn
  have eq (j : κ) : push f a j = if f u = j then 1 else 0 := by
    calc
      push f a j = ∑ i, if f u = j then a i else 0 := by
        apply sum_congr rfl
        intro i _
        rcases (ha.nonneg i).eq_or_lt with hi | hi
        · simp [← hi]
        have hv : f u = f i := by
          by_contra he
          exact hn ⟨u, i, hu, hi, he⟩
        rw [hv]
      _ = _ := by by_cases hj : f u = j <;> simp [hj, ha.total]
  have hz : ent (push f a) = 0 := by
    unfold ent
    rw [neg_eq_zero]
    apply sum_eq_zero
    intro j _
    rw [eq]
    split <;> simp
  exact h.ne' hz

variable {G : Type*} [Fintype G] [AddCommGroup G]

theorem mi_rigid_translation {Q : G × G → ℝ} (hQ : Law Q)
    (hzero : mi Q + mi (shear Q) = 0)
    {u v : G} (hu : 0 < right Q u) (hv : 0 < right Q v) (x : G) :
    left Q (x + (u-v)) = left Q x := by
  have h1 := (mi_zero_iff hQ).mp (by linarith [mi_nonneg hQ, mi_nonneg hQ.shear])
  have h2 := (mi_zero_iff hQ.shear).mp (by linarith [mi_nonneg hQ, mi_nonneg hQ.shear])
  have he (w : G) (hw : 0 < right Q w) (a : G) :
      left Q a = left (shear Q) (a+w) := by
    apply mul_right_cancel₀ hw.ne'
    calc
      _ = Q (a,w) := (congrFun h1 (a,w)).symm
      _ = shear Q (a+w,w) := by simp [shear]
      _ = _ := by
        have H := congrFun h2 (a+w,w)
        rw [shear_right] at H
        exact H
  rw [he v hv, he u hu]
  simp [add_assoc]

 
def lowDigit {p D : ℕ} (hD : 0 < D) (x : ZMod (p^D)) : ZMod p :=
  ZMod.castHom (dvd_pow_self p hD.ne') (ZMod p) x

theorem unit_difference {p D : ℕ} [Fact p.Prime] (hD : 0 < D) {u v : ZMod (p^D)}
    (h : lowDigit hD u ≠ lowDigit hD v) : IsUnit (u-v) := by
  let t := u-v
  have ht : lowDigit hD t ≠ 0 := by
    unfold lowDigit t
    rw [map_sub]
    exact sub_ne_zero.mpr h
  have hc : (t.val : ZMod p) ≠ 0 := by
    have he : lowDigit hD t = (t.val : ZMod p) := by
      unfold lowDigit
      have he := congrArg (ZMod.castHom (dvd_pow_self p hD.ne') (ZMod p))
        (ZMod.natCast_zmod_val t)
      rw [map_natCast] at he
      exact he.symm
    exact he ▸ ht
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow (p:=p) (a:=t.val) Fact.out hD).mpr
    (mt (ZMod.natCast_eq_zero_iff _ _).mpr hc)
  rw [ZMod.natCast_zmod_val] at hu
  exact hu

theorem constant_of_unit_period {m : ℕ} [NeZero m] (f : ZMod m → ℝ)
    {a : ZMod m} (ha : IsUnit a) (h : ∀ x, f (x+a) = f x) (z : ZMod m) :
    f z = f 0 := by
  have hn (n : ℕ) : f (n • a) = f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, h, ih]
  have hz := hn (z * a⁻¹).val
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, mul_comm a⁻¹ a,
    ZMod.mul_inv_of_unit a ha, mul_one] at hz
  exact hz

theorem ent_constant {a : ι → ℝ} (ha : Law a) {c : ℝ} (hc : ∀ x, a x = c) :
    ent a = Real.log (Fintype.card ι) := by
  have hm : (Fintype.card ι : ℝ) * c = 1 := by
    simpa only [hc, sum_const, card_univ, nsmul_eq_mul] using ha.total
  have he : ∑ i, a i * log (a i) = (∑ i, a i) * log c := by
    rw [sum_mul]
    exact sum_congr rfl (by intro i _; rw [hc i])
  rw [ent, he, ha.total, one_mul]
  have hi : c = (Fintype.card ι : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right hm
  rw [hi, log_inv, neg_neg]


 
theorem exact_rigidity {p D : ℕ} [Fact p.Prime] (hD : 0 < D)
    {Q : ZMod (p^D) × ZMod (p^D) → ℝ} (hQ : Law Q)
    (h : 0 < ent (push (lowDigit hD) (right Q)))
    (hzero : mi Q + mi (shear Q) = 0) :
    (∀ x, left Q x = left Q 0) ∧ ent (left Q) = (D : ℝ) * log p := by
  obtain ⟨u,v,hu,hv,hd⟩ := exists_distinct_of_ent_pos hQ.right h
  have hm := constant_of_unit_period (left Q) (unit_difference hD hd)
    (mi_rigid_translation hQ hzero hu hv)
  refine ⟨hm, ?_⟩
  rw [ent_constant hQ.left hm, ZMod.card, Nat.cast_pow, Real.log_pow]

theorem law_compact (α : Type*) [Fintype α] : IsCompact {a : α → ℝ | Law a} := by
  have hc : IsClosed {a : α → ℝ | Law a} := by
    have he : {a : α → ℝ | Law a} =
        {a | ∀ i, 0 ≤ a i} ∩ {a | ∑ i, a i = 1} := by
      ext x
      exact ⟨fun h => ⟨h.nonneg, h.total⟩, fun h => ⟨h.1, h.2⟩⟩
    rw [he, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  refine (isCompact_Icc (a := (0 : α → ℝ)) (b := 1)).of_isClosed_subset hc ?_
  intro a ha
  exact ⟨fun i => ha.nonneg i, fun i => ha.le_one i⟩

theorem continuous_ent : Continuous (ent (ι := ι)) :=
  (continuous_finsetSum _ fun i _ => continuous_mul_log.comp (continuous_apply i)).neg

omit [Fintype ι] in
theorem continuous_left : Continuous (left (ι := ι) (κ := κ)) :=
  continuous_pi fun x => continuous_finsetSum _ fun y _ => continuous_apply (x, y)

omit [Fintype κ] in
theorem continuous_right : Continuous (right (ι := ι) (κ := κ)) :=
  continuous_pi fun y => continuous_finsetSum _ fun x _ => continuous_apply (x, y)

omit [Fintype κ] in
theorem continuous_push [DecidableEq κ] (f : ι → κ) : Continuous (push f) := by
  apply continuous_pi
  intro j
  apply continuous_finsetSum
  intro i _
  by_cases hj : f i = j
  · simp only [hj, ite_true]
    exact continuous_apply i
  · simp only [hj, ite_false]
    exact continuous_const

omit [Fintype G] in
theorem continuous_shear : Continuous (shear (G := G)) :=
  continuous_pi fun z => continuous_apply (z.1 - z.2, z.2)

 
def miExt (Q : ι × κ → ℝ) : ℝ := ent (left Q) + ent (right Q) - ent Q

theorem continuous_miExt : Continuous (miExt (ι := ι) (κ := κ)) :=
  ((continuous_ent.comp continuous_left).add (continuous_ent.comp continuous_right)).sub
    continuous_ent

theorem log_prime_pos (p : ℕ) [hp : Fact p.Prime] : 0 < log p := by
  apply Real.log_pos
  exact_mod_cast hp.out.one_lt


 
theorem block_rigidity {p D : ℕ} [Fact p.Prime] (hD : 0 < D)
    {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 0 < ξ) :
    ∃ k : ℝ, 0 < k ∧ ∀ Q : ZMod (p^D) × ZMod (p^D) → ℝ, Law Q →
      δ * log p ≤ ent (push (lowDigit hD) (right Q)) →
      mi Q + mi (shear Q) ≤ k → (1-ξ) * D * log p ≤ ent (left Q) := by
  let R := ZMod (p^D)
  let bad : Set (R × R → ℝ) :=
    ({Q | Law Q} ∩ {Q | δ * log p ≤ ent (push (lowDigit hD) (right Q))}) ∩
    {Q | ent (left Q) ≤ (1-ξ) * D * log p}
  have hc : IsCompact bad := by
    refine ((law_compact _).inter_right ?_).inter_right ?_
    · exact isClosed_le continuous_const
        (continuous_ent.comp ((continuous_push _).comp continuous_right))
    · exact isClosed_le (continuous_ent.comp continuous_left) continuous_const
  by_cases hb : bad.Nonempty
  · let F := fun Q : R × R → ℝ => miExt Q + miExt (shear Q)
    have hf : Continuous F := continuous_miExt.add (continuous_miExt.comp continuous_shear)
    have he (Q : R × R → ℝ) (h : Law Q) : F Q = mi Q + mi (shear Q) := by
      rw [mi_ent h, mi_ent h.shear]
      rfl
    obtain ⟨Q, hQ, hmin⟩ := hc.exists_isMinOn hb hf.continuousOn
    have h : Law Q := hQ.1.1
    have hp := log_prime_pos p
    have hpos : 0 < F Q := by
      rw [he Q h]
      refine lt_of_le_of_ne (add_nonneg (mi_nonneg h) (mi_nonneg h.shear)) ?_
      intro hz
      have hm := (exact_rigidity hD h ((mul_pos hδ hp).trans_le hQ.1.2) hz.symm).2
      have hlt := mul_pos (mul_pos hξ (Nat.cast_pos.mpr hD : 0 < (D : ℝ))) hp
      linarith [show ent (left Q) ≤ (1-ξ) * D * log p from hQ.2]
    refine ⟨F Q / 2, half_pos hpos, ?_⟩
    intro P hP heP hs
    by_contra! hlt
    have hi := isMinOn_iff.mp hmin P ⟨⟨hP, heP⟩, hlt.le⟩
    rw [he P hP] at hi
    exact (not_le_of_gt (half_lt_self hpos)) (hi.trans hs)
  · refine ⟨1, one_pos, ?_⟩
    intro P hP heP _
    by_contra! hlt
    exact hb ⟨P, ⟨hP, heP⟩, hlt.le⟩

 
theorem block_rigidity_base {p D : ℕ} [Fact p.Prime] (hD : 0 < D)
    {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 0 < ξ) :
    ∃ k : ℝ, 0 < k ∧ ∀ Q : ZMod (p^D) × ZMod (p^D) → ℝ, Law Q →
      δ ≤ ent (push (lowDigit hD) (right Q)) / log p →
      mi Q / log p + mi (shear Q) / log p ≤ k →
      (1-ξ) * D ≤ ent (left Q) / log p := by
  obtain ⟨k, hk, hr⟩ := block_rigidity (p := p) hD hδ hξ
  have hp := log_prime_pos p
  refine ⟨k / log p, div_pos hk hp, ?_⟩
  intro Q hQ h hmi
  rw [← add_div, div_le_div_iff_of_pos_right hp] at hmi
  exact (le_div_iff₀ hp).mpr (hr Q hQ ((le_div_iff₀ hp).mp h) hmi)

end Ternary
end
end

section
 


noncomputable section

namespace Ternary
open Finset Real

variable {ι : Type*} [Fintype ι] {a b : ι → ℝ}

theorem ent_nonneg (ha : Law a) : 0 ≤ ent a := by
  exact neg_nonneg.mpr (sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (ha.nonneg i)
      (Real.log_nonpos (ha.nonneg i) (ha.le_one i)))

theorem ent_le_card (ha : Law a) : ent a ≤ log (Fintype.card ι) := by
  obtain ⟨i, _⟩ := ha.exists_pos
  let _ : Nonempty ι := ⟨i⟩
  have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let u := fun _ : ι => (Fintype.card ι : ℝ)⁻¹
  have hu : Law u := by
    refine ⟨fun _ => (inv_pos.mpr hc).le, ?_⟩
    simp only [u, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  have h := (kl_bounds ha hu (fun _ _ => inv_pos.mpr hc)).1
  simp only [kl, u, log_inv, sub_neg_eq_add, mul_add, sum_add_distrib, ← sum_mul,
    ha.total, one_mul] at h
  unfold ent
  linarith

 
theorem cross_ent_lower (ha : Law a) (hs : Dominated a b) {t : ℝ}
    (hb : ∀ i, b i ≤ exp (-t)) : t ≤ ent a + kl a b := by
  have hs' : ∑ i, a i * log (b i) ≤ ∑ i, a i * (-t) := by
    apply sum_le_sum
    intro i _
    rcases (ha.nonneg i).eq_or_lt with h | h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (hs i h)).mpr (hb i)) h.le
  rw [← sum_mul, ha.total, one_mul] at hs'
  simp only [ent, kl, mul_sub, sum_sub_distrib]
  linarith

section
variable {G : Type*} [Fintype G] [AddCommGroup G] {a b : G → ℝ} {q t : ℝ}


 
theorem gibbs_estimates (ha : Law a) (hb : Law b) (hq : 1 < q)
    (ht : ∀ y, b y ≤ exp (-t)) :
    let Q := gibbs q a b
    let L := log (moment q a / moment q (convolve a b))
    mi Q + mi (shear Q) ≤ L + L / (q-1) ∧
    kl (left Q) (tilt q a) + kl (right Q) b ≤ L ∧
    t - L ≤ ent Q - ent (left Q) := by
  let Q := gibbs q a b
  let L := log (moment q a / moment q (convolve a b))
  have hQ : Law Q := gibbs_law ha hb hq
  obtain ⟨hl, hr⟩ := gibbs_support ha hb hq
  have hx : 0 ≤ kl (left Q) (tilt q a) := (kl_bounds hQ.left (ha.tilt q) hl).1
  have hy : 0 ≤ kl (right Q) b := (kl_bounds hQ.right hb hr).1
  have he : L = kl (left Q) (tilt q a) + q * kl (right Q) b +
      mi Q + (q-1) * mi (shear Q) := gibbs_identity ha hb hq
  have hm := mi_nonneg hQ
  have ht' := mul_nonneg (sub_pos.mpr hq).le (mi_nonneg hQ.shear)
  have hy' := mul_nonneg (sub_pos.mpr hq).le hy
  have hu : mi Q ≤ L := by linarith only [he, hx, hy, ht', hy']
  have hv : mi (shear Q) ≤ L / (q-1) := by
    apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
    linarith only [he, hx, hy, hm, hy']
  refine ⟨add_le_add hu hv, ?_, ?_⟩
  · change kl (left Q) (tilt q a) + kl (right Q) b ≤ L
    linarith only [he, hm, ht', hy']
  · change t - L ≤ ent Q - ent (left Q)
    linarith only [he, hx, ht', hy', mi_ent hQ, cross_ent_lower hQ.right hr ht]

end

section
variable {p D : ℕ} [Fact p.Prime] {ω ξ : ℝ}

 
def fullEntropy (p D : ℕ) [Fact p.Prime] (ξ : ℝ) (Q : ZMod (p^D) × ZMod (p^D) → ℝ) : ℝ :=
  if (1-ξ) * D * log p ≤ ent (left Q) then 1 else 0


 
theorem many_full_blocks (hD : 0 < D) (hω : 0 < ω) (hξ : 0 < ξ) :
    ∃ k : ℝ, 0 < k ∧ ∀ (ι : Type*) [Fintype ι] (w : ι → ℝ) (Q : ι → ZMod (p^D) × ZMod (p^D) → ℝ),
      Law w → (∀ i, 0 < w i → Law (Q i)) →
      (3*ω/4) * log p ≤ ∑ i, w i * ent (push (lowDigit hD) (right (Q i))) →
      (∑ i, w i * (mi (Q i) + mi (shear (Q i)))) ≤ (ω/4)*k →
      ω/4 ≤ ∑ i, w i * fullEntropy p D ξ (Q i) := by
  obtain ⟨k, hk, hr⟩ := block_rigidity (p := p) hD (show 0 < ω/4 by linarith) hξ
  refine ⟨k, hk, ?_⟩
  intro ι _ w Q hw hQ he ht
  let e := fun i => ent (push (lowDigit hD) (right (Q i)))
  let t := fun i => mi (Q i) + mi (shear (Q i))
  let g := fun i => fullEntropy p D ξ (Q i)
  have hp := log_prime_pos p
  have hpt (i : ι) (hi : 0 < w i) :
      k * e i ≤ (ω/4*k + k*g i + t i) * log p := by
    have h := hQ i hi
    have hsmall : e i ≤ log p := by
      simpa only [ZMod.card] using ent_le_card (h.right.push (lowDigit hD))
    have ht0 : 0 ≤ t i := add_nonneg (mi_nonneg h) (mi_nonneg h.shear)
    have hg0 : 0 ≤ g i := by unfold g fullEntropy; split <;> simp
    have hg := mul_nonneg hk.le hg0
    have ho : 0 ≤ ω/4*k := mul_nonneg (by linarith) hk.le
    by_cases h1 : ω/4 * log p ≤ e i
    · apply (mul_le_mul_of_nonneg_left hsmall hk.le).trans
      apply mul_le_mul_of_nonneg_right _ hp.le
      by_cases h2 : t i ≤ k
      · have h3 : g i = 1 := by simp [g, fullEntropy, hr _ h h1 h2]
        rw [h3]
        linarith only [ho, ht0]
      · linarith only [ho, hg, h2]
    · have hlt := mul_le_mul_of_nonneg_left (le_of_not_ge h1) hk.le
      linarith only [hlt, mul_nonneg ht0 hp.le, mul_nonneg hg hp.le]
  have hsum : k * (∑ i, w i * e i) ≤
      ((∑ i, w i) * (ω/4*k) + k * (∑ i, w i * g i) + ∑ i, w i * t i) * log p := by
    rw [mul_sum, sum_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib, sum_mul]
    apply sum_le_sum
    intro i _
    rcases (hw.nonneg i).eq_or_lt with hi | hi
    · simp [← hi]
    linarith only [mul_le_mul_of_nonneg_left (hpt i hi) hi.le]
  rw [hw.total] at hsum
  change 3*ω/4 * log p ≤ ∑ i, w i * e i at he
  change ∑ i, w i * t i ≤ ω/4 * k at ht
  have hlow := mul_le_mul_of_nonneg_left he hk.le
  have hhigh := mul_le_mul_of_nonneg_right ht hp.le
  change ω/4 ≤ ∑ i, w i * g i
  apply le_of_mul_le_mul_right _ (mul_pos hk hp)
  linarith only [hlow, hhigh, hsum]

end

section
variable {p D : ℕ} [Fact p.Prime] {ω ξ q σ Δ : ℝ}


 
theorem averaged_score_bound (hω : 0 < ω) (hq : 1 < q) (hΔ : 0 < Δ)
    (hgap : σ + Δ/2 ≤ (q-1)*(1-ξ))
    {w : ι → ℝ} {Q : ι → ZMod (p^D) × ZMod (p^D) → ℝ}
    {A : ι → ZMod (p^D) → ℝ} (hw : Law w)
    (hQ : ∀ i, 0 < w i → Law (Q i)) (hA : ∀ i, 0 < w i → Law (A i))
    (hs : ∀ i, 0 < w i → Dominated (left (Q i)) (A i))
    (hcost : ∀ i, 0 < w i → log (moment q (A i)) ≤ -(σ - ω*Δ/64)*D*log p)
    (hfull : ω/4 ≤ ∑ i, w i * fullEntropy p D ξ (Q i)) :
    (∑ i, w i * (ent (left (Q i)) + q * (∑ x, left (Q i) x * log (A i x)))) ≤
      -(σ + 7*ω*Δ/64)*D*log p := by
  let S := fun i => ent (left (Q i)) + q * (∑ x, left (Q i) x * log (A i x))
  let g := fun i => fullEntropy p D ξ (Q i)
  let L := D * log p
  have hL : 0 ≤ L := mul_nonneg (Nat.cast_nonneg D) (log_prime_pos p).le
  have hpt (i : ι) (hi : 0 < w i) :
      S i ≤ -(σ - ω*Δ/64)*L - g i * (Δ/2 * L) := by
    have h1 := (score_le (hA i hi) (hQ i hi).left (hs i hi) q).trans (hcost i hi)
    have h2 := score_le_ent (hA i hi) (hQ i hi).left (hs i hi) (by linarith : 0 ≤ q)
    unfold g fullEntropy S L
    split
    next h =>
      have he := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hq.le)
      have hg := mul_le_mul_of_nonneg_right hgap hL
      have hu := mul_nonneg (mul_pos hω hΔ).le hL
      unfold L at hg hu
      linarith only [he, hg, hu, h2]
    next => linarith only [h1]
  have hsum : ∑ i, w i * S i ≤
      (∑ i, w i) * (-(σ - ω*Δ/64)*L) - (∑ i, w i * g i) * (Δ/2 * L) := by
    rw [sum_mul, sum_mul, ← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    rcases (hw.nonneg i).eq_or_lt with hi | hi
    · simp [← hi]
    linarith only [mul_le_mul_of_nonneg_left (hpt i hi) hi.le]
  rw [hw.total] at hsum
  apply hsum.trans
  change ω/4 ≤ ∑ i, w i * g i at hfull
  have he := mul_le_mul_of_nonneg_right hfull
    (mul_nonneg (half_pos hΔ).le hL)
  unfold L at *
  linarith only [he]

end

end Ternary
end
end
