import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.WalkBeams

section FileWalkBeamShift

namespace AdjacentPair.Projective
open Finset Filter Long
open scoped Classical
noncomputable section

def ShiftedRowFee (k : ℕ) (C : ℝ → ℝ) :=
  ∀ {T τ ν A : ℝ} {w₁ w₂ : ℝ → ℂ}, RowBox T τ ν → Cut k A w₁ → Cut k A w₂ → 1 ≤ A →
    ∀ (s : ℝ) {y : ℝ} {u x : ℝ → ℝ}, Jet k u y A → Jet k x y A →
      Jet k (fun z => rowReal T τ ν w₁ w₂ (s+u z) (x z)) y (C A)

theorem shifted_row_fee (k : ℕ) : ∃ C, Fee C ∧ ShiftedRowFee k C := by
  obtain ⟨D,hD,hD'⟩ := jet_wave k
  have h₁ := fee_const (show (1:ℝ) ≤ 2 by norm_num)
  have h₂ := (fee_const (show (1:ℝ) ≤ 4 by norm_num)).add
    ((fee_const (le_refl (1:ℝ))).mul fee_id)
  have h₃ := fee_id.mul (fee_chain k fee_id h₂)
  have h₄ := fee_chain k (fee_const hD) (h₁.mul fee_id)
  refine ⟨_,(fee_const (show (1:ℝ) ≤ 6 by norm_num)).mul (fee_mul k h₃ h₄),?_⟩
  intro T τ ν A w₁ w₂ h ha hb hA s y u x hu hx
  have ht := h.pos
  have hc : ((band (2*T)).card:ℝ) ≤ 6*T := by
    linarith [card_band (R := 2*T) (by positivity),h.length]
  apply jet_average ht hc (by positivity)
  intro i hi
  have hi' := (mem_band (by positivity)).mp hi
  have hv : |(i:ℝ)/T| ≤ 2 := by rwa [abs_div,abs_of_pos ht,div_le_iff₀ ht]
  have h₅ : ‖τ*(i/T)‖ ≤ 4 := by
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul h.left hv (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h₆ : ‖ν‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by linarith [h.right] : 0 ≤ ν)]
    exact h.upper
  have h₇ : ‖-(i:ℝ)/T‖ ≤ 2 := by rwa [Real.norm_eq_abs,neg_div,abs_neg]
  have hz := (jet_const k y h₅).sub (hx.const_mul h₆)
  have hg : ‖w₁ (i/T) * wave ((-(i:ℝ)/T)*s)‖ ≤ A := by
    rw [norm_mul,wave_norm,mul_one]
    exact (ha.jet (i/T)).value
  have he (z : ℝ) :
      w₁ (i/T) * w₂ (τ*(i/T) - ν*x z) * wave ((-(i:ℝ)/T)*(s+u z)) =
      (w₁ (i/T) * wave ((-(i:ℝ)/T)*s)) * w₂ (τ*(i/T) - ν*x z) * wave ((-(i:ℝ)/T)*u z) := by
    rw [mul_add,wave_add]
    ring
  simp only [he]
  exact (((hb.jet _).comp hz (h₂.one hA)).const_mul hg).mul
    ((hD' _).comp (hu.const_mul h₇) ((h₁.mul fee_id).one hA))

theorem center_fee (k : ℕ) : ∃ C, Fee C ∧ CenterFee k C := by
  obtain ⟨C,hC,hrow⟩ := shifted_row_fee k
  obtain ⟨P,hP,hkern⟩ := fee_kernel k
  obtain ⟨U,hU,hu'⟩ := jet_apodize k
  obtain ⟨V,hV,hv'⟩ := jet_margin k
  have hm := fee_mul k (fee_chain k (fee_const hU) fee_id)
    (fee_chain k (fee_const hV) fee_id)
  have hs := fee_id.add (fee_product k)
  refine ⟨_,fee_mul k hC (fee_mul k hm (hP.compose hs)),?_⟩
  intro T τ ν p t a A w₁ w₂ ψ h h₁ h₂ hψ hA hp ht ha s y u μ x H v w h₃ h₄ h₅ h₆ h₇ h₈
  have hc : A ≤ A + 2^k*A*A := le_add_of_nonneg_right (by positivity)
  have c (b : ℝ) (hb : |b| ≤ A) := (jet_const k y (a := b) hb).raise hc
  have hjet := hkern (hs.one hA) (fun z => (hψ z).raise hc)
    (h₆.raise hc) (c p hp) (c t ht) (h₇.raise hc) (h₈.raise hc)
    (c a ha) ((h₄.mul h₅).raise (le_add_of_nonneg_left (by positivity)))
  exact (hrow h h₁ h₂ hA s h₃ h₅).mul ((((hu' _).comp h₇ hA).mul ((hv' _).comp h₈ hA)).mul hjet)



lemma CompactSpread.shifted {F : Spread} (hf : CompactSpread F) (y : ℝ) :
    CompactSpread (shiftedSpread F y) := by
  refine ⟨?_,fun u μ x H v w h => hf.edge (y+u) μ x H v w h⟩
  let φ : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := fun t => (y+t.1,t.2)
  have hp : Continuous φ := by unfold φ;fun_prop
  exact hf.cont.comp hp

lemma shifted_error {F : Spread} (y s B W μ : ℝ) (q m : ℕ) (a : ℤ) :
    beamError (shiftedSpread F y) s B W 0 μ q m a = beamError F s B W y μ q m a := by
  have ht : shiftedSpread F y 0 = F y := by
    change F (y+0) = F y
    rw [add_zero]
  have he (H v w : ℝ) : spreadAt (shiftedSpread F y) 0 μ H v w = spreadAt F y μ H v w := by
    funext x
    rw [spreadAt,spreadAt,ht]
  have hb : beams (shiftedSpread F y) s B W 0 μ q m a = beams F s B W y μ q m a := by
    apply sum_congr rfl
    intro p _
    funext x
    simp only [beamAt,beam,spreadLobe,he]
  have hf : fan (shiftedSpread F y) s B 0 μ q m a = fan F s B y μ q m a := by
    funext x
    simp only [fan,he]
  rw [beamError,beamError,hb,hf]

end
end AdjacentPair.Projective

end FileWalkBeamShift

section FileWalkBeamIndex

namespace AdjacentPair.Projective
open Finset Filter Long
open scoped Classical
noncomputable section

namespace Stage

variable {t : Stage} {X A ρ Z W A₁ B₁ ε : ℝ} {k₀ k : ℕ} {q : Duo} {g : Rule} {b : TripleKey}

lemma mem_index (ht : t.Valid X A ρ Z k₀) (hw : t.wide) (_hq : q ∈ t.pairs)
    {i j n : ℤ} (hi : i ∈ band (2*t.T₁)) (hj : j ∈ band (2*t.T₂))
    (he : det q.1 q.2 i j = t.d₀*n) :
    (i,j) ∈ t.rowsAt q ∧ t.index q i j = n := by
  have hd := ht.d₀pos
  exact ⟨rowsAt_spec.mpr ⟨hi,hj,Or.inl hw,⟨n,he⟩⟩,by
    rw [index,he,Int.mul_ediv_cancel_left _ (by positivity : (t.d₀:ℤ) ≠ 0)]⟩

lemma index_det (t : Stage) {p : ℤ × ℤ} (hp : p ∈ t.rowsAt q) :
    det q.1 q.2 p.1 p.2 = t.d₀*t.index q p.1 p.2 :=
  (Int.mul_ediv_cancel' (rowsAt_spec.mp hp).2.2.2).symm

lemma level_scale (ht : t.Valid X A ρ Z k₀) (hq : q ∈ t.pairs) :
    t.τ q = q.2*t.T₁/(q.1*t.T₂) ∧ t.ν q = t.d₀*t.B/(q.1*t.T₂) := by
  have h₁ := ht.left_pos
  have h₂ := ht.right_pos
  have hr := ht.jp
  have hq₁ := (ht.pair _ hq).left_pos ht.vp
  constructor
  · rw [τ,T₁,T₂]
    field_simp
  rw [ν,T₂]
  field_simp
  linarith [ht.ratio]

lemma row_coord (ht : t.Valid X A ρ Z k₀) (hq : q ∈ t.pairs)
    {i j n : ℤ} (he : det q.1 q.2 i j = t.d₀*n) :
    t.τ q*(i/t.T₁) - t.ν q*(n/t.B) = j/t.T₂ := by
  have hq₁ := (ht.pair _ hq).left_pos ht.vp
  have ht₁ : 0 < t.T₁ := div_pos ht.jp ht.left_pos
  have ht₂ : 0 < t.T₂ := div_pos ht.jp ht.right_pos
  have hb := ht.bp
  have hn : (i:ℝ)*q.2-j*q.1 = t.d₀*(n:ℝ) := by exact_mod_cast he
  obtain ⟨h₁,h₂⟩ := level_scale ht hq
  rw [h₁,h₂]
  field_simp
  linarith

lemma index_band (ht : t.Valid X A ρ Z k₀) (hw : t.wide) (hq : q ∈ t.pairs)
    {p : ℤ × ℤ} (hp : p ∈ t.rowsAt q) :
    t.index q p.1 p.2 ∈ band (16*t.B) := by
  have hT : 0 < t.T₁ := div_pos ht.jp ht.left_pos
  have hU : 0 < t.T₂ := div_pos ht.jp ht.right_pos
  have hb := ht.bp
  obtain ⟨hi,hj,_⟩ := rowsAt_spec.mp hp
  have hi' : |(p.1:ℝ)/t.T₁| ≤ 2 := by
    rw [abs_div,abs_of_pos hT,div_le_iff₀ hT]
    exact (mem_band (by positivity)).mp hi
  have hj' : |(p.2:ℝ)/t.T₂| ≤ 2 := by
    rw [abs_div,abs_of_pos hU,div_le_iff₀ hU]
    exact (mem_band (by positivity)).mp hj
  have hh := (ht.pair _ hq).box ht hw.1
  have hl : |t.τ q*(p.1/t.T₁)| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul hh.left hi' (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have he := row_coord ht hq (t.index_det hp)
  have hsub := abs_sub (t.τ q*(p.1/t.T₁)) ((p.2:ℝ)/t.T₂)
  have he' : t.τ q*(p.1/t.T₁) - p.2/t.T₂ = t.ν q*(t.index q p.1 p.2/t.B) := by linarith
  rw [he',abs_mul] at hsub
  have hν := hh.right.trans (le_abs_self (t.ν q))
  have ha := mul_le_mul_of_nonneg_right hν (abs_nonneg ((t.index q p.1 p.2:ℝ)/t.B))
  rw [mem_band (by positivity),← div_le_iff₀ hb,← abs_of_pos hb,← abs_div]
  linarith

def fiber (t : Stage) (q : Duo) (n : ℤ) :=
  (t.rowsAt q).filter fun p => t.index q p.1 p.2 = n

lemma fiber_eq (ht : t.Valid X A ρ Z k₀) (hw : t.wide) (hq : q ∈ t.pairs) (n : ℤ) :
    ∑ p ∈ t.fiber q n, t.atWeight q p.1 p.2 =
    rowValue q.1 q.2 t.d₀ t.T₁ (t.τ q) (t.ν q) t.B (t.w₁ q) (t.w₂ q) n := by
  let S := (band (2*t.T₁)).filter fun i => (q.1:ℤ) ∣ i*(q.2:ℤ) - t.d₀*n
  have he (p : ℤ × ℤ) (hp : p ∈ t.fiber q n) : det q.1 q.2 p.1 p.2 = t.d₀*n := by
    rw [t.index_det (mem_filter.mp hp).1,(mem_filter.mp hp).2]
  have hs : (t.fiber q n).image Prod.fst ⊆ S := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    have h' := he p hp
    unfold det at h'
    exact mem_filter.mpr ⟨(rowsAt_spec.mp (mem_filter.mp hp).1).1,⟨p.2,by linarith⟩⟩
  have hinj : Set.InjOn Prod.fst (t.fiber q n : Set (ℤ × ℤ)) := by
    intro p hp r hr hpr
    have hp' := he p hp
    have hr' := he r hr
    have hq₁ := (ht.pair _ hq).left_pos ht.vp
    apply Prod.ext hpr
    apply mul_right_cancel₀ (by positivity : (q.1:ℤ) ≠ 0)
    unfold det at hp' hr'
    rw [hpr] at hp'
    linarith
  unfold rowValue
  rw [← sum_subset hs]
  · rw [sum_image hinj]
    exact sum_congr rfl fun p hp => by rw [atWeight,row_coord ht hq (he p hp)]
  intro i hi hn
  obtain ⟨hi,j,hj⟩ := mem_filter.mp hi
  have hd : det q.1 q.2 i j = t.d₀*n := by unfold det;linarith
  have hT : 0 < t.T₂ := div_pos ht.jp ht.right_pos
  have hj' : j ∉ band (2*t.T₂) := by
    intro hv
    have hg := mem_index ht hw hq hi hv hd
    exact hn (mem_image.mpr ⟨(i,j),mem_filter.mpr hg,rfl⟩)
  have hcut : 2 < |(j:ℝ)/t.T₂| := by
    rw [abs_div,abs_of_pos hT,lt_div_iff₀ hT]
    exact lt_of_not_ge fun h => hj' ((mem_band (by positivity)).mpr h)
  rw [row_coord ht hq hd,(ht.smooth _ hq).2.1.off _ hcut,mul_zero]

end Stage

end
end AdjacentPair.Projective

end FileWalkBeamIndex

section FileWalkBeamPlay

namespace AdjacentPair.Projective
open Finset Filter Long
open scoped Classical
noncomputable section

namespace Stage

variable {t : Stage} {X A ρ Z W A₁ B₁ ε : ℝ} {k₀ k : ℕ} {q : Duo} {g : Rule} {b : TripleKey}

def strip (t : Stage) (g : Rule) (b : TripleKey) (q : Duo) (m : ℕ) :=
  ∑ p ∈ t.rowsAt q, t.rearAt g b q m p.1 p.2

def played (t : Stage) (g : Rule) (b : TripleKey) (q : Duo) (m : ℕ) (n : ℤ) :=
  tune (-(m*n)) (t.rearSignal g b q (-(m*n)))

def fullRow (t : Stage) (g : Rule) (b : TripleKey) (q : Duo) (m : ℕ) :=
  ∑ n ∈ band (16*t.B),
    rowValue q.1 q.2 t.d₀ t.T₁ (t.τ q) (t.ν q) t.B (t.w₁ q) (t.w₂ q) n •
      t.played g b q m n

def lowRow (t : Stage) (g : Rule) (b : TripleKey) (q : Duo) (m : ℕ) (W : ℝ) :=
  ∑ n ∈ band (16*t.B),
    rowLow q.1 q.2 t.d₀ t.T₁ (t.τ q) (t.ν q) t.B (W/2) (t.w₁ q) (t.w₂ q) n •
      t.played g b q m n

lemma atom_seed (ht : t.Valid X A ρ Z k₀) (hq : q ∈ t.pairs)
    (h : KernelRule g A B₁ ε k₀) (hb : b ∈ g.triples) (m : ℕ) (i j : ℤ) :
    Seed (t.rearAt g b q m i j) :=
  ((rear_support ht ht.sp h hb hq _).note _).smul _

lemma strip_period (ht : t.Valid X A ρ Z k₀) (hw : t.wide) (hq : q ∈ t.pairs)
    (h : KernelRule g A B₁ ε k₀) (hb : b ∈ g.triples) (m : ℕ) :
    period (t.strip g b q m) = t.a m • t.fullRow g b q m := by
  funext x
  rw [strip,period_finset _ (fun p _ => atom_seed ht hq h hb m p.1 p.2)]
  rw [← sum_fiberwise_of_maps_to (s := t.rowsAt q) (t := band (16*t.B))
    (g := fun p => t.index q p.1 p.2) (fun _ hp => index_band ht hw hq hp)]
  rw [fullRow,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,mul_sum]
  apply sum_congr rfl
  intro n _
  rw [← fiber_eq ht hw hq,Pi.smul_apply,smul_eq_mul,sum_mul,mul_sum]
  apply sum_congr rfl
  intro p hp
  have he : t.index q p.1 p.2 = n := (mem_filter.mp hp).2
  rw [rearAt,period_smul,he,
    (rear_vertical _ _ _ _ _).note_period (rear_support ht ht.sp h hb hq _),played,mul_assoc]

lemma cut_mono {f : ℝ → ℂ} (hf : Cut k₀ A f) (hk : k ≤ k₀) (ha : A ≤ A₁) :
    Cut k A₁ f := ⟨fun x => ((hf.jet x).lower hk).raise ha,hf.off⟩

lemma low_error (ht : t.Valid X A ρ Z k₀) (hw : t.wide) (hq : q ∈ t.pairs)
    (h : KernelRule g A B₁ ε k₀) (hb : b ∈ g.triples)
    (hk : k ≤ k₀) (hW : 2 ≤ W) (m : ℕ) :
    SupportAt (t.fullRow g b q m - t.lowRow g b q m W) t.s 200
      (40*t.B * (t.T₁ * (rowLoss k A * ((W/2)⁻¹)^k) * (B₁/t.s))) := by
  have hp := ht.pair _ hq
  have hb' := ht.smooth _ hq
  have he (n : ℤ) := (hp.box ht hw.1).reduce (cut_mono hb'.1 hk le_rfl)
    (cut_mono hb'.2.1 hk le_rfl) hp.coprime.symm (hp.left_pos ht.vp)
    (by positivity : 0 < W/2) t.d₀ t.B n
  let L := t.T₁ * (rowLoss k A * ((W/2)⁻¹)^k) * (B₁/t.s)
  have hL : 0 ≤ L := mul_nonneg ((norm_nonneg _).trans (he 0))
    (div_nonneg (zero_le_one.trans h.cost) ht.sp.le)
  unfold fullRow lowRow
  rw [← sum_sub_distrib]
  apply SupportAt.raise (B := ∑ _ ∈ band (16*t.B), L)
  · apply support_sum _ ht.sp (by norm_num)
    intro n _
    rw [← sub_smul]
    apply SupportAt.raise ((rear_support ht ht.sp h hb hq (-(m*n))).tuned (-(m*n)) |>.factor _)
    exact mul_le_mul_of_nonneg_right (he n) (div_nonneg (zero_le_one.trans h.cost) ht.sp.le)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (band_sixteen ht.B) hL

end Stage

end
end AdjacentPair.Projective

end FileWalkBeamPlay

section FileWalkBeamFan

namespace AdjacentPair.Projective
open Finset Filter Long
open scoped Classical
noncomputable section

namespace Stage

variable {t : Stage} {X A ρ Z W A₁ B₁ ε : ℝ} {k₀ k : ℕ} {q : Duo} {g : Rule} {b : TripleKey}

def toneFans (t : Stage) (g : Rule) (b : TripleKey) (q : Duo) (m : ℕ) (W : ℝ) :=
  ∑ i ∈ retain q.1 t.T₁ (W/2),
    fan (t.field g b q) t.s t.B (i*t.T₁/q.1) (m/t.U) (qeff q i) m (shiftAt q.1 q.2 t.d₀ i)

def toneBeams (t : Stage) (g : Rule) (b : TripleKey) (q : Duo) (m : ℕ) (W : ℝ) :=
  ∑ i ∈ retain q.1 t.T₁ (W/2),
    beams (t.field g b q) t.s t.B W (i*t.T₁/q.1) (m/t.U) (qeff q i) m (shiftAt q.1 q.2 t.d₀ i)

def front (t : Stage) (q : Duo) : ℝ := t.T₁ / (q.1*t.s)

lemma phase_split (q : Duo) (d m : ℕ) (i n : ℤ) (y : ℝ) :
    wave (-(n:ℝ)*(m*y - shiftAt q.1 q.2 d i / (qeff q i:ℝ))) =
    wave (shiftAt q.1 q.2 d i * (n:ℝ) / q.1) * wave (↑(-(m*n):ℤ)*y) := by
  rw [← wave_add]
  congr 1
  simp only [Int.cast_neg,Int.cast_mul,Int.cast_natCast]
  by_cases hi : i = 0
  · simp [hi,shiftAt]
    ring
  rw [qeff,ite_eq_right hi]
  ring

lemma last_eq (ht : t.Valid X A ρ Z k₀) (g : Rule) (b : TripleKey) (q : Duo) (m : ℕ) (n : ℤ)
    (x : Space) :
    t.rearSignal g b q (-(m*n)) x =
      if area x ∈ Set.Icc 1 3 then
        apodize (x.1 1/t.s) * margin (x.2 1/t.s) / t.s *
          smoothKernel (t.ψ q) (area x) (g.loc b.1) (g.loc b.2.1)
            (x.1 1/t.s) (x.2 1/t.s) (g.loc b.2.2) ((m/t.U)*(n/t.B))
      else 0 := by
  have he : (↑(m*n:ℤ):ℝ) / t.s^2 = m/t.U*(n/t.B) := by
    rw [Int.cast_mul,Int.cast_natCast,ht.scale,div_mul_div_comm]
  simp only [rearSignal,neg_neg,lastWave,winR,sampledRight,Rule.at3,he]
  split <;> simp

lemma low_play (ht : t.Valid X A ρ Z k₀) (g : Rule) (b : TripleKey) (q : Duo) (m : ℕ) (W : ℝ) :
    t.lowRow g b q m W = (t.front q:ℂ) • t.toneFans g b q m W := by
  have hT : 0 < t.T₁ := div_pos ht.jp ht.left_pos
  funext x
  simp only [lowRow,toneFans,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,rowLow,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [fan]
  split
  · rename_i hx
    rw [lateral,mul_sum]
    apply sum_congr rfl
    intro n _
    rw [played,tune,last_eq ht,ite_eq_left hx,phase_split,front,Complex.ofReal_div,
      Complex.ofReal_mul,Complex.ofReal_natCast,spreadAt,field,spread,rowReal_eq hT]
    ring
  rename_i hx
  rw [mul_zero]
  exact sum_eq_zero fun n _ => by rw [played,tune,last_eq ht,ite_eq_right hx,mul_zero,mul_zero]

end Stage

end
end AdjacentPair.Projective

end FileWalkBeamFan

section FileWalkBeamLoss

namespace AdjacentPair.Projective
open Finset Filter Long
open scoped Classical
noncomputable section

namespace Stage

variable {t : Stage} {X A ρ Z W A₁ B₁ ε : ℝ} {k₀ k : ℕ} {q : Duo} {g : Rule} {b : TripleKey}

lemma modinv_coprime {u v : ℕ} [NeZero u] (h : v.Coprime u) :
    (modInverse u v).natAbs.Coprime u := by
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr h
  have hv : IsUnit ((v:ZMod u)*(v:ZMod u)⁻¹) := by
    rw [ZMod.mul_inv_of_unit _ hu]
    exact isUnit_one
  rw [← Dual.cast_unit,modInverse,Int.cast_natCast,ZMod.natCast_zmod_val]
  exact isUnit_of_mul_isUnit_right hv

lemma shift_unit (ht : t.Valid X A ρ Z k₀) (hq : q ∈ t.pairs)
    (hW : 2 ≤ W) (hz : W ≤ Z) {i : ℤ} (hi : i ∈ retain q.1 t.T₁ (W/2)) :
    0 < qeff q i ∧ Int.gcd (shiftAt q.1 q.2 t.d₀ i) (qeff q i) = 1 := by
  by_cases hi' : i = 0
  · simp [qeff,hi',shiftAt]
  have hp := ht.pair _ hq
  have hu : NeZero q.1 := ⟨(hp.left_pos ht.vp).ne'⟩
  have hc := hp.primitive ht (by positivity) (by linarith) hi hi'
  rw [qeff,ite_eq_right hi']
  refine ⟨hp.left_pos ht.vp,?_⟩
  rw [Int.gcd,Int.natAbs_natCast,shiftAt,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast]
  exact (hc.mul_left hp.unit₁).mul_left (modinv_coprime hp.coprime.symm)

lemma field_compact (ht : t.Valid X A ρ Z k₀) (hw : t.wide) (hq : q ∈ t.pairs)
    (g : Rule) (b : TripleKey) : CompactSpread (t.field g b q) := by
  obtain ⟨h₁,h₂,hψ,_⟩ := ht.smooth _ hq
  exact compact_spread ((ht.pair _ hq).box ht hw.1) h₁ h₂
    (hψ 0).smooth.continuous _ _ _

lemma field_jet (ht : t.Valid X A ρ Z k₀) (hw : t.wide) (hq : q ∈ t.pairs)
    (h : KernelRule g A B₁ ε k₀) (hb : b ∈ g.triples) (hk : k ≤ k₀)
    (ha : A ≤ A₁) (h₁ : 200 ≤ A₁) (h₂ : B₁ ≤ A₁)
    {C : ℝ → ℝ} (hf : CenterFee k C) (y : ℝ) :
    SpreadJet k (shiftedSpread (t.field g b q) y) A₁ (C A₁) := by
  obtain ⟨h₃,h₄,hψ,_⟩ := ht.smooth _ hq
  obtain ⟨hp,ht'⟩ := mem_product.mp hb
  obtain ⟨hu,hv⟩ := mem_product.mp ht'
  exact hf ((ht.pair _ hq).box ht hw.1) (cut_mono h₃ hk ha) (cut_mono h₄ hk ha)
    (fun z => ((hψ z).lower hk).raise ha) (by linarith)
    ((h.loc _ hp).trans h₂) ((h.loc _ hu).trans h₂) ((h.loc _ hv).trans h₂) y

lemma row_bounds (ht : t.Valid X A ρ Z k₀) {m : ℕ} (hm : m ∈ t.I) :
    0 < m ∧ 1 ≤ (m:ℝ)/t.U ∧ (m:ℝ)/t.U ≤ 2 ∧ ((m:ℝ)/t.U)*t.s^2 = (m:ℝ)*t.B := by
  have hr := ht.row _ hm
  refine ⟨by exact_mod_cast ht.up.trans_le hr.1,(one_le_div ht.up).mpr hr.1,
    (div_le_iff₀ ht.up).mpr hr.2.1,?_⟩
  rw [ht.scale,← mul_assoc,div_mul_cancel₀ _ ht.up.ne']

lemma tone_seed (ht : t.Valid X A ρ Z k₀) (hw : t.wide) (hq : q ∈ t.pairs) (hW : 2 ≤ W) {m : ℕ} (hm : m ∈ t.I)
    (g : Rule) (b : TripleKey) :
    Seed (t.toneBeams g b q m W) :=
  seed_sum _ fun _ _ =>
    (field_compact ht hw hq g b).beams_seed ht.sp ht.bp (by positivity)
      (row_bounds ht hm).2.1 _ _ _ _

lemma tone_loss (ht : t.Valid X A ρ Z k₀) (hw : t.wide) (hq : q ∈ t.pairs)
    (h : KernelRule g A B₁ ε k₀) (hb : b ∈ g.triples)
    (hk : k ≤ k₀) (hW : 2 ≤ W) (hz : W ≤ Z)
    (ha : A ≤ A₁) (h₁ : 200 ≤ A₁) (h₂ : B₁ ≤ A₁)
    {C : ℝ → ℝ} (hc : Fee C) (hf : CenterFee k C) {m : ℕ} (hm : m ∈ t.I) :
    SupportAt (t.toneFans g b q m W - (t.B:ℂ) • period (t.toneBeams g b q m W)) t.s 200
      ((retain q.1 t.T₁ (W/2)).card * lateralLoss k t.B (C A₁) W) := by
  have hF := field_compact ht hw hq g b
  obtain ⟨hm₁,hμ,hμ',he⟩ := row_bounds ht hm
  have hA : 1 ≤ A₁ := by linarith
  let R := retain q.1 t.T₁ (W/2)
  let V (i : ℤ) := beams (t.field g b q) t.s t.B W (i*t.T₁/q.1) (m/t.U)
    (qeff q i) m (shiftAt q.1 q.2 t.d₀ i)
  have hv (i : ℤ) (_ : i ∈ R) : Seed (V i) :=
    hF.beams_seed ht.sp ht.bp (by positivity) hμ _ _ _ _
  have hp : period (t.toneBeams g b q m W) = ∑ i ∈ R, period (V i) := by
    funext x
    exact (period_finset R hv x).trans (Finset.sum_apply _ _ _).symm
  rw [hp,smul_sum,toneFans,← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  apply support_sum _ ht.sp (by norm_num)
  intro i hi
  obtain ⟨hq',hu⟩ := shift_unit ht hq hW hz hi
  let y := (i:ℝ)*t.T₁/q.1
  have hjet : SpreadJet k (shiftedSpread (t.field g b q) y) A₁ (C A₁) := by
    intro z u μ x H v w ju jμ jx jH jv jw
    exact field_jet ht hw hq h hb hk ha h₁ h₂ hf y ju jμ jx jH jv jw
  have herr := hjet.beam_error (hF.shifted y) h₁ (zero_le_one.trans (hc.one hA))
    ht.sp ht.bp (by positivity : 0 < W) (by rw [abs_zero];linarith : |(0:ℝ)| ≤ A₁)
    hμ (hμ'.trans (by linarith)) hq' hm₁ hu he
  rw [shifted_error] at herr
  exact herr

end Stage

end
end AdjacentPair.Projective

end FileWalkBeamLoss

section FileWalkBeamCharge

namespace AdjacentPair.Projective
open Finset Filter Long
open scoped Classical
noncomputable section

namespace Stage

variable {t : Stage} {X A ρ Z W A₁ B₁ ε : ℝ} {k₀ k : ℕ} {q : Duo} {g : Rule} {b : TripleKey}

def beamCharge (t : Stage) (q : Duo) (k : ℕ) (A B₁ D W : ℝ) :=
   40*t.B * (t.T₁ * (rowLoss k A * ((W/2)⁻¹)^k) * (B₁/t.s)) +
     t.front q * ((retain q.1 t.T₁ (W/2)).card * lateralLoss k t.B D W)

lemma front_range (ht : t.Valid X A ρ Z k₀) (hq : q ∈ t.pairs) :
    0 ≤ t.front q ∧ t.front q ≤ 1 := by
  have hp := ht.pair _ hq
  have hq' := hp.left_pos ht.vp
  have hs := ht.sp
  have hT : 0 < t.T₁ := div_pos ht.jp ht.left_pos
  refine ⟨by unfold front;positivity,?_⟩
  rw [front,← div_div,div_le_one hs]
  apply (hp.front_size ht).2.trans
  have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 8) ht.height
  linarith [ht.se.1]

lemma row_card (ht : t.Valid X A ρ Z k₀) : (t.I.card:ℝ) ≤ 2*X := by
  have hx := ht.J.1.trans ht.je
  have hs : t.I ⊆ Icc 1 ⌊2*X⌋₊ := by
    intro m hm
    exact mem_Icc.mpr ⟨(row_bounds ht hm).1,
      Nat.le_floor ((ht.row _ hm).2.1.trans (by linarith [ht.ue]))⟩
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le (by positivity)

lemma retained_card (ht : t.Valid X A ρ Z k₀) (hq : q ∈ t.pairs) (W : ℝ) :
    ((retain q.1 t.T₁ (W/2)).card:ℝ) ≤ 2*X := by
  have hs : retain q.1 t.T₁ (W/2) ⊆ Long.centered q.1 := filter_subset _ _
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  rw [Long.centered_card]
  exact ((ht.pair _ hq).qmax ht).1

lemma lateral_le (ht : t.Valid X A ρ Z k₀) (hW : 2 ≤ W) (hk : (k:ℝ) ≤ X)
    {D : ℝ} (hd : 0 ≤ D) :
    lateralLoss k t.B D W ≤ 105*X^2*D*((W/2)⁻¹)^k := by
  have hx := ht.J.1.trans ht.je
  have hc : 3*(2*(16*t.B+k)+1) ≤ 105*X^2 := by nlinarith [ht.be]
  have hu : (W⁻¹)^k ≤ ((W/2)⁻¹)^k := pow_le_pow_left₀ (by positivity)
    ((inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)) _
  rw [lateralLoss,← mul_assoc,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hc hd) hu (by positivity) (by positivity)

lemma charge_le (ht : t.Valid X A ρ Z k₀) (hq : q ∈ t.pairs)
    (hW : 2 ≤ W) (hk : (k:ℝ) ≤ X) (ha : 1 ≤ A) (hb : 1 ≤ B₁)
    {D : ℝ} (hd : 0 ≤ D) :
    (t.I.card:ℝ) * t.beamCharge q k A B₁ D W ≤
      512*X^4*(B₁*rowLoss k A+D)*((W/2)⁻¹)^k := by
  have hx := ht.J.1.trans ht.je
  have hL := (fee_rowLoss k).one ha
  have hT : t.T₁ ≤ X := (div_le_self ht.jp.le ht.ve.1).trans ht.je
  have hB : B₁/t.s ≤ 4*B₁ := by
    rw [div_le_iff₀ ht.sp,mul_comm 4,mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by linarith [ht.se.1])
  have hrow : 40*t.B * (t.T₁ * (rowLoss k A * ((W/2)⁻¹)^k) * (B₁/t.s)) ≤
      40*X^2 * (X * (rowLoss k A * ((W/2)⁻¹)^k) * (4*B₁)) := by
    have hs := ht.sp
    have hb' := ht.bp
    have ht' : 0 < t.T₁ := div_pos ht.jp ht.left_pos
    exact mul_le_mul (mul_le_mul_of_nonneg_left ht.be (by norm_num))
      (mul_le_mul (mul_le_mul_of_nonneg_right hT (by positivity)) hB (by positivity)
        (by positivity)) (by positivity) (by positivity)
  have hbeam : t.front q * ((retain q.1 t.T₁ (W/2)).card * lateralLoss k t.B D W) ≤
      2*X * (105*X^2*D*((W/2)⁻¹)^k) := by
    have hn : 0 ≤ lateralLoss k t.B D W := by have hu := ht.bp;unfold lateralLoss;positivity
    apply (mul_le_of_le_one_left (by positivity) (front_range ht hq).2).trans
    exact mul_le_mul (retained_card ht hq W) (lateral_le ht hW hk hd) hn (by positivity)
  apply (mul_le_mul_of_nonneg_left (add_le_add hrow hbeam) (Nat.cast_nonneg t.I.card)).trans
  apply (mul_le_mul_of_nonneg_right (row_card ht) (by positivity)).trans
  rw [mul_add,mul_add (512*X^4),add_mul]
  apply add_le_add
  · apply le_trans (b := 320*X^4*(B₁*rowLoss k A)*((W/2)⁻¹)^k)
    · exact le_of_eq (by ring)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)) (by positivity)
  apply le_trans (b := 420*X^4*D*((W/2)⁻¹)^k)
  · exact le_of_eq (by ring)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)) (by positivity)

end Stage

end
end AdjacentPair.Projective

end FileWalkBeamCharge

section FileWalkBeamRear

namespace AdjacentPair.Projective
open Finset Filter Long
open scoped Classical
noncomputable section

namespace Stage

variable {t : Stage} {X A ρ Z W A₁ B₁ ε : ℝ} {k₀ k : ℕ} {q : Duo} {g : Rule} {b : TripleKey}

lemma period_scalar (a : ℂ) (f : Signal) : period (a • f) = a • period f :=
  funext fun x => period_smul a f x

lemma period_difference (ht : t.Valid X A ρ Z k₀) (hw : t.wide) (hq : q ∈ t.pairs)
    (h : KernelRule g A B₁ ε k₀) (hb : b ∈ g.triples)
    (m : ℕ) (W : ℝ) :
    period (t.strip g b q m) -
        period (((t.B*t.T₁/(q.1*t.s):ℝ):ℂ) • (t.a m • t.toneBeams g b q m W)) =
      t.a m • ((t.fullRow g b q m - t.lowRow g b q m W) +
        (t.front q:ℂ) • (t.toneFans g b q m W - (t.B:ℂ) • period (t.toneBeams g b q m W))) := by
  rw [strip_period ht hw hq h hb,period_scalar,period_scalar,low_play ht]
  have he : ((t.B*t.T₁/(q.1*t.s):ℝ):ℂ) = (t.B:ℂ) * (t.front q:ℂ) := by
    rw [front,mul_div_assoc,Complex.ofReal_mul]
  rw [he]
  funext x
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma approximate_strip (ht : t.Valid X A ρ Z k₀) (hw : t.wide) (hq : q ∈ t.pairs)
    (h : KernelRule g A B₁ ε k₀) (hb : b ∈ g.triples)
    (hk : k ≤ k₀) (hW : 2 ≤ W) (hz : W ≤ Z)
    (ha : A ≤ A₁) (h₁ : 200 ≤ A₁) (h₂ : B₁ ≤ A₁)
    {C : ℝ → ℝ} (hc : Fee C) (hf : CenterFee k C) {m : ℕ} (hm : m ∈ t.I) :
    ApproxFold (t.strip g b q m)
      (((t.B*t.T₁/(q.1*t.s):ℝ):ℂ) • (t.a m • t.toneBeams g b q m W))
      t.s 200 (t.beamCharge q k A B₁ (C A₁) W) := by
  refine ⟨seed_sum _ (fun p _ => atom_seed ht hq h hb _ _ _),
    ((tone_seed ht hw hq hW hm g b).smul _).smul _,?_⟩
  rw [period_difference ht hw hq h hb]
  have ha' := low_error ht hw hq h hb hk hW m
  have hb' := (tone_loss ht hw hq h hb hk hW hz ha h₁ h₂ hc hf hm).factor (t.front q:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (front_range ht hq).1] at hb'
  have hr := ha'.plus hb'
  exact (hr.factor _).raise (mul_le_of_le_one_left hr.amp (ht.row _ hm).2.2)

theorem rear_approx (ht : t.Valid X A ρ Z k₀) (hw : t.wide) (hq : q ∈ t.pairs)
    (h : KernelRule g A B₁ ε k₀) (hb : b ∈ g.triples)
    (hk : k ≤ k₀) (hW : 2 ≤ W) (hz : W ≤ Z)
    (ha : A ≤ A₁) (h₁ : 200 ≤ A₁) (h₂ : B₁ ≤ A₁)
    {C : ℝ → ℝ} (hc : Fee C) (hf : CenterFee k C)
    (hA : 1 ≤ A) (hx : (k:ℝ) ≤ X) :
    ApproxFold (t.rear g b q)
      (((t.B*t.T₁/(q.1*t.s):ℝ):ℂ) • t.beamSum g b q W)
      t.s 200 (512*X^4*(B₁*rowLoss k A+C A₁)*((W/2)⁻¹)^k) := by
  have he : ((t.B*t.T₁/(q.1*t.s):ℝ):ℂ) • t.beamSum g b q W =
      ∑ m ∈ t.I, ((t.B*t.T₁/(q.1*t.s):ℝ):ℂ) • (t.a m • t.toneBeams g b q m W) := by
    simp only [beamSum,toneBeams,smul_sum]
  rw [he]
  apply ApproxFold.up (M := (t.I.card:ℝ) * t.beamCharge q k A B₁ (C A₁) W)
  · exact ApproxFold.sum_le _ ht.sp (by norm_num)
      (fun _ hm => approximate_strip ht hw hq h hb hk hW hz ha h₁ h₂ hc hf hm)
  exact charge_le ht hq hW hx hA h.cost (zero_le_one.trans (hc.one (by linarith)))

end Stage

end
end AdjacentPair.Projective

end FileWalkBeamRear
