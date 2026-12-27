import Conjectures.GaussianBeal.FiveFivePrime.TwinDepth
import Conjectures.GaussianBeal.FiveFivePrime.FifthSpectralBoundPart01

noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic.Fiber
open Shape Numerics

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma valid_at5 : four.Valid 5 0.56758 := by
  constructor <;> simp [unitGain, q, minM, s, score, weightLog, same, cap]
  · norm_num
  · norm_num
  · exact (P.le (P.mul (P.natCast 2) (P.sci 56758 true 5)) (P.add (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.div (P.sqrt (P.natCast 21) ⟨⟨5809104830302066066028452100675,1267650600228229401496703205376⟩,⟨5809104830302066066028452100676,1267650600228229401496703205376⟩⟩ rfl) (P.sqrt (P.natCast 8) ⟨⟨3585457342386312954798844046557,1267650600228229401496703205376⟩,⟨3585457342386312954798844046558,1267650600228229401496703205376⟩⟩ rfl) rfl) (P.sqrt (P.mul (P.div (P.sub (P.natCast 5) P.one) (P.natCast 5) rfl) (P.sub (P.natCast 2) (P.div (P.sub (P.natCast 5) P.one) (P.natCast 5) rfl))) ⟨⟨1242038857076794785621745717070,1267650600228229401496703205376⟩,⟨1242038857076794785621745717071,1267650600228229401496703205376⟩⟩ rfl)) P.one)) (P.sub (P.div (P.natCast 21) (P.natCast 8) rfl) P.one) rfl) (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.natCast 2) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨818323753292969962226,1180591620717411303424⟩,⟨818323753292969962227,1180591620717411303424⟩⟩ rfl) (P.natCast 2) rfl)) (P.natCast 2) rfl) 72 5986310706507378352962293074805895248510699696029695 rfl) (P.div (P.sqrt (P.natCast 21) ⟨⟨5809104830302066066028452100675,1267650600228229401496703205376⟩,⟨5809104830302066066028452100676,1267650600228229401496703205376⟩⟩ rfl) (P.sqrt (P.natCast 8) ⟨⟨3585457342386312954798844046557,1267650600228229401496703205376⟩,⟨3585457342386312954798844046558,1267650600228229401496703205376⟩⟩ rfl) rfl)) (P.sqrt (P.mul (P.div (P.sub (P.natCast 5) P.one) (P.natCast 5) rfl) (P.sub (P.natCast 2) (P.div (P.sub (P.natCast 5) P.one) (P.natCast 5) rfl))) ⟨⟨1242038857076794785621745717070,1267650600228229401496703205376⟩,⟨1242038857076794785621745717071,1267650600228229401496703205376⟩⟩ rfl)) P.one)) (P.sub (P.div (P.natCast 21) (P.natCast 8) rfl) P.one) rfl)) rfl)

end OAI.NumberTheory.Beal.Cyclic.Fiber

namespace TwinDepth
open GaussianBealOdd
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real
variable {n : ℕ} {j τ : ℝ}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem sum_saving (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) {t : G} (ht : t ≠ 0) :
    (Fintype.card Bool : ℝ) * saving j τ p (((N t).factorization p.val : ℝ) / 2) ≤
      ∑ i : Bool, saving j τ p (padVal (σ (pair i t))) := by
  have he := sum_val (σ.comp emb) t ht
  rw [Fintype.sum_bool,Fintype.card_bool]
  change (↑(2:ℕ) : ℝ) * saving j τ p _ ≤ saving j τ p (padVal ((σ.comp emb) t)) +
    saving j τ p (padVal ((σ.comp emb) (star t)))
  unfold saving
  push_cast
  rw [← he]
  exact le_of_eq (by ring)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem sharp_comparison (H : OAI.NumberTheory.Beal.Spectral.SpectralInequality)
    (P : Admissible n j τ)
    {x y : G} {L : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (ht : x-y ≠ 0)
    (hc : IsCoprime x y) (fx : Deep n x) (fy : Deep n y) (ft : Deep n (x-y))
    (odd : ¬2 ∣ N (x-y)) (hl : 0 < L) (hxl : N x ≤ L) (hyl : N y ≤ 4*L)
    (big : 9 ≤ 0.882 + log L / 4) :
    j * (log (N (x-y)) / 2) - τ * log 2 ≤
      0.882 + log L / 4 + 2.020 := by
  have g := global_of_spectral H localBridge
  have hs : HasPrimeSum (fun p => saving j τ p (((N (x-y)).factorization p.val : ℝ)/2))
      (j * (log (N (x-y)) / 2) - τ * log 2) := by
    simpa only [saving,Nat.cast_ofNat] using
      (((HasPrimeSum.factorization (N (x-y))).div_const 2).const_mul j).sub
        (HasPrimeSum.single Nat.prime_two τ)
  obtain ⟨R,card,stable,avoid,mem⟩ := turn_frame hx hy ht
  have hw : Fiber.four.s.Root (emb ii) := by
    change Shape.square.Root (emb ii)
    simp [Shape.Root,Shape.e,sq_i]
  refine le_trans (Fiber.boundSmallFrame (X:=turn x y) (Y:=turn y x) g P.valid hw
    card stable avoid mem hs big ?_ ?_) (add_le_add le_rfl Fiber.expense_four)
  · intro σ i
    have hh := arch_bound (σ.comp (pair i)) hl hx hxl hyl
    cases i
    · simpa only [turn,Fiber.arch,RingHom.comp_apply,add_comm] using hh
    · exact hh
  · intro p σ
    refine ⟨fun i => saving j τ p (padVal (σ (pair i (x-y)))), ?_,sum_saving p σ ht⟩
    intro i
    cases i
    · have hf : Deep n (y-x) := by rw [← neg_sub]; exact ft.neg
      have hh := deep_input (p:=p) (σ.comp (pair false)) P hy hx
        (show y-x ≠ 0 by rw [← neg_sub]; exact neg_ne_zero.mpr ht) hc.symm fy fx hf
        (by rw [← neg_sub,N_neg]; exact odd)
      rw [show y-x = -(x-y) by ring, map_neg] at hh
      simpa only [turn,RingHom.comp_apply,padVal,norm_neg] using hh
    · exact deep_input (p:=p) (σ.comp (pair true)) P hx hy ht hc fx fy ft odd

end TwinDepth

namespace TwinDepth
open GaussianBealOdd
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Cutoff (n k : ℕ) (j τ : ℝ) : Prop extends Admissible n j τ where
  slope : 0.5 ≤ j
  tall : 9 ≤ 0.882 + ((k:ℝ)-2)*log 2/4
  strict : 2.902 + τ*log 2 < (j/2 - 1/4)*(((k:ℝ)-2)*log 2)

variable {n k : ℕ} {j τ : ℝ} (C : Cutoff n k j τ)
include C

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem orderedSharp {s t u : G} (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0)
    (he : s+t+u=0) (hcop : IsCoprime t u)
    (fs : Deep n s) (ft : Deep n t) (fu : Deep n u)
    (odd : ¬2 ∣ N s) (hle : N t ≤ N s) : 4*N s < 2^k := by
  have hs0 : 0 < N s := Nat.pos_of_ne_zero (norm_ne hs)
  have ub : N u ≤ 4*N s := by
    have h := estimate_sum s t
    rw [show s+t = -u by linear_combination he,N_neg] at h
    omega
  have hf := ft.neg
  have hxy : -t-u = s := by linear_combination -he
  by_contra! hh
  have low : (k:ℝ) * log 2 ≤ log ((4*N s : ℕ):ℝ) := by
    have h := log_le_log (show (0:ℝ) < 2^k by positivity)
      (show (2:ℝ)^k ≤ ((4*N s : ℕ):ℝ) by exact_mod_cast hh)
    rw [log_pow] at h
    exact_mod_cast h

  have lid : log ((4*N s : ℕ):ℝ) = 2*log 2 + log (N s) := by
    push_cast
    rw [log_mul (by norm_num) (by positivity),show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
  have hb : 9 ≤ 0.882 + log (N s) / 4 := by
    linarith only [low,lid,C.tall]
  have cmp := sharp_comparison OAI.NumberTheory.Beal.Spectral.inequality C.toAdmissible (neg_ne_zero.mpr ht) hu (hxy ▸ hs) hcop.neg_left hf fu
    (by rwa [hxy]) (by rwa [hxy]) hs0 (by rwa [N_neg]) ub hb
  rw [hxy] at cmp
  have hlog : ((k:ℝ)-2)*log 2 ≤ log (N s) := by linarith only [low,lid]
  have up := mul_le_mul_of_nonneg_left hlog (show 0 ≤ j/2 - 1/4 by linarith [C.slope])
  linarith only [up,C.strict,cmp]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem twoOddSharp {s t u : G} (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0)
    (he : s+t+u=0) (h1 : IsCoprime s u) (h2 : IsCoprime t u)
    (fs : Deep n s) (ft : Deep n t) (fu : Deep n u) (os : ¬2 ∣ N s) (ot : ¬2 ∣ N t) :
    N s < 2^k ∧ N t < 2^k ∧ N u < 2^k := by
  have h := estimate_sum s t
  rw [show s+t = -u by linear_combination he,N_neg] at h
  rcases le_total (N t) (N s) with hle|hle
  · have := orderedSharp C hs ht hu he h2 fs ft fu os hle
    omega
  · have := orderedSharp C ht hs hu (by rw [add_comm t s,he]) h1 ft fs fu ot hle
    omega

omit C in
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem otherOddSharp {x y : G} (hc : IsCoprime x y) (hx : 2 ∣ N x) :
    ¬2 ∣ N y := by
  intro hy
  exact ((nontrivial_iff ram).mp (by decide)).2
    (hc.isUnit_of_dvd' (even_ram (by omega)) (even_ram (by omega)))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem deep_bound {s t u : G} (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0)
    (he : s+t+u=0) (h1 : IsCoprime s t) (h2 : IsCoprime s u) (h3 : IsCoprime t u)
    (fs : Deep n s) (ft : Deep n t) (fu : Deep n u) :
    N s < 2^k ∧ N t < 2^k ∧ N u < 2^k := by
  by_cases h : 2 ∣ N s
  · obtain ⟨a,b,c⟩ := twoOddSharp C ht hu hs (by linear_combination he)
      h1.symm h2.symm ft fu fs (otherOddSharp h1 h) (otherOddSharp h2 h)
    exact ⟨c,a,b⟩
  by_cases k : 2 ∣ N t
  · obtain ⟨a,b,c⟩ := twoOddSharp C hs hu ht (by linear_combination he)
      h1 h3.symm fs fu ft h (otherOddSharp h3 k)
    exact ⟨a,c,b⟩
  exact twoOddSharp C hs ht hu he h2 h3 fs ft fu h k

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem deep_powers {a b c : G} {x y z : ℕ} (h : Solution a b c x y z)
    (hx : n ≤ x) (hy : n ≤ y) (hz : n ≤ z) :
    N (a^x) < 2^k ∧ N (b^y) < 2^k ∧ N (c^z) < 2^k := by
  have ha := pow_ne_zero x ((nontrivial_iff _).mp h.ha).1
  have hb := pow_ne_zero y ((nontrivial_iff _).mp h.hb).1
  have hc := pow_ne_zero z ((nontrivial_iff _).mp h.hc).1
  have hf := (deep_pow c hz).neg
  have he : a^x + b^y + -(c^z) = 0 := by rw [h.eqn,add_neg_cancel]
  have ht := deep_bound C ha hb (neg_ne_zero.mpr hc) he h.ab.pow h.ac.pow.neg_right
    h.bc.pow.neg_right (deep_pow a hx) (deep_pow b hy) hf
  rwa [N_neg] at ht

omit C in
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cut_four : Cutoff 4 221 0.54638 (7/8) := by
  refine ⟨⟨by decide, ?_,by norm_num,Or.inl rfl⟩,by norm_num, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using Fiber.valid_four
  · push_cast; linarith only [log_two_gt_d9]
  · push_cast; linarith only [log_two_gt_d9]

omit C in
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cut_5 : Cutoff 5 152 0.56758 (7/8) := by
  refine ⟨⟨by decide, ?_,by norm_num,Or.inr (by norm_num)⟩,by norm_num, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using Fiber.valid_at5
  · push_cast; linarith only [log_two_gt_d9]
  · push_cast; linarith only [log_two_gt_d9]

omit C in
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem fifth_height {a b c : G} {r : ℕ} (h : Solution a b c 5 5 r)
    (hr : 5 ≤ r) : N a ^ 5 < 2^152 ∧ N b ^ 5 < 2^152 ∧ N c ^ r < 2^152 := by
  simpa only [N_pow] using deep_powers cut_5 h le_rfl le_rfl hr

end TwinDepth
