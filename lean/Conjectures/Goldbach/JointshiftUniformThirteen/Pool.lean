import Conjectures.Goldbach.JointshiftUniformThirteen.Crop
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Pool

/-!
Character estimates and reflection of prime sums for a variable fractional window.

Adapted under Apache-2.0 from vege114514 and Goldbach-Proofs contributors,
SynthTwf5over8CompressedWindowParityReduction, ea9979e591f37e44d600f4aecd85e29d1fb0379c.
This includes estimates based on @gfhdhytghd, PortWangSieveSbbSameBandPairLowerPremise
(b2a343c18a578b18e8350e71caf5dbe8dd171e4b), WeakChenLi2026S2SieveLower
(64cc7901a8629e7d3865e45143b165b6924d9e6c) and logtrusoul's work on
RoughSemiprimeJointTenth (535756d182695a46dcc52db63def774131db933d).
-/

section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
noncomputable section
namespace J13.WinCount
open Wang2.Pack (Weight clean clean_apply)
open BB.WinBlocks J13.Move
open BB.WinCount (Price thetaWeight theta_apply)
variable (u : Band)

variable {k L d : ℕ}
open private BB.WinCount.center_bound BB.WinCount.prefix_eq BB.WinCount.price_lift from Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.HBLow

private lemma center_moment [NeZero d] (s : Site k L) (χ : DirichletCharacter ℂ d) :
    (∑ n ∈ (Ico 1 L).filter Odd, ((cropped u L (clean L thetaWeight)) n : ℂ) * χ (n : ZMod d)) =
      ∑ n ∈ Ioc (u.lo L) (u.hi L), χ.changeLevel (dvd_mul_right d L) (n : ZMod (d*L)) *
        (thetaWeight n : ℂ) := by
  have sub : Ioc (u.lo L) (u.hi L) ⊆ Ico 1 L := by
    intro n hn
    obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
    exact mem_Ico.mpr ⟨by omega,hn₂.trans_lt (u.hi_lt s.pos)⟩
  rw [sum_filter]
  rw [← sum_subset sub (fun n _ hn => by simp [cropped,cut_apply,cropLo,cropHi,hn])]
  refine sum_congr rfl fun n hn => ?_
  rw [changeLevel_natCast_mul_level,cropped,cut_apply,ite_eq_left hn,clean_apply]
  by_cases h : L.Coprime n
  · have ho : Odd n := Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_right
      (even_iff_two_dvd.mp s.even) h.symm)
    rw [ite_eq_left ho,ite_eq_left h,ite_eq_left h.symm,mul_comm]
  simp [h,show ¬ n.Coprime L from fun h' => h h'.symm]

theorem low_centered (hgrh : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k L d : ℕ}, Site k L → 200000 ≤ L →
      0 < d → d ≤ 2^k → L.Coprime d →
      |hbCentered L d (cropped u L (clean L thetaWeight))| ≤
        C * Real.sqrt ((2^k:ℕ):ℝ) * Real.log ((2^k:ℕ):ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := Dyadic2k.P3star.grh_primeWeighted_prefix_nonprincipal hgrh
  refine ⟨32*C,by positivity,?_⟩
  intro k L d s hb hd hdk hco
  have hlo : 2 ≤ u.lo L := by have := u.lo_le L; omega
  have hhi : u.lo L ≤ u.hi L := by
    have hx : (1-u.B)*(L:ℝ) ≤ (1-u.A)*(L:ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [u.lt]) (Nat.cast_nonneg L)
    have hceil : ⌈(1-u.B)*(L:ℝ)⌉₊ ≤ ⌊(1-u.A)*(L:ℝ)⌋₊+1 :=
      Nat.ceil_le.mpr (by rw [Nat.cast_add,Nat.cast_one]; exact (hx.trans_lt
        (Nat.lt_floor_add_one _)).le)
    unfold Band.lo Band.hi
    omega
  have hhi' := (u.hi_lt s.pos).le.trans s.high
  let _ : NeZero d := ⟨hd.ne'⟩
  let _ : NeZero (d*L) := ⟨(Nat.mul_pos hd s.pos).ne'⟩
  refine BB.WinCount.center_bound hco _ (by positivity) ?_
  intro χ hχ
  have hχ' := mt (DirichletCharacter.changeLevel_eq_one_iff (χ:=χ) (dvd_mul_right d L)).mp hχ
  have he : Ioc (u.lo L) (u.hi L) = Ico (u.lo L + 1) (u.hi L + 1) := by
    ext n
    rw [mem_Ioc,mem_Ico]
    omega
  rw [center_moment u s χ,he,sum_Ico_eq_sub _ (Nat.succ_le_succ hhi),BB.WinCount.prefix_eq,BB.WinCount.prefix_eq]
  have hupper := (h _ _ hχ' (u.hi L) (hlo.trans hhi)).trans
    (BB.WinCount.price_lift hC hd s.pos hdk s.high (hlo.trans hhi) hhi')
  have hlower := (h _ _ hχ' (u.lo L) hlo).trans
    (BB.WinCount.price_lift hC hd s.pos hdk s.high hlo (hhi.trans hhi'))
  refine (norm_sub_le _ _).trans ((add_le_add hupper hlower).trans_eq ?_)
  ring

end J13.WinCount
end

end

section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
noncomputable section
namespace J13.WinCount
open Wang2.Pack (Weight clean Small Capped save assess)
open BB.WinBlocks J13.Move
open BB.WinCount (Price thetaWeight theta_apply)
variable (u : Band)

theorem theta_low (hgrh : DirichletGRH) (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L → ∀ w : Weight,
      Wang2.Pack.Unit L w → Small 1 w → Capped (2^k) 0.49501 w →
      |cropProbe u (2^k) L w (clean L thetaWeight)| ≤ save (2^k) a := by
  obtain ⟨C,hC,h⟩ := low_centered u hgrh
  filter_upwards [dyadic.eventually r6_large,r6_slow 1,logs.eventually_ge_atTop 1,
    dyadic.eventually (eventually_ge_atTop 400000),
    casting.eventually (abl_eventually_logPower_mul_le_rpow 2 (C:=C)
      hC (η:=0.001) (by norm_num)),
    casting.eventually (abl_eventually_logPower_mul_le_rpow a (C:=1)
      (by norm_num) (η:=0.001) (by norm_num))]
    with k hh hs hl hlarge hcp hap L s w hu hz hw
  let H := (2^k:ℕ)
  have : R6Large H := hh
  have he : 0 < Real.log H := zero_lt_one.trans_le hl
  have hL : 200000 ≤ L := by have := s.low; omega
  have hc : R6Up H (C * Real.log H ^ 2) 0.001 := ⟨by positivity,hcp⟩
  have hv : R6Up H (Real.log H ^ a) 0.001 := ⟨by positivity,by simpa only [one_mul] using hap⟩
  have hH : R6Up H H 1 := ⟨by positivity,by simp⟩
  let S := (Icc 1 H).filter fun d => w d ≠ 0
  let F := cropped u L (clean L thetaWeight)
  let f (d : ℕ) := w d * hbCentered L d F
  have heq : cropProbe u H L w (clean L thetaWeight) = ∑ d ∈ S, f d := by
    symm
    refine sum_subset (filter_subset _ _) (fun d hd hn => ?_)
    exact mul_eq_zero_of_left (not_not.mp (fun h' => hn (mem_filter.mpr ⟨hd,h'⟩))) _
  have hm : R6Up H S.card 0.49501 :=
    mass_card (fun i hi => ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,hw i (mem_filter.mp hi).2⟩)
  have hf (i : ℕ) (hi : i ∈ S) : R6Up H |f i| (r6ι+(0.001+1*(1/2))) := by
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    obtain ⟨hi₀,hi₁⟩ := mem_Icc.mp hi
    unfold f
    rw [abs_mul]
    refine ((tau_bound hs hi₀ hi₁).of_le (abs_nonneg _) (by simpa using hz i)).times
      ((hc.times hH.root).of_le (abs_nonneg _) ?_)
    exact (h s hL hi₀ hi₁ (hu _ hn)).trans_eq (by dsimp [H]; ring)
  rw [heq]
  exact (le_div_iff₀ (by positivity)).mpr
    ((((sum_up hm hf).times hv).raise (b:=1) (by norm_num [r6ι])).le.trans_eq
      (Real.rpow_one _))

end J13.WinCount
end

end


section
open Goldbach.Dyadic2k.HighModulus Finset Filter WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section
namespace J13.WinCount
open Wang2.Pack (Weight Capped assess save clean clean_apply)
open BB.WinBlocks J13.Move
open BB.WinCount (Price thetaWeight theta_apply)
variable (u : Band)

variable {k L n d p : ℕ} {w : Weight}

open private BB.WinCount.kernel_reflection from Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Pool

def revenue (N : ℕ) (w : Weight) : ℝ :=
  ∑ p ∈ pool u N, Real.log p * divisorSum w (N-p)

private lemma pool_unit [R6Large (2^k)] (s : Site k L) (hw : Capped (2^k) 0.625 w)
    (hp : p ∈ pool u L) (hd : w d ≠ 0) : p.Coprime d := by
  have h₀ := r6_cst (H:=2^k) (by norm_num : (0:ℝ) ≤ 64) le_rfl
  have he := ((h₀.times h₀).times h₀).times (hw d hd)
  have hu : 64*64*64*d ≤ 2^k := by
    exact_mod_cast (he.raise (b:=1) (by norm_num [r6ι])).le.trans_eq (Real.rpow_one _)
  obtain ⟨hh,ht,_⟩ := mem_pool.mp hp
  have := s.low
  exact ht.coprime_iff_not_dvd.mpr (fun hv => by
    have := Nat.le_of_dvd (Wang2.Pack.pos hd) hv
    omega)

private lemma pool_sum (s : Site k L) (d : ℕ) :
    hbCentered L d (cropped u L (clean L thetaWeight)) =
      ∑ p ∈ pool u L, Real.log p * hbKernel L d p := by
  have he : pool u L ⊆ (Ico 1 L).filter Odd := by
    intro p hp
    obtain ⟨_,hh,hu⟩ := mem_pool.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hh.pos,pool_lt hp⟩,
      Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp s.even) hu.symm)⟩
  have ht (n : ℕ) :
      cropped u L (clean L thetaWeight) n = if n ∈ pool u L then Real.log n else 0 := by
    simp only [cropped,cut_apply,clean_apply,theta_apply,pool,cropLo,cropHi,mem_filter]
    split_ifs <;> tauto
  have hf : ((Ico 1 L).filter Odd).filter (· ∈ pool u L) = pool u L := by
    ext n;rw [mem_filter,and_iff_right_iff_imp];exact fun h => he h
  simp only [hbCentered,ht,ite_mul,zero_mul,← sum_filter,hf]

lemma pool_price [R6Large (2^k)] (s : Site k L) (hw : Wang2.Pack.Unit L w)
    (hc : Capped (2^k) 0.625 w) :
    cropProbe u (2^k) L w (clean L thetaWeight) = revenue u L w - volume u L * Price k w := by
  simp only [cropProbe,action,assess,pool_sum u s,mul_sum]
  rw [sum_comm,revenue,volume,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← mul_sub,← BB.WinCount.kernel_reflection s hw (pool_lt hp) (fun d hd => pool_unit u s hc hp hd),
    assess,mul_sum]
  exact sum_congr rfl fun d _ => by ring

end J13.WinCount
end
end

section
open Filter Finset Goldbach.Dyadic2k.HighModulus WangSieve
open Wang2.Pack (Weight assess clean Small Capped save)
open BB.WinBlocks J13.Move
open BB.WinCount (Price thetaWeight theta_apply)
variable (u : J13.Band)
open scoped Classical
noncomputable section
namespace J13.WinCount

theorem theta_split (hgrh : DirichletGRH)
    (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Site k N → ∀ hi lo : Weight,
      BB.WinPack.Ready k N J hi → Wang2.Pack.Unit N lo → Small 1 lo →
      Capped (2^k) 0.49501 lo →
      |cropProbe u (2^k) N (hi+lo) (clean N thetaWeight)| ≤ save (2^k) a := by
  filter_upwards [clip_theta u hgrh J (a+1),theta_low u hgrh (a+1),
    logs.eventually_ge_atTop 2] with k hh hl he N h x y hx hu hs hc
  have hadd : cropProbe u (2^k) N (x+y) (clean N thetaWeight) =
      cropProbe u (2^k) N x (clean N thetaWeight) + cropProbe u (2^k) N y (clean N thetaWeight) := by
    simp only [cropProbe,action,assess,add_apply,add_mul,sum_add_distrib]
  rw [hadd]
  exact (abs_add_le ..).trans ((add_le_add (hh N h x hx) (hl N h y hu hs hc)).trans
    (save_join he a))


end J13.WinCount
end
end
