import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.WalkBeams
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitRackEnergy

section FileWalkBlocks

namespace AdjacentPair.Projective
open Finset Filter Long
open scoped Classical
noncomputable section

namespace Stage

variable {t : Stage} {X A ρ Z Y W J : ℝ} {k : ℕ} {q : Duo} {a b c m N : ℕ}

def blocks (t : Stage) : Finset ℝ :=
  (range (Nat.log 2 ⌊2*t.U⌋₊+1)).image fun j => (2:ℝ)^j

def blockOf (b : ℕ) := (2:ℝ)^(Nat.log 2 b)

lemma dyad_le (hb : 0 < b) : blockOf b ≤ b := by
  unfold blockOf
  exact_mod_cast Nat.pow_log_le_self 2 hb.ne'

lemma dyad_lt (b : ℕ) : (b:ℝ) < 2*blockOf b := by
  have ht : b < 2*2^(Nat.log 2 b) := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) b
  unfold blockOf
  exact_mod_cast ht

lemma block_floor (ht : t.Valid X A ρ Z k) : 0 < ⌊2*t.U⌋₊ :=
  Nat.le_floor (by rw [Nat.cast_one];linarith [ht.length] : (↑(1:ℕ):ℝ) ≤ 2*t.U)

lemma block_range (ht : t.Valid X A ρ Z k) (hj : J ∈ t.blocks) :
    1 ≤ J ∧ J ≤ 2*t.U := by
  obtain ⟨j,hin,rfl⟩ := mem_image.mp hj
  have hj' : j ≤ Nat.log 2 ⌊2*t.U⌋₊ := Nat.le_of_lt_succ (mem_range.mp hin)
  have hu := ht.up
  refine ⟨one_le_pow₀ (by norm_num),?_⟩
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj').trans
    ((dyad_le (block_floor ht)).trans (Nat.floor_le (by positivity)))

lemma block_mem (hb : (b:ℝ) ≤ 2*t.U) : blockOf b ∈ t.blocks :=
  mem_image.mpr ⟨Nat.log 2 b,mem_range.mpr (Nat.lt_succ_of_le
    (Nat.log_mono_right (Nat.le_floor hb))),rfl⟩

lemma block_unique (hj : J ∈ t.blocks) (hb : 0 < b) (h₁ : J ≤ b) (h₂ : (b:ℝ) < 2*J) :
    blockOf b = J := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hj
  apply congrArg (fun n : ℕ => (2:ℝ)^n)
  rcases lt_trichotomy (Nat.log 2 b) j with h|h|h
  · have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_of_lt h)
    rw [pow_succ'] at hp
    exact ((dyad_lt b).not_ge (hp.trans h₁)).elim
  · exact h
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.succ_le_of_lt h)
  rw [pow_succ'] at hp
  exact (h₂.not_ge (hp.trans (dyad_le hb))).elim

lemma block_card (ht : t.Valid X A ρ Z k) (hx : 1000 ≤ X)
    (hy : 1+Real.log (1+X^100) ≤ Y) : (t.blocks.card:ℝ) ≤ 4*Y := by
  have h₁ : 1 ≤ X := by linarith
  have h₂ : 2*t.U ≤ 1+X^100 := by
    have he := pow_le_pow_right₀ h₁ (by decide : 2 ≤ (100:ℕ))
    nlinarith [ht.ue,sq_nonneg (X-1)]
  have hu := ht.up
  have hd := (dyad_le (block_floor ht)).trans ((Nat.floor_le (by positivity)).trans h₂)
  unfold blockOf at hd
  have hlog := Real.log_le_log (by positivity) hd
  rw [Real.log_pow] at hlog
  have hl : 1/2 ≤ Real.log 2 := by
    have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at he
    linarith
  have hh := mul_le_mul_of_nonneg_left hl
    (Nat.cast_nonneg (α := ℝ) (Nat.log 2 ⌊2*t.U⌋₊))
  unfold blocks
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [card_range,Nat.cast_add,Nat.cast_one]
  linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 ⌊2*t.U⌋₊)]

end Stage

end
end AdjacentPair.Projective

end FileWalkBlocks

section FileWalkBlockPool

namespace AdjacentPair.Projective
open Finset Filter Long
open scoped Classical
noncomputable section

namespace Stage

variable {t : Stage} {X A ρ Z Y W J : ℝ} {k : ℕ} {q : Duo} {a b c m N : ℕ}

abbrev Atom := Σ _ : ℕ × ℤ, ℕ

def pool (t : Stage) (x : ℕ) (T : Finset ℤ) : Finset Atom :=
  (t.I ×ˢ T).sigma fun r => r.1.divisors.filter fun d => d.Coprime x

def classify (N : ℕ) (p : Atom) : ℝ × ℕ := (blockOf p.2,(p.1.1/p.2).gcd N)

def mark (p : RackIndex) : Atom := ⟨(p.1*p.2.1,p.2.2),p.1⟩

lemma pool_mem {x : ℕ} {T : Finset ℤ} {p : Atom} :
    p ∈ t.pool x T ↔ p.1.1 ∈ t.I ∧ p.1.2 ∈ T ∧ p.2 ∈ p.1.1.divisors ∧ p.2.Coprime x := by
  rw [pool,mem_sigma,mem_product,mem_filter,and_assoc]

lemma pool_tag (ht : t.Valid X A ρ Z k) {x : ℕ} {T : Finset ℤ}
    (hn : 0 < N) {p : Atom} (hp : p ∈ t.pool x T) :
    classify N p ∈ t.blocks ×ˢ N.divisors := by
  obtain ⟨hm,_,hd,_⟩ := pool_mem.mp hp
  have he := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
    (Nat.dvd_of_mem_divisors hd)
  exact mem_product.mpr ⟨block_mem ((Nat.cast_le.mpr he).trans (ht.row _ hm).2.1),
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hn.ne'⟩⟩

lemma matching (hc : c ∣ m) (hn : c ∈ N.divisors) :
    m.gcd N = c ↔ (m/c).Coprime (N/c) := by
  have hp := Nat.pos_of_mem_divisors hn
  have he : c*((m/c).gcd (N/c)) = m.gcd N := by
    rw [← Nat.gcd_mul_left,Nat.mul_div_cancel' hc,
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hn)]
  rw [← he]
  constructor
  · exact fun h => Nat.eq_of_mul_eq_mul_left hp (by rw [h,mul_one])
  exact fun h => by rw [h.gcd_eq_one,mul_one]

variable {v : Rack} {p : RackIndex}

lemma active_mark (hr : v.rows = t.I) (hj : v.J ∈ t.blocks) (hc : v.c ∈ N.divisors)
    (hp : p ∈ v.active (N/v.c)) :
    mark p ∈ t.pool v.q v.tones ∧ classify N (mark p) = (v.J,v.c) := by
  obtain ⟨hd,hl,hi,hm,hp⟩ := Rack.mem_active.mp hp
  have hrp := Rack.pos_divis hd
  have hlp := Rack.pos_parts hl
  have hdiv : v.c ∣ p.2.1 := by simpa using (mem_filter.mp hl).2.2
  obtain ⟨h₁,h₂,h₃⟩ := (mem_filter.mp hd).2
  constructor
  · apply pool_mem.mpr
    exact ⟨hr ▸ hm,hi,Nat.mem_divisors.mpr
      ⟨dvd_mul_right _ _,(Nat.mul_pos hrp hlp).ne'⟩,h₃⟩
  simp only [classify,mark,Nat.mul_div_cancel_left _ hrp]
  exact Prod.ext (block_unique hj hrp h₁ h₂) ((matching hdiv hc).mpr hp)

lemma active_inj (v : Rack) (D : ℕ) : Set.InjOn mark (v.active D : Set RackIndex) := by
  intro p hp r _ hr
  have h₁ : p.1 = r.1 := congrArg (fun a : Atom => a.2) hr
  have h₂ : p.1*p.2.1 = r.1*r.2.1 := congrArg (fun a : Atom => a.1.1) hr
  have h₃ : p.2.2 = r.2.2 := congrArg (fun a : Atom => a.1.2) hr
  have hp' := Rack.pos_divis (Rack.mem_active.mp hp).1
  exact Prod.ext h₁ (Prod.ext (Nat.eq_of_mul_eq_mul_left hp' (by rw [h₂,h₁])) h₃)

lemma marked_active (ht : t.Valid X A ρ Z k) (hr : v.rows = t.I) (hu : v.U = t.U)
    (hj : v.J ∈ t.blocks) (hc : v.c ∈ N.divisors)
    (hp : mark p ∈ t.pool v.q v.tones) (he : classify N (mark p) = (v.J,v.c)) :
    p ∈ v.active (N/v.c) := by
  have hj' := (block_range ht hj).1
  obtain ⟨hm,hi,hd,hcop⟩ := pool_mem.mp hp
  have hb : 0 < p.1 := Nat.pos_of_mem_divisors hd
  have hl : 0 < p.2.1 := Nat.pos_of_ne_zero (fun hz =>
    (Nat.mem_divisors.mp hd).2 (show p.1*p.2.1 = 0 by rw [hz,Nat.mul_zero]))
  simp only [classify,mark,Nat.mul_div_cancel_left _ hb,Prod.mk.injEq] at he
  have h₁ : v.J ≤ p.1 := he.1 ▸ dyad_le hb
  have h₂ : (p.1:ℝ) < 2*v.J := he.1 ▸ dyad_lt p.1
  have h₃ : v.c ∣ p.2.1 := by rw [← he.2];exact Nat.gcd_dvd_left _ _
  have hrow : p.1*p.2.1 ∈ t.I := hm
  have hl₁ : v.U/(2*v.J) ≤ p.2.1 := by
    rw [hu,div_le_iff₀ (by positivity),mul_comm (p.2.1:ℝ)]
    apply (ht.row _ hrow).1.trans
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right h₂.le (by positivity)
  have hl₂ : (p.2.1:ℝ) ≤ 2*v.U/v.J := by
    rw [hu,le_div_iff₀ (by positivity),mul_comm (p.2.1:ℝ)]
    apply le_trans _ (ht.row _ hrow).2.1
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  apply Rack.mem_active.mpr
  exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hb,Nat.le_floor h₂.le⟩,h₁,h₂,hcop⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,Nat.le_floor hl₂⟩,hl₁,by simpa using h₃⟩,
    hi,hr.symm ▸ hrow,(matching h₃ hc).mp he.2⟩

lemma tagged_sum (ht : t.Valid X A ρ Z k) (hr : v.rows = t.I) (hu : v.U = t.U)
    (hj : v.J ∈ t.blocks) (hc : v.c ∈ N.divisors) (f : Atom → Signal) :
    (∑ p ∈ t.pool v.q v.tones with classify N p = (v.J,v.c), f p) =
    ∑ p ∈ v.active (N/v.c), f (mark p) := by
  symm
  apply sum_bij (fun p _ => mark p)
  · exact fun _ hp => mem_filter.mpr (active_mark hr hj hc hp)
  · exact fun _ hp _ hp' he => active_inj v _ hp hp' he
  · rintro ⟨⟨m,i⟩,r⟩ h
    obtain ⟨hp,he⟩ := mem_filter.mp h
    have hd : r ∣ m := Nat.dvd_of_mem_divisors (pool_mem.mp hp).2.2.1
    obtain ⟨l,rfl⟩ := hd
    exact ⟨(r,l,i),marked_active ht hr hu hj hc hp he,rfl⟩
  exact fun _ _ => rfl

end Stage

end
end AdjacentPair.Projective

end FileWalkBlockPool

section FileWalkBlockSample

namespace AdjacentPair.Projective
open Finset Filter Long
open scoped Classical
noncomputable section

namespace Stage

variable {t : Stage} {X A ρ Z Y W J : ℝ} {k : ℕ} {q : Duo} {a b c m N : ℕ}
variable {F : Spread} {x y : ℕ} {T : Finset ℤ}

def sample (t : Stage) (x y : ℕ) (arg : ℤ → ℝ) (F : Spread) (W : ℝ) (p : Atom) :=
  t.a p.1.1 • spreadGroup x p.1.1 p.2 (shiftAt x y t.d₀ p.1.2)
    (beam F t.s t.B W (arg p.1.2) (p.1.1/t.U) 0)

lemma forbidden {u : ℤ} (hu : Int.gcd u x = 1) (hb : ¬ b.Coprime x) (m : ℕ)
    (f : Signal) : spreadGroup x m b u f = 0 := by
  have hv : IsUnit (u:ZMod x) := by
    rw [Int.gcd,Int.natAbs_natCast] at hu
    exact (Dual.cast_unit x u).mpr hu
  apply sum_eq_zero
  intro r hr
  have hh := (Dual.unit_of_congr hv (mem_filter.mp hr).2).1
  rw [Int.cast_natCast,ZMod.isUnit_iff_coprime] at hh
  exact (hb hh).elim

lemma pool_sample (ht : t.Valid X A ρ Z k) (hf : CompactSpread F)
    (h : ∀ i ∈ T, Int.gcd (shiftAt x y t.d₀ i) x = 1)
    (arg : ℤ → ℝ) (W : ℝ) :
    (∑ m ∈ t.I, ∑ i ∈ T, t.a m • beams F t.s t.B W (arg i) (m/t.U) x m
        (shiftAt x y t.d₀ i)) =
      ∑ p ∈ t.pool x T, t.sample x y arg F W p := by
  rw [pool,sum_sigma,sum_product]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro i hi
  rw [hf.beams_group ht.sp,smul_sum]
  symm
  apply sum_subset (filter_subset _ _)
  intro b hb hn
  have hb' : ¬ b.Coprime x := fun h => hn (mem_filter.mpr ⟨hb,h⟩)
  dsimp only [sample]
  rw [forbidden (h _ hi) hb',smul_zero]

lemma sample_blocks (ht : t.Valid X A ρ Z k) (hn : 0 < N) (f : Atom → Signal) (x : ℕ)
    (T : Finset ℤ) :
    (∑ p ∈ t.pool x T, f p) =
      ∑ J ∈ t.blocks, ∑ c ∈ N.divisors,
        ∑ p ∈ t.pool x T with classify N p = (J,c), f p := by
  rw [← sum_fiberwise_of_maps_to (s := t.pool x T) (t := t.blocks ×ˢ N.divisors)
    (g := classify N) (fun _ hp => pool_tag ht hn hp),sum_product]

lemma run_sample (ht : t.Valid X A ρ Z k) (p : t.Aligned q a b) (hW : 2 ≤ W)
    (hz : W ≤ Z) (hf : CompactSpread F) :
    (∑ m ∈ t.I, ∑ i ∈ (retain q.1 t.T₁ (W/2)).erase 0, t.a m •
      beams F t.s t.B W (i*t.T₁/q.1) (m/t.U) q.1 m (shiftAt q.1 q.2 t.d₀ i)) =
    ∑ J ∈ t.blocks, ∑ c ∈ (q.2/b).divisors,
      (t.run q.1 b c J W).entrySum F W (foot q.2 b c) := by
  let T := (retain q.1 t.T₁ (W/2)).erase 0
  have hq := ht.pair _ p.mem
  have : NeZero q.1 := ⟨(hq.left_pos ht.vp).ne'⟩
  have hu (i : ℤ) (hi : i ∈ T) : Int.gcd (shiftAt q.1 q.2 t.d₀ i) q.1 = 1 := by
    apply shiftAt_unit hq.coprime.symm hq.unit₁
    obtain ⟨hi₁,hi₂⟩ := mem_erase.mp hi
    rw [Int.gcd,Int.natAbs_natCast]
    exact hq.primitive ht (by positivity) (by linarith) hi₂ hi₁
  let f := t.sample q.1 q.2 (fun i => i*t.T₁/q.1) F W
  apply (pool_sample ht hf hu (fun i => i*t.T₁/q.1) W).trans
  rw [sample_blocks ht (p.rp ht)]
  apply sum_congr rfl
  intro J hJ
  apply sum_congr rfl
  intro c hc
  have hp : t.Slice q a b c := ⟨p,Nat.dvd_of_mem_divisors hc⟩
  apply (tagged_sum (v := t.run q.1 b c J W) (N := q.2/b)
    ht rfl rfl hJ hc f).trans
  apply sum_congr rfl
  intro r _
  simp only [f,sample,mark,run,Rack.initial,Rack.lens,Rack.s,Rack.ratio,s,hp.support]

lemma rest_sample (ht : t.Valid X A ρ Z k) (p : t.Aligned q a b) (W : ℝ) (hf : CompactSpread F) :
    (∑ m ∈ t.I, ∑ i ∈ ({0} : Finset ℤ), t.a m •
      beams F t.s t.B W 0 (m/t.U) 1 m (shiftAt 1 1 t.d₀ i)) =
    ∑ J ∈ t.blocks, ∑ c ∈ (tier q a b).divisors,
      (t.rest c (tier q a b/c) J).entrySum F W (tier q a b/c) := by
  have hu (i : ℤ) (_ : i ∈ ({0} : Finset ℤ)) : Int.gcd (shiftAt 1 1 t.d₀ i) 1 = 1 := by simp
  let f := t.sample 1 1 (fun _ => 0) F W
  apply (pool_sample ht hf hu (fun _ => 0) W).trans
  rw [sample_blocks ht (p.pos ht)]
  apply sum_congr rfl
  intro J hJ
  apply sum_congr rfl
  intro c hc
  apply (tagged_sum (v := t.rest c (tier q a b/c) J) (N := tier q a b)
    ht rfl rfl hJ hc f).trans
  apply sum_congr rfl
  intro r hr
  have hi : r.2.2 = 0 := mem_singleton.mp (Rack.mem_active.mp hr).2.2.1
  simp only [f,sample,mark,rest,Rack.initial,Rack.lens,Rack.s,Rack.ratio,s,hi,shiftAt,zero_mul]

end Stage

end
end AdjacentPair.Projective

end FileWalkBlockSample

section FileWalkBeamGroup

namespace AdjacentPair.Projective
open Finset Filter Long
open scoped Classical
noncomputable section

namespace Stage

variable {t : Stage} {X A ρ Z Y W J : ℝ} {k : ℕ} {q : Duo} {a b c m N : ℕ}

theorem beamSum_group {g : Rule} {i : TripleKey}
    (ht : t.Valid X A ρ Z k) (_hw : t.wide) (p : t.Aligned q a b)
    (hW : 2 ≤ W) (hz : W ≤ Z) (hf : CompactSpread (t.field g i q)) :
    t.beamSum g i q W =
      ∑ J ∈ t.blocks,
        ((∑ c ∈ (q.2/b).divisors,
          (t.run q.1 b c J W).entrySum (t.field g i q) W (foot q.2 b c)) +
          (∑ c ∈ (tier q a b).divisors,
            (t.rest c (tier q a b/c) J).entrySum (t.field g i q) W (tier q a b/c))) := by
  have hq := (ht.pair _ p.mem).left_pos ht.vp
  have ht₁ : 0 < t.T₁ := div_pos ht.jp ht.left_pos
  have h₀ : (0:ℤ) ∈ retain q.1 t.T₁ (W/2) := by
    apply mem_filter.mpr
    refine ⟨mem_centered (by simp [hq]),?_⟩
    rw [Int.cast_zero,abs_zero]
    positivity
  rw [sum_add_distrib,← run_sample ht p hW hz hf,← rest_sample ht p W hf,
    ← sum_add_distrib,beamSum]
  apply sum_congr rfl
  intro m _
  rw [← sum_erase_add _ _ h₀,sum_singleton]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun j hj => by rw [qeff,ite_eq_right (mem_erase.mp hj).1]
  simp [qeff,shiftAt]

end Stage

end
end AdjacentPair.Projective

end FileWalkBeamGroup
