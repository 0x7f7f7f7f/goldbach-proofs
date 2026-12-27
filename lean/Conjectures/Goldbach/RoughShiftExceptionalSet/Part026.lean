import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.SparseWindows
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.LongFactors
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.MediumFactors

/-! 用一个任意的端点函数同时选择所有规模的区间。
改写自 Goldbach-Proofs 的 WeakChenLi2026S2SieveLower/SparseWindows.lean，
版本 f2c997a61645ec38b09bbebaa1357c0f20103dbd，采用 Apache-2.0。
原文中有关固定区间的步骤改为任意两个随 L 变化的端点，其余估计直接引用。
-/

namespace ExceptionalSetResearch.Moving
open Goldbach.Dyadic2k.HighModulus Finset Filter Wang2 Wang2.Blocks
open Wang2.Pack (Weight Ready assess save keep keep_ne clean clean_apply)
open scoped Classical
noncomputable section

variable (bounds : ℕ → ℕ × ℕ)

def cropLo (L : ℕ) := max (L/100000) (bounds L).1
def cropHi (L : ℕ) := max (L/100000) (min (L-1) (bounds L).2)
def cropped (L : ℕ) := cut (cropLo bounds L) (cropHi bounds L)

def cropProbe (H L : ℕ) (w F : Weight) := action H L w (cropped bounds L F)

def CropGood (J : ℕ) (F : ℕ → ℕ → Weight) :=
  Saving J fun H L w => cropProbe bounds H L w (F H L)

variable {H k L a b p n : ℕ} {w X Y V : Weight}

theorem crop_mem (h : n ∈ Ioc (cropLo bounds L) (cropHi bounds L)) : L < 100000*n ∧ n < L := by
  rw [mem_Ioc,cropLo,cropHi] at h
  omega

theorem crop_hi_lt (h : 0 < L) : cropHi bounds L < L := by
  unfold cropHi
  omega

theorem crop_edges [R6Large (2^k)] (h : Site k L) :
    edge (2^k) (cropLo bounds L) ∧ edge (2^k) (cropHi bounds L) := by
  have aux {u : ℕ} (hu : L/100000 ≤ u) : edge (2^k) u := by
    by_cases hz : u = 0
    · exact Or.inl hz
    apply large_edge
    have := h.low
    omega
  exact ⟨aux (le_max_left ..),aux (le_max_left ..)⟩

variable {J : ℕ}

def clipPiece (H W i a b L : ℕ) (X Y V : Weight) :=
  cell H W i a b (cropLo bounds L) (cropHi bounds L) X Y V

lemma use_pieces [R6Large (2^k)] (h : Site k L) (hw : Ready k L J w)
    (hp : Mesh (2^k) (meshFor p)) (ha : edge (2^k) a) (hb : edge (2^k) b)
    (hx : Tame (2^k) 1 0 X) (hy : Tame (2^k) 1 0 Y) (hv : Tame (2^k) 5 4 V)
    (hc : ∀ i : ℕ, |action (2^k) L w
      (clipPiece bounds (2^k) (meshFor p) i a b L X Y V)| ≤ save (2^k) (pay p)) :
    |cropProbe bounds (2^k) L w (cut a b (X*Y)*V)| ≤ save (2^k) p := by
  let H := (2^k:ℕ)
  let W := meshFor p
  let z := tiles H W a b (cropLo bounds L) (cropHi bounds L) X Y V
  have hl : 64 ≤ Real.log H := hp.large
  have h₁ : Tame H 7 6 (cropped bounds L (cut a b (X*Y)*V)) :=
    (((hx.mul hy).kept _).mul hv).kept _
  have h₂ : Tame H 7 6 z := tame_tiles hx hy hv
  have hd : |cropProbe bounds H L w (cut a b (X*Y)*V) - action H L w z| ≤ save H (p+1) := by
    refine sparse h hw (by linarith [hp.large]) h₁ h₂ _ (walls_card hp ha hb
      (crop_edges bounds h).1 (crop_edges bounds h).2) (fun n hn hn' => ?_)
    exact (tiles_match h.scale (Ico_subset_Ico_right h.high hn) hn').symm
  have ht : |action H L w z| ≤ save H (p+1) := by
    unfold z tiles
    rw [action_sum]
    have hcard : ((range (r3Count H W)).card:ℝ) ≤ (Real.log H)^(W+2) := by
      rw [card_range]
      exact r3_count_le (by linarith) W
    exact sum_save _ _ (by linarith) hcard (fun i _ => hc i)
  have hx' (x y : ℝ) : |x| ≤ |x-y|+|y| := by
    simpa only [sub_add_cancel] using abs_add_le (x-y) y
  exact (hx' _ (action H L w z)).trans
    ((add_le_add hd ht).trans (save_join (by linarith : 2 ≤ Real.log H) p))

end
end ExceptionalSetResearch.Moving

/-! 在移动端点下分别使用单长因子和双长因子的估计。
改写自 Goldbach-Proofs 的 WeakChenLi2026S2SieveLower/LongFactors.lean，
版本 f2c997a61645ec38b09bbebaa1357c0f20103dbd，采用 Apache-2.0。
原文中有关固定区间的步骤改为任意两个随 L 变化的端点，其余估计直接引用。
-/

namespace ExceptionalSetResearch.Moving
open Goldbach.Dyadic2k.HighModulus Finset Filter Wang2 Wang2.Blocks
open Wang2.Pack (Weight Ready assess save keep keep_ne clean clean_apply)
open scoped Classical
noncomputable section

variable (bounds : ℕ → ℕ × ℕ) {k H L : ℕ} {A B V : Weight}

lemma crop_inside (L : ℕ) (F : Weight) (n : ℕ) (h : cropped bounds L F n ≠ 0) : n < L := by
  have := crop_mem bounds (cut_mem h).1
  omega

theorem crop_linear [R6Large (2^k)] (s : R6Slow (2^k) k 1) (h : Site k L)
    (ha : R3Increasing A) (hv : Tame (2^k) 5 4 V) (hu : Pack.Unit L V)
    (hc : Pack.Capped (2^k) (125/1000) V) (a b : ℕ) :
    Tractable (2^k) L (cropped bounds L (smooth L a b A * V)) := by
  intro q hq _ hL _
  have ht := (crop_hi_lt bounds h.pos).le.trans h.high
  rw [full_sum (X:=cropped bounds L (smooth L a b A * V)) h (unit_kept ((smooth_unit L a b A).times hu) (fun n => n ∈ Ioc (cropLo bounds L) (cropHi bounds L))) (crop_inside bounds L (smooth L a b A * V)),cropped,unroll_smooth ht]
  refine counted s hv (fun _ h => h) (fun v _ hn _ => hc v hn) ?_
    (simple_charge s h.pos h.high) (by norm_num [r6ι])
  intro v _
  exact JointTenth.Box.single h.pos hq hL v _ _
    ((min_le_left ..).trans ((Nat.div_le_self ..).trans ht)) ha

lemma crop_pair [R6Large (2^k)] (h : Site k L) (s : R6Slow (2^k) k 1)
    (ha : R3Increasing A) (hb : R3Increasing B)
    (hv : Tame (2^k) 5 4 V) (hu : Pack.Unit L V) (htail : ShortRest (2^k) V) (W i : ℕ) :
    Tractable (2^k) L (clipPiece bounds (2^k) W i 0 (2^k) L (big (2^k) L A) (big (2^k) L B) V) := by
  let r := r3Right (2^k) W i
  rw [clipPiece,cell,big,window_smooth h.scale,shift,shift,show smooth L (high (2^k)) (2^k) B = cut (high (2^k)) (2^k) (clean L B) from rfl,cut_cut]
  have hQ : cropHi bounds L / r ≤ 2^k := (Nat.div_le_self ..).trans ((crop_hi_lt bounds h.pos).le.trans h.high)
  have hh : min r (2^k) * (cropHi bounds L / r) < L :=
    ((Nat.mul_le_mul_right _ (min_le_left ..)).trans
      (Nat.mul_div_le (cropHi bounds L) r)).trans_lt (crop_hi_lt bounds h.pos)
  exact pair_term s h ha hb hv hu htail (le_max_right ..) (le_max_right ..) (min_le_right ..) hQ hh _ _

lemma crop_mul (h : L ≤ H) (w X Y : Weight) :
    cropProbe bounds H L w (cut 0 H X * Y) = cropProbe bounds H L w (X*Y) := by
  apply action_congr
  intro n hn
  simp only [cropped,cut_apply]
  congr 1
  refine mul_congr fun d hd => ?_
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have he := (Nat.le_of_dvd hl (Nat.dvd_of_mem_divisors hd)).trans (hu.le.trans h)
  exact (cut_apply.trans (ite_eq_left (mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,he⟩)))

theorem crop_wide (p : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L J, Site k L → ∀ w : Weight, Ready k L J w →
      ∀ A B V : Weight, R3Increasing A → R3Increasing B →
      Tame H 1 0 A → Tame H 1 0 B → Tame H 5 4 V → Pack.Unit L V →
      ShortRest H V → |cropProbe bounds H L w (big H L A * big H L B * V)| ≤ save H p := by
  filter_upwards [dyadic.eventually r6_large,r6_slow 1,site_mesh p,saves (pay p)]
    with k hh hs hm he H L J h w hw A B V ha hb hx hy hv hu htail
  have : R6Large H := hh
  rw [← crop_mul bounds h.high]
  refine use_pieces bounds h hw hm (Or.inl rfl) (large_edge (by omega))
    ((hx.kept _).kept _) ((hy.kept _).kept _) hv ?_
  intro i
  exact he L J w _ hw (crop_pair bounds h hs ha hb hv hu htail _ i)

theorem crop_single (p : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L J, Site k L → ∀ w : Weight, Ready k L J w →
      ∀ A V : Weight, R3Increasing A → Tame H 5 4 V → Pack.Unit L V →
      Pack.Capped H (125/1000) V → ∀ a b : ℕ,
      |cropProbe bounds H L w (smooth L a b A * V)| ≤ save H p := by
  filter_upwards [dyadic.eventually r6_large,r6_slow 1,saves p]
    with k hh hs he H L J h w hw A V ha hv hu hc a b
  have : R6Large H := hh
  exact he L J w _ hw (crop_linear bounds hs h ha hv hu hc a b)

end
end ExceptionalSetResearch.Moving

/-! 在移动窗口上使用中等长度因子的消去估计。
改写自 Goldbach-Proofs 的 WeakChenLi2026S2SieveLower/MediumFactors.lean，
版本 f2c997a61645ec38b09bbebaa1357c0f20103dbd，采用 Apache-2.0。
原文中有关固定区间的步骤改为任意两个随 L 变化的端点，其余估计直接引用。
-/

namespace ExceptionalSetResearch.Moving
open Goldbach.Dyadic2k.HighModulus Finset Filter Wang2 Wang2.Blocks
open Wang2.Pack (Weight Ready assess save keep keep_ne clean clean_apply)
open scoped Classical
noncomputable section

variable (bounds : ℕ → ℕ × ℕ) {H L k W i J a : ℕ} {V w F G Y : Weight} {f g : ℕ → ℝ}

lemma crop_body (h : Site k L) (he : H = 2^k) (hp : Mesh H W) (a b i : ℕ)
    (X : Weight) (hy : Tame H 1 0 Y) (hv : Tame H 5 4 V) :
    Body H L (shift H W i (cropLo bounds L) (cropHi bounds L) (shift H W i a b Y * V)) (window H W i X) := by
  refine ⟨?_,(((hy.kept _).mul hv).kept _).increase (by linarith [hp.large])
    (by decide) (by decide)⟩
  intro n m hn hm
  have hr := mesh_right (show 1 < H by rw [he];exact h.scale) hp (window_mem hn).1
  have hh := crop_mem bounds (shift_mem ((Pack.pos hn).trans_le hr.1) hm).1
  rw [mul_comm (r3Right _ _ _) m] at hh
  have h₁ := Nat.mul_le_mul_left m hr.2
  simp only [show m*(4*r3Right H W i) = 4*(m*r3Right H W i) by ring,
    show m*(5*n)=5*(m*n) by ring] at h₁
  have h₂ := Nat.mul_le_mul_left m hr.1
  have hh' : H ≤ 2*L := he.symm ▸ h.low
  rw [mul_assoc]
  omega

def cropRest (H L W i : ℕ) (g : ℕ → ℝ) (V : Weight) :=
  shift H W i (cropLo bounds L) (cropHi bounds L) (shift H W i (low H) (high H) (fine H L g) * V)

lemma crop_short [hh : R6Large H] (h : Mesh H W) (hf : R4Kind f)
    (ha : Pack.Active (window H W i (rough H L f))) (hb : Pack.Active (cropRest bounds H L W i g V)) :
    Short H L (left H W i) (window H W i (rough H L f)) (r4RoughCoefficient H f) := by
  obtain ⟨n,hn⟩ := ha
  obtain ⟨m,hm⟩ := hb
  have hh' : 1 < H := by exact_mod_cast hh.large
  have hx := (window_mem hn).1
  have hr := (Pack.pos hn).trans_le (mesh_right hh' h hx).1
  obtain ⟨y,z,_,hy,_⟩ := Pack.mul_item (shift_mem hr hm).2
  obtain ⟨ht,hy'⟩ := shift_mem hr hy
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mesh_scale h hx (Pack.pos hy') (fine_small hy') ht
  exact ⟨h₁,h₂,h₃,⟨_,h₄,window_interval hh' L W i f⟩,
    fun _ h' _ hp => raw_avoids (window_mem h').2 hp,
    (rough_tame (by linarith [h.large]) hf L).kept _⟩

theorem crop_two (hgrh : DirichletGRH) (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L, Site k L → ∀ (w : Weight), Ready k L J w →
      ∀ (f g : ℕ → ℝ) (V : Weight), R4Kind f → R4Kind g → Tame H 5 4 V →
        |cropProbe bounds H L w (cut (low H) (high H) (rough H L f * fine H L g) * V)| ≤ save H a := by
  filter_upwards [medium_save J (pay a),cancelling_kinds hgrh (fee J (pay a)),
    site_mesh a,dyadic.eventually r6_large] with k hs hc hp hh H L h w hw f g V hf hg hv
  have : R6Large H := hh
  have hl : 1 ≤ Real.log H := by have : 64 ≤ Real.log H := hp.large;linarith
  have hx := rough_tame hl hf L
  have hy := fine_tame hl hg L
  refine use_pieces bounds h hw hp (edge_floor (by norm_num [bottom] : 24/1000 ≤ bottom))
    (edge_floor (by norm_num [top] : 24/1000 ≤ top)) hx hy hv fun i => ?_
  let A := window H (meshFor a) i (rough H L f)
  let B := cropRest bounds H L (meshFor a) i g V
  change |action H L w (A*B)| ≤ _
  by_cases ha : Pack.Active A
  · by_cases hb : Pack.Active B
    · exact hs L h w hw _ _ _ _ (crop_short bounds hp hf ha hb) (hc f hf)
        (crop_body bounds h rfl hp _ _ _ _ hy hv)
    rw [mul_comm A]
    exact inactive hb
  exact inactive ha
lemma clip_add (H L : ℕ) (w F G : Weight) :
    cropProbe bounds H L w (F+G) = cropProbe bounds H L w F + cropProbe bounds H L w G := by
  simp only [cropProbe,cropped,cut,keep_add,action_add]

lemma clip_sub (H L : ℕ) (w F G : Weight) :
    cropProbe bounds H L w (F-G) = cropProbe bounds H L w F - cropProbe bounds H L w G := by
  simp only [cropProbe,cropped,cut,keep_sub,action_sub]

lemma clip_near (hl : 1 ≤ Real.log H) (hf : Tame H 1 0 F) (hv : Tame H 5 4 V) :
    Tame H 7 6 (cropped bounds L (F*V)) ∧ Tame H 7 6 (cropped bounds L (r3Clean H F*V)) ∧
    ∀ n ∈ Ioc 0 H, n ∉ r3Rare H → (cropped bounds L (F*V)) n = (cropped bounds L (r3Clean H F*V)) n := by
  have hp := zero_le_one.trans hl
  have he := r3_clean_near hp (A:=F) (fun n hn => by simpa using hf n hn)
  have hu : Tame H 1 0 (r3Clean H F) := fun n hn => by simpa using (he.2 n hn).2.1
  have ht : r3Near H ((Real.log H)^5) 4 V V :=
    ⟨by positivity,fun n hn => ⟨hv _ hn,hv _ hn,fun _ => rfl⟩⟩
  refine ⟨((hf.mul hv).kept _).increase hl (by decide) (by decide),
    ((hu.mul hv).kept _).increase hl (by decide) (by decide),fun n hn hx => ?_⟩
  rw [cropped,cut_apply,cut_apply,((he.mul ht).2 n hn).2.2 hx]

lemma clip_shift [R6Large (2^k)] (h : Site k L) (hw : Ready k L J w)
    (hl : 16 ≤ Real.log ((2^k:ℕ):ℝ)) (hf : Tame (2^k) 1 0 F) (hv : Tame (2^k) 5 4 V)
    (hc : ((r3Rare (2^k)).card:ℝ) ≤ save (2^k) (thinPower a)) :
    |cropProbe bounds (2^k) L w (F*V) - cropProbe bounds (2^k) L w (r3Clean (2^k) F*V)| ≤ save (2^k) a := by
  obtain ⟨h₁,h₂,hh⟩ := clip_near bounds (L:=L) (by linarith) hf hv
  exact sparse h hw hl h₁ h₂ _ hc fun n hn => hh n (mem_Ioc.mpr
    ⟨(mem_Ico.mp hn).1,(mem_Ico.mp hn).2.le.trans h.high⟩)

lemma clip_restore (hgrh : DirichletGRH) (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L, Site k L → ∀ (w : Weight), Ready k L J w →
      ∀ (i : Kind) (V : Weight), Tame H 5 4 V →
        |cropProbe bounds H L w (r3Clean H (centralLeaf H L i)*V)| ≤ save H a := by
  filter_upwards [crop_two bounds hgrh J (a+1),logs.eventually_ge_atTop 2]
    with k hs hl H L h w hw i V hv
  have hp (f g : ℕ → ℝ) (hf : R4Kind f) (hg : R4Kind g) :
      |cropProbe bounds H L w (separated H L f g * V)| ≤ save H (a+1) := hs L h w hw _ _ V hf hg hv
  have hu : R4Kind r3U := Or.inl rfl
  have hm : R4Kind r3Mu := Or.inr (Or.inl rfl)
  have hg : R4Kind r3Log := Or.inr (Or.inr rfl)
  have he : 2 ≤ Real.log H := hl
  have hc := save_mono (by linarith : 1 ≤ Real.log H) (Nat.le_succ a)
  rw [restore]
  cases i
  · exact (hp _ _ hu hu).trans hc
  · exact (hp _ _ hm hm).trans hc
  · change |cropProbe bounds H L w ((_+_)*V)| ≤ _
    rw [add_mul,clip_add]
    exact (abs_add_le ..).trans ((add_le_add (hp _ _ hg hu) (hp _ _ hu hg)).trans
      (save_join he _))

theorem clip_medium (hgrh : DirichletGRH) (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L, Site k L → ∀ (w : Weight), Ready k L J w →
      ∀ (i : Kind) (V : Weight), Tame H 5 4 V →
        |cropProbe bounds H L w (centralLeaf H L i * V)| ≤ save H a := by
  filter_upwards [clip_restore bounds hgrh J (a+1),logs.eventually_ge_atTop 16,
    dyadic.eventually r6_large,dyadic.eventually (r3_rare_card (thinPower (a+1)))]
    with k hs hl hh hc H L h w hw i V hv
  have : R6Large H := hh
  have he : 16 ≤ Real.log H := hl
  have hm := clip_shift bounds (a:=a+1) h hw hl (central_tame (by linarith) L i) hv hc
  have ht := hs L h w hw i V hv
  exact (by simpa only [sub_add_cancel] using
    (abs_add_le _ _).trans ((add_le_add hm ht).trans (save_join (by linarith : 2 ≤ Real.log H) a)))

end
end ExceptionalSetResearch.Moving
