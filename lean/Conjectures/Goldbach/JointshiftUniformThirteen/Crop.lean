import Conjectures.Goldbach.JointshiftUniformThirteen.Band
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.HBTheta
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.PairComplete

/-!
Interior windows in the dispersion estimate. The cutoff on the product in
the medium range is retained by imposing the margin on the reflected band.

Adapted under Apache-2.0 from vege114514 and Goldbach-Proofs contributors,
SynthTwf5over8CompressedWindowParityReduction, ea9979e591f37e44d600f4aecd85e29d1fb0379c.
This includes estimates based on @gfhdhytghd, PortWangSieveSbbSameBandPairLowerPremise
(b2a343c18a578b18e8350e71caf5dbe8dd171e4b), WeakChenLi2026S2SieveLower
(64cc7901a8629e7d3865e45143b165b6924d9e6c) and logtrusoul's work on
RoughSemiprimeJointTenth (535756d182695a46dcc52db63def774131db933d).
The moving-endpoint argument adapts fchvvjchvccj-cmyk's RoughShiftUniformCost,
parts 16 and 17 (0487b37fc9d8e18bc1b8d7e0cb72875ecf33197a, Apache-2.0).
-/

namespace J13.Move
open Goldbach.Dyadic2k.HighModulus Finset Filter Wang2 BB.WinBlocks
open BB.WinPack (Ready)
open Wang2.Pack (Weight assess save keep keep_ne clean clean_apply)
open scoped Classical
noncomputable section

variable (bounds : Band)

abbrev cropLo (L : ℕ) := bounds.lo L
abbrev cropHi (L : ℕ) := bounds.hi L
def cropped (L : ℕ) := cut (cropLo bounds L) (cropHi bounds L)

def cropProbe (H L : ℕ) (w F : Weight) := action H L w (cropped bounds L F)

def CropGood (J : ℕ) (F : ℕ → ℕ → Weight) :=
  Saving J fun H L w => cropProbe bounds H L w (F H L)

variable {H k L a b p n : ℕ} {w X Y V : Weight}

theorem crop_mem (h : n ∈ Ioc (cropLo bounds L) (cropHi bounds L)) :
    L < 100000*n ∧ n < L ∧ 1000*n ≤ 999*L :=
  ⟨(bounds.hinges.mp h).1, (bounds.hinges.mp h).2.1,
    (Nat.mul_le_mul_left 1000 (mem_Ioc.mp h).2).trans (bounds.hi_le L)⟩

theorem crop_hi_lt (h : 0 < L) : cropHi bounds L < L := bounds.hi_lt h

theorem crop_edges [R6Large (2^k)] (h : Site k L) :
    edge (2^k) (cropLo bounds L) ∧ edge (2^k) (cropHi bounds L) := by
  have aux {v : ℕ} (hv : L/100000 ≤ v) : edge (2^k) v := by
    by_cases hz : v = 0
    · exact Or.inl hz
    apply large_edge
    have := h.low
    omega
  refine ⟨aux (bounds.lo_le L), aux ?_⟩
  have ha : bounds.A ≤ 0.999 := by linarith only [bounds.lt,bounds.right]
  have ha' := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) L)
  apply Nat.le_floor
  have hv : 100000 * ((L/100000:ℕ):ℝ) ≤ L := by
    exact_mod_cast (show 100000 * (L/100000) ≤ L by omega)
  linarith only [ha',hv,Nat.cast_nonneg (α:=ℝ) L]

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
end J13.Move

namespace J13.Move
open Goldbach.Dyadic2k.HighModulus Finset Filter Wang2 BB.WinBlocks
open BB.WinPack (Ready)
open Wang2.Pack (Weight assess save keep keep_ne clean clean_apply)
open scoped Classical
noncomputable section

variable (bounds : Band) {k H L : ℕ} {A B V : Weight}

lemma crop_inside (L : ℕ) (F : Weight) (n : ℕ) (h : cropped bounds L F n ≠ 0) : n < L := by
  exact (crop_mem bounds (cut_mem h).1).2.1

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
end J13.Move

namespace J13.Move
open Goldbach.Dyadic2k.HighModulus Finset Filter Wang2 BB.WinBlocks
open BB.WinPack (Ready)
open Wang2.Pack (Weight assess save keep keep_ne clean clean_apply)
open scoped Classical
noncomputable section

variable (bounds : Band) {H L k W i J a : ℕ} {V w F G Y : Weight} {f g : ℕ → ℝ}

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
  filter_upwards [medium_save BB.WinFirst.good J (pay a),cancelling_kinds hgrh (fee J (pay a)),
    site_mesh a,dyadic.eventually r6_large] with k hs hc hp hh H L h w hw f g V hf hg hv
  have : R6Large H := hh
  have hl : 1 ≤ Real.log H := by have : 64 ≤ Real.log H := hp.large;linarith
  have hx := rough_tame hl hf L
  have hy := fine_tame hl hg L
  refine use_pieces bounds h hw hp (edge_floor (by norm_num [bottom] : 14/1000 ≤ bottom))
    (edge_floor (by norm_num [top] : 14/1000 ≤ top)) hx hy hv fun i => ?_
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
end J13.Move

namespace J13.Move
open Goldbach.Dyadic2k.HighModulus Finset Filter Wang2 BB.WinBlocks
open BB.WinPack (Ready)
open Wang2.Pack (Weight assess save keep keep_ne clean clean_apply)
open scoped Classical
noncomputable section

open ArithmeticFunction (vonMangoldt)

variable (bounds : Band) {ι : Type*} {s : Finset ι} {H L k J a : ℕ} {X : ι → Weight} {w : Weight}

lemma clip_empty [R6Large (2^k)] (h : Site k L) (w : Weight)
    (hs : s.card ≤ 6) (ht : ∀ i ∈ s, Pack.Capped (2^k) bottom (X i)) :
    cropProbe bounds (2^k) L w (∏ i ∈ s, X i) = 0 := by
  have he : cropped bounds L (∏ i ∈ s, X i) = 0 := by
    ext n
    change _ = (0:ℝ)
    by_contra hn
    have hm := (crop_mem bounds (cut_mem hn).1).1
    have hu : (s.card:ℝ) ≤ 6 := by exact_mod_cast hs
    have h₁ := ((r6_cst (H:=2^k) (by norm_num : (0:ℝ) ≤ 64) (by norm_num)).power 3).times
      (tiny_prod ht n (cut_mem hn).2)
    have h₂ : 64^3*n ≤ 2^k := by
      exact_mod_cast (h₁.raise (b:=1) (by unfold bottom r6ι;linarith)).le.trans_eq (Real.rpow_one _)
    have := h.low
    omega
  simp [cropProbe,he,action,assess,hbCentered]

structure CropCases (H L a : ℕ) (w : Weight) : Prop where
  middle : ∀ (i : Kind) (V : Weight), Tame H 5 4 V →
      |cropProbe bounds H L w (centralLeaf H L i * V)| ≤ save H a
  paired : ∀ A B V : Weight, R3Increasing A → R3Increasing B →
      Tame H 1 0 A → Tame H 1 0 B → Tame H 5 4 V → Pack.Unit L V →
      ShortRest H V → |cropProbe bounds H L w (big H L A * big H L B * V)| ≤ save H a
  single : ∀ A V : Weight, R3Increasing A → Tame H 5 4 V → Pack.Unit L V →
      Pack.Capped H (125/1000) V → ∀ b c : ℕ, |cropProbe bounds H L w (smooth L b c A * V)| ≤ save H a

lemma crop_cases (hgrh : DirichletGRH) (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L, Site k L → ∀ w : Weight, Ready k L J w →
      CropCases bounds (2^k) L a w := by
  filter_upwards [clip_medium bounds hgrh J a,crop_wide bounds a,crop_single bounds a]
    with k hm hp hs L h w hw
  exact ⟨hm L h w hw,hp L J h w hw,hs L J h w hw⟩

lemma CropCases.placed [R6Large H] (hc : CropCases bounds H L a w) (hl : 1 ≤ Real.log H)
    {F : Weight} (hf : Wide H L F) (hs : s.card ≤ 5)
    (h : ∀ i ∈ s, Leaf H L (X i)) (hm : ∀ i ∈ s, ¬ Mid H L (X i)) :
    |cropProbe bounds H L w (F * ∏ i ∈ s, X i)| ≤ save H a := by
  obtain ⟨A,ha,ht,rfl⟩ := hf
  by_cases hw : ∃ i ∈ s, Wide H L (X i)
  · obtain ⟨i,hi,B,hb,hb',he⟩ := hw
    rw [← mul_prod_erase s X hi,he,← mul_assoc]
    have hh (j) (hj : j ∈ s.erase i) := h j (mem_of_mem_erase hj)
    exact hc.paired _ _ _ ha hb ht hb'
      (tame_five hl ((card_le_card (erase_subset i s)).trans hs) (fun j hj => (hh j hj).tame))
      (unit_prod (fun j hj => (hh j hj).unit))
      (short_rest_of_leaves (by rw [card_erase_of_mem hi]; omega) hh
        (fun j hj => hm j (mem_of_mem_erase hj)))
  have he (i) (hi : i ∈ s) : Pack.Capped H bottom (X i) :=
    ((h i hi).range.resolve_left (hm i hi)).resolve_left (fun ht => hw ⟨i,hi,ht⟩)
  exact hc.single _ _ ha (tame_five hl hs (fun j hj => (h j hj).tame))
    (unit_prod (fun j hj => (h j hj).unit)) (tiny_five hs he) _ _

lemma CropCases.enough [R6Large (2^k)] (hc : CropCases bounds (2^k) L a w) (h : Site k L)
    (hl : 1 ≤ Real.log ((2^k:ℕ):ℝ)) (hs : s.card ≤ 6)
    (he : ∀ i ∈ s, Leaf (2^k) L (X i)) :
    |cropProbe bounds (2^k) L w (∏ i ∈ s, X i)| ≤ save (2^k) a := by
  have hv (i) (hi : i ∈ s) : (s.erase i).card ≤ 5 := by rw [card_erase_of_mem hi];omega
  by_cases hm : ∃ i ∈ s, Mid (2^k) L (X i)
  · obtain ⟨i,hi,j,hj⟩ := hm
    rw [← mul_prod_erase s X hi,hj]
    exact hc.middle _ _ (tame_five hl (hv i hi) (fun x hx => (he x (mem_of_mem_erase hx)).tame))
  push Not at hm
  by_cases hw : ∃ i ∈ s, Wide (2^k) L (X i)
  · obtain ⟨i,hi,hf⟩ := hw
    rw [← mul_prod_erase s X hi]
    exact hc.placed bounds hl hf (hv i hi) (fun _ hj => he _ (mem_of_mem_erase hj))
      (fun _ hj => hm _ (mem_of_mem_erase hj))
  rw [clip_empty bounds h w hs (fun i hi =>
    ((he i hi).range.resolve_left (hm i hi)).resolve_left (fun hx => hw ⟨i,hi,hx⟩)),abs_zero]
  exact save_nonneg _ _

section
variable {F G : Weight}

lemma clip_on (hl : L ≤ H) (w : Weight)
    (h : ∀ d ∈ Ioc 0 H, F d = G d) : cropProbe bounds H L w F = cropProbe bounds H L w G := by
  apply action_congr
  intro n hn
  simp only [cropped,cut_apply,h n (mem_Ioc.mpr
    ⟨(mem_Ico.mp hn).1,(mem_Ico.mp hn).2.le.trans hl⟩)]

lemma clip_assemble [Fintype ι] [R6Large H] (hl : L ≤ H) (w : Weight) (t : ι → Kind) :
    cropProbe bounds H L w (clean L (∏ i, fullLeaf H (t i))) =
      ∑ x : ι → Fin 3, cropProbe bounds H L w (∏ i, leaves H L (t i) (x i)) := by
  rw [clean_prod]
  have he : cropProbe bounds H L w (∏ i, clean L (fullLeaf H (t i))) =
      cropProbe bounds H L w (∏ i, ∑ j, leaves H L (t i) j) := by
    apply clip_on bounds hl
    intro n hn
    exact prod_on (fun i _ d hd => (combine_leaves L (t i) d hd).symm) hn
  rw [he,Fintype.prod_sum (fun i j => leaves H L (t i) j)]
  simp only [cropProbe,cropped,cut_sum,action_sum]

theorem clip_full [Fintype ι] (hgrh : DirichletGRH) (J : ℕ) (t : ι → Kind)
    (ht : Fintype.card ι ≤ 6) :
    CropGood bounds J (fun H L => clean L (∏ i, fullLeaf H (t i))) := by
  intro a
  filter_upwards [crop_cases bounds hgrh J (a+1),logs.eventually_ge_atTop 1,
    logs.eventually_ge_atTop ((univ : Finset (ι → Fin 3)).card:ℝ),dyadic.eventually r6_large]
    with k hc hl hu hh H L h w hw
  have : R6Large H := hh
  rw [clip_assemble bounds h.high]
  refine sum_save _ _ (zero_lt_one.trans_le hl) (b:=1) (by rw [pow_one];exact hu) ?_
  intro x _
  exact (hc L h w hw).enough bounds h hl (by simpa using ht)
    (fun i _ => leafwise hl L (t i) (x i))

end

variable {F G : ℕ → ℕ → Weight}

lemma CropGood.add (h : CropGood bounds J F) (h' : CropGood bounds J G) : CropGood bounds J (fun H L => F H L + G H L) := by
  unfold CropGood
  simp only [clip_add]
  exact Saving.add h h'

lemma CropGood.sub (h : CropGood bounds J F) (h' : CropGood bounds J G) : CropGood bounds J (fun H L => F H L - G H L) := by
  unfold CropGood
  simp only [clip_sub]
  exact Saving.sub h h'

lemma clip_triples {X Y Z : ℕ → Weight}
    (h₂ : CropGood bounds J (fun H L => clean L (X H)))
    (h₄ : CropGood bounds J (fun H L => clean L (Y H)))
    (h₆ : CropGood bounds J (fun H L => clean L (Z H))) :
    CropGood bounds J (fun H L => clean L (triple (X H) - triple (Y H) + Z H)) := by
  unfold clean at h₂ h₄ h₆ ⊢
  simp only [triple,keep_add,keep_sub]
  exact CropGood.add bounds (CropGood.sub bounds (CropGood.add bounds (CropGood.add bounds h₂ h₂) h₂) (CropGood.add bounds (CropGood.add bounds h₄ h₄) h₄)) h₆

lemma clip_cubic (hgrh : DirichletGRH) (J : ℕ) :
    CropGood bounds J (fun H L => clean L (cubic (high H))) := by
  have h₂ := clip_full bounds hgrh J shapeTwo (by simp)
  have h₄ := clip_full bounds hgrh J shapeFour (by simp)
  have h₆ := clip_full bounds hgrh J shapeSix (by simp)
  simp only [productTwo] at h₂
  simp only [productFour] at h₄
  simp only [productSix] at h₆
  exact clip_triples bounds h₂ h₄ h₆

theorem clip_mangoldt (hgrh : DirichletGRH) (J : ℕ) :
    CropGood bounds J (fun _ L => clean L vonMangoldt) := by
  intro a
  filter_upwards [clip_cubic bounds hgrh J a,dyadic.eventually r6_large] with k hc hh H L h w hw
  have : R6Large H := hh
  have he : cropProbe bounds H L w (clean L vonMangoldt) = cropProbe bounds H L w (clean L (cubic (high H))) := by
    refine clip_on bounds h.high w fun n hn => ?_
    rw [clean_apply,clean_apply,cubic_here (mem_Ioc.mp hn).2]
  rw [he]
  exact hc L h w hw

end
end J13.Move

namespace J13.Move
open Goldbach.Dyadic2k.HighModulus Finset Filter Wang2 BB.WinBlocks
open BB.WinPack (Ready)
open Wang2.Pack (Weight assess save keep keep_ne clean clean_apply)
open scoped Classical
noncomputable section

open Wang2.Count
open Dyadic2k.P3star (properPowerCover mem_properPowerCover)
open ArithmeticFunction (vonMangoldt vonMangoldt_eq_zero_iff)

variable (bounds : Band)

lemma clip_powers (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L, Site k L → ∀ w : Weight, Ready k L J w →
      |cropProbe bounds H L w (clean L thetaWeight) - cropProbe bounds H L w (clean L vonMangoldt)| ≤ save H a := by
  filter_upwards [proper_card (thinPower a),logs.eventually_ge_atTop 16,dyadic.eventually r6_large]
    with k hc hl hh H L h w hw
  have : R6Large H := hh
  have hm := (show Tame H 1 0 vonMangoldt from tame_mangoldt H).increase (by linarith : 1 ≤ Real.log H)
    (by decide : 1 ≤ 7) (by decide : 0 ≤ 6)
  refine sparse h hw hl (((hm.kept _).kept _).kept _) ((hm.kept _).kept _) _ hc fun n hn he => ?_
  have hp : thetaWeight n = vonMangoldt n := by
    by_cases hnp : n.Prime
    · simp [thetaWeight,keep,hnp]
    have hh' : vonMangoldt n = 0 := vonMangoldt_eq_zero_iff.mpr
      (fun hv => he (mem_properPowerCover ((mem_Ico.mp hn).2.le.trans h.high) hv hnp))
    simp [thetaWeight,keep,hnp,hh']
  simp only [cropped,cut_apply,clean_apply,hp]

theorem clip_theta (hgrh : Goldbach.Dyadic2k.HighModulus.DirichletGRH) (J : ℕ) :
    CropGood bounds J (fun _ L => clean L thetaWeight) := by
  intro a
  filter_upwards [clip_powers bounds J (a+1),clip_mangoldt bounds hgrh J (a+1),
    logs.eventually_ge_atTop 2] with k hu hv hl H L h w hw
  simpa only [sub_add_cancel] using (abs_add_le ..).trans
    ((add_le_add (hu L h w hw) (hv L h w hw)).trans (save_join hl a))

end
end J13.Move
