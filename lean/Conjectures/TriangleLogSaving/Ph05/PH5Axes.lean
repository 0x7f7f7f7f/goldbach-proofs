import Conjectures.TriangleLogSaving.Ow05.Core
import Conjectures.TriangleLogSaving.Ow05.Separation

/- PH5Merge -/
section
/-!
The two row pairs below have the same disjoint union. Each of them can be
replaced by the union without losing the separation inequalities. The common
union acts trivially on the kernel of B. To check stability after insertion
of another row it suffices to exhibit one nonempty stable subfamily.
-/
namespace F.PH5Merge
open Finset
open scoped Classical
open F.Separation F.Separation.GapSolve

abbrev Rows := Finset (Finset ℕ)
def live (C : Finset ℕ) := ∃ d : ℕ → ℝ, (∀ U ∈ B, lin U d = 0) ∧ lin C d ≠ 0
noncomputable def act (H : Rows) := H.filter live
def admiss (H : Rows) := H ⊆ E ∧ free (B ∪ H) ∧ sep (B ∪ H) ∧ safe pos (B ∪ H)
noncomputable def optimum := (E.powersetCard 15).filter admiss

def leftA := 9223372037928517632
def rightA := 2831149292782208016015276733832311519444993
def leftB := 9223372037928648704
def rightB := 2831149292782208016015276733832311519313921
def m := 2831149292782208016015285957204349447962625
def pair (a b : ℕ) := a = leftA ∧ b = rightA ∨ a = leftB ∧ b = rightB
def rest (H : Rows) (a b : ℕ) := (H.erase (paint a)).erase (paint b)
def replace (H : Rows) (a b : ℕ) (V : Finset ℕ) :=
  insert V (insert (paint m) (rest H a b))

def sig (a x : ℕ) : ℤ := if a.testBit x then -1 else 1
def index (i : ℕ) := if i < 26 then i else i + 96
def wt (i : ℕ) : ℤ := if i = 1 then 23 else if i < 26 then 3 else -20
def relation : Bool := (List.range 171).all fun x =>
  20 * sig m x == ((List.range 29).map fun i => wt i * sig (code (index i)) x).sum

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem mask_equation : relation = true ∧ ∀ i ∈ range 29, index i ∈ I \ L := by
  decide +kernel

theorem lin_paint (a : ℕ) (d : ℕ → ℝ) :
    lin (paint a) d = ∑ x ∈ D, (sig a x : ℝ) * d x := by
  apply sum_congr rfl
  intro x hx
  simp only [paint,mem_filter,hx,true_and,sig]
  split <;> simp

theorem merged_inactive : ¬live (paint m) := by
  rintro ⟨d,hd,hn⟩
  have h : (20:ℝ) * lin (paint m) d =
      ∑ i ∈ range 29, (wt i : ℝ) * lin (paint (code (index i))) d := by
    simp_rw [lin_paint]
    simp only [Finset.mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    have hx' : x ∈ List.range 171 := List.mem_range.mpr (mem_range.mp hx)
    have eq : 20 * sig m x = ∑ i ∈ range 29, wt i * sig (code (index i)) x := by
      rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
      exact beq_iff_eq.mp (List.all_eq_true.mp mask_equation.1 x hx')
    have e : (20:ℝ) * (sig m x : ℝ) =
        ∑ i ∈ range 29, (wt i : ℝ) * (sig (code (index i)) x : ℝ) := by
      exact_mod_cast eq
    rw [← mul_assoc,e,sum_mul]
    simp only [mul_assoc]
  have zero : (∑ i ∈ range 29, (wt i : ℝ) * lin (paint (code (index i))) d) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hiB : paint (code (index i)) ∈ B :=
      mem_image.mpr ⟨index i,mask_equation.2 i hi,rfl⟩
    rw [hd _ hiB,mul_zero]
  exact hn ((mul_eq_zero.mp (h.trans zero)).resolve_left (by norm_num))

def passes (a b : ℕ) := (List.range 784).all fun i =>
  let t := bad i
  !(checks a t || checks b t) || (checks m t && decide (t ≠ (12,46,92,118)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem pair_data {a b : ℕ} (hp : pair a b) :
    paint a ≠ paint b ∧ Disjoint (paint a) (paint b) ∧
    paint a ∪ paint b = paint m ∧ passes a b = true := by
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

theorem hit_checks (a : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : checks a t = true ↔ hit (paint a) t := by
  obtain ⟨x,y,z,w⟩ := t
  simp only [checks,decide_eq_true_eq,ne_eq,marked,hit]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem carry {a b : ℕ} (hp : pair a b) {t : ℕ × ℕ × ℕ × ℕ}
    (ht : t ∈ gaps) (h : hit (paint a) t ∨ hit (paint b) t) :
    hit (paint m) t ∧ t ≠ (12,46,92,118) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (gaps_eq ▸ ht : t ∈ (range 784).image bad)
  have e := List.all_eq_true.mp (pair_data hp).2.2.2 i (List.mem_range.mpr (mem_range.mp hi))
  have good : (checks a (bad i) || checks b (bad i)) = true := by
    rw [Bool.or_eq_true,hit_checks,hit_checks]
    exact h
  simpa only [good,Bool.not_true,Bool.false_or,Bool.and_eq_true,hit_checks,
    decide_eq_true_eq] using e

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem preserved {a b : ℕ} (hp : pair a b) {H : Rows} (hs : sep (B ∪ H))
    (hm : paint m ∉ B) (V : Finset ℕ) : sep (B ∪ replace H a b V) := by
  have enough (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ tests) :
      2 ≤ count (B ∪ replace H a b V) t := by
    by_cases low : count B t < 2
    · by_cases old : hit (paint a) t ∨ hit (paint b) t
      · have ht' : t ∈ gaps := mem_filter.mpr ⟨ht,low⟩
        obtain ⟨new,ne⟩ := carry hp ht' old
        have one : count B t = 1 := by rw [gaps_one t ht',ite_eq_right ne]
        obtain ⟨U,hU⟩ := card_pos.mp (show 0 < count B t by omega)
        obtain ⟨hu,hu'⟩ := mem_filter.mp hU
        exact one_lt_card.mpr ⟨U,mem_filter.mpr ⟨mem_union_left _ hu,hu'⟩,
          paint m,mem_filter.mpr ⟨mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _)),new⟩,
          fun h => hm (h ▸ hu)⟩
      have bound : 2 ≤ count (B ∪ H) t := by
        by_cases e : t.1 = t.2.2.1
        · exact hs.1 t ht e
        exact hs.2 t ht e
      refine bound.trans (card_le_card ?_)
      intro U hU
      obtain ⟨mem,hitU⟩ := mem_filter.mp hU
      refine mem_filter.mpr ⟨?_,hitU⟩
      rcases mem_union.mp mem with hu | hu
      · exact mem_union_left _ hu
      have neA : U ≠ paint a := fun e => old (.inl (e ▸ hitU))
      have neB : U ≠ paint b := fun e => old (.inr (e ▸ hitU))
      exact mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem
        (mem_erase.mpr ⟨neB,mem_erase.mpr ⟨neA,hu⟩⟩)))
    refine (le_of_not_gt low).trans (card_le_card ?_)
    intro U hU
    exact mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp hU).1,(mem_filter.mp hU).2⟩
  exact ⟨fun t ht _ => enough t ht, fun t ht _ => enough t ht⟩

theorem safe_superset {M N : Rows} (ne : M.Nonempty) (sub : M ⊆ N)
    (hs : safe pos M) : safe pos N := by
  intro C _ w v hw hv sameN
  by_cases hc : C ∈ M
  · exact hs C hc w v hw hv fun U hu =>
      sameN U (mem_erase.mpr ⟨(mem_erase.mp hu).1,sub (mem_erase.mp hu).2⟩)
  obtain ⟨A,hA⟩ := ne
  apply hs A hA w v hw hv
  intro U hu
  have inM := (mem_erase.mp hu).2
  exact sameN U (mem_erase.mpr ⟨fun e => hc (e ▸ inM),sub inM⟩)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem merged_small : small (paint m) := by
  have different : ∀ i ∈ range 175, m % 2^171 ≠ code i % 2^171 := by decide +kernel
  refine ⟨filter_subset _ _,?_,by decide +kernel⟩
  intro h
  obtain ⟨i,hi,e⟩ := mem_image.mp h
  exact different i (mem_sdiff.mp hi).1 (Twin.same e.symm)

theorem free_subset {M N : Rows} (sub : M ⊆ N) (hf : free N) : free M := by
  apply eq_empty_of_forall_notMem
  intro S h
  obtain ⟨hS,w⟩ := mem_filter.mp h
  obtain ⟨subset,size⟩ := mem_powersetCard.mp hS
  have h' : S ∈ quads N :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Subset.trans subset sub,size⟩,w⟩
  rw [show quads N = ∅ from hf] at h'
  exact notMem_empty S h'

theorem joined_ok {A U : Finset ℕ} (d : Disjoint A U) (ha : ok A) (hu : ok U) :
    ok (A ∪ U) := by
  intro W hw
  have e : (A ∪ U) ∩ W = (A ∩ W) ∪ (U ∩ W) := by
    ext x
    simp only [mem_inter,mem_union,or_and_right]
  have dis : Disjoint (A ∩ W) (U ∩ W) :=
    Disjoint.mono (inter_subset_left) (inter_subset_left) d
  rw [e,card_union_of_disjoint dis]
  exact (ha W hw).add (hu W hw)

def exchanges (H : Rows) :=
  ∃ C ∈ act H, ∃ U ∈ act H, C ≠ U ∧ Disjoint C U ∧ C ∪ U ∉ H ∧ ¬live (C ∪ U) ∧
  ∃ V ∈ E, V ∉ H ∧ live V ∧ insert V (insert (C ∪ U) ((H.erase C).erase U)) ∈ optimum

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem exchange {H : Rows} {a b : ℕ} {V : Finset ℕ} {M : Rows}
    (ho : H ∈ optimum) (hp : pair a b) (ha : paint a ∈ act H) (hb : paint b ∈ act H)
    (hm : paint m ∉ H) (he : V ∈ E) (hn : V ∉ H) (hl : live V)
    (hf : free (B ∪ replace H a b V))
    (ne : M.Nonempty) (sub : M ⊆ B ∪ replace H a b V) (hs : safe pos M) :
    exchanges H := by
  obtain ⟨hsize,hall,_,hsep,_⟩ := mem_filter.mp ho
  have hcard := (mem_powersetCard.mp hsize).2
  obtain ⟨diff,dis,un,_⟩ := pair_data hp
  have ma := (mem_filter.mp ha).1
  have mb := (mem_filter.mp hb).1
  have okm : ok (paint m) := by
    rw [← un]
    exact joined_ok dis (mem_filter.mp (hall ma)).2.2.1 (mem_filter.mp (hall mb)).2.2.1
  have clean : free (insert (paint m) B) := by
    refine free_subset ?_ hf
    intro C hc
    rcases mem_insert.mp hc with rfl | h
    · exact mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _))
    exact mem_union_left _ h
  have em : paint m ∈ E :=
    mem_filter.mpr ⟨mem_powerset.mpr merged_small.1,merged_small,okm,clean⟩
  have shrinks : rest H a b ⊆ H :=
    fun _ h => (mem_erase.mp (mem_erase.mp h).2).2
  have allowed : replace H a b V ⊆ E := by
    intro C hc
    rcases mem_insert.mp hc with rfl | h
    · exact he
    rcases mem_insert.mp h with rfl | k
    · exact em
    exact hall (shrinks k)
  have fresh : V ∉ insert (paint m) (rest H a b) := by
    intro h
    rcases mem_insert.mp h with h | h
    · exact merged_inactive (h ▸ hl)
    exact hn (shrinks h)
  have mb' : paint b ∈ H.erase (paint a) := mem_erase.mpr ⟨Ne.symm diff,mb⟩
  have newsize : (replace H a b V).card = 15 := by
    rw [replace,card_insert_of_notMem fresh,card_insert_of_notMem (fun h => hm (shrinks h)),
      rest,card_erase_of_mem mb',card_erase_of_mem ma,hcard]
  have legal : replace H a b V ∈ optimum :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨allowed,newsize⟩,allowed,hf,
      preserved hp hsep merged_small.2.1 V,safe_superset ne sub hs⟩
  refine ⟨paint a,ha,paint b,hb,diff,dis,?_⟩
  rw [un]
  exact ⟨hm,merged_inactive,V,he,hn,hl,legal⟩

end F.PH5Merge
end

/- PH5Critical -/
section
/-!
Four independent probes detect a necessary dimension constraint on every
stable completion. The first three base rows are bisected by the common
positive mass below. The fourth is the allowed erasure.
-/
namespace F.PH5Critical
open Finset
open scoped Classical

def label : Fin 4 → ℕ := ![77,125,135,27]
def word : Fin 4 → ℕ := ![0x388e621579b1dc687d48cbd50cde52950d6b67d7a833cf160adcf26079acfb0b67e1e6f9eefb52b53af0c142c1dd9e12ca0a8000034d7da00001113109d742ce0a4d8fadac83099861db6a909d1ab2c517b6b59dc142c19d499315b4624122b55f60adcef79dd800d7c0000200000a609f7d7a83ef71190612f966f7d48cc12b55e5295000006cfc3c771a1c473100000855e6c35ada5298b2607969afb4142c259414faf508256ac44c42a550758a1f82b73cdf3de62b68eecf0794a53145ee61876fa9198000033cf162e54ed9f87a7a9f4eba15ffca2cea4c7da95a9827df5ea1050b09dbee4771a1ea866d35f663eb6ce0a4e1579b0000064184c956fa0a1610d6b6ac50fb88e61f5ea137cf784311c12b561ad6d06991965053ed4ae22621315b4675262eec013f50f15d65a0bb9b1f5b676fb8c9375628bda7e1ce0000100000931143ff946705271a62b75b7553fe3e4ab7d3ae859861db3cf150ed20ffe5164cdcb4020e10c47294c57d7a834d7da64c3752a83b390c435ada0a160794f65899b4da7c21783310bfb5a3f263ffaa00000c6c0c6e3f4b0066557e0963f64aaffb46c861c0bc7000004086ace6432618777a6087f09041a644ae70952a83,0x39ff961383d1801b7db23bd8f89e90b70b7a57ce45b5ea9a093731f0a7a42b2383d666031efcb145bd4e418dd5e15bd24a688000036d662000010f52297c404ba27da2ec2cfe71942ad386879d66f6d07806fa5cc18dd5aaeeb2a88b67e1a2f13c609372f719b802cd40000200000b7a9c7d8e6bef68d9fce2fa63f7db23c0d3b1e90b700000707acc6006dcffcb0000084e0f42de964168f1f0a76dacc418dd6494d0f9c8b81a7643d48a8761f48564824dccc063e55116f0ade7a42db41e0250ab4fb6478000035ea9a2990ae0f599fdf74be201ff4ccd57757e58a2dea71f391704e33981e646006dec7c4db59868bb0cba27e1383d0000067f38c7978a0c6eb0b7a5a42b239ff95f39173018f84732c0d3b216f4b059c1925343f2c521ea452a88b6abbab216896466d14c859a2f6b45d8660798d329d683c02bb34e00001000008fb20bfe99a5d13f16884776ed5060763cbc52f880942ad35ea99395f8ffa666a70c362aa211ccb20b477ce45b6d662553ff43b0faaef742de9609c66924f75fcd9cbe18a10d110f6c660585dd8b6e00000cefc8710d3b2b211789cb5386ea32ffc5577dc18b9000004abbccba2ae50ab565e3e7e54fc16704eb36b45051,0x437e21f6b22f2078811ab4129be0b8cefa39980601452f91fb954efe606c01d440681d20930219193fe33fcffa0dfc2ed0e38000044bc7600000f901f732a7b9ce62318d116fb775a0e445616120eb19ab189372bfcffa2948aeb5bb8d02448c2f5fb95501aba7ff2040000202a8527fc6806014073ca2df6f02d7d811ab3f79be0b8cf00000880d03c81e21bf11000007dac8be8e65db236efe608978ebfcff9da1c700c027ef37be407db9e86d803a7ee553a4125d6b7706fe182e33c66ac5d68390235680000452f91edf17101a06ebbdb9953e0038114a45810c8c9ff1a01804ff3fe72fdc3c81e2094df12f1d8c63439ce61f6b22feabe8b7dbbba9edfe7fcfa3996c01d437e2201804e90497f2a33f79bdf4732fd28376871c08645f203eeb5bb8a522c7ae9654af8f6f8b71f924631a1cbf7117ec18cd58ca65460000100000788f1400701ce730f5320850d9378599dd4f6e654f75a0e452f9266de5001c08c0a8c54c5dfca8ced91b8060144bc75d51a6dcf4369468be8e65fe7fd3a1e690d66ba5461f59e0f9b6190618b0519200001169eb8748e46b1024a6e2d5a376d5a4bca17e17fa4feabe9b100399899d6838cca557faa43f4a0e9244cdcf43,0x45d375edc1ee8b23820a3c247c615096f57b58292049e0f9f7d72e15295ce68c7ab5da643d042a6a3197beb7021d7aedc0228000048ff7a00000f142968a4db4bbf25a2092e3246c3e14770fe2655d2eb659048ebeb7025127cd76c297c03d0aad5f7d7307e087fb24400002000014632f8292040f3aa59bc505507820a3bef56a15097000008f56bba2c8e2e9bb000007b707bd5ed5bedc6e152991fef3eb701b8045052407dead3c50a57aa96b9cd17d4bbb47371aed850ebd785425cbad95b0f85041478000049e0f9d9aa51ead76060634526e013712893e82153518cbe0a480fadc0683fcba2c8e123e323fde9688234bbf1edc1f00000966f1388f05f5b80f57b55ce68c5d3760a480d1cdc7c0fc3ef569eaf6afaaf96e011410a99e2852d76c29449f4d9d1a9a926ecd52660914b4411a0ff32bf16975b2d3a8120000100000705b8c026e1a5df8ea3d98818eafc0bdc4782d149b6c3e149e0fac2327009b89547049ae99f03f0df6e38292048ff79ac874bd54b568cebd5ed5f5b816c1399f60c34c535eec42f20f49e86ea343b6000012f2c78e497cd024a85cc8afb415d4c1bae16a38b7f00000b3131b4ad35b0f849d26881cb23eabe70fe64bd54b]
def coord (j : Fin 4) (x : ℕ) : ℤ :=
  (((word j >>> (21*x)) % 2^21 : ℕ) : ℤ) - 1048576
def mass (x : ℕ) : ℤ := if x = 56 then 165 else if x = 141 then 4 else 1
def vec (a : ℕ → ℤ) (x : ℕ) : ℝ := a x
def signed (i : ℕ) (a : ℕ → ℤ) : ℤ :=
  ((List.range 171).map fun x => if (code i).testBit x then -a x else a x).sum
def test (j : Fin 4) : Bool := (List.range 175).all fun i =>
  decide (i ∈ L) || (signed i (coord j) == if i = label j then 10884 else 0)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem probes : ∀ j : Fin 4, test j = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem table : Function.Injective label ∧ (∀ j, label j ∈ I \ L) ∧
    ∀ j, label j ≠ 27 → signed (label j) mass = 0 := by
  change (∀ ⦃i j⦄, label i = label j → i = j) ∧ _
  decide +kernel

theorem cast_signed (i : ℕ) (a : ℕ → ℤ) :
    lin (r i) (vec a) = (signed i a : ℝ) := by
  have h : signed i a = ∑ x ∈ D, if (code i).testBit x then -a x else a x := by
    rw [D,← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
    rfl
  rw [h,Int.cast_sum]
  apply sum_congr rfl
  intro x hx
  simp only [r,mem_filter,hx,true_and,vec]
  split <;> simp

theorem coordinate (j : Fin 4) {i : ℕ} (hi : i ∈ I \ L) :
    lin (r i) (vec (coord j)) = if i = label j then 10884 else 0 := by
  have p := List.all_eq_true.mp (probes j) i (List.mem_range.mpr (mem_range.mp (mem_sdiff.mp hi).1))
  have e := beq_iff_eq.mp ((Bool.or_eq_true_iff.mp p).resolve_left
    (fun h => (mem_sdiff.mp hi).2 (of_decide_eq_true h)))
  rw [cast_signed,e]
  split <;> norm_num

def combination (v : Fin 4 → ℝ) := fun x => ∑ j, v j * vec (coord j) x
def reading (C : Finset ℕ) (v : Fin 4 → ℝ) := ∑ j, v j * lin C (vec (coord j))

theorem combine (C : Finset ℕ) (v : Fin 4 → ℝ) :
    lin C (combination v) = reading C v := by
  unfold reading lin combination
  simp only [Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : x ∈ C <;> simp [h,Finset.sum_neg_distrib]

theorem isolate (v : Fin 4 → ℝ) (j : Fin 4) :
    lin (r (label j)) (combination v) = v j * 10884 := by
  rw [combine,reading]
  simp_rw [coordinate _ (table.2.1 j),table.1.eq_iff]
  simp

theorem scale_add (C : Finset ℕ) (x y : ℕ → ℝ) (s : ℝ) :
    lin C (fun i => s*x i + y i) = s*lin C x + lin C y := by
  unfold lin
  rw [Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> ring

theorem scale_sub (C : Finset ℕ) (x y : ℕ → ℝ) (s : ℝ) :
    lin C (fun i => s*x i - y i) = s*lin C x - lin C y := by
  unfold lin
  rw [Finset.mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split <;> ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem kernel_zero {H : Finset (Finset ℕ)} (hs : safe pos (B ∪ H))
    {v : Fin 4 → ℝ} (hv : ∀ C ∈ H, reading C v = 0) : v = 0 := by
  let d := combination v
  let c := vec mass
  let s := 1 + ∑ i ∈ D, |d i|
  have bound (x : ℕ) (hx : x ∈ D) : |d x| < s*c x := by
    have le : |d x| ≤ ∑ i ∈ D, |d i| :=
      single_le_sum (fun i _ => abs_nonneg (d i)) hx
    have large : |d x| < s := by unfold s; linarith
    have posS : 0 ≤ s := (abs_nonneg _).trans large.le
    have lower : 1 ≤ c x := by
      simp only [c,vec,mass]
      split_ifs <;> norm_num
    exact large.trans_le (le_mul_of_one_le_right posS lower)
  let x := fun i => s*c i + d i
  let y := fun i => s*c i - d i
  have px : pos x := by
    intro i hi
    have q := (abs_lt.mp (bound i hi)).1
    dsimp [x]
    linarith
  have py : pos y := fun i hi => sub_pos.mpr (abs_lt.mp (bound i hi)).2
  have erased : r 27 ∈ B ∪ H :=
    mem_union_left _ (mem_image.mpr ⟨27, by decide, rfl⟩)
  have equals : same ((B ∪ H).erase (r 27)) x y := by
    intro C hc
    obtain ⟨hne,hc⟩ := mem_erase.mp hc
    have zero : lin C d = 0 ∨ lin C c = 0 := by
      rcases mem_union.mp hc with h | h
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        by_cases j : ∃ j, i = label j
        · obtain ⟨j,rfl⟩ := j
          have neq : label j ≠ 27 := fun e => hne (congrArg r e)
          right
          rw [show c = vec mass from rfl,cast_signed,table.2.2 j neq,Int.cast_zero]
        left
        rw [show d = combination v from rfl,combine,reading]
        refine sum_eq_zero fun k _ => ?_
        rw [coordinate k hi,ite_eq_right (fun h => j ⟨k,h⟩),mul_zero]
      left
      exact (combine C v).trans (hv C h)
    dsimp only [x,y]
    rw [scale_add,scale_sub]
    rcases zero with z | z <;> rw [z] <;> ring
  have dz : ∀ i ∈ D, d i = 0 := by
    intro i hi
    have e := hs _ erased x y px py equals i hi
    dsimp only [x,y] at e
    linarith
  funext j
  have z : lin (r (label j)) (combination v) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    change (if i ∈ r (label j) then -d i else d i) = 0
    rw [dz i hi]
    simp
  rw [isolate] at z
  exact (mul_eq_zero.mp z).resolve_right (by norm_num)

end F.PH5Critical
end

/- PH5Anchor -/
section
/-!
An alternative exchange for double anchors. It keeps the row numbered 408.
This is essential for the exceptional gap requiring two distinct outside hits.
-/
namespace F.PH5Anchor
open Finset
open scoped Classical
open F.Separation F.Separation.GapSolve
open F.PH5Merge (Rows live act optimum exchanges safe_superset lin_paint sig
  joined_ok free_subset hit_checks)

def a44 := 1324982698297633575477972992
def a664 := 5580631482117388694466205833399157982756864
def a631 := 5575186299632655796264261944693752948850688
def a442 := 5445182484734223184642186338980511879168
def a443 := 5445182484734234064974562870643084230656
def a630 := 5575186299632655785383929568162090376499200
def a665 := 5580631482117388702928686570701562205704192
def a43 := 1316520217560331171255025664
def keep := 2722258935367507707706996929822889869312
def m := 5580631482117390019448904131032733460729856

def pair (a b : ℕ) :=
  a = a44 ∧ b = a664 ∨ a = a631 ∧ b = a442 ∨ a = a443 ∧ b = a630 ∨ a = a665 ∧ b = a43
def valid (v : ℕ) := v = a43 ∨ v = a44 ∨ v = a442 ∨ v = a443
def replace (H : Rows) (a b v : ℕ) :=
  insert (paint v) (insert (paint m) ((H.erase (paint a)).erase (paint b)))

def index (i : ℕ) := if i < 26 then i else if i = 29 then 174 else i+144
def wt (i : ℕ) : ℤ := if i = 21 then 6 else if i < 26 then 1 else -5
def relation : Bool := (List.range 171).all fun x =>
  5 * sig m x == ((List.range 30).map fun i => wt i * sig (code (index i)) x).sum

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem mask_equation : relation = true ∧ ∀ i ∈ range 30, index i ∈ I \ L := by
  decide +kernel

theorem merged_inactive : ¬live (paint m) := by
  rintro ⟨d,hd,hn⟩
  have h : (5:ℝ) * lin (paint m) d =
      ∑ i ∈ range 30, (wt i : ℝ) * lin (paint (code (index i))) d := by
    simp_rw [lin_paint]
    simp only [Finset.mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    have hx' : x ∈ List.range 171 := List.mem_range.mpr (mem_range.mp hx)
    have eq : 5 * sig m x = ∑ i ∈ range 30, wt i * sig (code (index i)) x := by
      rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
      exact beq_iff_eq.mp (List.all_eq_true.mp mask_equation.1 x hx')
    have e : (5:ℝ) * (sig m x : ℝ) =
        ∑ i ∈ range 30, (wt i : ℝ) * (sig (code (index i)) x : ℝ) := by
      exact_mod_cast eq
    rw [← mul_assoc,e,sum_mul]
    simp only [mul_assoc]
  have zero : (∑ i ∈ range 30, (wt i : ℝ) * lin (paint (code (index i))) d) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hiB : paint (code (index i)) ∈ B :=
      mem_image.mpr ⟨index i,mask_equation.2 i hi,rfl⟩
    rw [hd _ hiB,mul_zero]
  exact hn ((mul_eq_zero.mp (h.trans zero)).resolve_left (by norm_num))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem merged_small : small (paint m) := by
  have different : ∀ i ∈ range 175, m % 2^171 ≠ code i % 2^171 := by decide +kernel
  refine ⟨filter_subset _ _,?_,by decide +kernel⟩
  intro h
  obtain ⟨i,hi,e⟩ := mem_image.mp h
  exact different i (mem_sdiff.mp hi).1 (Twin.same e.symm)

def passes (a b : ℕ) := (List.range 784).all fun i =>
  let t := bad i
  !(checks a t || checks b t) || (checks m t || checks keep t ||
    (checks a43 t && checks a44 t && checks a442 t && checks a443 t))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem pair_data {a b : ℕ} (hp : pair a b) :
    paint a ≠ paint b ∧ Disjoint (paint a) (paint b) ∧
    paint a ∪ paint b = paint m ∧ paint keep ≠ paint a ∧
    paint keep ≠ paint b ∧ passes a b = true := by
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

theorem special : paint m ≠ paint keep ∧ hit (paint m) (12,46,92,118) ∧
    hit (paint keep) (12,46,92,118) := by
  rw [← hit_checks,← hit_checks]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem carry {a b v i : ℕ} (hp : pair a b) (hv : valid v) (hi : i ∈ range 784)
    (h : hit (paint a) (bad i) ∨ hit (paint b) (bad i)) :
    hit (paint m) (bad i) ∨ hit (paint keep) (bad i) ∨ hit (paint v) (bad i) := by
  have e := List.all_eq_true.mp (pair_data hp).2.2.2.2.2 i (List.mem_range.mpr (mem_range.mp hi))
  have good : (checks a (bad i) || checks b (bad i)) = true := by
    rw [Bool.or_eq_true,hit_checks,hit_checks]
    exact h
  simp only [good,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,hit_checks] at e
  rcases e with (h | h) | ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩
  · exact .inl h
  · exact .inr (.inl h)
  right
  right
  rcases hv with rfl | rfl | rfl | rfl
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem preserved {a b v : ℕ} (hp : pair a b) (hv : valid v) {H : Rows}
    (hk : paint keep ∈ H) (hs : sep (B ∪ H)) (he : replace H a b v ⊆ E) :
    sep (B ∪ replace H a b v) := by
  have k : paint keep ∈ replace H a b v := by
    obtain ⟨_,_,_,na,nb,_⟩ := pair_data hp
    exact mem_insert_of_mem (mem_insert_of_mem
      (mem_erase.mpr ⟨nb,mem_erase.mpr ⟨na,hk⟩⟩))
  have w : paint m ∈ replace H a b v := mem_insert_of_mem (mem_insert_self _ _)
  have q : paint v ∈ replace H a b v := mem_insert_self _ _
  have dis : Disjoint B (replace H a b v) :=
    disjoint_left.mpr fun _ hB hK => (mem_filter.mp (he hK)).2.1.2.1 hB
  refine sep_of_gaps dis ?_
  intro i hi
  split
  next e =>
    rw [e]
    exact one_lt_card.mpr ⟨_,mem_filter.mpr ⟨w,special.2.1⟩,
      _,mem_filter.mpr ⟨k,special.2.2⟩,special.1⟩
  next =>
    have ht : bad i ∈ gaps := by rw [gaps_eq]; exact mem_image_of_mem bad hi
    have old : ∃ C ∈ H, hit C (bad i) := by
      obtain ⟨test,low⟩ := mem_filter.mp ht
      have bound : 2 ≤ count (B ∪ H) (bad i) := by
        by_cases e : (bad i).1 = (bad i).2.2.1
        · exact hs.1 _ test e
        exact hs.2 _ test e
      by_contra no
      refine (not_le_of_gt low) (bound.trans (card_le_card ?_))
      intro C hc
      obtain ⟨cm,ch⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨(mem_union.mp cm).resolve_right (fun h => no ⟨C,h,ch⟩),ch⟩
    obtain ⟨C,cm,ch⟩ := old
    apply card_pos.mpr
    by_cases gone : hit (paint a) (bad i) ∨ hit (paint b) (bad i)
    · rcases carry hp hv hi gone with h | h | h
      · exact ⟨_,mem_filter.mpr ⟨w,h⟩⟩
      · exact ⟨_,mem_filter.mpr ⟨k,h⟩⟩
      · exact ⟨_,mem_filter.mpr ⟨q,h⟩⟩
    have na : C ≠ paint a := fun e => gone (.inl (e ▸ ch))
    have nb : C ≠ paint b := fun e => gone (.inr (e ▸ ch))
    exact ⟨C,mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem
      (mem_erase.mpr ⟨nb,mem_erase.mpr ⟨na,cm⟩⟩)),ch⟩⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem exchange {H : Rows} {a b v : ℕ} {M : Rows}
    (ho : H ∈ optimum) (hp : pair a b) (ha : paint a ∈ act H) (hb : paint b ∈ act H)
    (hk : paint keep ∈ H) (hv : valid v) (hm : paint m ∉ H)
    (he : paint v ∈ E) (hn : paint v ∉ H) (hl : live (paint v))
    (hf : free (B ∪ replace H a b v))
    (ne : M.Nonempty) (sub : M ⊆ B ∪ replace H a b v) (hs : safe pos M) :
    exchanges H := by
  obtain ⟨hsize,hall,_,hsep,_⟩ := mem_filter.mp ho
  have hcard := (mem_powersetCard.mp hsize).2
  obtain ⟨diff,dis,un,_⟩ := pair_data hp
  have ma := (mem_filter.mp ha).1
  have mb := (mem_filter.mp hb).1
  have okm : ok (paint m) := by
    rw [← un]
    exact joined_ok dis (mem_filter.mp (hall ma)).2.2.1 (mem_filter.mp (hall mb)).2.2.1
  have clean : free (insert (paint m) B) := by
    refine free_subset ?_ hf
    intro C hc
    rcases mem_insert.mp hc with rfl | h
    · exact mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _))
    exact mem_union_left _ h
  have em : paint m ∈ E :=
    mem_filter.mpr ⟨mem_powerset.mpr merged_small.1,merged_small,okm,clean⟩
  have shrinks : (H.erase (paint a)).erase (paint b) ⊆ H :=
    fun _ h => (mem_erase.mp (mem_erase.mp h).2).2
  have allowed : replace H a b v ⊆ E := by
    intro C hc
    rcases mem_insert.mp hc with rfl | h
    · exact he
    rcases mem_insert.mp h with rfl | k
    · exact em
    exact hall (shrinks k)
  have fresh : paint v ∉ insert (paint m) ((H.erase (paint a)).erase (paint b)) := by
    intro h
    rcases mem_insert.mp h with h | h
    · exact merged_inactive (h ▸ hl)
    exact hn (shrinks h)
  have mb' : paint b ∈ H.erase (paint a) := mem_erase.mpr ⟨Ne.symm diff,mb⟩
  have newsize : (replace H a b v).card = 15 := by
    rw [replace,card_insert_of_notMem fresh,card_insert_of_notMem (fun h => hm (shrinks h)),
      card_erase_of_mem mb',card_erase_of_mem ma,hcard]
  have legal : replace H a b v ∈ optimum :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨allowed,newsize⟩,allowed,hf,
      preserved hp hv hk hsep allowed,safe_superset ne sub hs⟩
  refine ⟨paint a,ha,paint b,hb,diff,dis,?_⟩
  rw [un]
  exact ⟨hm,merged_inactive,paint v,he,hn,hl,legal⟩

end F.PH5Anchor
end

/- PH5Dimension -/
section
/-!
For a stable completion, its nonzero probe rows must span a space of
dimension four. Each of the six possible anchor families also supplies
a nonempty zero-sum subsystem, forcing at least five such rows.
-/
namespace F.PH5Critical
open Finset
open scoped Classical
open F.PH5Merge (Rows)
open F.PH5Anchor (a43 a44 a442 a443 a630 a631 a664 a665)

noncomputable def measurement (J : Rows) : (Fin 4 → ℝ) →ₗ[ℝ] (↥J → ℝ) where
  toFun v C := reading C.val v
  map_add' x y := by
    funext C
    simp [reading,add_mul,sum_add_distrib]
  map_smul' a x := by
    funext C
    simp [reading,Finset.mul_sum,mul_assoc]

theorem four {J : Rows}
    (detect : ∀ v, (∀ C ∈ J, reading C v = 0) → v = 0) : 4 ≤ J.card := by
  have inj : Function.Injective (measurement J) := by
    intro x y e
    have dz : measurement J (x-y) = 0 := by rw [map_sub,e,sub_self]
    exact sub_eq_zero.mp (detect _ fun C hc => congrFun dz ⟨C,hc⟩)
  have b := LinearMap.finrank_le_finrank_of_injective inj
  simpa only [Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] using b

def moves (C : Finset ℕ) := ∃ j, lin C (vec (coord j)) ≠ 0
noncomputable def projected (H : Rows) := H.filter moves

theorem detection {H : Rows} (hs : safe pos (B ∪ H))
    {v} (hv : ∀ C ∈ projected H, reading C v = 0) : v = 0 := by
  refine kernel_zero hs fun C hc => ?_
  by_cases e : moves C
  · exact hv C (mem_filter.mpr ⟨hc,e⟩)
  refine sum_eq_zero fun j _ => ?_
  have z : lin C (vec (coord j)) = 0 := by
    by_contra h
    exact e ⟨j,h⟩
  exact mul_eq_zero_of_right _ z

theorem minimum {H : Rows} (hs : safe pos (B ∪ H)) :
    4 ≤ (projected H).card := four fun _ h => detection hs h

theorem five {H S : Rows} (hs : safe pos (B ∪ H)) (ne : S.Nonempty)
    (sub : S ⊆ projected H) (rel : ∀ j, ∑ C ∈ S, lin C (vec (coord j)) = 0) :
    5 ≤ (projected H).card := by
  obtain ⟨A,hA⟩ := ne
  have bound : 4 ≤ ((projected H).erase A).card := by
    apply four
    intro v hv
    refine detection hs fun C hc => ?_
    by_cases eq : C = A
    · subst C
      have total : ∑ U ∈ S, reading U v = 0 := by
        unfold reading
        rw [sum_comm]
        refine sum_eq_zero fun j _ => ?_
        rw [← Finset.mul_sum,rel j,mul_zero]
      rw [sum_eq_single_of_mem A hA] at total
      · exact total
      exact fun U hu na => hv U (mem_erase.mpr ⟨na,sub hu⟩)
    exact hv C (mem_erase.mpr ⟨eq,hc⟩)
  rw [card_erase_of_mem (sub hA)] at bound
  omega

def a441 := 5445182484732917544757002539471829204992
def a632 := 5575186299632657101904147128493261631524864
def double (a b : ℕ) := F.PH5Anchor.pair a b ∨ a = a441 ∧ b = a632
def probe (a : ℕ) (j : Fin 4) : ℤ :=
  ((List.range 171).map fun x => if a.testBit x then -coord j x else coord j x).sum

theorem lin_probe (a : ℕ) (j : Fin 4) :
    lin (paint a) (vec (coord j)) = (probe a j : ℝ) := by
  have h : probe a j = ∑ x ∈ D, if a.testBit x then -coord j x else coord j x := by
    rw [D,← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
    rfl
  rw [h,Int.cast_sum]
  apply sum_congr rfl
  intro x hx
  simp only [paint,mem_filter,hx,true_and,vec]
  split <;> simp

theorem moves_of {a : ℕ} (ha : probe a 0 ≠ 0) : moves (paint a) := by
  refine ⟨0,?_⟩
  rw [lin_probe]
  exact_mod_cast ha

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem double_data {a b : ℕ} (ha : double a b) :
    paint a ≠ paint b ∧ probe a 0 ≠ 0 ∧ probe b 0 ≠ 0 ∧ ∀ j, probe a j + probe b j = 0 := by
  rcases ha with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨rfl,rfl⟩ <;>
    decide +kernel

theorem double_forces_five {H : Rows} (hs : safe pos (B ∪ H))
    {a b} (ha : double a b) (ca : paint a ∈ H) (cb : paint b ∈ H) :
    5 ≤ (projected H).card := by
  obtain ⟨ne,nza,nzb,rel⟩ := double_data ha
  refine five (S := {paint a,paint b}) hs ⟨paint a,mem_insert_self _ _⟩ ?_ ?_
  · intro C hc
    rcases mem_insert.mp hc with rfl | hc
    · exact mem_filter.mpr ⟨ca,moves_of nza⟩
    rw [mem_singleton.mp hc]
    exact mem_filter.mpr ⟨cb,moves_of nzb⟩
  intro j
  rw [sum_pair ne,lin_probe,lin_probe,← Int.cast_add,rel j,Int.cast_zero]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem triple_data :
    paint a43 ∉ ({paint a441,paint a630} : Rows) ∧ paint a441 ≠ paint a630 ∧
    probe a43 0 ≠ 0 ∧ probe a441 0 ≠ 0 ∧ probe a630 0 ≠ 0 ∧
    ∀ j, probe a43 j + (probe a441 j + probe a630 j) = 0 := by decide +kernel

theorem triple_forces_five {H : Rows} (hs : safe pos (B ∪ H))
    (ca : paint a43 ∈ H) (cb : paint a441 ∈ H) (cc : paint a630 ∈ H) :
    5 ≤ (projected H).card := by
  obtain ⟨na,nb,va,vb,vc,rel⟩ := triple_data
  refine five (S := {paint a43,paint a441,paint a630}) hs
    ⟨paint a43,mem_insert_self _ _⟩ ?_ ?_
  · intro C hc
    simp only [mem_insert,mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨ca,moves_of va⟩
    · exact mem_filter.mpr ⟨cb,moves_of vb⟩
    · exact mem_filter.mpr ⟨cc,moves_of vc⟩
  intro j
  rw [sum_insert na,sum_pair nb,lin_probe,lin_probe,lin_probe,
    ← Int.cast_add,← Int.cast_add,rel j,Int.cast_zero]

end F.PH5Critical
end
