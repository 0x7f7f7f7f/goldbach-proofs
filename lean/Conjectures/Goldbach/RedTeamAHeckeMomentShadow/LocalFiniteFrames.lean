import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalShearComparison
-- SPDX-License-Identifier: Apache-2.0

section
/-! Arithmetic on finite words over a prime alphabet. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
noncomputable section

abbrev W (q n : ℕ) := ZMod (q^n)

variable {q : ℕ} [NeZero q] {L b M s k : ℕ}

@[simp] lemma card (q n : ℕ) [NeZero q] : Nat.card (W q n) = q^n :=
  (Nat.card_eq_fintype_card).trans (ZMod.card _)

def low (s : ℕ) (x : W q M) : W q s := (x.val : W q s)

def high (s b : ℕ) (x : W q M) : W q b := (↑(x.val / q^s) : W q b)

def red (h : s ≤ M) : W q M →+* W q s := ZMod.castHom (pow_dvd_pow q h) _

lemma red_apply (h : s ≤ M) (x : W q M) : red h x = low s x := by
  unfold low
  conv => lhs; rw [← ZMod.natCast_zmod_val x,map_natCast]

omit [NeZero q] in
@[simp] lemma low_val (s : ℕ) (x : W q M) : (low s x).val = x.val % q^s :=
  ZMod.val_natCast ..

@[simp] lemma low_low (h : s ≤ b) (x : W q M) : low s (low b x) = low s x := by
  rw [← red_apply h,low, map_natCast,low]

@[simp] lemma low_self (x : W q M) : low M x = x := ZMod.natCast_zmod_val _

lemma val_div_lt (x : W q M) (h : M ≤ s+b) : x.val / q^s < q^b := by
  rw [Nat.div_lt_iff_lt_mul (pow_pos (NeZero.pos q) _),mul_comm,← pow_add]
  exact (ZMod.val_lt x).trans_le (pow_le_pow_right₀ (NeZero.pos q) h)

lemma val_high (x : W q M) (h : M ≤ s+b) : (high s b x).val = x.val / q^s :=
  ZMod.val_natCast_of_lt (val_div_lt x h)

lemma low_add_high (x : W q M) (h : M ≤ s+b) :
    (low s x).val + q^s * (high s b x).val = x.val := by
  rw [low_val,val_high x h,Nat.mod_add_div]

lemma join (x : W q M) (h : M ≤ s+b) :
    (↑(low s x).val : W q M) + (q:W q M)^s * (high s b x).val = x := by
  rw [← Nat.cast_pow,← Nat.cast_mul,← Nat.cast_add,low_add_high x h,ZMod.natCast_zmod_val]

lemma red_val (h : s ≤ M) (x : W q M) : (red h x).val = x.val % q^s := by
  rw [red_apply,low_val]

lemma red_eq_zero (h : s ≤ M) (x : W q M) : red h x = 0 ↔ (q : W q M)^s ∣ x := by
  constructor
  · rw [red_apply,low,ZMod.natCast_eq_zero_iff]
    intro hx
    have := map_dvd (Nat.castRingHom (W q M)) hx
    simpa using this
  rintro ⟨y,rfl⟩
  rw [map_mul,map_pow,map_natCast,← Nat.cast_pow,ZMod.natCast_self,zero_mul]

lemma red_eq (h : s ≤ M) (x y : W q M) :
    red h x = red h y ↔ (q : W q M)^s ∣ x-y := by
  rw [← sub_eq_zero,← map_sub,red_eq_zero]

@[simp] lemma red_lift (h : s ≤ M) (x : W q s) :
    red h (x.val : W q M) = x := by rw [map_natCast,ZMod.natCast_zmod_val]

lemma lift_val (h : s ≤ M) (x : W q s) :
    (x.val : W q M).val = x.val :=
  ZMod.val_natCast_of_lt ((ZMod.val_lt x).trans_le (pow_le_pow_right₀ (NeZero.pos q) h))

def split (h : s+b = M) : W q M ≃ W q b × W q s :=
  Equiv.ofBijective (fun x => (high s b x,low s x)) (by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun x y he => ?_,?_⟩
    · apply ZMod.val_injective
      rw [← low_add_high x h.ge,← low_add_high y h.ge,
        (Prod.mk.inj he).1,(Prod.mk.inj he).2]
    simp [← pow_add,add_comm b s,h])

lemma high_add_mul (h : s+b ≤ M) (x y : W q M) :
    high s b (x+(q:W q M)^s*y) = high s b x + red (by omega : b ≤ M) y := by
  have hd : q^s*q^b ∣ q^M := by rw [← pow_add]; exact pow_dvd_pow _ h
  have e : x + (q:W q M)^s*y = ((x.val + q^s*y.val : ℕ) : W q M) := by
    push_cast; simp
  rw [e,high,high,red_apply,low,← Nat.cast_add,ZMod.val_natCast,ZMod.natCast_eq_natCast_iff,
    Nat.ModEq,← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hd,Nat.mod_mul_right_div_self,
    Nat.add_mul_div_left _ _ (pow_pos (NeZero.pos q) _)]

end
end HeckeResearch.Readings.Word
end

section
/-! Digits and initial digit congruences. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
noncomputable section

variable {q : ℕ} [NeZero q] {L b M s k : ℕ}

def digit (x : W q M) (j : ℕ) : Fin q := ⟨x.val / q^j % q,Nat.mod_lt _ (NeZero.pos q)⟩

lemma div_iff (h : s ≤ M) {x y : W q M} :
    (q:W q M)^s ∣ x-y ↔ x.val % q^s = y.val % q^s := by
  rw [← red_eq h,← (ZMod.val_injective _).eq_iff,red_val,red_val]

lemma digit_iff {x y : W q M} (h : s < M) (hd : (q:W q M)^s ∣ x-y) :
    digit x s = digit y s ↔ (q:W q M)^(s+1) ∣ x-y := by
  rw [div_iff h.le] at hd
  rw [Fin.ext_iff,div_iff h,pow_succ,Nat.mod_mul,Nat.mod_mul (x := y.val),hd,
    (add_right_inj),mul_right_inj' (pow_ne_zero s (NeZero.ne q))]
  rfl

lemma dvd_of_digits {x y : W q M} (hs : s ≤ M)
    (h : ∀ j < s, digit x j = digit y j) : (q:W q M)^s ∣ x-y := by
  induction s with
  | zero => simp
  | succ s ih =>
    exact (digit_iff hs (ih (by omega) (fun j hj => h j (by omega)))).mp (h s (by omega))

lemma eq_of_digit {x y : W q M} (h : ∀ j < M, digit x j = digit y j) : x = y := by
  have hd := (red_eq le_rfl x y).mpr (dvd_of_digits le_rfl h)
  simpa only [red_apply,low_self] using hd

lemma digit_high (x : W q M) (h : M ≤ s+b) (j : ℕ) :
    digit (high s b x) j = digit x (s+j) := by
  ext
  simp only [digit,val_high x h,Nat.div_div_eq_div_mul,pow_add]

lemma high_iff (x y : W q M) (h : s+b = M) :
    high s b x = high s b y ↔ ∀ j, s ≤ j → j < M → digit x j = digit y j := by
  constructor
  · intro e j hj _
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [← digit_high x h.ge,← digit_high y h.ge,e]
  intro e
  apply eq_of_digit
  intro j hj
  rw [digit_high x h.ge,digit_high y h.ge]
  exact e _ (by omega) (by omega)

def code (q M : ℕ) [NeZero q] : DigitCode (W q M) (Fin M) q :=
  Equiv.ofBijective (fun x j => digit x j.val) (by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun x y h => eq_of_digit fun j hj => congrFun h ⟨j,hj⟩,?_⟩
    simp)

end
end HeckeResearch.Readings.Word
end

section
/-!
Interleaved frames over ordinary residue rings.
Adapted from the community CurveBSD development and OpenAI math,
commit 0364b3e06d1c3b91010358658966a9ae79491f15.
-/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
noncomputable section

variable {q : ℕ} [NeZero q] {d L : ℕ}
abbrev Front (q:ℕ) (d L:ℕ):=Fin d → W q L
def tick (i:Fin d) (j:ℕ):=j*d+i.val
lemma tick_lt (i:Fin d) {j:ℕ} (hj:j<L):tick i j<L*d:=
 lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (by
  simpa [Nat.succ_mul] using Nat.mul_le_mul_right d (show j+1≤L from hj))
lemma tick_inj {i i':Fin d} {j j':ℕ} (h:tick i j=tick i' j'):
  i=i'∧j=j':=by
 rcases lt_trichotomy j j' with hj | rfl | hj
 · have:=tick_lt i hj; unfold tick at *; omega
 · unfold tick at *; omega
 · have:=tick_lt i' hj; unfold tick at *; omega
def PrefixEq (t:ℕ) (v w:Front q d L):Prop:=
 ∀ i j,j<L → tick i j<t → digit (v i) j=digit (w i) j
def Tri (f:Front q d L → Front q d L):Prop:=
 ∀ v w m,(∀ i,(q:W q L)^m∣v i-w i) →
  ∀ i,(q:W q L)^(m+1)∣(f v i-f w i)-(v i-w i)
lemma Tri.step {f:Front q d L → Front q d L} (hf:Tri f)
  {v w:Front q d L} (i:Fin d) {j t:ℕ} (hj:j<L) (ht:tick i j≤t)
  (h:PrefixEq t v w):
  digit (f v i) j=digit (f w i) j ↔ digit (v i) j=digit (w i) j:=by
 have hv (k:Fin d):(q:W q L)^j∣v k-w k:=
  dvd_of_digits hj.le (fun a ha => h _ _ (ha.trans hj) ((tick_lt k ha).trans_le (by
   unfold tick at ht; omega)))
 have hdiff:=hf v w j hv i
 have hv':=(dvd_sub_left (hv i)).mp ((pow_dvd_pow _ (Nat.le_succ _)).trans hdiff)
 rw [digit_iff hj hv',digit_iff hj (hv i)]
 exact ⟨fun h => (dvd_sub_right h).mp hdiff,fun h => (dvd_sub_left h).mp hdiff⟩
lemma Tri.same {f:Front q d L → Front q d L} (hf:Tri f) (t:ℕ) (v w:Front q d L):
  PrefixEq t (f v) (f w) ↔ PrefixEq t v w:=by
 induction t with
 | zero => simp [PrefixEq]
 | succ t ih =>
   constructor
   · intro h i j hj ht
     have h':PrefixEq t v w:=ih.mp (fun _ _ h₁ h₂ => h _ _ h₁ (by omega))
     exact (hf.step i hj (by omega) h').mp (h i j hj ht)
   · intro h i j hj ht
     exact (hf.step i hj ht.le h).mpr (h i j hj ht)
lemma Tri.injective {f:Front q d L → Front q d L} (hf:Tri f):Function.Injective f:=by
 intro v w h
 have hs:=(hf.same (L*d) v w).mp (by simp [PrefixEq,h])
 exact funext fun i => eq_of_digit (fun _ hj => hs _ _ hj (tick_lt i hj))
abbrev Slot (d L:ℕ) (τ:Type):=(Fin d×Fin L)⊕τ
variable {τ α:Type}
def time (s:τ → ℕ):Slot d L τ → ℕ:=
 Sum.elim (fun ij => tick ij.1 ij.2.val) (fun k => L*d+s k)
lemma time_front (s:τ → ℕ) (i:Fin d) (j:Fin L) (k:Slot d L τ)
  (h:time s (.inl (i,j))=time s k):k = .inl (i,j):=by
 rcases k with ⟨⟨i',j'⟩⟩ | ⟨k⟩
 · obtain ⟨rfl,hj⟩:=tick_inj (i:=i) (i':=i') (j:=j.val) (j':=j'.val) h
   rw [Fin.ext hj]
 · have:=tick_lt i j.isLt
   change tick i j.val=L*d+s k at h
   omega
structure Frame (q:ℕ) (α:Type) (d L:ℕ) (τ:Type) where
 front:α → Front q d L
 tail:α → τ → Fin q
 inj : ∀ a b,front a=front b → tail a=tail b → a=b
 card:Nat.card α=q^(d*L+Nat.card τ)
namespace Frame
variable (F:Frame q α d L τ)
def string (a:α):Slot d L τ → Fin q:=
 Sum.elim (fun ij => digit (F.front a ij.1) ij.2.val) (F.tail a)
variable [Fintype τ]
def code:Obs.DigitCode α (Slot d L τ) q:=
 Equiv.ofBijective (F.string) (by
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨fun a b h => F.inj a b ?_ ?_, ?_⟩
  · exact funext fun i => eq_of_digit (fun j hj => congrFun h (.inl (i,⟨j,hj⟩)))
  · exact funext fun k => congrFun h (.inr k)
  · simp [F.card,Slot])
lemma code_inl (a:α) (i:Fin d) (j:Fin L):
  F.code a (.inl (i,j))=digit (F.front a i) j.val:=rfl
lemma prefix_iff (s:τ → ℕ) (t:ℕ) (a b:α):
  (∀ i,time s i<t → F.code a i=F.code b i) ↔
   PrefixEq t (F.front a) (F.front b) ∧ ∀ k,L*d+s k<t → F.tail a k=F.tail b k:=by
 constructor
 · intro h
   exact ⟨fun i j hj => h (.inl (i,⟨j,hj⟩)),fun k => h (.inr k)⟩
 · rintro ⟨hf,ht⟩ (⟨⟨i,j⟩⟩|⟨k⟩)
   · exact hf i j.val j.isLt
   · exact ht k
lemma prefix_tri (F':Frame q α d L τ) {f:Front q d L → Front q d L} (hf:Tri f)
  (he : ∀ a,F'.front a=f (F.front a))
  (s:τ → ℕ) (hs:F'.tail=F.tail∨s=0)
  (t:ℕ) (a b:α):
  (∀ i,time s i<t → F'.code a i=F'.code b i) ↔
   ∀ i,time s i<t → F.code a i=F.code b i:=by
 rcases hs with hs | rfl
 · rw [prefix_iff,prefix_iff,he,he,hf.same,hs]
 by_cases ht:L*d<t
 · have h (i:Slot d L τ):time 0 i<t:=by
    rcases i with ⟨⟨i,j⟩⟩|⟨k⟩
    · exact (tick_lt i j.isLt).trans ht
    · simpa [time]
   simp [h, ← funext_iff]
 · rw [prefix_iff,prefix_iff]
   simp [he,hf.same,ht]
end Frame
def slots (m:ℕ) (i:Fin d):Finset (Slot d L τ):=
 (Finset.univ.filter (fun j:Fin L => m≤j.val)).map
  ⟨fun j => Sum.inl (i,j),by intro j k h; simpa using h⟩
lemma mem_slots {m:ℕ} {i:Fin d} {k:Slot d L τ}:
  k∈slots m i ↔ ∃ j:Fin L,m≤j.val∧Sum.inl (i,j)=k:=by simp [slots]; rfl
lemma card_slots (m:ℕ) (i:Fin d):
  (slots m i:Finset (Slot d L τ)).card=L-m:=by
 rw [slots,Finset.card_map, ← Nat.card_Ico m L]
 refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
 · intro j hj
   exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2,j.isLt⟩
 · exact fun _ _ _ _ => Fin.ext
 · intro n hn
   obtain ⟨hle,hlt⟩:=Finset.mem_Ico.mp hn
   exact ⟨⟨n,hlt⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hle⟩,rfl⟩
lemma disjoint_slots (m:ℕ):
  Pairwise (fun i j:Fin d =>
   Disjoint (slots m i:Finset (Slot d L τ)) (slots m j)):=by
 intro i j hij
 rw [Finset.disjoint_left]
 intro k hi hj
 obtain ⟨_,_,rfl⟩:=mem_slots.mp hi
 obtain ⟨_,_,he⟩:=mem_slots.mp hj
 exact hij (congrArg Prod.fst (Sum.inl.inj he.symm))
lemma time_slots (s:τ → ℕ) {m:ℕ} {i:Fin d} (j k:Slot d L τ)
  (h:time s j=time s k) (hj:j∈slots m i):k∈slots m i:=by
 obtain ⟨_,_,rfl⟩:=mem_slots.mp hj
 rwa [time_front _ _ _ _ h]
lemma Frame.slots_iff [Fintype τ] {m₀:ℕ} (hm:m₀≤L) (F:Frame q α d L τ) (i:Fin d) (a b:α):
  (∀ k∈slots m₀ i,F.code a k=F.code b k) ↔
   high m₀ (L-m₀) (F.front a i)=high m₀ (L-m₀) (F.front b i):=by
 rw [high_iff _ _ (Nat.add_sub_of_le hm)]
 constructor
 · intro h j hj hj'
   exact h _ (mem_slots.mpr ⟨⟨j,hj'⟩,hj,rfl⟩)
 · intro h k hk
   obtain ⟨j,hj,rfl⟩:=mem_slots.mp hk
   exact h _ hj j.isLt
lemma Frame.compl_slots_iff [Fintype τ] [DecidableEq τ]
  (F:Frame q α d L τ) (i:Fin d) (a b:α):
  (∀ k∈(slots 0 i)ᶜ,F.code a k=F.code b k) ↔
   (∀ j,j≠i → F.front a j=F.front b j)∧F.tail a=F.tail b:=by
 constructor
 · intro h
   constructor
   · intro j hj
     refine eq_of_digit (fun m hm => h (.inl (j,⟨m,hm⟩)) ?_)
     simp [mem_slots,Ne.symm hj]
   · exact funext fun k => h (.inr k) (by simp [mem_slots])
 · rintro ⟨hf,ht⟩ (⟨⟨j,m⟩⟩|⟨k⟩) hk
   · have hj:j≠i:=by
      rintro rfl
      exact (Finset.mem_compl.mp hk) (mem_slots.mpr ⟨m,Nat.zero_le _,rfl⟩)
     rw [F.code_inl,F.code_inl,hf j hj]
   · exact congrFun ht k

end
end HeckeResearch.Readings.Word
end

section
/-!
Coding observations along lines in a residue module.
Adapted from the community CurveBSD development and OpenAI math,
commit 0364b3e06d1c3b91010358658966a9ae79491f15.
-/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
noncomputable section

variable {q:ℕ} [NeZero q] {d L:ℕ} {α τ:Type}
def Lines (pos:α → Front q d L) (o:Obs α) (k:Front q d L):Prop:=
 ∀ a, ∃ (e:{b // o a b} ≃ W q L) (v:Front q d L),
  ∀ b:{b // o a b},pos b=v+e b•k
lemma Lines.axis (F:Frame q α d L τ) {o:Obs α} {k:Front q d L}
  (h:Lines F.front o k) (i:Fin d)
  (hk : ∀ j,(q:W q L)∣k j-(if j=i then 1 else 0)):
  ∃ g:Equiv.Perm (Front q d L),Tri g∧Lines (g.symm∘F.front) o (Pi.single i 1):=by
 let f (v:Front q d L):=v+v i•(k-Pi.single i 1)
 have hf:Tri f:=by
  intro v w m h j
  simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.single_apply]
  rw [add_sub_add_comm,add_sub_cancel_left, ← sub_mul,pow_succ]
  exact mul_dvd_mul (h i) (hk j)
 have hadd (v:Front q d L) (t:W q L):
   f (v+t•Pi.single i 1)=f v+t•k:=by
  simp only [f,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one, add_smul,smul_sub]

  abel
 let g:=Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf.injective)
 refine ⟨g,hf,fun a => ?_⟩
 obtain ⟨e,v,hv⟩:=h a
 refine ⟨e,g.symm v,fun b => g.injective ?_⟩
 change g (g.symm _)=f _
 rw [g.apply_symm_apply,hv,hadd,show f (g.symm v)=v from g.apply_symm_apply _]
omit [NeZero q] in
lemma Lines.on_axis {v:α → Front q d L} {o:Obs α} {i:Fin d}
  (h:Lines v o (Pi.single i 1)):
  (∀ a, ∃ b,o a b∧v b i=0) ∧
  ∀ a b,o a b → (v a i=v b i → a=b) ∧ ∀ j,j≠i → v a j=v b j:=by
 constructor
 · intro a
   obtain ⟨e,x,hx⟩:=h a
   refine ⟨_,(e.symm (-x i)).property, ?_⟩
   rw [hx]
   simp
 · intro a b hab
   obtain ⟨e,x,hx⟩:=h a
   rw [show v a=_ from hx ⟨a,o.refl _⟩,show v b=_ from hx ⟨b,hab⟩]
   constructor
   · intro he
     simp only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,
      mul_one,add_right_inj] at he
     exact congrArg Subtype.val (e.injective he)
   · intro j hj
     simp [hj]
lemma Lines.encoded [Fintype τ] [DecidableEq τ]
  (F:Frame q α d L τ) {o:Obs α} {k:Front q d L}
  (h:Lines F.front o k) (i:Fin d)
  (hk : ∀ j,(q:W q L)∣k j-(if j=i then 1 else 0)):
  Obs.DigitEncoded (F.code ) (time 0) o (slots 0 i)ᶜ:=by
 obtain ⟨g,hg,hl⟩:=h.axis F i hk
 let v:=g.symm∘F.front
 have hl':Lines v o (Pi.single i 1):=hl
 obtain ⟨hz,hu⟩:=hl'.on_axis
 choose r hr hr0 using hz
 have he (a b:α):o a b ↔
   (∀ j,j≠i → v a j=v b j)∧F.tail (r a)=F.tail (r b):=by
  constructor
  · intro hab
    have eq:r a=r b:=
     (hu _ _ (o.trans (o.symm (hr a)) (o.trans hab (hr b)))).1 (by rw [hr0,hr0])
    exact ⟨(hu a b hab).2,congrArg F.tail eq⟩
  · rintro ⟨hv,ht⟩
    have eq:r a=r b:=by
     refine F.inj _ _ (g.symm.injective ?_) ht
     change v _=v _
     funext j
     by_cases hj:j=i
     · rw [hj,hr0,hr0]
     · rw [← (hu _ _ (hr a)).2 j hj, ← (hu _ _ (hr b)).2 j hj,hv j hj]
    exact o.trans (hr a) (by rw [eq]; exact o.symm (hr b))
 let F':Frame q α d L τ:={
  front:=v
  tail:=F.tail∘r
  inj a b hv ht:=
   (hu _ _ ((he a b).mpr ⟨fun _ _ => congrFun hv _,ht⟩)).1 (congrFun hv _)
  card:=F.card
 }
 refine ⟨?_,F'.code ,fun a b => (he a b).trans (F'.compl_slots_iff i a b).symm,
  fun t a b => (F'.prefix_tri F hg (fun a => (g.apply_symm_apply _).symm)
   0 (.inr rfl) t a b).symm⟩
 intro j k heq
 rw [Finset.mem_compl,Finset.mem_compl]
 exact mt (time_slots _ _ _ heq.symm)
lemma frame_of_translations [Finite α] (pos:α → Front q d L)
  (h : ∀ v, ∃ e:Equiv.Perm α, ∀ a,pos (e a)=pos a+v)
  {m:ℕ} (hc:Nat.card α=q^(d*L+m)):
  ∃ F:Frame q α d L (Fin m),F.front=pos:=by
 choose e he using h
 let out:α ≃ Front q d L×{a // pos a=0}:=
  (Equiv.sigmaFiberEquiv pos).symm.trans <|
   (Equiv.sigmaCongrRight (fun v => (e (-v)).subtypeEquiv
    (q:=fun a => pos a=0) (fun a => by
     rw [he, ← sub_eq_add_neg,sub_eq_zero]))).trans (Equiv.sigmaEquivProd _ _)
 have hb:Nat.card {a // pos a=0}=Nat.card (Fin m → Fin q):=by
  rw [Nat.card_congr out,Nat.card_prod,pow_add] at hc
  have hd:Nat.card (Front q d L)=q^(d*L):=by
   rw [Nat.card_fun,card,Nat.card_fin,pow_mul']
  rw [hd] at hc
  simpa [Nat.card_fun] using (Nat.eq_of_mul_eq_mul_left (pow_pos (NeZero.pos q) _) hc)
 obtain ⟨z⟩:=Finite.card_eq.mp hb
 exact ⟨{
  front:=pos
  tail a:=z (out a).2
  inj _ _ hv ht:=out.injective (Prod.ext hv (z.injective ht))
  card:=by simpa
 },rfl⟩

end
end HeckeResearch.Readings.Word
end

section
/-! Extending active digit codes by unobserved digits at the final time. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
noncomputable section

open Finset
variable {q : ℕ} [NeZero q] {d L s m : ℕ} {α β : Type} {τ : Type} [Fintype τ]

abbrev Index (d L s : ℕ) (τ : Type) := Slot d L τ ⊕ Fin s

def append (e : α ≃ β × W q s) {ι : Type} (c : DigitCode β ι q) :
    DigitCode α (ι ⊕ Fin s) q :=
  e.trans ((c.prodCongr (code q s)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm)

lemma append_eq {ι : Type} (e : α ≃ β × W q s) (c : DigitCode β ι q) (U : Finset ι) :
    (ofCode c U).fst.comap e = ofCode (append e c) (U.map Function.Embedding.inl) := by
  apply Obs.ext
  funext a b
  apply propext
  rw [comap_rel,fst_rel,ofCode_rel,ofCode_rel,Finset.forall_mem_map]
  rfl

def last : Index d L s τ → ℕ :=
  Sum.elim (time 0) (fun _ => L*d)

omit [Fintype τ] in
lemma last_prefix (e : α ≃ β × W q s) (c : DigitCode β (Slot d L τ) q)
    (t : ℕ) (ht : t ≤ L*d) (a b : α) :
    (∀ i, last i < t → append e c a i = append e c b i) ↔
      ∀ i, time 0 i < t → c (e a).1 i = c (e b).1 i := by
  refine ⟨fun h i => h (.inl i),?_⟩
  rintro h (i | i)
  · exact h i
  intro hi
  exact (ht.not_gt hi).elim

lemma append_same (F : Frame q β d L τ) (e f : α ≃ β × W q s)
    (h : ∀ a, F.front (f a).1 = F.front (e a).1)
    {c : DigitCode β (Slot d L τ) q} (hc : Same F.code c (time 0)) :
    Same (append e F.code) (append f c) last := by
  intro t a b
  by_cases ht : t ≤ L*d
  · rw [last_prefix f c t ht,last_prefix e F.code t ht,hc,F.prefix_iff,F.prefix_iff,h,h]
    simp [ht.not_gt]
  have he (i : Index d L s τ) : last i < t := by
    rcases i with (⟨⟨i,j⟩⟩|k)|k
    · exact (tick_lt i j.isLt).trans (not_le.mp ht)
    · simpa [last,time] using not_le.mp ht
    exact not_le.mp ht
  simp [he,← funext_iff]

def core (d L : ℕ) (τ : Type) [Fintype τ] : Finset (Slot d L τ) :=
  univ.map Function.Embedding.inl

lemma slots_sub (i : Fin d) : (slots 0 i : Finset (Slot d L τ)) ⊆ core d L τ := by
  intro j hj
  obtain ⟨u,_,rfl⟩ := mem_slots.mp hj
  simp [core]

lemma last_whole (i : Fin d) : Whole (last (s := s))
    ((core d L τ).map Function.Embedding.inl \ (slots 0 i).map Function.Embedding.inl) := by
  intro a b h ha
  have he : b = a := by
    obtain ⟨u,hu,rfl⟩ := mem_map.mp (mem_sdiff.mp ha).1
    obtain ⟨⟨j,k⟩,_,rfl⟩ := mem_map.mp hu
    rcases b with b | b
    · exact congrArg Sum.inl (time_front _ _ _ _ h)
    exact ((tick_lt j k.isLt).ne h).elim
  rwa [he]

lemma output_set [DecidableEq τ] (i : Fin d) :
    ((core d L τ).map (Function.Embedding.inl (β := Fin s)) \
      (slots 0 i).map Function.Embedding.inl) ∪
      (core d L τ)ᶜ.map Function.Embedding.inl =
    ((slots 0 i : Finset (Slot d L τ))ᶜ.map Function.Embedding.inl) := by
  rw [← Finset.map_sdiff,← Finset.map_union]
  congr 1
  ext j
  have h := @slots_sub d L τ _ i
  simp only [mem_union,mem_sdiff,mem_compl]
  exact ⟨fun e => e.elim And.right (fun k w => k (h w)),fun e =>
    or_iff_not_imp_right.mpr fun k => ⟨not_not.mp k,e⟩⟩

theorem finish_of_lines {r T : ℕ} {Y : Type} [Finite β]
    (p : β → Front q (r+1) L)
    (e : α ≃ β × W q s) (f : Fin (r+1) × Y → α ≃ β × W q s)
    (k : Fin (r+1) × Y → Front q (r+1) L)
    (o : Fin (r+1) × Y → Obs β)
    (ht : ∀ v, ∃ e : Equiv.Perm β, ∀ a, p (e a) = p a + v)
    (hc : Nat.card β = q^T) (hle : (r+1)*L ≤ T)
    (hf : ∀ y a, p (f y a).1 = p (e a).1)
    (hl : ∀ y, Lines p (o y) (k y))
    (hk : ∀ y j, (q:W q L) ∣ k y j - (if j=y.1 then 1 else 0)) :
    Nonempty (Trial.Finish q T L fun y => (o y).fst.comap (f y)) := by
  let m := T - (r+1)*L
  obtain ⟨F,he⟩ := frame_of_translations p ht (m := m) (by rw [hc,Nat.add_sub_of_le hle])
  have H y : DigitEncoded F.code (time 0) (o y) (slots 0 y.1)ᶜ :=
    Lines.encoded F (by rw [he];exact hl y) _ (hk y)
  choose c ho hp using fun y => (H y).exists_eq_ofCode
  let U := core (r+1) L (Fin m)
  refine ⟨{
    ι := Index (r+1) L s (Fin m)
    base := append e F.code
    time := last
    c := U.map Function.Embedding.inl
    t := fun i => (slots 0 i).map Function.Embedding.inl
    extra := Uᶜ.map Function.Embedding.inl
    code := fun y => append (f y) (c y)
    sub := fun i => map_subset_map.mpr (slots_sub i)
    sz := fun i => by rw [card_map,card_slots,tsub_zero]
    dis := fun i j h => (disjoint_map _).mpr (disjoint_slots _ h)
    separate := (disjoint_map _).mpr disjoint_compl_left
    length := ?_
    same := fun y => append_same F e (f y) (by rw [he];exact hf y) (hp y)
    groups := fun i => by convert! last_whole (τ := Fin m) (L := L) (s := s) i using 3
    output := ?_
  }⟩
  · rw [card_map,card_map,card_add_card_compl]
    simpa [Slot] using Nat.add_sub_of_le hle
  intro y
  rw [ho,append_eq]
  congr 1
  ext a
  rcases a with ((⟨i,l⟩|t)|j) <;> simp [U,core,mem_slots]

end
end HeckeResearch.Readings.Word
end

section
/-! Deleting a block in one source direction and parameterizing the fibers explicitly. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
noncomputable section

variable {q : ℕ} [NeZero q] {r M b H s : ℕ}

abbrev Canvas (q r M : ℕ) := Front q r M × W q M
abbrev Page (q r M H : ℕ) := Canvas q r M × W q H
abbrev Sheet (q r M : ℕ) := Page q r M M

def count (r M H : ℕ) := (r+1)*M+H

lemma card_canvas : Nat.card (Canvas q r M) = q^((r+1)*M) := by
  rw [Canvas,Front,Nat.card_prod,Nat.card_fun,card,Nat.card_fin,
    (add_mul),one_mul,pow_add,pow_mul']

@[simp] lemma card_page : Nat.card (Page q r M H) = q^(count r M H) := by
  rw [Page,Nat.card_prod,card_canvas,card,count,pow_add]

structure Panel (q r M b : ℕ) where
  col : Front q r M
  row : Front q r M
  retraction : row ⬝ᵥ col = 1
  fit : b ≤ M

namespace Panel
variable (P : Panel q r M b)

def index (v : Front q r M) : W q b := red P.fit (P.row ⬝ᵥ v)

def coeff (v : Front q r M) : W q M := ((P.index v).val : W q M)

def offset (v : Front q r M) := v - P.coeff v • P.col

omit [NeZero q] in
lemma bind (v : Front q r M) : P.offset v + P.coeff v • P.col = v := sub_add_cancel ..

lemma shift (v : Front q r M) (x : W q b) :
    P.index (P.offset v + (x.val:W q M) • P.col) = x := by
  unfold index offset coeff
  rw [dotProduct_add,dotProduct_sub,dotProduct_smul,dotProduct_smul,P.retraction,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one,map_add,map_sub,red_lift,red_lift]
  simp [index]

lemma shifted (v : Front q r M) (x : W q b) :
    P.offset (P.offset v + (x.val:W q M) • P.col) = P.offset v := by
  rw [offset,coeff,shift,add_sub_cancel_right]

def save (u : W q M) (a : Page q r M H) : Page q r M H :=
  ((P.offset a.1.1,a.1.2 - P.coeff a.1.1*u),a.2)

def restore (u : W q M) (a : Page q r M H) (x : W q b) : Page q r M H :=
  (a.1 + (x.val:W q M) • (P.col,u), a.2)

omit [NeZero q] in
lemma restored (u : W q M) (a : Page q r M H) :
    P.restore u (P.save u a) (P.index a.1.1) = a := by
  exact Prod.ext (Prod.ext (P.bind _) (sub_add_cancel ..)) rfl

lemma restore_index (u : W q M) (a : Page q r M H) (x : W q b) :
    P.index (P.restore u (P.save u a) x).1.1 = x := P.shift _ _

lemma resave (u : W q M) (a : Page q r M H) (x : W q b) :
    P.save u (P.restore u (P.save u a) x) = P.save u a := by
  refine Prod.ext (Prod.ext (P.shifted _ _) ?_) rfl
  change a.1.2 - _ + (x.val:W q M) * u - P.coeff (P.restore u (P.save u a) x).1.1 * u =
    a.1.2 - P.coeff a.1.1 * u
  unfold coeff;rw [restore_index,add_sub_cancel_right]

def fiber (u : W q M) (a : Page q r M H) :
    {x // P.save u a = P.save u x} ≃ W q b where
  toFun x := P.index x.val.1.1
  invFun x := ⟨P.restore u (P.save u a) x,(P.resave u a x).symm⟩
  left_inv x := Subtype.ext (by change P.restore u (P.save u a) (P.index x.val.1.1) = x.val; exact (congrArg (fun w => P.restore u w (P.index x.val.1.1)) x.property).trans (P.restored u x.val))
  right_inv x := P.restore_index u a x

def file (u : W q M) (H : ℕ) : Obs (Page q r M H) :=
  ofFun (P.save u) (q^b) (fun a => (Nat.card_congr (P.fiber u a)).trans (card q b))

lemma file_rel (u : W q M) (a z : Page q r M H) :
    P.file u H a z ↔ P.save u a = P.save u z := Iff.rfl

lemma file_digits (u : W q M) (H : ℕ) : (P.file u H).Digits q (count r M H - b) := by
  apply digits_ofFun
  have h : b ≤ count r M H := P.fit.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
    (Nat.le_add_right _ _))
  rw [card_page,← pow_add,Nat.add_sub_of_le h]

end Panel

end
end HeckeResearch.Readings.Word
end

section
/-! Shifting the last word by a linear reading and erasing the low digits. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
noncomputable section

variable {q : ℕ} [NeZero q] {r M b H s : ℕ}

def slice (hs : s+H = M) : Sheet q r M ≃ Page q r M H × W q s :=
  ((Equiv.refl (Canvas q r M)).prodCongr (split hs)).trans (Equiv.prodAssoc _ _ _).symm

def slide (f : Front q r M → W q M) : Equiv.Perm (Sheet q r M) :=
  Equiv.prodCongrRight fun a => Equiv.addRight (f a.1)

omit [NeZero q] in
lemma slide_eval (f : Front q r M → W q M) (a : Sheet q r M) :
    slide f a = (a.1,a.2+f a.1.1) := rfl

namespace Panel

variable (P : Panel q r M b) (hs : s+H = M)
  (L : Front q r M) (J : ℤ)

def bias (v : Front q r M) : W q M := L ⬝ᵥ P.offset v - J*P.coeff v

def view (hs : s+H = M) (L : Front q r M) (J : ℤ) : Sheet q r M ≃ Page q r M H × W q s :=
  (slide (P.bias L J)).trans (slice hs)

def observe (hs : s+H = M) (L : Front q r M) (J : ℤ) (u : W q M) : Obs (Sheet q r M) :=
  (P.file u H).fst.comap (P.view hs L J)

lemma view_base (x : Sheet q r M) : (P.view hs L J x).1.1 = x.1 := rfl

lemma obs_digits (u : W q M) : (P.observe hs L J u).Digits q (count r M H - b) :=
  ((P.file_digits u H).fst).comap _

def signal (x : Sheet q r M) := high s H (x.2 + P.bias L J x.1.1)

lemma obs_rel (u : W q M) (x y : Sheet q r M) :
    P.observe hs L J u x y ↔
    P.offset x.1.1 = P.offset y.1.1 ∧
    x.1.2 - P.coeff x.1.1*u = y.1.2 - P.coeff y.1.1*u ∧
    P.signal (H := H) (s := s) L J x = P.signal (H := H) (s := s) L J y := by
  rw [observe,comap_rel,fst_rel,file_rel,save,save,Prod.mk.injEq,Prod.mk.injEq,and_assoc]
  rfl

lemma obs_zero (x y : Sheet q r M) :
    P.observe hs L J 0 x y ↔
    P.offset x.1.1 = P.offset y.1.1 ∧ x.1.2 = y.1.2 ∧
    P.signal (H := H) (s := s) L J x = P.signal (H := H) (s := s) L J y := by
  simp only [obs_rel,mul_zero,sub_zero]

omit [NeZero q] in
lemma change_bias (R : Front q r M) (c : ℤ) (hc : (c:W q M) = R ⬝ᵥ P.col)
    (v : Front q r M) :
    P.bias (L + -R) (J+c) v = P.bias L J v + (-(R ⬝ᵥ v)) := by
  have h : R ⬝ᵥ P.offset v + P.coeff v * (R ⬝ᵥ P.col) = R ⬝ᵥ v := by
    rw [← smul_eq_mul,← dotProduct_smul,← dotProduct_add,P.bind]
  unfold bias
  rw [add_dotProduct,neg_dotProduct,Int.cast_add,hc,← h]
  ring

lemma period (R : Front q r M) (c : ℤ) (hc : (c:W q M) = R ⬝ᵥ P.col) :
    P.observe hs (L + -R) (J+c) 0 =
      (P.observe hs L J 0).comap (slide fun v => -(R ⬝ᵥ v)) := by
  apply Obs.ext
  funext x y
  apply propext
  rw [comap_rel,obs_zero,obs_zero,slide_eval,slide_eval]
  simp only [signal,P.change_bias L J R c hc,← add_assoc,add_right_comm]

end Panel

end
end HeckeResearch.Readings.Word
end

section
/-! The augmented decoder and the final digit certificate. -/

open CurveBSD CurveBSD.BSD CurveBSD.BSD.P7
open P2 SharedCat P7.Energy Obs MeasureTheory
namespace HeckeResearch.Readings.Word
open scoped Classical Topology BigOperators
noncomputable section

variable {q : ℕ} [NeZero q] {r M b H s : ℕ}
variable {Y : Type} {P : Fin (r+1) × Y → Panel q r M b} {u : Fin (r+1) × Y → W q M}
  {D : ℕ}

structure Reader (P : Fin (r+1) × Y → Panel q r M b) (u : Fin (r+1) × Y → W q M)
    (D : ℕ) where
  A : Canvas q r M →ₗ[W q M] Front q (r+1) M
  k : Fin (r+1) × Y → Front q (r+1) M
  fit : D + b ≤ M
  covers : ∀ i, ∃ x, A x = Pi.single i ((q:W q M)^D)
  aug : ∀ y, A ((P y).col,u y) = (q:W q M)^D • k y
  parity : ∀ y j, (q:W q M) ∣ k y j - (if j=y.1 then 1 else 0)

namespace Reader
variable (R : Reader P u D)

def pos (a : Page q r M H) : Front q (r+1) b := fun i => high D b (R.A a.1 i)

lemma translate (v : Front q (r+1) b) :
    ∃ e : Equiv.Perm (Page q r M H), ∀ a, R.pos (e a) = R.pos a + v := by
  have fit := R.fit
  let w (j) := ((v j).val : W q M)
  choose x hx using R.covers
  let t := ∑ j, w j • x j
  have ht (i) : R.A t i = (q:W q M)^D * w i := by
    unfold t
    rw [map_sum,Finset.sum_apply]
    simp [hx,Pi.single_apply,mul_comm]
  refine ⟨Equiv.addRight (t,0),fun a => funext fun i => ?_⟩
  change high D b (R.A (a.1 + t) i) = high D b (R.A a.1 i) + v i
  rw [map_add,Pi.add_apply,ht,high_add_mul R.fit,show red (by omega : b ≤ M) (w i) = v i from
    red_lift _ _]

def dir (y : Fin (r+1) × Y) : Front q (r+1) b :=
  red (P y).fit ∘ R.k y

omit [NeZero q] in
lemma dir_parity (y j) : (q:W q b) ∣ R.dir y j - (if j=y.1 then 1 else 0) := by
  have h := map_dvd (red (P y).fit) (R.parity y j)
  simpa [dir,apply_ite] using h

lemma restored (y) (a : Page q r M H) (m : W q b) :
    R.pos ((P y).restore (u y) a m) = R.pos a + m • R.dir y := by
  funext i
  change high D b (R.A (a.1 + (m.val:W q M) • ((P y).col,u y)) i) = _
  rw [map_add,map_smul,R.aug,smul_comm,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    high_add_mul R.fit,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,map_mul,red_lift]
  rfl

lemma lines (y) : Lines (R.pos (H := H)) ((P y).file (u y) H) (R.dir y) := by
  intro a
  refine ⟨(P y).fiber (u y) a, R.pos ((P y).save (u y) a),?_⟩
  rintro ⟨x,hx⟩
  change (P y).save (u y) a = (P y).save (u y) x at hx
  change R.pos x = _ + (P y).index x.1.1 • _
  rw [← R.restored,hx,Panel.restored]

include R in
theorem finish (hs : s+H=M) (L : Fin (r+1) × Y → Front q r M)
    (J : Fin (r+1) × Y → ℤ) :
    Nonempty (Trial.Finish q (count r M H) b
      fun y => (P y).observe hs (L y) (J y) (u y)) := by
  have h := R.fit
  refine finish_of_lines (R.pos (H := H)) (slice hs)
    (fun y => (P y).view hs (L y) (J y)) R.dir
    (fun y => (P y).file (u y) H) R.translate card_page ?_ (fun _ _ => rfl)
    R.lines R.dir_parity
  exact (Nat.mul_le_mul_left _ (by omega : b ≤ M)).trans (Nat.le_add_right _ _)

end Reader

end
end HeckeResearch.Readings.Word
end
