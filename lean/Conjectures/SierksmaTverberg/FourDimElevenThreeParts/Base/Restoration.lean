import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Base.Inventory
import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Base.Recovery
import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Lift.Equations
import Conjectures.SierksmaTverberg.FourDimElevenThreeParts.Geometry.NineBridge

section
open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven

open ElevenGeom.Packed

variable {C D E I J T : Type} {m n : ℕ}
variable {x : View m} {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ}
    {u : Fin m → K} {v : Fin n → K}

def Affine (U : C → I → K) (V : D → J → K) :=
  ∃ (f : D ≃ C) (r : J ≃ I), ∀ j, ∃ a b : K, a ≠ 0 ∧ ∀ i, U (f j) (r i) = a * V j i + b

def OnList (L : ℕ) (U : C → I → K) := ∃ k < Inventory.count L,
  Affine U (Inventory.raw L (Inventory.fetch L k))

theorem Affine.trans {U : C → I → K} {V : D → J → K} {W : E → T → K}
    (h : Affine U V) (a : Affine V W) : Affine U W := by
  obtain ⟨f,r,h⟩ := h
  obtain ⟨g,p,a⟩ := a
  refine ⟨g.trans f,p.trans r,fun j => ?_⟩
  obtain ⟨c,d,hc,he⟩ := h (g j)
  obtain ⟨a,b,ha,hf⟩ := a j
  refine ⟨c*a,c*b+d,mul_ne_zero hc ha,fun i => ?_⟩
  rw [Equiv.trans_apply, Equiv.trans_apply, he, hf]
  ring

theorem Affine.symm {U : C → I → K} {V : D → J → K} (h : Affine U V) : Affine V U := by
  obtain ⟨f,r,h⟩ := h
  refine ⟨f.symm,r.symm,fun j => ?_⟩
  obtain ⟨a,b,ha,he⟩ := h (f.symm j)
  refine ⟨a⁻¹,-(a⁻¹*b),inv_ne_zero ha,fun i => ?_⟩
  specialize he (r.symm i)
  rw [f.apply_symm_apply,r.apply_symm_apply] at he
  rw [he,mul_add,inv_mul_cancel_left₀ ha,add_neg_cancel_right]

lemma Affine.onList {U : C → I → K} {V : D → J → K} {L : ℕ} (h : Affine U V)
    (hv : OnList L V) : OnList L U := by
  obtain ⟨k,hk,hv⟩ := hv
  exact ⟨k,hk,h.trans hv⟩

lemma Affine.cap [Fintype I] [Fintype J] {U : C → I → K} {V : D → J → K}
    (h : Affine U V) (hu : boundedColors U) : boundedColors V := by
  obtain ⟨f,r,h⟩ := h
  intro j c
  obtain ⟨a,b,_,he⟩ := h j
  refine le_trans (card_le_card_of_injOn r ?_ r.injective.injOn) (hu (f j) (a*c+b))
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,by rw [he, (mem_filter.mp hi).2]⟩

def Wide [Fintype C] (m : ℕ) (U : C → I → K) : Prop :=
  ∀ i k, i ≠ k → m ≤ gap U i k

lemma Affine.wide [Fintype I] [Fintype J] [Fintype C] [Fintype D] {U : C → I → K} {V : D → J → K}
    (h : Affine U V) (hu : Wide m U) : Wide m V := by
  obtain ⟨f,r,h⟩ := h
  intro i k hne
  refine (hu _ _ (r.injective.ne hne)).trans_eq ?_
  rw [gap_sum, gap_sum, ← Equiv.sum_comp f]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨a,b,ha,e⟩ := h j
  simp [e,ha]

abbrev NineRow := Option (Option Index)

def vec9 (d a b : K) (q : Color) : NineRow → K
  | none => 0
  | some none => -d
  | some (some i) => d + a * (q i+b)

def joined9 (x : View m) (y : View n) (s : Fin m → ℤ) (u : Fin m → K) (v : Fin n → K) :
    Fin m ⊕ Fin n → NineRow → K :=
  Sum.elim (fun j => vec9 1 (s j : K) (u j) (x j)) (fun j => vec9 0 1 (v j) (y j))

structure Further (x : View m) (y : View n) (s : Fin m → ℤ) (_t : Fin n → ℤ)
    (u : Fin m → K) (v : Fin n → K) : Prop where
  cap : boundedColors (joined9 x y s u v)
  distance : Wide m (joined9 x y s u v)
  missing : ¬ OnList (m+n) (joined9 x y s u v)

lemma Further.of_affine {x' : View m} {y' : View n} {s' : Fin m → ℤ} {t' : Fin n → ℤ}
    {u' : Fin m → K} {v' : Fin n → K} (h : Further x y s t u v)
    (ha : Affine (joined9 x y s u v) (joined9 x' y' s' u' v')) :
    Further x' y' s' t' u' v' :=
  ⟨ha.cap h.cap, ha.wide h.distance, fun a => h.missing (ha.onList a)⟩

lemma Further.permute (h : Further x y s t u v) (p : Equiv.Perm Index) :
    Further (fun j => x j ∘ p) (fun i => y i ∘ p) s t u v := by
  apply h.of_affine
  refine ⟨Equiv.refl _, (p.optionCongr).optionCongr, fun j => ⟨1,0,one_ne_zero,?_⟩⟩
  intro i
  rcases j with j|j <;> rcases i with _|(_|i) <;> simp [joined9,vec9]

lemma Further.sign (h : Further x y s t u v) {d : Fin n → K} (hd : ∀ j, d j ≠ 0) :
    Further x (fun j i => d j * y j i) s t u (fun j => d j * v j) := by
  apply h.of_affine
  refine ⟨Equiv.refl _, Equiv.refl _, ?_⟩
  rintro (j|j)
  · exact ⟨1,0,one_ne_zero,fun i => by simp [joined9]⟩
  · refine ⟨(d j)⁻¹,0,inv_ne_zero (hd j), ?_⟩
    rintro (_|(_|i)) <;> simp [joined9,vec9,← mul_add,inv_mul_cancel_left₀ (hd j)]

lemma Further.sort (h : Further x y s t u v) (r : Equiv.Perm (Fin n)) :
    Further x (y ∘ r) s (t ∘ r) u (v ∘ r) := by
  apply h.of_affine
  refine ⟨Equiv.sumCongr (Equiv.refl _) r, Equiv.refl _,fun j => ⟨1,0,one_ne_zero,?_⟩⟩
  intro i
  cases j <;> simp [joined9]

section Chart
variable [Fintype C] {sign : C → ℤ} {W : C → Nine.X → K}

def indexSplit (e : Pair) (W : C → Nine.X → K) (f : Fin m ≃ ↥(e.active W))
    (g : Fin n ≃ ↥(quiet e W)) : Fin m ⊕ Fin n ≃ C :=
  let h : ↥(quiet e W) ≃ {x : C // x ∉ e.active W} :=
    Equiv.subtypeEquivRight fun j => by simp [quiet, Pairing.active]
  (Equiv.sumCongr f (g.trans h)).trans (Equiv.sumCompl (fun j : C => j ∈ e.active W))

lemma chart_affine (e : Pair) (W : C → Nine.X → K) : Affine W (chart e W) := by
  apply Affine.symm
  refine ⟨Equiv.refl _,Equiv.refl _, fun j =>
    ⟨orient e W j, -(orient e W j * W j e.fst), orient_ne _ _ _,?_⟩⟩
  intro i
  simp only [chart,Equiv.refl_apply]
  ring

lemma link_chart (e : Pair) (f : Fin m ≃ ↥(e.active W)) (g : Fin n ≃ ↥(quiet e W))
    (r : Index ≃ Nine.B)
    (ha : ∀ j i, chart e W (f j).val (e.rest i) =
      1 + (sign (f j).val : K) *
        (ElevenGeom.normalize (e.coeff sign W) (e.column W) (f j) i + u j))
    (hb : ∀ j i, chart e W (g j).val (e.rest i) = recenter e W (g j).val i + v j) :
    Affine W (joined9 (live e sign W f r) (rest e W g r)
        (fun j => sign (f j).val) u v) := by
  refine (chart_affine e W).trans ⟨indexSplit e W f g,
    r.optionCongr.optionCongr.trans e.pull, fun j => ⟨1,0,one_ne_zero,?_⟩⟩
  intro i
  rw [one_mul,add_zero]
  rcases j with j|j
  · rcases i with _|(_|i)
    · exact chart_fst _ _ _
    · have hh := chart_snd e W (f j).val
      rw [ite_eq_left (f j).property] at hh
      exact hh
    · exact ha j (r i)
  · rcases i with _|(_|i)
    · exact chart_fst _ _ _
    · have hq : (g j).val ∉ e.active W :=
        fun h => (mem_filter.mp (g j).property).2 (mem_filter.mp h).2
      have hh := chart_snd e W (g j).val
      rw [ite_eq_right hq] at hh
      change chart e W (g j).val e.snd = -(0:K)
      simpa only [neg_zero] using hh
    · change chart e W (g j).val (e.rest (r i)) = 0 + 1 * (recenter e W (g j).val (r i) + v j)
      rw [hb,one_mul,zero_add]

end Chart

section Pending
variable [Fintype C] {s : C → ℤ} {v : C → Nine.X → K}

def pending (x : View m) (n : ℕ) : Prop :=
  ∃ y : View n, ∃ s t u v, Extension x y s t u v ∧ Further x y s t u v

lemma pending.permute (h : pending x n) (p : Equiv.Perm Index) :
    pending (fun j => x j ∘ p) n := by
  obtain ⟨y,s,t,u,v,he,hf⟩ := h
  exact ⟨_,_,_,_,_, he.permute p, hf.permute p⟩

lemma pending.ordered (h : pending x n) :
    ∃ y : View n, ∃ s t u v, Extension x y s t u v ∧ (∀ j, positive (y j)) ∧ sorted y ∧
      Further x y s t u v := by
  obtain ⟨y,s,t,u,v,he,hf⟩ := h
  choose d hd hp using fun j => make_positive (y j)
  let z : View n := fun j i => d j * y j i
  obtain ⟨r,hr⟩ := arrangement (fun j => number (z j) 7)
  refine ⟨z ∘ r,s,t ∘ r,u,_,(he.sign hd).sort r,fun j => hp (r j),?_,(hf.sign hd).sort r⟩
  intro a b hab i hi
  exact number_order (hr hab.le) i.isLt hi

lemma full_pending (e : Pair) (hu : ∀ j, s j = 1 ∨ s j = -1) (hf : FourierLaw realPart s v)
    (hn : Nearest e v) (f : Fin m ≃ ↥(e.active v)) (g : Fin n ≃ ↥(quiet e v))
    (r : Index ≃ Nine.B) (hc : boundedColors v) (hno : ¬ OnList (m+n) v) :
    pending (live e s v f r) n := by
  choose a ha using fun j => chart_active e hu (f j)
  choose b hb using fun j => chart_quiet e v (g j)
  have hx (j : Fin m) : ∑ i, live e s v f r j i = 0 := by
    exact (Equiv.sum_comp r (ElevenGeom.normalize (e.coeff s v) (e.column v) (f j))).trans (normalize_column _ _ _)
  have hy (j : Fin n) : ∑ i, rest e v g r j i = 0 := by
    exact (Equiv.sum_comp r (recenter e v (g j).val)).trans (recenter_zero _ _ _)
  have hA := link_chart (sign:=s) (u:=a) (v:=b) e f g r ha hb
  have hw : Wide m v := by
    have hm : (e.active v).card = m := by simpa using Fintype.card_congr f.symm
    intro i k hik
    rw [← hm]
    exact hn _ _ hik
  refine ⟨rest e v g r,fun j => s (f j).val,fun j => s (g j).val,a,b,
    ⟨fun j => hu _,fun j => hu _,hy,?_,?_,?_⟩,
    hA.cap hc, hA.wide hw, fun h => hno (hA.onList h)⟩
  · intro i k hik
    have he := matching e hu hf (r i) (r k) (r.injective.ne hik)
    dsimp only at he
    rw [← Equiv.sum_comp f,← Equiv.sum_comp g] at he
    exact he.symm
  · intro i k hik
    have hm : (e.active v).card = m := by simpa using Fintype.card_congr f.symm
    rw [← gap_exact e hu,← hm]
    exact hn _ _ (e.inj.ne (r.injective.ne hik))
  intro q
  have h := chart_tests e hf (q.labels e r) (q.size e r)
  rw [← split e v,← sum_coe_sort (e.active v),← sum_coe_sort (quiet e v),
    ← Equiv.sum_comp f,← Equiv.sum_comp g] at h
  refine Eq.trans ?_ h
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun j _ => ?_
    have hj := chart_snd e v (f j).val
    rw [ite_eq_left (f j).property] at hj
    exact congrArg (s (f j).val * ·)
      (chart_value (e := e) (r := r) (b := a j) (d := 1)
        (normalize_nz hu (f j).val) (hx j) (chart_fst _ _ _) hj (fun i => ha j (r i)) q).symm
  refine sum_congr rfl fun j _ => ?_
  have hq : (g j).val ∉ e.active v := by
    intro h
    exact (mem_filter.mp (g j).property).2 (mem_filter.mp h).2
  have hj := chart_snd e v (g j).val
  rw [ite_eq_right hq] at hj
  exact congrArg (s (g j).val * ·)
    (chart_value (e := e) (r := r) (b := b j) (d := 0) (a := 1) one_ne_zero (hy j)
      (chart_fst _ _ _) (by simpa using hj) (fun i => by simpa [rest] using hb j (r i)) q).symm

end Pending

lemma pending_of_frame [Fintype C] {s : C → ℤ} {v : C → Nine.X → K}
    (h : NineFrame s v) (e : Pair) (he : Nearest e v)
    (hl : Fintype.card C = m+n) (f : Fin m ≃ ↥(e.active v)) (r : Index ≃ Nine.B)
    {code : ℕ} (hz : ∀ i j, ElevenGeom.normalize (e.coeff s v) (e.column v) (f j) (r i) =
      Zhex m code i j)
    (hno : ¬ OnList (m+n) v) : pending (decode m code) n := by
  let g : Fin n ≃ ↥(quiet e v) :=
    Fintype.equivOfCardEq ((Fintype.card_fin n).trans (quiet_card e f hl).symm)
  have hg : live e s v f r = decode m code := by
    funext j i
    exact hz i j
  rw [← hg]
  exact full_pending e h.units h.even he f g r h.cap hno

lemma onList_of_tests [Fintype C] {s : C → ℤ} {v : C → Nine.X → K}
    (h : NineFrame s v) (e : Pair) (he : Nearest e v)
    (hl : Fintype.card C = m+n) {ref : List ℕ}
    (hc : ElevenGeom.Seven.Lists m ref (ElevenGeom.normalize (e.coeff s v) (e.column v)))
    (hchk : ∀ code ∈ ref, ¬ pending (decode m code) n) :
    OnList (m+n) v := by
  by_contra hno
  obtain ⟨code,hcode,f,r,hz⟩ := hc
  exact hchk code hcode (pending_of_frame h e he hl f r hz hno)

/-- Swapping the two recovered rows allows simultaneous sign reversal. -/
lemma Further.neg (h : Further x y s t u v) : Further x y (-s) (-t) u v := by
  apply h.of_affine
  refine ⟨Equiv.refl _,Equiv.swap none (some (none : Option Index)),?_⟩
  rintro (j|j)
  · refine ⟨-1,-1,by decide,?_⟩
    rintro (_|(_|i))
    · rw [Equiv.swap_apply_left]; rfl
    · rw [Equiv.swap_apply_right]
      change (0:K) = -1 * (-1) + -1
      decide
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
      simp only [Equiv.refl_apply,joined9,Sum.elim_inl,vec9,Pi.neg_apply,Int.cast_neg]
      exact (show ∀ a b : K, 1+a*b = -1*(1+ -a*b) + -1 by decide) _ _
  · refine ⟨1,0,one_ne_zero,?_⟩
    rintro (_|(_|i)) <;> simp [joined9,vec9,Equiv.swap_apply_of_ne_of_ne]

lemma Further.recolumn (h : Further x y s t u v) (r : Equiv.Perm (Fin m)) :
    Further (x ∘ r) y (s ∘ r) t (u ∘ r) v := by
  apply h.of_affine
  refine ⟨Equiv.sumCongr r (Equiv.refl _), Equiv.refl _,fun j => ⟨1,0,one_ne_zero,?_⟩⟩
  intro i
  cases j <;> simp [joined9]
end ElevenGeom.Recovery.Seven
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Assembly

open ElevenGeom.Recovery
open ElevenGeom.Recovery.Seven
variable {C : Type} [Fintype C] {v : C → Word}

lemma allPositive (hv : Twin.Cycle v) : OddLaw (fun _ => 1) v := by
  intro F hF
  have he (q : Word) : (∑ t, F (Anchor.move (-q) t)) = - ∑ t, F (Anchor.move q t) := by
    rw [← Equiv.sum_comp (Equiv.neg K) (fun t => F (Anchor.move (-q) t))]
    simp only [Equiv.neg_apply, ← Anchor.neg_move,hF.2, sum_neg_distrib]
  have hb : Twin.Bal F := by
    intro q i
    refine Eq.trans ?_ (hF.1 q i)
    apply sum_congr rfl
    intro c _
    congr 1
    funext k
    by_cases hh : k=i
    · simp [hh]
    simp [Function.update,hh]
  have hz := hv F hb
  simp only [Twin.alternator,sum_sub_distrib,he,sum_neg_distrib] at hz
  simp only [one_mul]
  change (∑ j, ∑ t, F (Anchor.move (v j) t)) = 0
  omega

lemma reindexed {L : ℕ} {e : Pairing Nine.X X} (he : Nearest e v)
    (h : OnList L (e.column v)) :
    ∃ (d : Pairing (Fin 9) X) (f : Fin L ≃ ↥(d.active v)) (k : ℕ),
      k < Inventory.count L ∧ Nearest d v ∧ (d.active v).card = (e.active v).card ∧
      d.orientedAs v f (Inventory.raw L (Inventory.fetch L k)) := by
  obtain ⟨k,hk,f,r,a⟩ := h
  exact ⟨⟨(r.optionCongr.optionCongr).trans e.pull⟩,f,k,hk,he,rfl,a⟩

/-- Four complete scans of the legal seven-row words. -/
structure Catalog : Prop where
  c42 : ∀ {D : Type} [Fintype D] {L : ℕ} {z : D → Nine.B → K},
    SevenFrame L z → Fintype.card D = 4 → ElevenGeom.Seven.Lists 4 shapes4 z
  c52 : ∀ {D : Type} [Fintype D] {L : ℕ} {z : D → Nine.B → K},
    SevenFrame L z → Fintype.card D = 5 → ElevenGeom.Seven.Lists 5 shapes5 z
  c64 : ∀ {D : Type} [Fintype D] {L : ℕ} {z : D → Nine.B → K},
    SevenFrame L z → Fintype.card D = 6 → L ≤ 8 → ElevenGeom.Seven.Lists 6 shapes6Strong z
  c63 : ∀ {D : Type} [Fintype D] {L : ℕ} {z : D → Nine.B → K},
    SevenFrame L z → Fintype.card D = 6 → L ≤ 9 → ElevenGeom.Seven.Lists 6 shapes6 z

/-- Restoring the second pair of rows at each possible active and quiet width. -/
structure Lifts : Prop where
  c44 : ∀ k ∈ shapes4, ¬ pending (decode 4 k) 4
  c53 : ∀ k ∈ shapes5, ¬ pending (decode 5 k) 3
  c62 : ∀ k ∈ shapes6Strong, ¬ pending (decode 6 k) 2
  c45 : ∀ k ∈ shapes4, ¬ pending (decode 4 k) 5
  c54 : ∀ k ∈ shapes5, ¬ pending (decode 5 k) 4
  c63 : ∀ k ∈ shapes6, ¬ pending (decode 6 k) 3

lemma foundEight (a : Catalog) (b : Lifts) {s : C → ℤ} {w : C → Nine.X → K}
    (h : NineFrame s w) (hL : Fintype.card C = 8) : OnList 8 w := by
  obtain ⟨e,he,f⟩ := second h
  have hh := f.size
  have hw : Fintype.card ↥(e.active w) = 4 ∨ Fintype.card ↥(e.active w) = 5 ∨
      Fintype.card ↥(e.active w) = 6 := by omega
  rcases hw with hw|hw|hw
  · exact onList_of_tests h e he hL (a.c42 f hw) b.c44
  · exact onList_of_tests h e he hL (a.c52 f hw) b.c53
  exact onList_of_tests h e he hL (a.c64 f hw hL.le) b.c62

lemma foundNine (a : Catalog) (b : Lifts) {s : C → ℤ} {w : C → Nine.X → K}
    (h : NineFrame s w) (hL : Fintype.card C = 9) : OnList 9 w := by
  obtain ⟨e,he,f⟩ := second h
  have hh := f.size
  have hw : Fintype.card ↥(e.active w) = 4 ∨ Fintype.card ↥(e.active w) = 5 ∨
      Fintype.card ↥(e.active w) = 6 := by omega
  rcases hw with hw|hw|hw
  · exact onList_of_tests h e he hL (a.c42 f hw) b.c45
  · exact onList_of_tests h e he hL (a.c52 f hw) b.c54
  exact onList_of_tests h e he hL (a.c63 f hw hL.le) b.c63

/-- The two finite exclusion tests only see one representative of each table. -/
def EightEnd : Prop :=
  ∀ {D : Type} [Fintype D] {w : D → Word} (d : Pairing (Fin 9) X)
    {f : Fin 8 ≃ ↥(d.active w)}, OddLaw (fun _ => 1) w →
    ∀ k < 79, d.orientedAs w f (Inventory.raw 8 (Inventory.fetch 8 k)) →
      16 ≤ Fintype.card D

def NineEnd : Prop :=
  ∀ {D : Type} [Fintype D] {w : D → Word} (d : Pairing (Fin 9) X)
    {f : Fin 9 ≃ ↥(d.active w)}, Twin.Cycle w → Nearest d w → (d.active w).card = 9 →
    Fintype.card D ≤ 15 → boundedColors w →
    ∀ k < 2754, d.orientedAs w f (Inventory.raw 9 (Inventory.fetch 9 k)) → False

lemma generalPosition (a : Catalog) (b : Lifts) (h8 : EightEnd) (h9 : NineEnd)
    {P : Map11} (hp : Generic P) : 16 ≤ Tver.countT 3 P := by
  by_contra! hl
  obtain ⟨D,inst,w,e,hc,_,hv,he,hf,hL⟩ := Twin.generic_nine_or_eight hp hl
  rcases hL with hL|⟨hL,hb⟩
  · obtain ⟨d,f,k,hk,_,_,ha⟩ := reindexed he (foundEight a b hf (by simpa using hL))
    exact (show ¬ 16 ≤ Fintype.card D by omega) (h8 d (f:=f) (allPositive hv) k hk ha)
  obtain ⟨d,f,k,hk,hd,hs,ha⟩ := reindexed he (foundNine a b hf (by simpa using hL))
  exact h9 d (f:=f) hv hd (hs.trans hL) hc hb k hk ha

lemma all_sixteen (a : Catalog) (b : Lifts) (h8 : EightEnd) (h9 : NineEnd) (P : Map11) : 16 ≤ Tver.countT 3 P := by
  have hd : Dense {Q | Generic Q} := SignedTV.dense_general (d := 4) (k := 2)
  exact (Tver.closed_count 4 3 16).closure_subset (closure_mono
    (show {Q | Generic Q} ⊆ {Q : Map11 | 16 ≤ Tver.countT 3 Q} from fun _ h =>
      generalPosition a b h8 h9 h) (hd P))

theorem sixteen (a : Catalog) (b : Lifts) (h8 : EightEnd) (h9 : NineEnd) (P : Fin 11 → Tver.Pt 4) : 16 ≤ Tver.countT 3 P := by
  let e : X ≃ Fin 11 := Fintype.equivOfCardEq (by rw [cardX,Fintype.card_fin])
  have hi := image_injective e.injective
  refine (all_sixteen a b h8 h9 (P ∘ e)).trans ?_
  rw [Tver.count_fin,Tver.count_fin]
  refine card_le_card_of_injOn (image (image e)) ?_ (image_injective hi).injOn
  intro F hF
  have h := (mem_filter.mp hF).2
  refine mem_filter.mpr ⟨mem_univ _,?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ hi]; exact h.1
  · intro A hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    exact (h.2.1 B hB).image _
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    obtain ⟨B,⟨hB,hb⟩,hu⟩ := h.2.2.1 i
    refine ⟨B.image e,⟨mem_image_of_mem _ hB,mem_image_of_mem _ hb⟩,?_⟩
    rintro A ⟨hA,ha⟩
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hA
    obtain ⟨k,hk,hki⟩ := mem_image.mp ha
    exact congrArg (image e) (hu C ⟨hC,e.injective hki ▸ hk⟩)
  obtain ⟨y,hy⟩ := h.2.2.2
  refine ⟨y,?_⟩
  intro A hA
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
  rw [coe_image,← Set.image_comp]
  exact hy B hB
end ElevenGeom.Assembly
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

variable {m n : ℕ}
variable {x : View m} {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ}
    {u : Fin m → K} {v : Fin n → K}

lemma encoded_digit {r l j : ℕ} {f : ℕ → ℕ} (h : ∀ i < l, f i < r)
    (hj : j < l) : encode r f l / r^j % r = f j := by
  induction l with
  | zero => omega
  | succ l ih =>
    have hlo : ∀ i < l, f i < r := fun i hi => h i (by omega)
    have hr : 0 < r := (Nat.zero_le _).trans_lt (h j hj)
    by_cases e : j = l
    · subst j
      rw [encode, Nat.add_mul_div_right _ _ (Nat.pow_pos hr),
        Nat.div_eq_of_lt (encode_lt hlo), zero_add, Nat.mod_eq_of_lt (h l (by omega))]
    have hv : r^j * r ∣ f l * r^l :=
      dvd_mul_of_dvd_right (by rw [← pow_succ]; exact Nat.pow_dvd_pow _ (by omega)) _
    rw [encode, ← Nat.mod_mul_right_div_self, Nat.add_mod, Nat.mod_eq_zero_of_dvd hv, add_zero, Nat.mod_mod, Nat.mod_mul_right_div_self]
    exact ih hlo (by omega)

def sgnAt (a j : ℕ) : ℤ := if a / 2^j % 2 = 0 then 1 else -1

def tritAt (b j : ℕ) : K := ((b / 3^j % 3 : ℕ) : K)

lemma sgnAt_eq (h : Extension x y s t u v) {j : ℕ} (hj : j < m+n) :
    sgnAt (signCode s t) j = serial s t 1 j := by
  rw [sgnAt,signCode,encoded_digit (fun i _ => signDigit_lt _ i) hj]
  rcases serial_units h.left h.right j with he|he <;> simp [signDigit,he]

lemma tritAt_eq (u : Fin m → K) (v : Fin n → K) {j : ℕ} (hj : j < m+n) :
    tritAt (ternary u v) j = serial u v 0 j := by
  rw [tritAt,ternary,encoded_digit (fun _ _ => ZMod.val_lt _) hj,ZMod.natCast_zmod_val]

def rowIndex : Fin 9 ≃ NineRow :=
  (finSuccEquiv 8).trans (finSuccEquiv 7).optionCongr

def display (x : View m) (y : View n) (a b : ℕ) (j : Fin (m+n)) (i : Fin 9) : K :=
  let d : K := if j.val < m then 1 else 0
  let r : K := if j.val < m then (sgnAt a j.val : K) else 1
  if i.val = 0 then 0 else if i.val = 1 then -d else
    d + r * (serial x y 0 j.val (Fin.ofNat 7 (i.val-2)) + tritAt b j.val)

lemma display_eq (h : Extension x y s t u v) :
    Affine (joined9 x y s u v) (display x y (signCode s t) (ternary u v)) := by
  refine ⟨finSumFinEquiv.symm,rowIndex,?_⟩
  intro j
  refine ⟨1,0,one_ne_zero,?_⟩
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  rw [Equiv.symm_apply_apply]
  have hred (i : Index) : Fin.ofNat 7 i.val = i := by
    ext
    exact Nat.mod_eq_of_lt i.isLt
  have hs (i : Fin m) : sgnAt (signCode s t) i.val = s i := by
    rw [sgnAt_eq h (i.isLt.trans_le (Nat.le_add_right _ _)),serial_left]
  have hu (i : Fin m) : tritAt (ternary u v) i.val = u i := by
    rw [tritAt_eq u v (i.isLt.trans_le (Nat.le_add_right _ _)), serial_left]
  have hv (i : Fin n) : tritAt (ternary u v) (m+i.val) = v i := by
    rw [tritAt_eq u v (Nat.add_lt_add_left i.isLt _),serial_right]
  apply Fin.cases
  · cases j <;> simp [display, joined9, rowIndex, vec9]
  apply Fin.cases
  · cases j <;> simp [display, joined9, rowIndex, vec9, Fin.isLt] <;> rfl
  intro i
  cases j <;> simp [display, joined9, rowIndex, vec9, Fin.isLt, hs, hu, hv, hred,
    serial_left, serial_right]

def pick9 (l w i : ℕ) := ((w >>> (4*i)) % 16) % l

def atPick {l : ℕ} (w : ℕ) (i : Fin l) : Fin l :=
  ⟨pick9 l w i.val,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def ontoBits (l w : ℕ) := collect (fun i => 2 ^ pick9 l w i) l == board l

lemma ontoBits_ok {l w : ℕ} (he : ontoBits l w = true) :
    Function.Bijective (atPick w : Fin l → Fin l) := by
  apply Finite.surjective_iff_bijective.mp
  intro k
  have hk := board_read k.isLt
  rw [← (beq_iff_eq.mp he), collect_read] at hk
  obtain ⟨i,hi,h⟩ := hk
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
  exact ⟨⟨i,hi⟩,Fin.ext h⟩

def scaleAt (w j : ℕ) : K := if w.testBit (84+j) then -1 else 1
def shiftAt (w j : ℕ) : K := (((w >>> (93+2*j)) % 4 : ℕ) : K)

lemma scaleAt_ne (w j : ℕ) : scaleAt w j ≠ 0 := by unfold scaleAt; split <;> decide

def agreeAll {l : ℕ} (U : Fin l → Fin 9 → K) (w g : ℕ) :=
  decide (∀ (j : Fin l) (i : Fin 9), U (atPick (w >>> 48) j) (atPick (w >>> 12) i) =
    scaleAt w j.val * Inventory.raw l g j i + shiftAt w j.val)

def listed {l : ℕ} (U : Fin l → Fin 9 → K) (w : ℕ) :=
  let k := w % 4096
  decide (k < Inventory.count l) && ontoBits 9 (w >>> 12) && ontoBits l (w >>> 48) &&
    agreeAll U w (Inventory.fetch l k)

lemma listed_sound {l : ℕ} {U : Fin l → Fin 9 → K} {w : ℕ} (h : listed U w = true) :
    OnList l U := by
  simp only [listed,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,hr⟩,hc⟩,ha⟩ := h
  refine ⟨w % 4096,hk,Equiv.ofBijective _ (ontoBits_ok hc),
    Equiv.ofBijective _ (ontoBits_ok hr),fun j => ?_⟩
  exact ⟨_,_,scaleAt_ne w j.val,(of_decide_eq_true ha) j⟩

def probeSum (x : View m) (y : View n) (a b : ℕ) (z : Query) : ℤ :=
  ∑ j : Fin (m+n), sgnAt a j.val * cost z (serial x y 0 j.val) (tritAt b j.val)

lemma probeSum_eq (h : Extension x y s t u v) (z : Query) :
    probeSum x y (signCode s t) (ternary u v) z = 0 := by
  unfold probeSum
  simp only [fun j : Fin (m+n) => sgnAt_eq h j.isLt,fun j : Fin (m+n) => tritAt_eq u v j.isLt,
    Fin.sum_univ_add (a:=m) (b:=n), Fin.val_castAdd, Fin.val_natAdd, serial_left, serial_right]
  exact h.tests z

def overCap {l : ℕ} (U : Fin l → Fin 9 → K) (w : ℕ) : Bool :=
  if hj : w % 16 < l then
    decide (5 < (univ.filter fun i => U ⟨w % 16,hj⟩ i = ((w / 16 : ℕ) : K)).card)
  else false

def tooClose {l : ℕ} (U : Fin l → Fin 9 → K) (m w : ℕ) : Bool :=
  let i := Fin.ofNat 9 (w % 16)
  let k := Fin.ofNat 9 (w/16)
  decide (i ≠ k) && decide (gap U i k < m)

lemma overCap_no {l : ℕ} {U : Fin l → Fin 9 → K} (hc : boundedColors U) (w : ℕ) :
    overCap U w ≠ true := by
  unfold overCap
  split
  · intro h
    exact not_lt_of_ge (hc _ _) (of_decide_eq_true h)
  · decide

lemma tooClose_no {l : ℕ} {U : Fin l → Fin 9 → K} (hd : Wide m U) (w : ℕ) :
    tooClose U m w ≠ true := by
  intro h
  simp only [tooClose,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨he,hh⟩ := h
  exact not_lt_of_ge (hd _ _ he) hh

/-- The low two bits choose the kind of evidence. All other bits are untrusted. -/
def done (x : View m) (y : View n) (a b w : ℕ) : Bool :=
  let U := display x y a b
  let z := w / 4
  if w % 4 = 0 then listed U z
  else if w % 4 = 1 then decide (probeSum x y a b (tests.getD z .empty) ≠ 0)
  else if w % 4 = 2 then overCap U z
  else tooClose U m z

lemma done_sound (h : Extension x y s t u v) (hf : Further x y s t u v) {w : ℕ} :
    done x y (signCode s t) (ternary u v) w ≠ true := by
  have ha := display_eq h
  unfold done
  dsimp only
  split
  · exact fun hz => hf.missing (ha.onList (listed_sound hz))
  split
  · simp [probeSum_eq h]
  split
  · exact overCap_no (ha.cap hf.cap) _
  exact tooClose_no (ha.wide hf.distance) _
end ElevenGeom.Recovery.Seven
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace ElevenGeom.Recovery.Seven
open ElevenGeom.Packed

variable {m n : ℕ}
variable {x : View m} {y : View n} {s : Fin m → ℤ} {t : Fin n → ℤ}
    {u : Fin m → K} {v : Fin n → K}

def eachIndex (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | l+1 => eachIndex p l && p l

lemma eachIndex_ok {p : ℕ → Bool} {l : ℕ} (h : eachIndex p l = true) :
    ∀ i < l, p i = true := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [eachIndex,Bool.and_eq_true] at h
    intro i hi
    by_cases he : i = l
    · simpa [he] using h.2
    exact ih h.1 i (by omega)

def fastCell (m n g y a b j i : ℕ) :=
  if i = 0 then 0 else if i = 1 then (if j < m then 2 else 0) else
  let t := b / 3^j % 3
  if j < m then
    let c := (g >>> (2 * ((i-2)*m+j))) % 4
    (1+(1+a/2^j % 2)*(c+t)) % 3
  else
    let c := (y >>> (2 * ((i-2)*n+(j-m)))) % 4
    (c+t) % 3

def fastMatch (m n g y a b w H : ℕ) :=
  eachIndex (fun j =>
    let q := pick9 (m+n) (w >>> 48) j
    let r := if w.testBit (84+j) then 2 else 1
    let d := (w >>> (93+2*j)) % 4
    eachIndex (fun i =>
      let p := pick9 9 (w >>> 12) i
      let v := (H >>> (2*(9*j+i))) % 4
      fastCell m n g y a b q p == (r*v+d) % 3) 9) (m+n)

def flatTry (m n g y a b z : ℕ) :=
  let w := z / 4
  let k := w % 4096
  decide (k < Inventory.count (m+n)) && ontoBits 9 (w >>> 12) && ontoBits (m+n) (w >>> 48) &&
    fastMatch m n g y a b w (Inventory.fetch (m+n) k)

lemma natSign {a j : ℕ} :
    ((1+a/2^j % 2 : ℕ) : K) = (sgnAt a j : K) := by
  have hm := Nat.mod_lt (a / 2 ^ j) (show 0 < 2 by decide)
  unfold sgnAt
  rcases (show a / 2 ^ j % 2 = 0 ∨ a / 2 ^ j % 2 = 1 by omega) with hz|hz <;>
    rw [hz] <;> decide

lemma fastCell_eq (g y a b : ℕ) (j : Fin (m+n)) (i : Fin 9) :
    (fastCell m n g y a b j.val i.val : K) =
      display (decode m g) (decode n y) a b j i := by
  unfold fastCell display
  have hcast : ((2 : ℕ) : K) = -1 := by decide
  dsimp only
  split
  · simp
  split
  · split <;> simp [hcast] <;> decide
  rename_i h₀ h₁
  have hi : (Fin.ofNat 7 (i.val-2)).val = i.val-2 :=
    Nat.mod_eq_of_lt (show i.val-2 < 7 by omega)
  have hred (z : ℕ) : ((z % 3 : ℕ) : K) = (z : K) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ 3).mpr
    exact Nat.mod_mod _ _
  by_cases h : j.val < m
  · simp only [h,ite_true,hred,natSign,serial,pad,dite_true,hi,tritAt,decode,Zhex]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    have ht := @natSign a j.val
    rw [Nat.cast_add,Nat.cast_one] at ht
    rw [ht,hred]
  have hn : j.val - m < n := by omega
  simp only [h,ite_false,hred,serial,pad,hn,dite_true,hi,tritAt,decode,Zhex,
    Nat.cast_add,zero_add,one_mul]

lemma fastMatch_ok {g y a b w H : ℕ} (h : fastMatch m n g y a b w H = true) :
    agreeAll (display (decode m g) (decode n y) a b) w H = true := by
  apply decide_eq_true
  intro j i
  have hc := eachIndex_ok (eachIndex_ok h j.val j.isLt) i.val i.isLt
  have e := congrArg (Nat.cast (R := K)) (beq_iff_eq.mp hc)
  change (fastCell _ _ _ _ _ _ (atPick (w >>> 48) j).val (atPick (w >>> 12) i).val : K) =
    (((((if w.testBit (84+j.val) then 2 else 1) * ((H >>> (2*(9*j.val+i.val))) % 4) +
      ((w >>> (93+2*j.val)) % 4)) % 3) : ℕ) : K) at e
  have hred (z : ℕ) : ((z % 3 : ℕ) : K) = (z : K) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ 3).mpr
    exact Nat.mod_mod _ _
  have hs : ((if w.testBit (84+j.val) then 2 else 1 : ℕ) : K) = scaleAt w j.val := by
    unfold scaleAt
    split <;> decide
  rw [fastCell_eq,hred,Nat.cast_add,Nat.cast_mul,hs] at e
  exact e

def fastDone (m n g y a b w : ℕ) :=
  if w % 4 = 0 then flatTry m n g y a b w
  else done (decode m g) (decode n y) a b w

lemma fastDone_sound {g y : ℕ} (h : Extension (decode m g) (decode n y) s t u v)
    (hf : Further (decode m g) (decode n y) s t u v) {w : ℕ} :
    fastDone m n g y (signCode s t) (ternary u v) w ≠ true := by
  intro hw
  apply done_sound h hf (w := w)
  unfold fastDone at hw
  split at hw
  · rename_i he
    simp only [done,he,ite_true,listed,Bool.and_eq_true]
    simp only [flatTry,Bool.and_eq_true] at hw
    exact ⟨hw.1,fastMatch_ok hw.2⟩
  exact hw
end ElevenGeom.Recovery.Seven
end
end
