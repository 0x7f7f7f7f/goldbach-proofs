import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup032

-- SPDX-License-Identifier: Apache-2.0

section
-- Strata
open Real Finset CMGold
open scoped Classical
namespace Sixteen.Front.Patch
noncomputable section

variable {α : Type} {s r : Finset α} {h : α → Logs}
  {m d n : ℕ} {p : Fin 4} {E A W : ℝ}

def desc (h : α → Logs) (p : Fin 4) (W : ℝ) (x : α × Fin n) :=
  lowerAt (h x.1) p (x.2.val * W)

def lane (h : α → Logs) (p : Fin 4) (W : ℝ) (x : α × Fin n) :=
  x.2.val * W - h x.1 p

lemma desc_at (x : α × Fin n) : desc h p W x p = -lane h p W x := by
  simp [desc,lane,lowerAt]

lemma desc_off (x : α × Fin n) {q : Fin 4} (hq : q ≠ p) :
    desc h p W x q = h x.1 q := by simp [desc,lowerAt,hq]

def lines (n : ℕ) (h : α → Logs) (p : Fin 4) (W : ℝ) (s : Finset α) :=
  (s ×ˢ univ).image (lane (n:=n) h p W)

def piece (n : ℕ) (h : α → Logs) (p : Fin 4) (W : ℝ) (s : Finset α) (a : ℝ) :=
  (s ×ˢ univ).filter (fun x => lane (n:=n) h p W x = a)

lemma mem_piece {x : α × Fin n} {a : ℝ} :
    x ∈ piece n h p W s a ↔ x.1 ∈ s ∧ lane h p W x = a := by
  simp [piece]

lemma piece_ne {a : ℝ} (ha : a ∈ lines n h p W s) : (piece n h p W s a).Nonempty := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩

lemma piece_mono (hr : r ⊆ s) (n : ℕ) (a : ℝ) :
    piece n h p W r a ⊆ piece n h p W s a := by
  intro x hx
  rw [mem_piece] at hx ⊢
  exact ⟨hr hx.1,hx.2⟩

lemma piece_card (hw : 0 < W) (a : ℝ) :
    (piece n h p W s a).card ≤ s.card := by
  apply card_le_card_of_injOn Prod.fst (fun _ hx => (mem_piece.mp hx).1)
  rintro ⟨x,i⟩ hi ⟨y,j⟩ hj he
  change x = y at he; subst y
  have h₁ := (mem_piece.mp hi).2.trans (mem_piece.mp hj).2.symm
  simp only [lane,sub_left_inj,mul_left_inj' hw.ne',Nat.cast_inj] at h₁
  exact Prod.ext rfl (Fin.ext h₁)

lemma lane_limit (hw : 0 < W) (hA : n*W ≤ A) (i : Fin n) :
    ((i.val:ℝ)+1)*W ≤ A := by
  exact (mul_le_mul_of_nonneg_right (show (i.val:ℝ)+1 ≤ n by
    exact_mod_cast i.isLt) hw.le).trans hA

lemma Space.jump (hs : Space (d+1) A h s) (hp : p.val = d)
    (hw : 0 < W) (hA : n*W ≤ A) {x y : α × Fin n} (hx : x.1 ∈ s) (hy : y.1 ∈ s)
    (he : h x.1 p < h y.1 p) : lane h p W y + W ≤ lane h p W x := by
  have h₁ := hs.gap _ hx _ hy p (by omega) he
  have h₂ := lane_limit hw hA y.2
  unfold lane
  linarith only [h₁,h₂,mul_nonneg (Nat.cast_nonneg (α:=ℝ) x.2.val) hw.le]

lemma Space.lane_gap (hs : Space (d+1) A h s) (hp : p.val = d)
    (hw : 0 < W) (hA : n*W ≤ A) {a b : ℝ}
    (ha : a ∈ lines n h p W s) (hb : b ∈ lines n h p W s) (hlt : a < b) :
    a+W ≤ b := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have hx' := (mem_product.mp hx).1
  have hy' := (mem_product.mp hy).1
  rcases lt_trichotomy (h x.1 p) (h y.1 p) with h|h|h
  · linarith only [hs.jump hp hw hA (x:=x) (y:=y) hx' hy' h,hlt,hw]
  · rw [lane,lane,h] at hlt ⊢
    have h' : (x.2.val:ℝ) < y.2.val :=
      lt_of_mul_lt_mul_right (by linarith only [hlt]) hw.le
    have h'' : (x.2.val:ℝ)+1 ≤ y.2.val := by
      exact_mod_cast (Nat.cast_lt.mp h' : x.2.val < y.2.val)
    linarith only [mul_le_mul_of_nonneg_right h'' hw.le]
  exact hs.jump hp hw hA (x:=y) (y:=x) hy' hx' h

end
end Sixteen.Front.Patch

end

section
-- Within
open Real Finset CMGold
open scoped Classical
namespace Sixteen.Front.Patch
noncomputable section

variable {α : Type} {s r : Finset α} {h : α → Logs}
  {m d n : ℕ} {p : Fin 4} {E A W : ℝ}

lemma Space.piece (hs : Space (d+1) A h s) (hp : p.val = d)
    (hw : 0 < W) (hA : n*W ≤ A) (b : ℝ) :
    Space d A (desc h p W) (Patch.piece n h p W s b) := by
  constructor
  · intro x hx
    have h₀ := hs.room _ (mem_piece.mp hx).1
    have h₁ := lane_limit hw hA x.2
    rw [desc,lowerAt_sum]
    push_cast at h₀
    linarith only [h₀,h₁,hw]
  · intro x hx y hy i hi he
    have hne : i ≠ p := by intro h; subst i; omega
    rw [desc_off _ hne,desc_off _ hne] at he ⊢
    exact hs.gap _ (mem_piece.mp hx).1 _ (mem_piece.mp hy).1 _ (by omega) he
  intro x hx y hy he
  obtain ⟨hx,hx'⟩ := mem_piece.mp hx
  obtain ⟨hy,hy'⟩ := mem_piece.mp hy
  have hl : lane h p W x = lane h p W y := hx'.trans hy'.symm
  have hh : h x.1 p = h y.1 p := by
    rcases lt_trichotomy (h x.1 p) (h y.1 p) with h|h|h
    · linarith only [hl,hs.jump hp hw hA (x:=x) (y:=y) hx hy h,hw]
    · exact h
    linarith only [hl,hs.jump hp hw hA (x:=y) (y:=x) hy hx h,hw]
  refine Prod.ext (hs.unique _ hx _ hy ?_) (Fin.ext ?_)
  · intro i hi
    by_cases hik : i = p
    · subst i; exact hh
    simpa only [desc_off _ hik] using he i (by omega)
  simpa only [lane,hh,sub_left_inj,mul_left_inj' hw.ne',Nat.cast_inj] using hl

lemma lift_point {k : ℕ} (l : Digit m p k) (hp : p.val = d) (hw : 0 ≤ W)
    {b X : ℝ} {u : Oˣ}
    (hu : Resides d (desc h p W) (piece n h p W s b) E u)
    (hx : ∀ x : Fin k, ∀ i, |(x.val:ℝ)*unitLog (wedgeEmb i) l.g| ≤ X) (x : Fin k) :
    Resides (d+1) h s (E+X) (l.unit u x) := by
  obtain ⟨y,hy,hl,hr⟩ := hu
  refine ⟨y.1,(mem_piece.mp hy).1,?_,?_⟩
  · intro i
    have hh := hl i
    have hu' := (abs_le.mp (hx x i)).2
    rw [desc,lowerAt] at hh
    rw [digit_logs]
    have hs := mul_nonneg (Nat.cast_nonneg (α:=ℝ) y.2.val) hw
    split at hh <;> linarith only [hh,hu',hs]
  intro i hi hi'
  have hh := hr i (by omega) hi'
  rw [desc_off y (show i ≠ p by intro e; subst i; omega)] at hh
  rw [digit_logs]
  linarith only [hh,(abs_le.mp (hx x i)).1]

lemma row_above {a : Oˣ} {b : ℝ}
    (hr : Resides d (desc h p W) (piece n h p W s b) E a)
    (hp : p.val = d) (hd : d < 3) :
    -b-E ≤ unitLog (wedgeEmb p) a ∧ unitLog (wedgeEmb p) a ≤ -b+E := by
  obtain ⟨x,hx,hu,hl⟩ := hr
  have he := (mem_piece.mp hx).2
  simpa only [desc_at,he] using And.intro (hl p hp.ge (by omega)) (hu p)

end
end Sixteen.Front.Patch

end

section
-- ThinRows
open Real Finset CMGold
open scoped Classical
namespace Sixteen.Front.Patch
noncomputable section

variable {n k N G d m : ℕ} {p : Fin 4} {W E D K A L : ℝ}
  {b : Fin N → ℝ} {l : Digit m p k}

def Gapped (W : ℝ) (b : Fin N → ℝ) :=
  ∀ i j, i < j → b i + W ≤ b j

lemma Gapped.jump (hb : Gapped W b) (hw : 0 ≤ W) {i j : Fin N}
    (hg : lead G i j) : b i+(G+1:ℝ)*W ≤ b j := by
  have h : ∀ t : ℕ, i.val+t < N → ∀ r : Fin N, r.val = i.val+t →
      b i + (t:ℝ)*W ≤ b r := by
    intro t
    induction t with
    | zero =>
      intro _ r hr
      rw [show r = i from Fin.ext hr]; simp
    | succ t ih =>
      intro ht r hr
      let y : Fin N := ⟨i.val+t,by omega⟩
      have hh := hb y r (show y.val < r.val by dsimp [y]; omega)
      push_cast
      linarith only [hh,ih y.isLt y rfl]
  let t := j.val-i.val
  have ht : j.val = i.val+t := by unfold lead at hg; unfold t; omega
  have hl : (G:ℝ)+1 ≤ t := by exact_mod_cast (by unfold lead at hg; omega : G+1 ≤ t)
  exact (add_le_add_right (mul_le_mul_of_nonneg_right hl hw) _).trans (h t (by omega) j ht)

def point (b : Fin N → ℝ) (E : ℝ) (i : Fin N) := exp (-b i - E)

lemma Gapped.fall (hb : Gapped W b) (hw : 0 ≤ W) {i j : Fin N} (hg : lead G i j) :
    exp ((G+1:ℝ)*W) * point b E j ≤ point b E i := by
  rw [point,point,← exp_add,exp_le_exp]
  linarith only [hb.jump hw hg]

lemma Gapped.clear (hb : Gapped W b) (hw : 0 ≤ W)
    (hg : 2*(2*k*K)*(2*(L*widenBy E)) < exp ((G+1:ℝ)*W)) :
    NoOverlap G k K (widenBy E) L (point b E) := by
  intro j
  have hj : 0 < point b E j := exp_pos _
  refine ⟨exp ((G+1:ℝ)*W) * point b E j,by positivity,?_,fun i hi => hb.fall hw hi⟩
  exact lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_right hg hj)

variable {α : Type} {s : Finset α} {h : α → Logs} {U : Fin N → Batch}

theorem make_layout (hf : Frame D K) (l : Digit m p k) (hk : 0 < k)
    (hp : p.val = d) (hd : d < 3) (hE : 0 ≤ E)
    (hw : 0 < W) (hW : 1+4*(2*D*widenBy E)*(2*k*K) ≤ exp W)
    (hb : Gapped W b)
    (hu : ∀ i, InSpace m d (desc h p W) (piece n h p W s (b i)) E (U i)) :
    Layout l (fun i => (U i).u) D K (widenBy E) (point b E) := by
  have hD := zero_lt_one.trans_le hf.cone
  have hK := zero_lt_one.trans_le hf.constant
  have hc : 0 < widenBy E := exp_pos _
  refine ⟨hk,hf,one_le_exp_iff.mpr (by positivity),fun i t => (hu i t).1,?_,?_,?_⟩
  · intro i t
    exact (Real.le_log_iff_exp_le
      (norm_pos_iff.mpr (((U i).u t).isUnit.map _).ne_zero)).mp
      (row_above (hu i t).2 hp hd).1
  · rintro i ⟨x,t⟩
    have ht := (row_above (hu i t).2 hp hd).2
    rw [widenBy,point,← exp_add]
    refine (log_le_iff_le_exp
      (norm_pos_iff.mpr ((rowSample l (U i).u (x,t)).isUnit.map (wedgeEmb p)).ne_zero)).mp ?_
    change unitLog (wedgeEmb p) (l.unit ((U i).u t) x) ≤ _
    rw [digit_logs]
    linarith only [ht,digit_cap l x]
  · refine ⟨by positivity,by positivity,fun _ => exp_pos _,?_⟩
    intro i j hij
    have ht := hb.fall (E:=E) (G:=0) (i:=i) (j:=j) hw.le (by
      simpa only [lead,Nat.add_zero,Fin.lt_def] using hij)
    rw [Nat.cast_zero,zero_add,one_mul] at ht
    exact (mul_le_mul_of_nonneg_right hW (exp_pos _).le).trans ht

end
end Sixteen.Front.Patch

end

section
-- LineGrid
open Finset Real
open scoped Classical
namespace Sixteen.Front.Patch
noncomputable section

variable {α : Type} {h : α → Logs} {n N k d m : ℕ} {p : Fin 4}
  {A W : ℝ} {s : Finset α}

def sorted (t : Finset ℝ) := t.orderEmbOfFin rfl

lemma sorted_mem (t : Finset ℝ) (i : Fin t.card) : sorted t i ∈ t := orderEmbOfFin_mem _ rfl _

lemma sorted_sum {M : Type} [AddCommMonoid M] (t : Finset ℝ) (f : ℝ → M) :
    ∑ i, f (sorted t i) = ∑ y ∈ t, f y := by
  rw [← sum_coe_sort t f]
  exact Fintype.sum_equiv (t.orderIsoOfFin rfl).toEquiv _ _ fun _ => rfl

lemma sorted_gap (hs : Space (d+1) A h s) (hp : p.val = d) (hw : 0 < W)
    (hA : n*W ≤ A) : Gapped W (sorted (lines n h p W s)) :=
  fun i j hij => hs.lane_gap hp hw hA (sorted_mem _ i) (sorted_mem _ j)
    ((sorted _).strictMono hij)

lemma sorted_pieces {M : Type} [AddCommMonoid M] (s : Finset α) (f : α × Fin n → M) :
    ∑ i, ∑ v ∈ piece n h p W s (sorted (lines n h p W s) i), f v =
    ∑ x ∈ s, ∑ j, f (x,j) := by
  have hmap : ∀ x ∈ s ×ˢ univ, lane (n:=n) h p W x ∈ lines n h p W s :=
    fun x hx => mem_image_of_mem _ hx
  rw [← sum_product,← sum_fiberwise_of_maps_to hmap]
  exact sorted_sum _ (fun a => ∑ v ∈ piece n h p W s a, f v)

lemma piece_total (s : Finset α) :
    ∑ i, (piece n h p W s (sorted (lines n h p W s) i)).card = s.card*n := by
  simpa using sorted_pieces (h:=h) (p:=p) (W:=W) s (fun _ : α × Fin n => (1:ℕ))

def assemble (l : Digit m p k) (h : α → Logs) (W : ℝ) (F : ℝ → α × Fin n → Integral)
    (x : α) : Integral :=
  fun g => ∑ j, ∑ y : Fin k, F (lane h p W (x,j)) (x,j) (fun u => g (l.unit u y))

lemma clauses (l : Digit m p k) (s : Finset α) (F : ℝ → α × Fin n → Integral)
    (g : Oˣ → ℂ) :
    ∑ i, ∑ y : Fin k,
      ∑ v ∈ piece n h p W s (sorted (lines n h p W s) i),
        F (sorted (lines n h p W s) i) v (fun u => g (l.unit u y)) =
      ∑ x ∈ s, assemble l h W F x g := by
  let f (v : α × Fin n) := ∑ y : Fin k, F (lane h p W v) v (fun u => g (l.unit u y))
  refine Eq.trans ?_ (sorted_pieces (h:=h) (p:=p) (W:=W) s f)
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  unfold f
  rw [(mem_piece.mp hv).2]

lemma lines_ne [NeZero n] (hs : s.Nonempty) : (lines n h p W s).Nonempty :=
  (hs.product univ_nonempty).image _

lemma lines_bound (n : ℕ) (h : α → Logs) (p : Fin 4) (W : ℝ) (s : Finset α) :
    (lines n h p W s).card ≤ s.card*n :=
  card_image_le.trans (by rw [card_product,card_univ,Fintype.card_fin])

end
end Sixteen.Front.Patch

end

section
-- Raise
open Finset Real
open scoped Classical
namespace Sixteen.Front.Patch
noncomputable section

variable {α : Type} {h : α → Logs} {n k d m C G : ℕ} {p : Fin 4}
  {A W D K B E X L J Z γ M M' : ℝ} {s : Finset α}

def growBatch [NeZero k] {N : ℕ} [NeZero N] (l : Digit m p k) (U : Fin N → Batch) :
    Batch where
  I := Σ i, Fin k × (U i).I
  ne := ⟨⟨0,0,Classical.choice (U 0).ne⟩⟩
  u := grow l (fun i => (U i).u)

lemma grow_housed [NeZero k] {N : ℕ} [NeZero N] (l : Digit m p k) {U : Fin N → Batch}
    (hp : p.val = d) (hw : 0 < W)
    (hx : ∀ x : Fin k, ∀ i, |(x.val:ℝ)*unitLog (wedgeEmb i) l.g| ≤ X)
    {b : Fin N → ℝ} (hu : ∀ i, InSpace m d (desc h p W) (piece n h p W s (b i)) E (U i)) :
    InSpace m (d+1) h s (E+X) (growBatch l U) := by
  rintro ⟨i,x,j⟩
  exact ⟨l.mem_unit (hu i j).1 x,lift_point l hp hw.le (hu i j).2 hx x⟩

lemma grow_size [NeZero k] [NeZero (lines n h p W s).card]
    (l : Digit m p k) {U : Fin (lines n h p W s).card → Batch}
    (hu : ∀ i, Fintype.card (U i).I =
      (piece n h p W s (sorted (lines n h p W s) i)).card*C) :
    Fintype.card (growBatch l U).I = s.card*(n*k*C) := by
  change Fintype.card (Σ i, Fin k × (U i).I) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,hu,
    ← mul_sum,← sum_mul,piece_total]
  ring

lemma grow_integral [NeZero k] [NeZero (lines n h p W s).card]
    (l : Digit m p k) {U : Fin (lines n h p W s).card → Batch}
    {F : ℝ → α × Fin n → Integral}
    (hu : ∀ i, ∀ g : Oˣ → ℂ, ∑ j, g ((U i).u j) =
      ∑ v ∈ piece n h p W s (sorted (lines n h p W s) i),
        F (sorted (lines n h p W s) i) v g)
    (g : Oˣ → ℂ) :
    ∑ j, g ((growBatch l U).u j) = ∑ x ∈ s, assemble l h W F x g := by
  rw [← clauses]
  change ∑ z : (Σ i, Fin k × (U i).I), g (l.unit ((U z.1).u z.2.2) z.2.1) = _
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  exact hu i (fun v => g (l.unit v x))

def FitsPrice (G k : ℕ) (K E W B D L M J M' : ℝ) (n : ℕ) :=
  2*(2*k*K)*(2*(L*widenBy E)) < exp ((G+1:ℝ)*W) ∧
  ∀ N : ℕ, N ≤ n → N*(2*D) + L ≤ J ∧ stepCost G N k B M ≤ M'

set_option maxRecDepth 4096 in
set_option maxHeartbeats 950000 in
theorem collect_next (hf : Frame D K) (l : Digit m p k) (hk : 0 < k)
    (hp : p.val = d) (hd : d < 3) (hE : 0 ≤ E)
    (hw : 0 < W) (hW : 1+4*(2*D*widenBy E)*(2*k*K) ≤ exp W)
    (hx : ∀ x : Fin k, ∀ i, |(x.val:ℝ)*unitLog (wedgeEmb i) l.g| ≤ X)
    (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hZ : 0 ≤ Z) (hB : 0 < B)
    (he : exp B ≤ k*γ^2) (hn : 0 < n)
    (hs : Space (d+1) A h s) (hA : n*W ≤ A)
    (hP : FitsPrice G k K E W B D L M J M' (s.card*n))
    (hh : ∀ a, ∃ F, Collection m d C (desc h p W) (piece n h p W s a) γ Z E L M F) :
    ∃ F, Collection m (d+1) (n*k*C) h s γ (rate (k*Z) B d) (E+X) J M' F := by
  choose F hF using hh
  let _ : NeZero k := ⟨hk.ne'⟩
  let _ : NeZero n := ⟨hn.ne'⟩
  refine ⟨assemble l h W F,⟨?_⟩⟩
  intro r hr hne
  let T := lines n h p W r
  let b := sorted T
  let _ : NeZero T.card := ⟨(card_pos.mpr (lines_ne hne)).ne'⟩
  choose U hu hc hi ha using fun i : Fin T.card =>
    (hF (b i)).realize _ (piece_mono hr _ _) (piece_ne (sorted_mem T i))
  refine ⟨growBatch l U,grow_housed l hp hw hx hu,grow_size l hc,grow_integral l hi,?_⟩
  have hs' : Space (d+1) A h r := ⟨fun x hx => hs.room _ (hr hx),
    fun x hx y hy => hs.gap x (hr hx) y (hr hy),
    fun x hx y hy => hs.unique x (hr hx) y (hr hy)⟩
  have hg : Gapped W b := sorted_gap hs' hp hw hA
  have h₁ := make_layout hf l hk hp hd hE hw hW hg hu
  have h₂ := h₁.raise (hg.clear hw.le hP.1) hL (by omega) hγ hZ hB he
    (fun i x => (ha i).shift l x)
  have h₃ := hP.2 T.card ((lines_bound n h p W r).trans (Nat.mul_le_mul_right _ (card_le_card hr)))
  exact h₂.mono le_rfl h₃.1 h₃.2

end
end Sixteen.Front.Patch

end

section
-- WidthPay
open Real Finset Filter
open scoped Classical
namespace Sixteen.Front.Patch
noncomputable section

variable {k n d C P : ℕ} {A R ε δ D B K W Z : ℝ}

lemma bins_late (hd : 0 < δ) (hB : 0 < B) (hw : 0 < W) (hb : W ≤ B*(1+δ/2)) :
    ∀ᶠ A : ℝ in atTop, 0 < ⌊A/W⌋₊ ∧ (⌊A/W⌋₊:ℝ)*W ≤ A ∧
      A/(1+δ) ≤ (⌊A/W⌋₊:ℝ)*B := by
  filter_upwards [eventually_ge_atTop W,
    (tendsto_id.const_mul_atTop (show 0 < δ/2 by positivity)).eventually
      (eventually_ge_atTop (W*(1+δ)))] with A hA h₂
  change W*(1+δ) ≤ δ/2*A at h₂
  have hA' := hw.trans_le hA
  refine ⟨Nat.floor_pos.mpr ((le_div_iff₀ hw).mpr (by simpa using hA)),
    (le_div_iff₀ hw).mp (Nat.floor_le (by positivity)),?_⟩
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < 1+δ/2 by positivity)
  have h₁ := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (A/W))
  have h₃ := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ (⌊A/W⌋₊:ℝ)*(1+δ) by positivity)
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right h₁.le (show 0 ≤ 1+δ by positivity)]

lemma new_stock (hZ : 0 < Z) (hB : 0 < B) (hA : 0 ≤ A) (hd : 0 < δ)
    (hC : Z*(d.factorial:ℝ)*(A/(1+δ))^d ≤ C)
    (hn : A/(1+δ) ≤ n*B) (k : ℕ) :
    rate (k*Z) B d * ((d+1).factorial:ℝ) * (A/(1+δ))^(d+1) ≤ ((n*k*C:ℕ):ℝ) := by
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,rate,pow_succ,
    Nat.cast_mul,Nat.cast_mul]
  have hd' : 0 < (d:ℝ)+1 := by positivity
  have he : k*Z/(B*(d+1))*(((d:ℝ)+1)*(d.factorial:ℝ))*
      ((A/(1+δ))^d*(A/(1+δ))) =
      ((k:ℝ)/B) * ((Z*d.factorial*(A/(1+δ))^d)*(A/(1+δ))) := by
    field_simp
  rw [he]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hC hn (by positivity) (by positivity))
    (show 0 ≤ (k:ℝ)/B by positivity)).trans_eq ?_
  field_simp

theorem charge_late (he : 0 < ε) (hB : 0 < B) (hw : 1 ≤ W) (hg : 8*log 65 ≤ W*ε)
    (hD : 0 ≤ D) (K E L : ℝ) (k : ℕ) :
    ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ ∃ G : ℕ, ∀ n : ℕ, (n:ℝ)*W ≤ R →
      FitsPrice G k K E W B D (L*R) (exp (ε/4*R)) ((4*D+L)*R) (exp (ε*R)) n := by
  have hw' := zero_lt_one.trans_le hw
  filter_upwards [eventually_ge_atTop W,eventually_beats_line (show 0 < ε/4 by positivity)
    (1+2*k),separate_price he hB hw' (2*(2*k*K)*(2*(L*widenBy E)))]
    with R hr hk ⟨G,hG,hG'⟩
  refine ⟨hw.trans hr,G,fun n hn => ⟨lt_of_eq_of_lt (by ring) hG,?_⟩⟩
  intro N hN
  have hN' : (N:ℝ)*W ≤ R :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) hw'.le).trans hn
  have h₁ := (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) N) hw).trans hN'
  have h₂ : (N:ℝ) ≤ 2*R := by linarith
  have h₃ : (65:ℝ)^N ≤ exp (ε/4*R) := by
    have he' : exp ((N:ℝ)*log 65) = (65:ℝ)^N := by rw [exp_nat_mul,exp_log (by norm_num)]
    rw [← he',exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) N),
      mul_le_mul_of_nonneg_right hN' he.le, mul_nonneg (hw'.trans_le hr).le he.le]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right h₂ hD],
    price4 he (hw.trans hr) h₂ h₃ hk.le hG'⟩

end
end Sixteen.Front.Patch

end

section
-- Program
open Real Finset Filter
open scoped Classical
namespace Sixteen.Front.Patch
noncomputable section

variable {m d P : ℕ} {γ δ ε : ℝ}

def Program (m d P : ℕ) (γ δ ε : ℝ) :=
  ∃ E Z L : ℝ, 0 ≤ E ∧ 0 < Z ∧ 0 ≤ L ∧ ∀ᶠ A : ℝ in atTop,
    ∃ C : ℕ, 0 < C ∧ Z*(d.factorial:ℝ)*(A/(1+δ))^d ≤ C ∧
    ∀ {α : Type} (h : α → Logs) (s : Finset α), s.card ≤ P →
       Space d A h s →
       ∃ F, Collection m d C h s γ Z E (L*(P*A)) (exp (ε*(P*A))) F

lemma program_zero (hm : 0 < m) (hγ : 0 < γ) (he : 0 < ε) (P : ℕ) (δ : ℝ) :
    Program m 0 P γ δ ε := by
  obtain ⟨E,hE,hr⟩ := base_caps hm
  refine ⟨E,1,0,hE.le,one_pos,le_rfl,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with A hA
  refine ⟨1,one_pos,by simp,?_⟩
  intro α h s _ hs
  rw [zero_mul]
  exact zero_case hγ.le (one_le_exp_iff.mpr (by positivity)) hr hs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem Program.succ (hm : 0 < m) (hP : 0 < P) (hd : d < 3) (hγ : 0 < γ)
    (hδ : 0 < δ) (he : 0 < ε) (ih : Program m d P γ δ (ε/4)) :
    Program m (d+1) P γ δ ε := by
  obtain ⟨E,Z,L,hE,hZ,hL,ih⟩ := ih
  obtain ⟨D,K,hf⟩ := frame_exists
  have hD := zero_lt_one.trans_le hf.cone
  obtain ⟨k,B,W,hk,hB,hW,hprice,hwb,hg,hstep⟩ := fine_widths (E:=E) hf he hγ
    (show 0 < δ/2 by positivity)
  have hw := zero_lt_one.trans_le hW
  let p : Fin 4 := ⟨d,by omega⟩
  obtain ⟨l⟩ := digit_exists hm hk p
  obtain ⟨X,hx,hcross⟩ := digit_cross l
  refine ⟨E+X,rate (k*Z) B d,4*D+L,by positivity,by unfold rate; positivity,by positivity,?_⟩
  have hh : Tendsto (fun A : ℝ => P*A) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  filter_upwards [ih,hh.eventually (charge_late he hB hW hg hD.le K E L k),
    bins_late hδ hB hw hwb,eventually_ge_atTop (0:ℝ)] with
    A ⟨C,hC,hC',hA⟩ ⟨_,G,hG⟩ ⟨hn,hn',hn''⟩ h₀
  let n := ⌊A/W⌋₊
  refine ⟨n*k*C,by unfold n; positivity,new_stock hZ hB h₀ hδ hC' hn'' k,?_⟩
  intro α h s hs ht
  have hsize : ((s.card*n:ℕ):ℝ)*W ≤ P*A := by
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul (Nat.cast_le.mpr hs) hn' (by positivity) (by positivity)
  refine collect_next hf l hk rfl hd hE hw hstep hcross hγ.le (by positivity) hZ.le
    hB hprice hn ht hn' (hG _ hsize) ?_
  intro a
  exact hA _ _ ((piece_card hw _).trans hs) (ht.piece rfl hw hn' _)

theorem program (hm : 0 < m) (hP : 0 < P) (hd : d ≤ 3)
    (hγ : 0 < γ) (hδ : 0 < δ) (he : 0 < ε) :
    Program m d P γ δ ε := by
  induction d generalizing ε with
  | zero => exact program_zero hm hγ he P δ
  | succ d ih =>
    exact Program.succ hm hP (by omega) hγ hδ he (ih (by omega) (by positivity))

end
end Sixteen.Front.Patch

end

section
-- CellSetup
open Real Finset CMGold Filter
open scoped Classical
namespace Sixteen.Front.Patch
noncomputable section

variable {m n : ℕ} {A T δ γ : ℝ}

def ceiling (T A : ℝ) (x : Cell) : Logs := fun i => T - x i*A

lemma cell_sum {x : Cell} (hx : x ∈ cells n) :
    ∑ i, (x i:ℝ) = n := by
  rw [Fin.sum_univ_four]
  exact_mod_cast (mem_cells _ _).mp hx

lemma cell_space (ha : 0 < A) (he : ((n:ℝ)+3)*A ≤ 4*T) :
    Space 3 A (ceiling T A) (cells n) := by
  constructor
  · intro x hx
    simp only [ceiling,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← sum_mul,cell_sum hx,Nat.cast_ofNat]
    linarith only [he]
  · intro x hx y hy i _ hi
    unfold ceiling at hi ⊢
    have he' : y i < x i := by
      have h : (y i:ℝ) < x i := lt_of_mul_lt_mul_right
        (show (y i:ℝ)*A < x i*A by linarith only [hi]) ha.le
      exact_mod_cast h
    have h : (y i:ℝ)+1 ≤ x i := by exact_mod_cast he'
    linarith only [mul_le_mul_of_nonneg_right h ha.le]
  intro x hx y hy hs
  have ht (i : Fin 4) (hi : i.val < 3) : x i = y i := by
    have hk := hs i hi
    simp only [ceiling,sub_right_inj,mul_left_inj' ha.ne',Nat.cast_inj] at hk
    exact hk
  have h₀ := ht 0 (by decide)
  have h₁ := ht 1 (by decide)
  have h₂ := ht 2 (by decide)
  have hx' := (mem_cells _ _).mp hx
  have hy' := (mem_cells _ _).mp hy
  ext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · change x 3 = y 3
    omega

lemma cells_many (n : ℕ) : (n:ℝ)^3 ≤ 6*((cells n).card:ℝ) := by
  rw [card_cells]
  have hc := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ n+3 by omega)
  rw [Nat.add_sub_cancel,Nat.factorial_succ (n+2),Nat.factorial_succ (n+1),Nat.factorial_succ n] at hc
  have hff := Nat.factorial_pos n
  have hi : (n+3).choose 3 * 6 = (n+3)*(n+2)*(n+1) := by
    apply mul_right_cancel₀ hff.ne'
    change (n+3).choose 3 * 6 * n.factorial = _
    rw [show 6 = Nat.factorial 3 by decide,hc]
    ring
  exact_mod_cast (show n^3 ≤ 6 * (n+3).choose 3 by
    rw [mul_comm,hi,pow_succ,sq]
    gcongr <;> omega)

lemma cells_stock {Z : ℝ} {C : ℕ} (hz : 0 < Z) (hd : 0 < δ) (ha : 0 < A)
    (hC : Z*((3:ℕ).factorial:ℝ)*(A/(1+δ))^3 ≤ C) :
    Z*(n*A/(1+δ))^3 ≤ ((cells n).card:ℝ)*C := by
  have hn := mul_le_mul_of_nonneg_right (cells_many n)
    (show 0 ≤ Z*(A/(1+δ))^3 by positivity)
  norm_num [Nat.factorial] at hC
  rw [mul_div_assoc,mul_pow]
  linarith only [hn,mul_le_mul_of_nonneg_left hC
    (Nat.cast_nonneg (α:=ℝ) (cells n).card)]

end
end Sixteen.Front.Patch

end

section
-- MassPrice
open Real Finset CMGold
open scoped Classical
namespace Sixteen.Front.Patch
noncomputable section

variable {m k B n : ℕ} {L M Z γ R D r : ℝ} {θ : Freq}
  {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {s : Finset (AddChar G ℂ)} {V : Batch}

lemma priced {f : Freq → ℝ} (h : Priced V.u 3 γ Z f) (hz : 0 < Z)
    (ξ : AddChar G ℂ)
    (hs : Z*R^3 ≤ Fintype.card V.I*(V.intensity φ z ξ-γ)) :
    exp (2*R) ≤ f (pull φ z ξ) := by
  obtain ⟨h₁,h₂⟩ := h (pull φ z ξ)
  have ht := (margin_score φ z ξ V.u γ).trans (h₂ (pull_unit φ z ξ)).1
  have hu : R^3 ≤ heat (f (pull φ z ξ))^3 := by
    apply le_of_mul_le_mul_left _ hz
    unfold Batch.intensity Batch.raw at hs
    linarith only [ht,hs]
  rw [← unheat (zero_lt_one.trans_le h₁),exp_le_exp]
  have hp : R ≤ heat (f (pull φ z ξ)) := by
    by_contra! hn
    exact hu.not_gt (pow_lt_pow_left₀ hn (heat_nonneg h₁) (by decide))
  linarith only [hp]

theorem packing (h : Cert m V.u 3 γ Z L M) (hz : 0 < Z)
    (ht : ∀ W, Inside m V.u L W → ∀ x ∈ W, ht x ≤ n)
    (hd : Degree (pull φ z) s B D) (hD : 0 ≤ D) (hn : 0 < n)
    (hk : 2*tally n k * cost n B k ≤ 1)
    (hs : ∀ ξ ∈ s, Z*R^3 ≤ Fintype.card V.I*(V.intensity φ z ξ-γ)) :
    (s.card:ℝ)*exp (2*R) ≤ M*(2*tally n k*D) := by
  obtain ⟨f,hf,h⟩ := h
  have ha := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (tally_positive (n:=n) (k:=k)).le) hD
  refine le_trans ?_ (h.mass φ z s ha
    (fun W hw => hd.packing hD (fun i _ => pull_unit _ _ i) hn hk (ht _ hw)))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun ξ hξ => priced hf hz ξ (hs ξ hξ)

def tweak (V : Batch) (a : Oˣ) : Batch where
  I := V.I
  u := byUnit V.u a

theorem tweak_price (V : Batch) (a : Oˣ) (φ : O →+ G) (z : O) (ξ : AddChar G ℂ) :
    (tweak V a).intensity φ (z*(a⁻¹:Oˣ).val) ξ = V.intensity φ z ξ := by
  refine expect_congr rfl fun i _ => ?_
  have hh := pull_norm (u:=(tweak V a).u) φ (z*(a⁻¹:Oˣ).val) ξ i
  have he : sumPhase (tweak V a).u (pull φ (z*(a⁻¹:Oˣ).val) ξ) i =
      sumPhase V.u (pull φ z ξ) i := by
    refine sum_congr rfl fun j _ => ?_
    simp only [pull_eval,tweak,byUnit,Units.val_mul]
    rw [show z*(a⁻¹:Oˣ).val*(direction i*((V.u j:O)*a)) =
        z*(direction i*(V.u j:O))*((a⁻¹:Oˣ).val*a) by ring,Units.inv_mul,mul_one]
  rw [he,pull_norm] at hh
  exact mul_left_cancel₀ (by positivity : (Fintype.card V.I:ℝ) ≠ 0) hh.symm

end
end Sixteen.Front.Patch

end

section
-- Reposition
open Real CMGold Finset
open scoped Classical
namespace Sixteen.Front.Patch
noncomputable section

variable {α : Type} {s : Finset α} {h : α → Logs}
  {m : ℕ} {K' E T A t : ℝ} {u : Oˣ} {V : Batch}

def Rounds (m : ℕ) (K' : ℝ) :=
  ∀ x : Logs, ∑ i, x i = 0 →
    ∃ w : Oˣ, w ∈ coneE (frozenLevel m) ∧ ∀ i, |unitLog (wedgeEmb i) w - x i| ≤ K'

def Region (h : α → Logs) (s : Finset α) (T t : ℝ) :=
  ∃ b : Logs, ∑ i, b i = 4*t ∧ (∀ i, b i ≤ T) ∧ ∀ x ∈ s, ∀ i, h x i ≤ b i

lemma neg_log (w : Oˣ) (i) :
    unitLog (wedgeEmb i) w⁻¹ = -unitLog (wedgeEmb i) w := by
  have he := unitLog_mul (wedgeEmb i) w w⁻¹
  rw [mul_inv_cancel] at he
  have h₁ : unitLog (wedgeEmb i) 1 = 0 := by simp [unitLog]
  linarith only [he,h₁]

theorem reposition (hr : Rounds m K') (hs : InSpace m 3 h s E V)
    (hg : Region h s T t) :
    ∃ w : Oˣ, ‖emb (w:O)‖ ≤ exp (T-t+K') ∧
      Cap (tweak V w⁻¹).u m 3 (fun _ => t) (E+K') := by
  obtain ⟨b,hb,hb',ha⟩ := hg
  obtain ⟨w,hw,hx⟩ := hr (fun i => b i-t) (by
    rw [sum_sub_distrib,hb,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; norm_num)
  refine ⟨w,unit_bound hw (fun i => by linarith only [(abs_le.mp (hx i)).2,hb' i]),
    fun j => (coneE _).mul_mem (hs j).1 ((coneE _).inv_mem hw),?_,?_⟩
  · intro i j
    obtain ⟨x,hmem,hl,_⟩ := (hs j).2
    change unitLog _ (V.u j * w⁻¹) ≤ _
    rw [unitLog_mul,neg_log]
    linarith only [(abs_le.mp (hx i)).1,hl i,ha x hmem i]
  intro i hi hi'
  omega

theorem InSpace.safe {s : Finset Cell} (hs : InSpace m 3 (ceiling T A) s E V) (hA : 0 ≤ A) :
    V.safe m (T+E) := by
  intro i
  obtain ⟨v,_,hl,_⟩ := (hs i).2
  refine ⟨(hs i).1,unit_bound (hs i).1 (fun j => ?_)⟩
  exact (hl j).trans (add_le_add_left (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hA)) E)

lemma region_of {s : Finset Cell} (hA : 0 ≤ A) (c : Logs) (hc : ∀ i, 0 ≤ c i)
    (he : 4*T-(∑ i, c i)*A = 4*t)
    (hs : ∀ x ∈ s, ∀ i, c i ≤ (x i:ℝ)) :
    Region (ceiling T A) s T t := by
  refine ⟨fun i => T-c i*A,?_,fun i => sub_le_self _ (mul_nonneg (hc i) hA),?_⟩
  · rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul]
    norm_num; exact he
  exact fun x hx i => sub_le_sub_left (mul_le_mul_of_nonneg_right (hs x hx i) hA) _

end
end Sixteen.Front.Patch

end

section
-- Contour
open Real Finset CMGold Filter
open scoped Classical
namespace Sixteen.Front.Patch
noncomputable section

variable {δ T t J E L : ℝ}

def Clear (δ t E L : ℝ) :=
  (horizon t:ℝ) ≤ exp ((1+δ/4)*t) ∧ geoConst K*L*exp (t+E) ≤ size δ t ∧
  ∃ k, 2*tally (size δ t) k ≤ exp (8*((1+3*δ)*t)) ∧
    2*tally (size δ t) k * cost (size δ t) (horizon t) k ≤ 1

lemma clear_eventually (hd : 0 < δ) (J E : ℝ) (hj : 0 ≤ J) :
    ∀ᶠ t : ℝ in atTop, ∀ L, L ≤ J*t → Clear δ t E L := by
  obtain ⟨k,hk⟩ := bandwidth hd
  filter_upwards [hk,horizon_bound hd,buffer_small (geoConst K*J) E hd] with
    t ht hh hb L hl
  refine ⟨hh,?_,k,ht.1,ht.2 _ hh⟩
  have hg := geoConst_pos K
  refine le_trans ?_ (hb.le.trans (size_floor δ t))
  linarith only [mul_le_mul_of_nonneg_left hl
    (show 0 ≤ geoConst K*exp (t+E) by positivity)]

lemma clear_interval (hd : 0 < δ) (J E : ℝ) (hj : 0 ≤ J) :
    ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, T ≤ 4*t → ∀ L : ℝ, L ≤ J*T → Clear δ t E L := by
  obtain ⟨r,hr⟩ := eventually_atTop.1 (clear_eventually hd (4*J) E (by positivity))
  filter_upwards [eventually_ge_atTop (4*r)] with T hT t ht L hl
  exact hr t (by linarith) L (by linarith only [mul_le_mul_of_nonneg_left ht hj,hl])

variable {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {s : Finset (AddChar G ℂ)} {V : Batch}
  {m Q : ℕ} {D γ R Z M : ℝ}

theorem Clear.count (hc : Clear δ t E L)
    (hv : Cap V.u m 3 (fun _ => t) E)
    (hf : Cert m V.u 3 γ Z L M) (hz : 0 < Z) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hd : Degree (pull φ z) s (horizon t) D) (hD : 0 ≤ D)
    (hs : ∀ ξ ∈ s, Z*(4*R)^3 ≤ Fintype.card V.I*(V.intensity φ z ξ-γ)) :
    (s.card:ℝ)*exp (8*R) ≤ M*(exp (8*((1+3*δ)*t))*D) := by
  obtain ⟨_,hh,k,hk,hk'⟩ := hc
  have ht : ∀ W, Inside m V.u L W → ∀ x ∈ W, CMGold.ht x ≤ size δ t := by
    intro W hw x hx
    have hh' := (ht_le_norm_emb _).trans (mul_le_mul_of_nonneg_left
      (hv.word_norm hw hL hx) (geoConst_pos K).le)
    rw [mul_assoc] at hh
    exact hh'.trans hh
  rw [show 8*R = 2*(4*R) by ring]
  exact (packing hf hz ht hd hD (size_pos δ t) hk' hs).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hD) hM)

end
end Sixteen.Front.Patch

end

section
-- Restrict
open Real Finset CMGold
open scoped Classical
namespace Sixteen.Front.Patch
noncomputable section

variable {α : Type} {l : Finset α} {h : α → Logs}
  {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {s : Finset (AddChar G ℂ)} {V : Batch} {θ : Freq} {ρ : AddChar G ℂ → Freq}
  {m Q H : ℕ} {D γ R Z M δ T t K' E L : ℝ}

lemma Clear.space (hc : Clear δ t (E+K') L) (ht : t ≤ T) (ht' : 0 ≤ t)
    (hd : 0 < δ) (hK : K' ≤ δ*T) (hr : Room δ T H) :
    spanRadius (T-t+K') (horizon t) ≤ H := by
  have hg := geoConst_pos K
  refine le_trans ?_ hr
  unfold spanRadius
  refine (mul_le_mul_of_nonneg_left hc.1 (by positivity)).trans ?_
  rw [← mul_assoc (geoConst K),mul_assoc ((geoConst K)*(geoConst K)),← exp_add,← sq]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left ht hd.le,hK,mul_nonneg hd.le ht']

theorem sub_count (hk : Rounds m K') (hd : 0 < δ)
    (hc : Clear δ t (E+K') L) (ht : t ≤ T) (ht' : 0 ≤ t)
    (hK : K' ≤ δ*T) (hr : Room δ T H) (hQ : Q ≤ exp (4*t))
    (hv : InSpace m 3 h l E V) (hg : Region h l T t)
    (hf : Cert m V.u 3 γ Z L M) (hz : 0 < Z) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hu : ∀ x, ‖θ x‖ = 1) (ha : Approx H Q θ ρ (pull φ z) s D) (hD : 0 ≤ D)
    (hs : ∀ ξ ∈ s, Z*(4*R)^3 ≤ Fintype.card V.I*(V.intensity φ z ξ-γ)) :
    (s.card:ℝ)*exp (8*R) ≤ M*(exp (8*((1+3*δ)*t))*D) := by
  obtain ⟨w,hw,hw'⟩ := reposition hk hv hg
  have he := ha.twistPhase hw (hc.space ht ht' hd hK hr) Subset.rfl
  have hm := he.degree (fun y => hu _) (denHeight_gt hQ) (Nat.le_ceil _)
  refine hc.count (V:=tweak V w⁻¹) hw' (hf.by_unit _) hz hL hM hm hD ?_
  intro ξ hξ
  have hh := tweak_price V w⁻¹ φ z ξ
  rw [inv_inv] at hh
  rw [hh]
  exact hs ξ hξ

end
end Sixteen.Front.Patch

end

section
-- Revenue
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {α β : Type} {l s : Finset α} {h : α → Logs}
  {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {a : Finset (AddChar G ℂ)} {V : Batch} {θ : Freq} {ρ : AddChar G ℂ → Freq}
  {m C Q H : ℕ} {D γ R Z M δ T t K' E L : ℝ} {F : α → Integral}

def gain (F : α → Integral) (s : Finset α) (C : ℕ) (γ : ℝ) (η : Freq) : ℝ :=
  (𝔼 i : Fin 8, ‖∑ x ∈ s, F x (fun u => η (direction i * (u:O)))‖) -
    ∑ _x ∈ s, (C:ℝ)*γ

lemma gain_empty (F : α → Integral) (C : ℕ) (γ : ℝ) (η : Freq) :
    gain F ∅ C γ η = 0 := by simp [gain]

lemma gain_realize (hh : Fintype.card V.I = s.card * C)
    (hl : ∀ g : Oˣ → ℂ, ∑ i, g (V.u i) = ∑ x ∈ s, F x g)
    (φ : O →+ G) (z : O) (ξ : AddChar G ℂ) :
    gain F s C γ (pull φ z ξ) =
      (Fintype.card V.I:ℝ)*(V.intensity φ z ξ-γ) := by
  unfold gain
  rw [mul_sub,sum_const,nsmul_eq_mul,← mul_assoc,
    ← Nat.cast_mul,← hh,Batch.intensity,score,mul_expect]
  congr 1
  refine expect_congr rfl fun i _ => ?_
  rw [← hl]
  exact pull_norm φ z ξ i

lemma Collection.upper (hc : Collection m 3 C h s γ Z E L M F)
    (hγ : 0 ≤ γ) (hl : l ⊆ s) (φ : O →+ G) (z : O) (ξ : AddChar G ℂ) :
    gain F l C γ (pull φ z ξ) ≤ l.card*(C:ℝ) := by
  rcases l.eq_empty_or_nonempty with rfl|he
  · simp [gain_empty]
  obtain ⟨W,_,hw,hw',_⟩ := hc.realize l hl he
  rw [gain_realize hw hw',← Nat.cast_mul,← hw]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) ((sub_le_self _ hγ).trans (W.intensity_le _ _ _))

variable [DecidableEq β]

def part (s : Finset α) (c : α → β) (j : β) := s.filter fun i => c i = j

lemma part_sub (s : Finset α) (c : α → β) (j : β) : part s c j ⊆ s :=
  filter_subset _ _

lemma distribute [Fintype β] (c : α → β) (η : Freq) :
    gain F s C γ η ≤ ∑ j, gain F (part s c j) C γ η := by
  simp only [gain,part,sum_sub_distrib,sum_fiberwise,← expect_sum_comm]
  refine sub_le_sub ?_ le_rfl
  refine expect_le_expect fun i _ => ?_
  simpa only [sum_fiberwise] using norm_sum_le (univ : Finset β)
    (fun j => ∑ x ∈ s with c x = j, F x (fun u => η (direction i * (u:O))))

end
end Sixteen.Front.Patch

end

section
-- Mosaic
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {α β : Type} {l s : Finset α} {h : α → Logs}
  {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {a : Finset (AddChar G ℂ)} {V : Batch} {θ : Freq} {ρ : AddChar G ℂ → Freq}
  {m C Q H : ℕ} {D γ R Z M δ T t K' E L : ℝ} {F : α → Integral}
variable {J : ℕ} {b : ℝ}

def Mosaic (h : α → Logs) (s : Finset α) (T t : ℝ) (J : ℕ) (b : ℝ) :=
  ∃ c : α → Option (Fin J), ((part s c none).card:ℝ) ≤ s.card*b ∧
    ∀ j, Region h (part s c (some j)) T t

lemma find_part (hc : Collection m 3 C h s γ Z E L M F)
    (hγ : 0 ≤ γ) (c : α → Option (Fin J)) (η : AddChar G ℂ)
    (hm : ((part s c none).card:ℝ) ≤ s.card*b)
    (hh : s.card*(C:ℝ)*b+J*(Z*(4*R)^3) < gain F s C γ (pull φ z η)) :
    ∃ j, Z*(4*R)^3 < gain F (part s c (some j)) C γ (pull φ z η) := by
  have hu := (hc.upper hγ (part_sub s c none) φ z η).trans
    (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))
  have hl := hh.trans_le (distribute c _)
  rw [Fintype.sum_option] at hl
  by_contra! hn
  have ht := sum_le_sum (s:=univ) (fun i _ => hn i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  linarith only [hu,hl,ht]

lemma approx_sub {a' : Finset (AddChar G ℂ)} (ha : Approx H Q θ ρ (pull φ z) a D)
    (hsub : a' ⊆ a) : Approx H Q θ ρ (pull φ z) a' D := by
  intro i hi
  obtain ⟨h₁,h₂,h₃⟩ := ha i (hsub hi)
  exact ⟨h₁,h₂,(Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hsub))).trans h₃⟩

lemma union_mass {β : Type} [Fintype β] {X : Type} {A : Finset X} {Y Y' : ℝ}
    (hy : 0 ≤ Y) (g : β → Finset X) (hc : ∀ x ∈ A, ∃ j, x ∈ g j)
    (hb : ∀ j, (g j).card * Y ≤ Y') :
    A.card * Y ≤ Fintype.card β * Y' := by
  have hh : A ⊆ univ.biUnion g := by
    intro x hx
    obtain ⟨j,hj⟩ := hc x hx
    exact mem_biUnion.mpr ⟨j,mem_univ _,hj⟩
  have hl := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_card hh).trans card_biUnion_le)) hy
  rw [Nat.cast_sum,sum_mul] at hl
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    hl.trans (sum_le_sum fun i _ => hb i)

end
end Sixteen.Front.Patch

end

section
-- MosaicCount
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {α β : Type} {l s : Finset α} {h : α → Logs}
  {G : Type} [AddCommGroup G] [Fintype G] {φ : O →+ G} {z : O}
  {a : Finset (AddChar G ℂ)} {V : Batch} {θ : Freq} {ρ : AddChar G ℂ → Freq}
  {m C Q H : ℕ} {D γ R Z M δ T t K' E L : ℝ} {F : α → Integral}
variable {J : ℕ} {b r : ℝ}

theorem mosaic_count (hk : Rounds m K') (hd : 0 < δ)
    (hc : Clear δ t (E+K') L) (ht : t ≤ T) (ht' : 0 ≤ t)
    (hK : K' ≤ δ*T) (hr : Room δ T H) (hQ : Q ≤ exp (4*t))
    (hv : Collection m 3 C h s γ Z E L M F) (hg : Mosaic h s T t J b)
    (hz : 0 < Z) (hL : 0 ≤ L) (hM : 0 ≤ M) (hγ : 0 ≤ γ) (hR : 0 ≤ R)
    (hu : ∀ x, ‖θ x‖ = 1) (ha : Approx H Q θ ρ (pull φ z) a D) (hD : 0 ≤ D)
    (hs : ∀ ξ ∈ a, s.card*(C:ℝ)*b+J*(Z*(4*R)^3) < gain F s C γ (pull φ z ξ)) :
    (a.card:ℝ)*exp (8*R) ≤ J*(M*(exp (8*((1+3*δ)*t))*D)) := by
  obtain ⟨c,hm,hh⟩ := hg
  let g (j : Fin J) := a.filter fun ξ =>
    Z*(4*R)^3 < gain F (part s c (some j)) C γ (pull φ z ξ)
  rw [← Fintype.card_fin J]
  refine union_mass (exp_pos _).le g ?_ ?_
  · intro ξ hξ
    obtain ⟨j,hj⟩ := find_part hv hγ c ξ hm (hs ξ hξ)
    exact ⟨j,mem_filter.mpr ⟨hξ,hj⟩⟩
  intro j
  rcases (part s c (some j)).eq_empty_or_nonempty with he|he
  · have he' : g j = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ξ hξ
      have hn := (mem_filter.mp hξ).2
      rw [he,gain_empty] at hn
      exact hn.not_ge (by positivity)
    rw [he',card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨U,hi,hn,hl,hf⟩ := hv.realize _ (part_sub _ _ _) he
  refine sub_count hk hd hc ht ht' hK hr hQ hi (hh j) hf hz hL hM hu
    (approx_sub ha (filter_subset _ _)) hD ?_
  intro ξ hξ
  rw [← gain_realize hn hl]
  exact (mem_filter.mp hξ).2.le

lemma enough (hn : Fintype.card V.I = s.card*C)
    (hl : ∀ g : Oˣ → ℂ, ∑ i, g (V.u i) = ∑ x ∈ s, F x g)
    (ξ : AddChar G ℂ) (ht : γ+b+J*r^3 < V.intensity φ z ξ)
    (hr : Z*(4*R)^3 ≤ s.card*(C:ℝ)*r^3) :
    s.card*(C:ℝ)*b+J*(Z*(4*R)^3) < gain F s C γ (pull φ z ξ) := by
  rw [gain_realize hn hl]
  have he : 0 < (s.card:ℝ)*C := by rw [← Nat.cast_mul,← hn]; positivity
  rw [hn,Nat.cast_mul]
  linarith only [mul_lt_mul_of_pos_left ht he,mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg J)]

end
end Sixteen.Front.Patch

end

section
-- ReflectCell
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {n : ℕ} {s : Finset Cell} {b : ℝ}

lemma cells_few (n : ℕ) : 6*((cells n).card:ℝ) ≤ ((n:ℝ)+3)^3 := by
  rw [card_cells]
  have hc := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ n+3 by omega)
  rw [Nat.add_sub_cancel,Nat.factorial_succ (n+2),Nat.factorial_succ (n+1),Nat.factorial_succ n] at hc
  have hff := Nat.factorial_pos n
  have hi : (n+3).choose 3 * 6 = (n+3)*(n+2)*(n+1) := by
    apply mul_right_cancel₀ hff.ne'
    change (n+3).choose 3 * 6 * n.factorial = _
    rw [show 6 = Nat.factorial 3 by decide,hc]
    ring
  exact_mod_cast (show 6 * (n+3).choose 3 ≤ (n+3)^3 by
    rw [mul_comm,hi,pow_succ,sq]
    gcongr <;> omega)

lemma inside_box (hs : s ⊆ cells n) (c : Cell) (hc : ∀ x ∈ s, ∀ i, x i ≤ c i) :
    s.card ≤ (cells ((∑ i, c i)-n)).card := by
  let f (x : Cell) : Cell := fun i => c i - x i
  refine card_le_card_of_injOn f ?_ ?_
  · intro x hx
    rw [mem_coe,mem_cells,Fin.sum_univ_four]
    have he := (mem_cells _ _).mp (hs hx)
    have h₀ := hc x hx 0
    have h₁ := hc x hx 1
    have h₂ := hc x hx 2
    have h₃ := hc x hx 3
    unfold f
    omega
  intro x hx y hy he
  ext i
  have ht := congrFun he i
  have h₁ := hc x hx i
  have h₂ := hc y hy i
  unfold f at ht
  omega

lemma small_box (hs : s ⊆ cells n) (c : Logs) (hc : ∀ x ∈ s, ∀ i, (x i:ℝ) ≤ c i)
    (hb : 0 ≤ b) (hk : (∑ i, c i)+3 ≤ n+b*n) :
    (s.card:ℝ) ≤ (cells n).card*b^3 := by
  rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp only [card_empty,Nat.cast_zero]; positivity
  let d : Cell := fun i => ⌊c i⌋₊
  have hd (y) (hy : y ∈ s) (i) : y i ≤ d i := Nat.le_floor (hc y hy i)
  have he : n ≤ ∑ i, d i := by
    have hi : ∑ i, x i = n := by rw [Fin.sum_univ_four]; exact (mem_cells _ _).mp (hs hx)
    rw [← hi]
    exact sum_le_sum fun i _ => hd x hx i
  have hj : (∑ i, (d i:ℝ)) ≤ ∑ i, c i := sum_le_sum fun i _ =>
    Nat.floor_le ((Nat.cast_nonneg _).trans (hc x hx i))
  have hl : (((∑ i, d i)-n:ℕ):ℝ)+3 ≤ b*n := by
    rw [Nat.cast_sub he,Nat.cast_sum]
    linarith only [hj,hk]
  have hu := (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (inside_box hs d hd)) (by norm_num : (0:ℝ) ≤ 6)).trans
    ((cells_few _).trans (pow_le_pow_left₀ (by positivity) hl 3))
  rw [mul_pow] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left (cells_many n) (pow_nonneg hb 3)]

end
end Sixteen.Front.Patch

end

section
-- Subdivision
open Real CMGold Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Patch
noncomputable section

variable {n J : ℕ} {b u A T t : ℝ} {β : Type} [Fintype β]

def CoversCell (c : Logs) (x : Cell) := ∀ i, c i ≤ (x i:ℝ)

theorem subdivide (hA : 0 ≤ A) (c : β → Logs) (hj : Fintype.card β = J)
    (hc : ∀ j i, 0 ≤ c j i) (he : ∀ j, ∑ i, c j i = u) (hu : 4*T-u*A = 4*t)
    (hm : ∀ s ⊆ cells n, (∀ x ∈ s, ∀ j, ¬ CoversCell (c j) x) →
      (s.card:ℝ) ≤ (cells n).card*b) :
    Mosaic (ceiling T A) (cells n) T t J b := by
  let e := Fintype.equivFinOfCardEq hj
  let d (x : Cell) := if hx : ∃ j, CoversCell (c j) x
    then some (e hx.choose) else none
  refine ⟨d,hm _ (part_sub _ _ _) ?_,?_⟩
  · intro x hx j h
    have h₁ := (mem_filter.mp hx).2
    have h₂ : ∃ j, CoversCell (c j) x := ⟨_,h⟩
    simp [d,h₂] at h₁
  intro j
  refine region_of hA (c (e.symm j)) (hc _) (by rw [he]; exact hu) ?_
  intro x hx
  have hf := (mem_filter.mp hx).2
  simp only [d] at hf
  split at hf
  · rename_i h
    have hl := Option.some.inj hf
    rw [← hl,e.symm_apply_apply]
    exact h.choose_spec
  contradiction

lemma box_union {s : Finset Cell} (hs : s ⊆ cells n) (d : β → Logs)
    (ht : ∀ x ∈ s, ∃ j, ∀ i, (x i:ℝ) ≤ d j i)
    (hb : 0 ≤ b) (hk : ∀ j, (∑ i, d j i)+3 ≤ n+b*n) :
    (s.card:ℝ) ≤ (cells n).card*(Fintype.card β*b^3) := by
  let g (j : β) := s.filter fun x => ∀ i, (x i:ℝ) ≤ d j i
  have he : ∀ x ∈ s, ∃ j, x ∈ g j := by
    intro x hx
    obtain ⟨j,hj⟩ := ht x hx
    exact ⟨j,mem_filter.mpr ⟨hx,hj⟩⟩
  have hi := union_mass (zero_le_one' ℝ) g he (Y':=(cells n).card*b^3) (by
    intro j
    rw [mul_one]
    exact small_box ((filter_subset _ _).trans hs) (d j)
      (fun x hx => (mem_filter.mp hx).2) hb (hk j))
  linarith only [hi]

end
end Sixteen.Front.Patch

end
