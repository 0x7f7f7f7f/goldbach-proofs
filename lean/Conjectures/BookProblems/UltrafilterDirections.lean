import Mathlib

/-!
Two complementary bounds for ultrafilter limits under the continuum hypothesis.

Motivated by J. E. Vaughan, Open Problems in Topology II, Chapter 29, 518 and
519. The Goldbach formulations follow The Formal Conjectures Authors,
google-deepmind/formal-conjectures, Apache-2.0, at revision
3bc39c3ca064f803f3c959ece04039846e6b3b33, OpenProblemsInTopologyII/Chapter29.lean.
Classical context includes Ginsburg and Saks on powers and small spaces,
van Douwen on products, and García-Ferreira and Tomita on ultrafilter limits
in countably compact groups. We do not decide either question in ZFC.

The graph topology of convergence requirements enters through complete
decreasing filtrations. The construction treats countably many active
functionals at each stage. Natural letters provide a common sequence,
and later letters close the group under selected subsequential limits.
-/

open Filter

namespace CHSeq

variable {E : Type} [AddCommGroup E]

/-- Repeat each center until the next prescribed depth to apply completeness. -/
private theorem complete_subsequence (U : ℕ → AddSubgroup E) (mono : Antitone U)
    (complete : ∀ v : ℕ → E, (∀ n, v (n+1) - v n ∈ U n) →
      ∃ y : E, ∀ n, y - v n ∈ U n)
    (r : ℕ → ℕ) (hr : StrictMono r) (v : ℕ → E)
    (hv : ∀ n, v (n+1) - v n ∈ U (r n)) :
    ∃ y : E, ∀ n, y - v n ∈ U (r n) := by
  have ex (j : ℕ) : ∃ n, j ≤ r n := ⟨j, hr.id_le j⟩
  let f (j : ℕ) := Nat.find (ex j)
  have le (j : ℕ) : j ≤ r (f j) := Nat.find_spec (ex j)
  have inv (n : ℕ) : f (r n) = n :=
    (Nat.find_eq_iff (ex (r n))).mpr ⟨le_rfl, fun _ h => not_le_of_gt (hr h)⟩
  have step (j : ℕ) : v (f (j+1)) - v (f j) ∈ U j := by
    have lo : f j ≤ f (j+1) := Nat.find_min' (ex j) ((Nat.le_succ j).trans (le (j+1)))
    have hi : f (j+1) ≤ f j + 1 :=
      Nat.find_min' (ex (j+1)) ((le j).trans_lt (hr (Nat.lt_succ_self (f j))))
    rcases lo.eq_or_lt with h | h
    · rw [h, sub_self]
      exact (U j).zero_mem
    · rw [show f (j+1) = f j + 1 from le_antisymm hi h]
      exact mono (le j) (hv (f j))
  obtain ⟨y, hy⟩ := complete (fun j => v (f j)) step
  exact ⟨y, fun n => by simpa only [inv] using hy (r n)⟩

/-- A pointwise stabilizing sequence on a complete open subgroup stabilizes
uniformly on some smaller open subgroup. The proof constructs nested cosets
on which progressively later pairs of characters disagree. -/
private theorem uniform_tail (U : ℕ → AddSubgroup E) (mono : Antitone U)
    (complete : ∀ v : ℕ → E, (∀ n, v (n+1) - v n ∈ U n) →
      ∃ y : E, ∀ n, y - v n ∈ U n)
    (h : ℕ → (E →+ ZMod 2)) (cont : ∀ i, ∃ n, U n ≤ (h i).ker)
    (m : ℕ) (pt : ∀ x ∈ U m, ∃ z, ∀ᶠ i in atTop, h i x = z) :
    ∃ n t : ℕ, ∀ j ≥ n, ∀ x ∈ U t, h n x = h j x := by
  by_contra! bad
  have shrink : ∀ (n : ℕ) (s : ℕ × E), ∃ t : ℕ × E,
      s.1 < t.1 ∧ t.2 - s.2 ∈ U s.1 ∧
      ∀ z, z - t.2 ∈ U t.1 → ∃ j ≥ n, h n z ≠ h j z := by
    rintro n ⟨r, v⟩
    obtain ⟨j, hj, x, hx, hne⟩ := bad n r
    obtain ⟨w, hw, hn⟩ : ∃ w, w - v ∈ U r ∧ h n w ≠ h j w := by
      by_cases he : h n v = h j v
      · exact ⟨x + v, by simpa using hx, by simpa [map_add, he] using hne⟩
      · exact ⟨v, by simp, he⟩
    obtain ⟨a, ha⟩ := cont n
    obtain ⟨b, hb⟩ := cont j
    let u := max (r + 1) (max a b)
    refine ⟨(u, w), (Nat.lt_succ_self r).trans_le (le_max_left _ _), hw, ?_⟩
    intro z hz
    have hab : max a b ≤ u := le_max_right _ _
    have hz₁ : h n (z - w) = 0 := ha (mono ((le_max_left _ _).trans hab) hz)
    have hz₂ : h j (z - w) = 0 := hb (mono ((le_max_right _ _).trans hab) hz)
    rw [map_sub, sub_eq_zero] at hz₁ hz₂
    exact ⟨j, hj, by rwa [hz₁, hz₂]⟩
  choose step hstep using shrink
  let s : ℕ → ℕ × E := Nat.rec (m, 0) step
  have inc : StrictMono (fun n => (s n).1) :=
    strictMono_nat_of_lt_succ fun n => (hstep n (s n)).1
  obtain ⟨y, hy⟩ := complete_subsequence U mono complete _ inc (fun n => (s n).2)
    (fun n => (hstep n (s n)).2.1)
  have hy₀ : y ∈ U m := by
    have : y - 0 ∈ U m := hy 0
    rwa [sub_zero] at this
  obtain ⟨z, hz⟩ := pt y hy₀
  obtain ⟨n, ht⟩ := eventually_atTop.mp hz
  obtain ⟨j, hj, hne⟩ := (hstep n (s n)).2.2 y (hy (n+1))
  exact hne ((ht n le_rfl).trans (ht j hj).symm)

/-- Each open subgroup has a witness to discontinuity on which infinitely
many of the continuous characters vanish. -/
private theorem frequent_zero (U : ℕ → AddSubgroup E) (mono : Antitone U)
    (complete : ∀ v : ℕ → E, (∀ n, v (n+1) - v n ∈ U n) →
      ∃ y : E, ∀ n, y - v n ∈ U n)
    (L : E →+ ZMod 2) (disc : ∀ n, ∃ x ∈ U n, L x = 1)
    (h : ℕ → (E →+ ZMod 2)) (cont : ∀ i, ∃ n, U n ≤ (h i).ker) (m : ℕ) :
    ∃ x ∈ U m, L x = 1 ∧ ∃ᶠ i in atTop, h i x = 0 := by
  by_contra! bad
  have binary : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  have one (x : E) (hx : x ∈ U m) (hL : L x = 1) : ∀ᶠ i in atTop, h i x = 1 :=
    (bad x hx hL).mono fun _ hi => binary _ hi
  have pt : ∀ x ∈ U m, ∃ z, ∀ᶠ i in atTop, h i x = z := by
    intro x hx
    by_cases he : L x = 0
    · obtain ⟨y, hy, hLy⟩ := disc m
      refine ⟨0, ?_⟩
      filter_upwards [one (x+y) ((U m).add_mem hx hy) (by simp [he, hLy]), one y hy hLy]
        with i hxy hyi
      rw [map_add, hyi] at hxy
      exact add_right_cancel (hxy.trans (zero_add _).symm)
    · exact ⟨1, one x hx (binary _ he)⟩
  obtain ⟨n, t, uniform⟩ := uniform_tail U mono complete h cont m pt
  obtain ⟨a, ha⟩ := cont n
  let r := max m (max t a)
  obtain ⟨x, hx, hL⟩ := disc r
  have hta : max t a ≤ r := le_max_right _ _
  have hn : h n x = 0 := ha (mono ((le_max_right _ _).trans hta) hx)
  obtain ⟨j, hj, he⟩ := ((eventually_ge_atTop n).and
    (one x (mono (le_max_left _ _) hx) hL)).exists
  exact zero_ne_one (hn.symm.trans ((uniform j hj x
    (mono ((le_max_left _ _).trans hta) hx)).trans he))

/-- Schedule every pair of a functional and a subgroup depth exactly once.
At each stage, keep the first index and find a witness killed by every
character up to this index. Thin the remaining tail to indices whose
characters also kill that witness. -/
private theorem fuse_zeros (U : ℕ → AddSubgroup E) (mono : Antitone U)
    {J : Type} [Countable J] [Nonempty J] (L : J → E →+ ZMod 2)
    (h : ℕ → (E →+ ZMod 2)) (cont : ∀ i, ∃ n, U n ≤ (h i).ker)
    (zeros : ∀ (j : J) (b : ℕ ↪o ℕ) (r : ℕ),
      ∃ x ∈ U r, L j x = 1 ∧ ∃ᶠ i in atTop, h (b i) x = 0) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j m, ∃ x ∈ U m, L j x = 1 ∧ ∀ n, h (σ n) x = 0 := by
  choose d hd using cont
  have thin : ∀ (p : J × ℕ) (b : ℕ ↪o ℕ), ∃ c : ℕ ↪o ℕ,
      b 0 < c 0 ∧ Set.range c ⊆ Set.range b ∧
      ∃ x ∈ U p.2, L p.1 x = 1 ∧ (∀ i ≤ b 0, h i x = 0) ∧ ∀ k, h (c k) x = 0 := by
    rintro ⟨j, m⟩ b
    let r := max m ((Finset.Iic (b 0)).sup d)
    obtain ⟨x, hx, hL, freq⟩ := zeros j b r
    obtain ⟨τ, hτ, hzero⟩ := extraction_of_frequently_atTop freq
    have inc : StrictMono (fun i : ℕ => b (τ (i+1))) :=
      fun _ _ hij => b.strictMono (hτ (Nat.succ_lt_succ hij))
    refine ⟨OrderEmbedding.ofStrictMono _ inc,
      b.strictMono ((Nat.zero_le _).trans_lt (hτ Nat.zero_lt_one)),
      ?_, x, mono (le_max_left _ _) hx, hL, ?_, fun k => hzero (k+1)⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨τ (i+1), rfl⟩
    · intro i hi
      have bound : d i ≤ r :=
        (Finset.le_sup (f := d) (Finset.mem_Iic.mpr hi)).trans (le_max_right _ _)
      exact hd i (mono bound hx)
  obtain ⟨schedule⟩ : Nonempty (ℕ ≃ J × ℕ) := nonempty_equiv_of_countable
  choose step hstep using (fun n => thin (schedule n))
  let b : ℕ → (ℕ ↪o ℕ) := Nat.rec (OrderEmbedding.ofStrictMono id strictMono_id) step
  let σ (n : ℕ) := b n 0
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun n => (hstep n (b n)).1
  have nested : Antitone (fun n => Set.range (b n)) :=
    antitone_nat_of_succ_le fun n => (hstep n (b n)).2.1
  refine ⟨σ, hσ, ?_⟩
  intro j m
  obtain ⟨s, hs⟩ := schedule.surjective (j, m)
  have witness := (hstep s (b s)).2.2
  rw [hs] at witness
  obtain ⟨x, hx, hL, earlier, later⟩ := witness
  refine ⟨x, hx, hL, ?_⟩
  intro n
  rcases le_or_gt n s with hn | hn
  · exact earlier _ (hσ.monotone hn)
  · obtain ⟨k, hk⟩ : σ n ∈ Set.range (b (s+1)) := nested hn ⟨0, rfl⟩
    rw [← hk]
    exact later k

/-- Preserve convergence on countably many marked elements. For each member
of a countable family of functionals, retain witnesses to discontinuity
in the common kernel of the selected characters. -/
theorem fusion (U : ℕ → AddSubgroup E) (mono : Antitone U)
    (complete : ∀ v : ℕ → E, (∀ n, v (n+1) - v n ∈ U n) →
      ∃ y : E, ∀ n, y - v n ∈ U n)
    {J : Type} [Countable J] [Nonempty J]
    (L : J → E →+ ZMod 2) (disc : ∀ j n, ∃ x ∈ U n, L j x = 1)
    (h : ℕ → (E →+ ZMod 2)) (cont : ∀ i, ∃ n, U n ≤ (h i).ker)
    (A : Set E) (cnt : A.Countable) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ x ∈ A, ∃ z, ∀ᶠ n in atTop, h (σ n) x = z) ∧
      ∀ j m, ∃ x ∈ U m, L j x = 1 ∧ ∀ n, h (σ n) x = 0 := by
  let : Countable A := cnt.to_subtype
  obtain ⟨z, φ, hφ, hz⟩ := CompactSpace.tendsto_subseq (fun i (x : A) => h i x.val)
  obtain ⟨σ, hσ, hzero⟩ := fuse_zeros U mono L (fun i => h (φ i)) (fun i => cont (φ i))
    (fun j b r => frequent_zero U mono complete (L j) (disc j) (fun i => h (φ (b i)))
      (fun i => cont (φ (b i))) r)
  refine ⟨φ ∘ σ, hφ.comp hσ, ?_, hzero⟩
  intro x hx
  refine ⟨z ⟨x, hx⟩, ?_⟩
  have conv := (tendsto_pi_nhds.mp hz ⟨x, hx⟩).comp hσ.tendsto_atTop
  rw [nhds_discrete] at conv
  exact tendsto_pure.mp conv

end CHSeq

open Filter

namespace CHSeq

variable {ι : Type}

abbrev Letter (ι : Type) := ℕ ⊕ ι
abbrev CharSpace (ι : Type) := Letter ι → ZMod 2
abbrev Row (ι : Type) := ℕ → Finset (Letter ι)
abbrev Table (ι : Type) := ι → Row ι

/-- Read a word as a binary linear combination of letters. -/
def readWord (w : Finset (Letter ι)) : CharSpace ι →+ ZMod 2 where
  toFun x := ∑ i ∈ w, x i
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

/-- The `i`th row must converge to the value of the `i`th new letter. -/
def Fits (B : Table ι) (i : ι) (x : CharSpace ι) : Prop :=
  ∀ᶠ n in atTop, readWord (B i n) x = x (.inr i)

private def groupOfClosedSet {E : Type} [AddCommGroup E] (S : Set E)
    (hz : 0 ∈ S) (ha : ∀ {x y : E}, x ∈ S → y ∈ S → x + y ∈ S)
    (hn : ∀ {x : E}, x ∈ S → -x ∈ S) : AddSubgroup E :=
  ⟨⟨⟨S, ha⟩, hz⟩, hn⟩

def system (B : Table ι) (s : Set ι) : AddSubgroup (CharSpace ι) := by
  refine groupOfClosedSet ({x | ∀ i ∈ s, Fits B i x}) ?_ ?_ ?_
  · intro i _
    exact .of_forall fun n => by simp
  · intro x y hx hy i hi
    filter_upwards [hx i hi, hy i hi] with n h k
    rw [map_add, h, k, Pi.add_apply]
  · intro x hx i hi
    filter_upwards [hx i hi] with n h
    rw [map_neg, h, Pi.neg_apply]

def oldLetters (s : Set ι) : Set (Letter ι) := {a | ∀ i, a = .inr i → i ∈ s}

/-- Freeze a letter together with the full monitor sequence if it is a row label. -/
def Frozen (B : Table ι) (a : Letter ι) (x : CharSpace ι) : Prop :=
  x a = 0 ∧ ∀ i, a = .inr i → ∀ n, readWord (B i n) x = 0

def cylinder (B : Table ι) (s : Set ι) (t : Finset (Letter ι)) : AddSubgroup (system B s) := by
  refine groupOfClosedSet ({x | ∀ a ∈ t, Frozen B a x.val}) ?_ ?_ ?_
  · intro a _
    exact ⟨rfl,fun _ _ _ => map_zero _⟩
  · intro x y hx hy a ha
    refine ⟨?_,fun i hi n => ?_⟩
    · change x.val a + y.val a = 0
      rw [(hx a ha).1, (hy a ha).1, zero_add]
    · change readWord (B i n) (x.val + y.val) = _
      rw [map_add,(hx a ha).2 i hi n,(hy a ha).2 i hi n,zero_add]
  · intro x hx a ha
    refine ⟨?_,fun i hi n => ?_⟩
    · change -x.val a = 0
      rw [(hx a ha).1,neg_zero]
    · change readWord (B i n) (-x.val) = _
      rw [map_neg,(hx a ha).2 i hi n,neg_zero]

@[simp] theorem inl_old (s : Set ι) (n : ℕ) : Sum.inl n ∈ oldLetters s := by
  simp [oldLetters]

@[simp] theorem inr_old (s : Set ι) (i : ι) : Sum.inr i ∈ oldLetters s ↔ i ∈ s := by
  simp [oldLetters]

theorem exhaust {s : Set ι} (cs : s.Countable) :
    ∃ t : ℕ → Finset (Letter ι), Monotone t ∧ (∀ n, ↑(t n) ⊆ oldLetters s) ∧
      ∀ a ∈ oldLetters s, ∀ᶠ n in atTop, a ∈ t n := by
  classical
  have h : (oldLetters s).Countable := by
    apply ((Set.countable_range (Sum.inl : ℕ → Letter ι)).union (cs.image Sum.inr)).mono
    rintro (n | i) h
    · exact Or.inl ⟨n,rfl⟩
    · exact Or.inr ⟨i,(inr_old _ _).mp h,rfl⟩
  obtain ⟨f, hf⟩ := h.exists_eq_range ⟨_,inl_old s 0⟩
  rw [hf]
  refine ⟨fun n => (Finset.range n).image f,fun m n h =>
    Finset.image_mono f (Finset.range_mono h),?_,?_⟩
  · intro n a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨i,rfl⟩
  · rintro _ ⟨i,rfl⟩
    exact (eventually_gt_atTop i).mono fun n hn => Finset.mem_image.mpr
      ⟨i,Finset.mem_range.mpr hn,rfl⟩

theorem eval_eq {x y : CharSpace ι} {w : Finset (Letter ι)}
    (h : ∀ a ∈ w, x a = y a) : readWord w x = readWord w y :=
  Finset.sum_congr rfl h

theorem cylinder_anti (B : Table ι) (s : Set ι)
    {t : ℕ → Finset (Letter ι)} (m : Monotone t) :
    Antitone fun n => cylinder B s (t n) :=
  fun _ _ h _ hx a ha => hx a (m h ha)

theorem eventually_kernel (B : Table ι) (s : Set ι)
    {t : ℕ → Finset (Letter ι)} (ex : ∀ a ∈ oldLetters s, ∀ᶠ n in atTop, a ∈ t n)
    {w : Finset (Letter ι)} (hw : ↑w ⊆ oldLetters s) :
    ∃ n, cylinder B s (t n) ≤ ((readWord w).comp (system B s).subtype).ker := by
  obtain ⟨n,hn⟩ := ((w.eventually_all (l := atTop)).mpr
    (fun a ha => ex a (hw ha))).exists
  refine ⟨n,fun x hx => ?_⟩
  exact Finset.sum_eq_zero fun a ha => (hx a (hn a ha)).1

/-- Cauchy sequences for these cylinders have a limit. Fixing a row freezes its
entire trace, so convergence of that row survives passage to the limit. -/
theorem cylinder_complete (B : Table ι) (s : Set ι)
    (uses : ∀ i ∈ s, ∀ n, ↑(B i n) ⊆ oldLetters s)
    {t : ℕ → Finset (Letter ι)} (m : Monotone t)
    (sub : ∀ n, ↑(t n) ⊆ oldLetters s) (ex : ∀ a ∈ oldLetters s, ∀ᶠ n in atTop, a ∈ t n)
    (v : ℕ → system B s) (step : ∀ n, v (n+1) - v n ∈ cylinder B s (t n)) :
    ∃ y : system B s, ∀ n, y - v n ∈ cylinder B s (t n) := by
  classical
  have hv (n j : ℕ) (h : n ≤ j) : v j - v n ∈ cylinder B s (t n) := by
    induction j, h using Nat.le_induction with
    | base => rw [sub_self]; exact AddSubgroup.zero_mem _
    | succ j hj ih =>
      have hh := (cylinder_anti B s m hj) (step j)
      simpa only [sub_add_sub_cancel] using (cylinder B s (t n)).add_mem hh ih
  have fixval (a : Letter ι) (n : ℕ) (ha : a ∈ t n) :
      ∀ᶠ j in atTop, (v j).val a = (v n).val a := by
    filter_upwards [eventually_ge_atTop n] with j hj
    exact sub_eq_zero.mp (hv n j hj a ha).1
  have stable (a : Letter ι) : ∃ z, a ∈ oldLetters s →
      ∀ᶠ j in atTop, (v j).val a = z := by
    by_cases ha : a ∈ oldLetters s
    · obtain ⟨n,hn⟩ := (ex a ha).exists
      exact ⟨_,fun _ => fixval a n hn⟩
    · exact ⟨0,fun h => (ha h).elim⟩
  choose y eq using stable
  have hy (a : Letter ι) (n : ℕ) (ha : a ∈ t n) : y a = (v n).val a := by
    obtain ⟨_,h,k⟩ := ((eq a (sub n ha)).and (fixval a n ha)).exists
    exact h.symm.trans k
  have rows (i : ι) (n : ℕ) (hi : Sum.inr i ∈ t n) (k : ℕ) :
      readWord (B i k) y = readWord (B i k) (v n).val := by
    have hs := (inr_old _ _).mp (sub n hi)
    obtain ⟨j,hj,h⟩ := ((eventually_ge_atTop n).and
      ((B i k).eventually_all.mpr fun a ha => eq a (uses i hs k ha))).exists
    have hr : readWord (B i k) ((v j).val - (v n).val) = 0 :=
      (hv n j hj _ hi).2 i rfl k
    rw [map_sub,sub_eq_zero] at hr
    exact (eval_eq h).symm.trans hr
  have good : y ∈ system B s := by
    intro i hi
    obtain ⟨n,hn⟩ := (ex _ ((inr_old s i).mpr hi)).exists
    filter_upwards [(v n).property i hi] with k hk
    exact (rows i n hn k).trans (hk.trans (hy _ n hn).symm)
  refine ⟨⟨y,good⟩,?_⟩
  intro n a ha
  refine ⟨sub_eq_zero.mpr (hy a n ha),?_⟩
  rintro i rfl k
  change readWord (B i k) (y - (v n).val) = 0
  rw [map_sub,rows i n ha k,sub_self]

/-- On binary sequences the ultrafilter eventually selects a unique bit. -/
theorem binary_limit (p : Ultrafilter ℕ) (u : ℕ → ZMod 2) :
    ∃ z, ∀ᶠ n in (p : Filter ℕ), u n = z := by
  have h : ∀ᶠ n in (p : Filter ℕ), u n = 0 ∨ u n = 1 :=
    .of_forall fun n => (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (u n)
  rcases Ultrafilter.eventually_or.mp h with h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩

noncomputable def limitMap (p : Ultrafilter ℕ) : (ℕ → ZMod 2) →+ ZMod 2 where
  toFun u := (binary_limit p u).choose
  map_zero' := by
    obtain ⟨n,hn⟩ := (binary_limit p 0).choose_spec.exists
    exact hn.symm
  map_add' u v := by
    obtain ⟨n,h,h₁,h₂⟩ := ((binary_limit p (u+v)).choose_spec.and
      ((binary_limit p u).choose_spec.and (binary_limit p v).choose_spec)).exists
    rw [← h, Pi.add_apply, h₁, h₂]

theorem limit_eq (p : Ultrafilter ℕ) (u : ℕ → ZMod 2) {z : ZMod 2} :
    limitMap p u = z ↔ ∀ᶠ n in (p : Filter ℕ), u n = z := by
  have h : ∀ᶠ n in (p : Filter ℕ), u n = limitMap p u := (binary_limit p u).choose_spec
  constructor
  · rintro rfl
    exact h
  · intro k
    obtain ⟨_,hx,hz⟩ := (h.and k).exists
    exact hx.symm.trans hz

def seed : CharSpace ι →+ (ℕ → ZMod 2) where
  toFun x n := x (.inl n)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- No finite collection of old letters and whole rows controls the ultralimit. -/
def Rich (B : Table ι) (s : Set ι) (L : (ℕ → ZMod 2) →+ ZMod 2) : Prop :=
  ∀ t : Finset (Letter ι), ↑t ⊆ oldLetters s → ∃ x ∈ system B s,
    L (seed x) = 1 ∧ ∀ a ∈ t, Frozen B a x

theorem initial (B : Table ι) (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ atTop) :
    Rich B ∅ (limitMap p) := by
  classical
  intro t ht
  let x : CharSpace ι := fun a => if a ∈ t then 0 else 1
  refine ⟨x,fun _ hi => hi.elim, (limit_eq _ _).mpr ?_,?_⟩
  · have h : ∀ᶠ n : ℕ in atTop, ∀ a ∈ t, Sum.inl n ≠ a := by
      rw [Finset.eventually_all]
      rintro (m | i) _
      · exact (eventually_gt_atTop m).mono fun _ hn e => hn.ne' (Sum.inl.inj e)
      · exact .of_forall fun _ => by simp
    filter_upwards [h.filter_mono hp] with n hn
    exact ite_eq_right fun h' => hn _ h' rfl
  · intro a ha
    exact ⟨ite_eq_left ha,fun i e => (ht ha i e).elim⟩


abbrev Test := (ℕ → ZMod 2) →+ ZMod 2

def sample (φ : ℕ → ℕ) : (ℕ → ZMod 2) →+ (ℕ → ZMod 2) where
  toFun u := u ∘ φ
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def probe (q : Ultrafilter ℕ) (φ : ℕ → ℕ) : Test :=
  (limitMap q).comp (sample φ)

/-- A single subsequence puts every incoming limit functional outside
the continuous dual of the current graph. -/
theorem new_probes {p : Ultrafilter ℕ} (hp : (p : Filter ℕ) ≤ atTop)
    {B : Table ι} {s : Set ι} (ct : s.Countable) (good : Rich B s (limitMap p)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ q : Ultrafilter ℕ, (q : Filter ℕ) ≤ atTop → Rich B s (probe q φ) := by
  classical
  obtain ⟨t,_,sub,ex⟩ := exhaust ct
  choose x hx one z using fun m => good _ (sub m)
  have align (n r : ℕ) : ∃ k > r, ∀ i ≤ n, seed (x i) k = 1 := by
    have small : ∀ᶠ k in (p : Filter ℕ), ∀ i ∈ Finset.Iic n, seed (x i) k = 1 :=
      (Finset.Iic n).eventually_all.mpr fun i _ => (limit_eq p _).mp (one i)
    obtain ⟨k,hk,h⟩ := (((eventually_gt_atTop r).filter_mono hp).and small).exists
    exact ⟨k,hk,fun i hi => h i (Finset.mem_Iic.mpr hi)⟩
  choose w hw he using align
  let φ (n : ℕ) : ℕ := Nat.rec (w 0 0) (fun i j => w (i+1) j) n
  have atφ (n i : ℕ) (hi : i ≤ n) : seed (x i) (φ n) = 1 := by
    cases n with
    | zero => exact he 0 0 i hi
    | succ n => exact he (n+1) (φ n) i hi
  refine ⟨φ,strictMono_nat_of_lt_succ (fun n => hw (n+1) (φ n)),?_⟩
  intro q hq r hr
  obtain ⟨m,hm⟩ := (r.eventually_all.mpr fun i hi => ex i (hr hi)).exists
  refine ⟨x m,hx m,?_,fun i hi => z m i (hm i hi)⟩
  exact (limit_eq q (sample φ (seed (x m)))).mpr (((eventually_ge_atTop m).filter_mono hq).mono
    fun n hn => atφ n m hn)

variable [LinearOrder ι]

/-- A triangular table refers only to old letters in each row. -/
def Earlier (B : Table ι) : Prop :=
  ∀ a n i, Sum.inr i ∈ B a n → i < a

theorem Earlier.row {B : Table ι} (h : Earlier B) (a : ι) (n : ℕ) :
    ↑(B a n) ⊆ oldLetters (Set.Iio a) := by
  rintro _ ha i rfl
  exact h a n i ha

theorem Earlier.uses {B : Table ι} (h : Earlier B) {s : Set ι} (down : IsLowerSet s)
    (i : ι) (hi : i ∈ s) (n : ℕ) : ↑(B i n) ⊆ oldLetters s := by
  rintro _ ha j rfl
  exact down (h i n j ha).le hi

theorem words_agree {B : Table ι} (h : Earlier B) {s : Set ι} (down : IsLowerSet s)
    {x y : CharSpace ι} (e : Set.EqOn x y (oldLetters s)) {i : ι} (hi : i ∈ s) (n : ℕ) :
    readWord (B i n) x = readWord (B i n) y :=
  eval_eq fun _ ha => e (h.uses down i hi n ha)

theorem preserve {B : Table ι} (h : Earlier B) {s : Set ι} (down : IsLowerSet s)
    {x y : CharSpace ι} (e : Set.EqOn x y (oldLetters s))
    {a : Letter ι} (ha : a ∈ oldLetters s) (z : Frozen B a x) : Frozen B a y := by
  refine ⟨(e ha).symm.trans z.1,?_⟩
  rintro i rfl n
  exact (words_agree h down e ((inr_old s i).mp ha) n).symm.trans (z.2 i rfl n)

theorem agree_fits {B : Table ι} (h : Earlier B) {s : Set ι} (down : IsLowerSet s)
    {x y : CharSpace ι} (e : Set.EqOn x y (oldLetters s)) {i : ι} (hi : i ∈ s)
    (hx : Fits B i x) : Fits B i y := by
  filter_upwards [hx] with n hn
  exact (words_agree h down e hi n).symm.trans (hn.trans (e ((inr_old s i).mpr hi)))

/-- The base bits determine all coordinates that have been introduced. -/
theorem unique_on [WellFoundedLT ι] {B : Table ι} (h : Earlier B)
    {s : Set ι} (down : IsLowerSet s) {x y : CharSpace ι}
    (hx : x ∈ system B s) (hy : y ∈ system B s) (he : seed x = seed y) :
    Set.EqOn x y (oldLetters s) := by
  rintro (n | i) hi
  · exact congrFun he n
  rw [inr_old] at hi
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    obtain ⟨n,hx',hy'⟩ := ((hx i hi).and (hy i hi)).exists
    rw [← hx',← hy']
    apply eval_eq
    rintro (n | j) hj
    · exact congrFun he n
    have lt := h i n j hj
    exact ih j lt (down lt.le hi)

omit [LinearOrder ι] in
theorem restrict {B : Table ι} {s t : Set ι} (st : s ⊆ t)
    {x : CharSpace ι} (hx : x ∈ system B t) : x ∈ system B s :=
  fun i hi => hx i (st hi)

/-- On a union of initial segments there is no new obstruction to extending a seed. -/
theorem glue [WellFoundedLT ι] {B : Table ι} (h : Earlier B)
    {s : Set ι} (down : IsLowerSet s) {u : ℕ → ZMod 2}
    (ex : ∀ i ∈ s, ∃ x ∈ system B (Set.Iic i), seed x = u) :
    ∃ x ∈ system B s, seed x = u := by
  classical
  choose! y hy he using ex
  let x : CharSpace ι := Sum.elim u (fun i => y i (.inr i))
  refine ⟨x,?_,rfl⟩
  intro i hi
  have e : Set.EqOn (y i) x (oldLetters (Set.Iic i)) := by
    rintro (n | j) hj
    · exact congrFun (he i hi) n
    have le : j ≤ i := (inr_old _ _).mp hj
    have hj' := down le hi
    exact unique_on h (IsLowerSet.Iic j)
      (restrict (Set.Iic_subset_Iic.mpr le) (hy i hi)) (hy j hj')
      ((he i hi).trans (he j hj').symm) ((inr_old _ _).mpr le_rfl)
  exact agree_fits h (IsLowerSet.Iic i) e le_rfl (hy i hi i le_rfl)

/-- A new letter can be given any prescribed value without changing older rows. -/
theorem extend_at {B : Table ι} (h : Earlier B) {a : ι}
    {x : CharSpace ι} (hx : x ∈ system B (Set.Iio a)) {z : ZMod 2}
    (hz : ∀ᶠ n in atTop, readWord (B a n) x = z) :
    ∃ y ∈ system B (Set.Iic a), seed y = seed x ∧
      Set.EqOn x y (oldLetters (Set.Iio a)) ∧ y (.inr a) = z := by
  classical
  let y := Function.update x (.inr a) z
  have hy : y (.inr a) = z := Function.update_self ..
  have e : Set.EqOn x y (oldLetters (Set.Iio a)) := by
    intro i hi
    exact (Function.update_of_ne (show i ≠ .inr a from fun h' => lt_irrefl a (hi a h')) ..).symm
  refine ⟨y,?_,funext (fun n => (e (inl_old _ n)).symm),e,hy⟩
  intro i hi
  rcases (Set.mem_Iic.mp hi).lt_or_eq with lt | rfl
  · exact agree_fits h (IsLowerSet.Iio a) e lt (hx i lt)
  · filter_upwards [hz] with n hn
    rw [← eval_eq (fun k hk => e (h.row i n hk)),hn,hy]

/-- The finite control witnesses are remembered by their base bits only. -/
structure Decision where
  take : ℕ → ℕ
  pull : ℕ → ℕ
  marks : Set (ℕ → ZMod 2)
  deriving Inhabited

def thinned (R : Table ι) (d : ι → Decision) : Table ι :=
  fun i n => R i ((d i).take n)

theorem Earlier.thin {R : Table ι} (h : Earlier R) (d : ι → Decision) :
    Earlier (thinned R d) :=
  fun i _ k hk => h i _ k hk

abbrev Requests (ι : Type) := ι → ℕ → Ultrafilter ℕ

/-- Keep the original test, and add the tests assigned to earlier stages. -/
noncomputable def tests (p : Ultrafilter ℕ) (P : Requests ι)
    (d : ι → Decision) (s : Set ι) : Set Test :=
  insert (limitMap p) (⋃ i ∈ s, Set.range fun n => probe (P i n) (d i).pull)

omit [LinearOrder ι] in
theorem tests_countable (p : Ultrafilter ℕ) (P : Requests ι)
    (d : ι → Decision) {s : Set ι} (cs : s.Countable) : (tests p P d s).Countable :=
  (cs.biUnion (fun _ _ => Set.countable_range _)).insert _

omit [LinearOrder ι] in
theorem tests_congr (p : Ultrafilter ℕ) (P : Requests ι)
    {d e : ι → Decision} {s : Set ι} (eq : Set.EqOn d e s) :
    tests p P d s = tests p P e s := by
  unfold tests
  congr 1
  exact Set.iUnion_congr fun i => Set.iUnion_congr fun hi => by rw [eq hi]

theorem stage_test (p : Ultrafilter ℕ) (P : Requests ι)
    {d e : ι → Decision} {a : ι} (eq : Set.EqOn d e (Set.Iio a)) :
    tests p P e (Set.Iic a) = tests p P d (Set.Iio a) ∪
      Set.range (fun n => probe (P a n) (e a).pull) := by
  rw [tests_congr p P eq]
  ext L
  simp only [tests,Set.mem_insert_iff,Set.mem_iUnion,Set.mem_Iic,Set.mem_Iio,Set.mem_union]
  constructor
  · rintro (rfl | ⟨i,hi,h⟩)
    · exact Or.inl (Or.inl rfl)
    · rcases hi.lt_or_eq with lt | rfl
      · exact Or.inl (Or.inr ⟨i,lt,h⟩)
      · exact Or.inr h
  · rintro ((rfl | ⟨i,hi,h⟩) | h)
    · exact Or.inl rfl
    · exact Or.inr ⟨i,hi.le,h⟩
    · exact Or.inr ⟨a,le_rfl,h⟩

structure Valid (R : Table ι) (p : Ultrafilter ℕ) (P : Requests ι)
    (d : ι → Decision) (a : ι) : Prop where
  inc : StrictMono (d a).take
  pull_inc : StrictMono (d a).pull
  cnt : (d a).marks.Countable
  keep : ∀ b ≤ a, ∀ u ∈ (d b).marks,
    ∃ x ∈ system (thinned R d) (Set.Iic a), seed x = u
  rich : ∀ L ∈ tests p P d (Set.Iic a), ∀ t : Finset (Letter ι), ↑t ⊆ oldLetters (Set.Iic a) →
    ∃ x ∈ system (thinned R d) (Set.Iic a), seed x ∈ (d a).marks ∧
      L (seed x) = 1 ∧ ∀ i ∈ t, Frozen (thinned R d) i x

omit [LinearOrder ι] in
theorem old_mono {s t : Set ι} (h : s ⊆ t) : oldLetters s ⊆ oldLetters t :=
  fun _ ha i hi => h (ha i hi)

theorem old_bound {s : Set ι} (ne : s.Nonempty)
    (t : Finset (Letter ι)) (ht : ↑t ⊆ oldLetters s) :
    ∃ b ∈ s, ↑t ⊆ oldLetters (Set.Iic b) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨b,hb⟩ := ne
    exact ⟨b,hb,by simp⟩
  | @insert x t _ ih =>
    rw [Finset.coe_insert,Set.insert_subset_iff] at ht
    obtain ⟨b,hb,sub⟩ := ih ht.2
    rcases x with n | i
    · exact ⟨b,hb,by rw [Finset.coe_insert,Set.insert_subset_iff]; exact ⟨inl_old _ _,sub⟩⟩
    · have hi := (inr_old _ _).mp ht.1
      refine ⟨max b i,?_,?_⟩
      · rcases max_choice b i with h | h <;> rw [h] <;> assumption
      · rw [Finset.coe_insert,Set.insert_subset_iff,inr_old]
        exact ⟨le_max_right _ _,sub.trans (old_mono (Set.Iic_subset_Iic.mpr (le_max_left _ _)))⟩

variable [WellFoundedLT ι] {R : Table ι} {p : Ultrafilter ℕ} {P : Requests ι} {d : ι → Decision}

/-- All earlier witnesses persist at a limit or successor stage. -/
theorem retain (h : Earlier R) {s : Set ι} (down : IsLowerSet s)
    (ok : ∀ a ∈ s, Valid R p P d a) {b : ι} (hb : b ∈ s)
    {u : ℕ → ZMod 2} (hu : u ∈ (d b).marks) :
    ∃ x ∈ system (thinned R d) s, seed x = u := by
  apply glue (h.thin d) down
  intro a ha
  rcases le_total b a with ba | ab
  · exact (ok a ha).keep b ba u hu
  · obtain ⟨x,hx,e⟩ := (ok b hb).keep b le_rfl u hu
    exact ⟨x,restrict (Set.Iic_subset_Iic.mpr ab) hx,e⟩

theorem inherited (h : Earlier R) (hp : (p : Filter ℕ) ≤ atTop)
    {s : Set ι} (down : IsLowerSet s) (ok : ∀ a ∈ s, Valid R p P d a)
    {L : Test} (act : L ∈ tests p P d s) :
    Rich (thinned R d) s L := by
  rcases s.eq_empty_or_nonempty with rfl | ne
  · simp [tests] at act
    subst L
    exact initial _ _ hp
  intro t ht
  obtain ⟨c,hc,sc⟩ := old_bound ne t ht
  obtain ⟨b,hb,le,ac⟩ : ∃ b ∈ s, c ≤ b ∧ L ∈ tests p P d (Set.Iic b) := by
    rcases Set.mem_insert_iff.mp act with rfl | old
    · exact ⟨c,hc,le_rfl,Set.mem_insert _ _⟩
    obtain ⟨a,ha,mem⟩ := Set.mem_iUnion₂.mp old
    have hmax : max c a ∈ s := by
      rcases max_choice c a with h | h <;> rw [h] <;> assumption
    exact ⟨_,hmax,le_max_left _ _,Set.mem_insert_of_mem _
      (Set.mem_iUnion₂.mpr ⟨a,le_max_right _ _,mem⟩)⟩
  have sub := sc.trans (old_mono (Set.Iic_subset_Iic.mpr le))
  obtain ⟨x,hx,hm,hl,hz⟩ := (ok b hb).rich L ac t sub
  obtain ⟨y,hy,e⟩ := retain h down ok hb hm
  have onOld := unique_on (h.thin d) (IsLowerSet.Iic b) hx
    (restrict (show Set.Iic b ⊆ s from fun _ h => down h hb) hy) e.symm
  exact ⟨y,hy,by rw [e,hl],fun i hi => preserve (h.thin d) (IsLowerSet.Iic b)
    onOld (sub hi) (hz i hi)⟩

omit [LinearOrder ι] [WellFoundedLT ι] in
theorem eq_system {e : ι → Decision} {s : Set ι} (h : Set.EqOn d e s) (R : Table ι) :
    system (thinned R d) s = system (thinned R e) s := by
  ext x
  have rows (i : ι) (hi : i ∈ s) : thinned R d i = thinned R e i := by
    unfold thinned
    rw [h hi]
  exact forall_congr' fun i => forall_congr' fun hi => by
    simp only [Fits, rows i hi]

omit [LinearOrder ι] [WellFoundedLT ι] in
theorem eq_frozen {e : ι → Decision} {s : Set ι} (h : Set.EqOn d e s) {a : Letter ι}
    (ha : a ∈ oldLetters s) {x : CharSpace ι} (z : Frozen (thinned R d) a x) :
    Frozen (thinned R e) a x := by
  refine ⟨z.1,?_⟩
  rintro i rfl n
  change readWord (R i ((e i).take n)) x = 0
  rw [← h (ha i rfl)]
  exact z.2 i rfl n

omit [WellFoundedLT ι] in
theorem Valid.congr {a : ι} {e : ι → Decision} (ok : Valid R p P d a)
    (h : Set.EqOn d e (Set.Iic a)) : Valid R p P e a := by
  have ha := h (Set.mem_Iic.mpr (le_refl a))
  refine ⟨ha ▸ ok.inc, ha ▸ ok.pull_inc, ha ▸ ok.cnt, ?_, ?_⟩
  · intro b le u hu
    rw [← eq_system h]
    exact ok.keep b le u (by rw [h le]; exact hu)
  · intro L act t ht
    rw [← tests_congr p P h] at act
    obtain ⟨x,hx,m,l,z⟩ := ok.rich L act t ht
    rw [← eq_system h]
    exact ⟨x,hx,by rw [← ha]; exact m,l,fun i hi => eq_frozen h (ht hi) (z i hi)⟩

/-- Choose a subsequence preserving a countable set of old witnesses and
providing a fresh countable system of witnesses for enlarged cylinders. -/
theorem prepare (h : Earlier R) (C : Set Test) (cC : C.Countable)
    (ne : C.Nonempty)
    {a : ι} (ct : (Set.Iio a).Countable) (ok : ∀ b < a, Valid R p P d b)
    (rich : ∀ L ∈ C, Rich (thinned R d) (Set.Iio a) L) :
    ∃ (σ : ℕ → ℕ) (v : C → ℕ → system (thinned R d) (Set.Iio a)), StrictMono σ ∧
      (∀ b < a, ∀ u ∈ (d b).marks, ∃ x ∈ system (thinned R d) (Set.Iio a),
        seed x = u ∧ ∃ z, ∀ᶠ n in atTop, readWord (R a (σ n)) x = z) ∧
      (∀ (L : C) m, L.val (seed (v L m).val) = 1 ∧
        ∀ n, readWord (R a (σ n)) (v L m).val = 0) ∧
      ∀ (L : C) (t : Finset (Letter ι)), ↑t ⊆ oldLetters (Set.Iio a) →
        ∃ m, ∀ i ∈ t, Frozen (thinned R d) i (v L m).val := by
  classical
  let B := thinned R d
  let s := Set.Iio a
  let E := system B s
  let S := ⋃ b ∈ s, (d b).marks
  have cnt : S.Countable := ct.biUnion (fun b hb => (ok b hb).cnt)
  have covers (u : S) : ∃ x : E, seed x.val = u.val := by
    obtain ⟨b,hb,hu⟩ := Set.mem_iUnion₂.mp u.property
    obtain ⟨x,hx,e⟩ := retain h (IsLowerSet.Iio a) ok hb hu
    exact ⟨⟨x,hx⟩,e⟩
  choose f hf using covers
  have : Countable S := cnt.to_subtype
  obtain ⟨t,mt,st,ex⟩ := exhaust ct
  have : Countable C := cC.to_subtype
  have : Nonempty C := ne.to_subtype
  let L (i : C) : E →+ ZMod 2 := i.val.comp (seed.comp E.subtype)
  have disc (i : C) (n : ℕ) : ∃ x ∈ cylinder B s (t n), L i x = 1 := by
    obtain ⟨x,hx,l,z⟩ := rich i.val i.property (t n) (st n)
    exact ⟨⟨x,hx⟩,z,l⟩
  let row := fun i => (readWord (R a i)).comp E.subtype
  obtain ⟨σ,inc,keep,more⟩ := fusion _ (cylinder_anti B s mt)
    (cylinder_complete B s ((h.thin d).uses (IsLowerSet.Iio a)) mt st ex)
    L disc row (fun i => eventually_kernel B s ex (h.row a i))
    (Set.range f) (Set.countable_range f)
  choose v hv hv' hz using more
  refine ⟨σ,v,inc,?_,fun i m => ⟨hv' i m,hz i m⟩,?_⟩
  · intro b hb u hu
    let w : S := ⟨u,Set.mem_iUnion₂.mpr ⟨b,hb,hu⟩⟩
    exact ⟨(f w).val,(f w).property,hf w,keep (f w) (Set.mem_range_self w)⟩
  · intro i r hr
    obtain ⟨m,hm⟩ := (r.eventually_all.mpr fun i hi => ex i (hr hi)).exists
    exact ⟨m,fun k hk => hv i m k (hm k hk)⟩

theorem decide_at (h : Earlier R) (hp : (p : Filter ℕ) ≤ atTop)
    {a : ι} (ct : (Set.Iio a).Countable) (ok : ∀ b < a, Valid R p P d b)
    (free : ∀ i n, (P i n : Filter ℕ) ≤ atTop) :
    ∃ z : Decision, ∀ e : ι → Decision, Set.EqOn d e (Set.Iio a) →
      e a = z → Valid R p P e a := by
  classical
  have prior : ∀ L ∈ tests p P d (Set.Iio a), Rich (thinned R d) (Set.Iio a) L :=
    fun _ act => inherited h hp (IsLowerSet.Iio a) ok act
  obtain ⟨φ,grows,new⟩ := new_probes hp ct (prior _ (Set.mem_insert _ _))
  let C := tests p P d (Set.Iio a) ∪ Set.range fun n => probe (P a n) φ
  have cnt : C.Countable := (tests_countable p P d ct).union (Set.countable_range _)
  have ne : C.Nonempty := ⟨_, Or.inl (Set.mem_insert _ _)⟩
  have rich (L) (hL : L ∈ C) : Rich (thinned R d) (Set.Iio a) L := by
    rcases hL with k | ⟨n,rfl⟩
    · exact prior L k
    · exact new _ (free a n)
  obtain ⟨σ,v,inc,keep,zero,more⟩ := prepare h C cnt ne ct ok rich
  let fresh (w : C × ℕ) := seed (v w.1 w.2).val
  refine ⟨⟨σ,φ,Set.range fresh⟩,?_⟩
  intro e eq ea
  have ht := h.thin e
  have hv (L : C) (m : ℕ) : ∃ y ∈ system (thinned R e) (Set.Iic a), seed y = fresh (L,m) ∧
      Set.EqOn (v L m).val y (oldLetters (Set.Iio a)) ∧
      Frozen (thinned R e) (.inr a) y := by
    have hx : (v L m).val ∈ system (thinned R e) (Set.Iio a) := by
      rw [← eq_system eq]
      exact (v L m).property
    have row (n : ℕ) : readWord (thinned R e a n) (v L m).val = 0 := by
      simp only [thinned,ea]
      exact (zero L m).2 n
    obtain ⟨y,hy,t,o,z⟩ := extend_at ht hx (.of_forall row)
    refine ⟨y,hy,t,o,z,?_⟩
    intro i he n
    obtain rfl := Sum.inr.inj he
    exact (eval_eq (w := thinned R e a n) (fun k hk => o (ht.row a n hk))).symm.trans (row n)
  refine ⟨by rw [ea]; exact inc, by rw [ea]; exact grows, ?_, ?_, ?_⟩
  · have : Countable C := cnt.to_subtype
    rw [ea]
    exact Set.countable_range _
  · intro b hb u hu
    rcases hb.lt_or_eq with lt | rfl
    · rw [← eq lt] at hu
      obtain ⟨x,hx,t,z,hz⟩ := keep b lt u hu
      rw [eq_system eq] at hx
      have hrow : ∀ᶠ n in atTop, readWord (thinned R e a n) x = z := by
        simp only [thinned,ea]
        exact hz
      obtain ⟨y,hy,r,_⟩ := extend_at ht hx hrow
      exact ⟨y,hy,r.trans t⟩
    · rw [ea] at hu
      obtain ⟨⟨L,n⟩,rfl⟩ := hu
      obtain ⟨y,hy,t,_⟩ := hv L n
      exact ⟨y,hy,t⟩
  · intro l act t sub
    rw [stage_test p P eq,ea] at act
    let L : C := ⟨l,act⟩
    have old : ↑(t.erase (.inr a)) ⊆ oldLetters (Set.Iio a) := by
      intro i hi j he
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
      exact lt_of_le_of_ne (sub mem j he) (fun e => ne (he.trans (congrArg _ e)))
    obtain ⟨m,hm⟩ := more L _ old
    obtain ⟨y,hy,t',o,z⟩ := hv L m
    refine ⟨y,hy,?_,?_,?_⟩
    · rw [ea,t']
      exact Set.mem_range_self (L,m)
    · rw [t']
      exact (zero L m).1
    · intro i hi
      by_cases eqi : i = .inr a
      · exact eqi.symm ▸ z
      · have mem := Finset.mem_erase.mpr ⟨eqi,hi⟩
        exact preserve ht (IsLowerSet.Iio a) o (old mem) (eq_frozen eq (old mem) (hm i mem))

theorem build (h : Earlier R) (hp : (p : Filter ℕ) ≤ atTop)
    (ct : ∀ a : ι, (Set.Iio a).Countable)
    (free : ∀ i n, (P i n : Filter ℕ) ≤ atTop) :
    ∃ e : ι → Decision, ∀ a, Valid R p P e a := by
  classical
  let fill (a : ι) (g : ∀ b, b < a → Decision) : ι → Decision :=
    fun b => if hb : b < a then g b hb else default
  let step (a : ι) (g : ∀ b, b < a → Decision) : Decision :=
    if good : ∀ b < a, Valid R p P (fill a g) b then
      (decide_at h hp (ct a) good free).choose else default
  let e := wellFounded_lt.fix (C := fun _ : ι => Decision) step
  refine ⟨e,?_⟩
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    let g : ∀ b, b < a → Decision := fun b _ => e b
    have eq : Set.EqOn (fill a g) e (Set.Iio a) :=
      fun b hb => dite_eq_left (show b < a from hb)
    have good (b : ι) (hb : b < a) : Valid R p P (fill a g) b :=
      (ih b hb).congr fun _ le => (eq (lt_of_le_of_lt le hb)).symm
    apply (decide_at h hp (ct a) good free).choose_spec e eq
    have dae : e a = step a g := wellFounded_lt.fix_eq step a
    rw [dae]
    exact dite_eq_left good

end CHSeq

namespace CHSeq

open Cardinal

/-- The first uncountable ordinal, realized as a well-ordered small type. -/
abbrev Ω : Type := (Cardinal.aleph 1).ord.ToType

theorem old_countable (a : Ω) : (Set.Iio a).Countable := by
  have h := Cardinal.mk_Iio_lt (α := Ω) a (by simp [Ω])
  rw [show #Ω = ℵ₁ from mk_ord_toType _, lt_aleph_one_iff] at h
  exact le_aleph0_iff_set_countable.mp h

theorem late (a : Ω) : ∃ b, a < b := by
  have : NoMaxOrder Ω := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  exact exists_gt a

/-- Some stage in any injectively indexed family lies above the entire countable set. -/
private theorem above_countable {s : Set Ω} (hs : s.Countable)
    {f : Ω → Ω} (hf : Function.Injective f) : ∃ b, ∀ i ∈ s, i < f b := by
  have : Uncountable Ω := aleph0_lt_mk_iff.mp <|
    aleph0_lt_aleph_one.trans_eq (mk_ord_toType _).symm
  have h : (⋃ i ∈ s, Set.Iic i).Countable := hs.biUnion fun i _ => by
    obtain ⟨j, hij⟩ := late i
    exact (old_countable j).mono (Set.Iic_subset_Iio.mpr hij)
  by_contra! hfail
  refine Set.not_countable_univ (α := Ω) ((h.preimage hf).mono ?_)
  intro b _
  obtain ⟨i, hi, hib⟩ := hfail b
  exact Set.mem_iUnion₂.mpr ⟨i, hi, hib⟩

/-- Reserve an uncountable family of stages for each request. At any stage
where the request refers to a coordinate still to come, use the empty request.
Only countably many stages in each family can be lost in this way. -/
theorem schedule (ch : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ∃ R : Ω → ℕ → Finset (ℕ ⊕ Ω),
      (∀ a n i, Sum.inr i ∈ R a n → i < a) ∧ Function.Surjective R := by
  classical
  have hΩ : #Ω = 𝔠 := (mk_ord_toType _).trans ch.symm
  have hcard : #((ℕ → Finset (ℕ ⊕ Ω)) × Ω) = #Ω := by
    simp only [mk_prod, mk_arrow, mk_finset_of_infinite, mk_sum, lift_id, mk_nat, hΩ,
      aleph0_add_continuum, continuum_power_aleph0, continuum_mul_self]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let ready (a : Ω) (r : ℕ → Finset (ℕ ⊕ Ω)) := ∀ n i, Sum.inr i ∈ r n → i < a
  refine ⟨fun a => if ready a (e.symm a).1 then (e.symm a).1 else fun _ => ∅, ?_, ?_⟩
  · intro a n i
    dsimp only
    split
    · exact fun h => ‹ready a (e.symm a).1› n i h
    · simp
  · intro r
    have hs : (⋃ n, (r n : Set (ℕ ⊕ Ω))).Countable :=
      Set.countable_iUnion fun n => (r n).finite_toSet.countable
    have hf : Function.Injective (fun b : Ω => e (r, b)) :=
      fun _ _ h => congrArg Prod.snd (e.injective h)
    obtain ⟨b, hb⟩ := above_countable (hs.preimage Sum.inr_injective) hf
    have hr : ready (e (r, b)) r := fun n i hi => hb i (Set.mem_iUnion.mpr ⟨n, hi⟩)
    exact ⟨e (r, b), by simp only [Equiv.symm_apply_apply, ite_eq_left hr]⟩

end CHSeq

namespace CHSeq

open Filter

section BooleanSpan

variable {I D : Type}

private theorem boolean_double (x : D → ZMod 2) : x + x = 0 := by
  funext d
  change x d + x d = 0
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private theorem boolean_neg (x : D → ZMod 2) : -x = x :=
  neg_eq_of_add_eq_zero_left (boolean_double x)

/-- In a Boolean group, a finite set of indices suffices to represent any sum.
The sum of two such representations is represented by their symmetric difference. -/
private def finiteSums (v : I → D → ZMod 2) : AddSubgroup (D → ZMod 2) := by
  refine groupOfClosedSet (Set.range fun t : Finset I => ∑ i ∈ t, v i) ?_ ?_ ?_
  · exact ⟨∅, by simp⟩
  · classical
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    refine ⟨(s ∪ t) \ (s ∩ t), ?_⟩
    have h : s ∩ t ⊆ s ∪ t := Finset.inter_subset_left.trans Finset.subset_union_left
    dsimp only
    rw [Finset.sum_sdiff_eq_sub h, sub_eq_add_neg, boolean_neg, Finset.sum_union_inter]
  · intro x hx
    rwa [boolean_neg]

private theorem atom_mem (v : I → D → ZMod 2) (i : I) : v i ∈ finiteSums v :=
  ⟨{i}, by simp⟩

private theorem finiteSums_le {v : I → D → ZMod 2} {H : AddSubgroup (D → ZMod 2)}
    (h : ∀ i, v i ∈ H) : finiteSums v ≤ H := by
  rintro _ ⟨t, rfl⟩
  exact H.sum_mem fun i _ => h i

end BooleanSpan

section Limits

variable {ι D : Type}

/-- The natural generators have countable span. Every later generator is a
limit of sums of earlier generators, so the same span is dense in the group. -/
private theorem span_separable [LinearOrder ι] [WellFoundedLT ι]
    (v : (ℕ ⊕ ι) → D → ZMod 2) (A : ι → ℕ → Finset (ℕ ⊕ ι))
    (old : ∀ a n i, Sum.inr i ∈ A a n → i < a)
    (lim : ∀ a, Tendsto (fun n => ∑ i ∈ A a n, v i) atTop (nhds (v (.inr a)))) :
    TopologicalSpace.SeparableSpace (finiteSums v) := by
  let H := finiteSums fun n : ℕ => v (.inl n)
  have sub : H ≤ finiteSums v := finiteSums_le fun n => atom_mem v (.inl n)
  have cnt : Countable H :=
    (Set.countable_range fun t : Finset ℕ => ∑ n ∈ t, v (.inl n)).to_subtype
  have dense : finiteSums v ≤ H.topologicalClosure := by
    have nat : ∀ n, v (.inl n) ∈ H.topologicalClosure :=
      fun n => H.le_topologicalClosure (atom_mem (fun m : ℕ => v (.inl m)) n)
    apply finiteSums_le
    rintro (n | a)
    · exact nat n
    · induction a using WellFoundedLT.induction with
      | ind a ih =>
        apply H.isClosed_topologicalClosure.mem_of_tendsto (lim a)
        refine Eventually.of_forall fun n => H.topologicalClosure.sum_mem ?_
        rintro (m | i) hi
        · exact nat m
        · exact ih i (old a n i hi)
  have hs : (H : Set (D → ZMod 2)) ⊆ (finiteSums v : Set (D → ZMod 2)) := sub
  exact TopologicalSpace.SeparableSpace.of_denseRange (Set.inclusion hs)
    ((denseRange_inclusion_iff hs).mpr dense)

/-- A sequence in the group lifts to a sequence of finite sums. The schedule
supplies a convergent subsequence with a generator as its limit. -/
private theorem span_seqCompact (v : (ℕ ⊕ ι) → D → ZMod 2)
    (R : ι → ℕ → Finset (ℕ ⊕ ι)) (surj : Function.Surjective R)
    (σ : ι → ℕ → ℕ) (inc : ∀ a, StrictMono (σ a))
    (lim : ∀ a, Tendsto (fun n => ∑ i ∈ R a (σ a n), v i) atTop (nhds (v (.inr a)))) :
    SeqCompactSpace (finiteSums v) := by
  apply (isSeqCompact_iff_seqCompactSpace (A := (finiteSums v : Set (D → ZMod 2)))).mp
  intro u hu
  change ∀ n, ∃ t : Finset (ℕ ⊕ ι), (∑ i ∈ t, v i) = u n at hu
  choose t ht using hu
  obtain ⟨a, rfl⟩ := surj t
  exact ⟨v (.inr a), atom_mem v _, σ a, inc a,
    (lim a).congr' (Eventually.of_forall fun n => ht (σ a n))⟩

/-- Use the same sequence of natural generators for all the specified pairs.
For each pair and candidate limit, a coordinate separates the two limits in `ZMod 2`. -/
private theorem span_no_limit {J : Type} (p : J → Ultrafilter ℕ) (φ : J → ℕ → ℕ)
    (v : (ℕ ⊕ ι) → D → ZMod 2)
    (sep : ∀ (j : J) (t : Finset (ℕ ⊕ ι)), ∃ d, (∀ i ∈ t, v i d = 0) ∧
      ∀ᶠ n in (p j : Filter ℕ), v (.inl (φ j n)) d = 1) :
    ∃ u : ℕ → finiteSums v,
      ∀ j, ¬ ∃ x, Tendsto (u ∘ φ j) (p j : Filter ℕ) (nhds x) := by
  refine ⟨fun n => ⟨v (.inl n), atom_mem v _⟩, ?_⟩
  rintro j ⟨⟨x, hx⟩, hu⟩
  obtain ⟨t, rfl⟩ := hx
  obtain ⟨d, hd, hn⟩ := sep j t
  have hz : (∑ i ∈ t, v i) d = 0 := by
    rw [Finset.sum_apply, Finset.sum_eq_zero hd]
  have he := tendsto_pi_nhds.mp (tendsto_subtype_rng.mp hu) d
  have ho : Tendsto (fun n => v (.inl (φ j n)) d) (p j : Filter ℕ) (nhds 1) :=
    tendsto_nhds_of_eventually_eq hn
  exact zero_ne_one (hz.symm.trans (tendsto_nhds_unique he ho))

end Limits

/-- Assemble the finite sums of the columns of a binary matrix into a
separable sequentially compact Hausdorff Boolean group. A single sequence
witnesses failure of convergence for every specified pair of a reindexing
and an ultrafilter. -/
theorem assemble {ι : Type} [LinearOrder ι] [WellFoundedLT ι]
    {J : Type} (p : J → Ultrafilter ℕ) (φ : J → ℕ → ℕ)
    (R : ι → ℕ → Finset (ℕ ⊕ ι))
    (old : ∀ a n i, Sum.inr i ∈ R a n → i < a) (surj : Function.Surjective R)
    (σ : ι → ℕ → ℕ) (inc : ∀ a, StrictMono (σ a))
    (D : Type) (X : D → (ℕ ⊕ ι) → ZMod 2)
    (fit : ∀ d a, ∀ᶠ n in atTop, (∑ i ∈ R a (σ a n), X d i) = X d (.inr a))
    (sep : ∀ (j : J) (t : Finset (ℕ ⊕ ι)), ∃ d, (∀ i ∈ t, X d i = 0) ∧
      ∀ᶠ n in (p j : Filter ℕ), X d (.inl (φ j n)) = 1) :
    ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ T2Space G ∧ SeqCompactSpace G ∧
      TopologicalSpace.SeparableSpace G ∧ Cardinal.mk G ≤ Cardinal.mk (Finset (ℕ ⊕ ι)) ∧
      (∀ g : G, g ^ 2 = 1) ∧ ∃ u : ℕ → G,
        ∀ j, ¬ ∃ x, Tendsto (u ∘ φ j) (p j : Filter ℕ) (nhds x) := by
  let v : (ℕ ⊕ ι) → D → ZMod 2 := fun i d => X d i
  have lim : ∀ a, Tendsto (fun n => ∑ i ∈ R a (σ a n), v i) atTop (nhds (v (.inr a))) := by
    intro a
    refine tendsto_pi_nhds.mpr fun d => tendsto_nhds_of_eventually_eq ?_
    simpa only [Finset.sum_apply, v] using fit d a
  refine ⟨Multiplicative (finiteSums v), inferInstance, inferInstance, inferInstance,
    inferInstanceAs (T2Space (finiteSums v)), span_seqCompact v R surj σ inc lim,
    span_separable v (fun a n => R a (σ a n)) (fun a n => old a (σ a n)) lim,
    Cardinal.mk_range_le (f := fun t : Finset (ℕ ⊕ ι) => ∑ i ∈ t, v i), ?_,
    span_no_limit p φ v sep⟩
  intro g
  rw [sq]
  change g.toAdd + g.toAdd = 0
  exact Subtype.ext (boolean_double _)

end CHSeq

open Filter

namespace CHSeq

/-- A descending chain of tail filters has a nontrivial infimum.
Including `atTop` ensures freeness even when the chain is empty. -/
private theorem tail_inf_neBot {J : Type} [LinearOrder J] (s : J → ℕ → ℕ)
    (cofinal : ∀ j, Tendsto (s j) atTop atTop)
    (nested : ∀ i j, j < i → map (s i) atTop ≤ map (s j) atTop) :
    NeBot (atTop ⊓ ⨅ j, map (s j) atTop) := by
  cases isEmpty_or_nonempty J with
  | inl h =>
    simp
    infer_instance
  | inr h =>
    have ha : Antitone (fun j => map (s j) atTop) :=
      antitone_iff_forall_lt.mpr fun _ _ hj => nested _ _ hj
    have le : (⨅ j, map (s j) atTop) ≤ atTop :=
      (iInf_le _ h.some).trans (cofinal _)
    rw [inf_eq_right.mpr le]
    exact iInf_neBot_of_directed ha.directed_ge fun _ => inferInstance

/-- Meet at most ℵ₁ subsequence requirements with one free ultrafilter.
At a stage with countably many predecessors the infimum of the previous
tail filters still has a countable base, so a single sequence can refine it.
Only the last step, passage to an ultrafilter, uses the full infimum. -/
private theorem common_refinement {I : Type} (m : Cardinal.mk I ≤ Cardinal.aleph 1)
    (P : I → (ℕ → ℕ) → Prop)
    (thin : ∀ i (v : ℕ → ℕ), ∃ r, StrictMono r ∧ P i (v ∘ r)) :
    ∃ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop ∧
      ∀ i, ∃ s, (p : Filter ℕ) ≤ map s atTop ∧ P i s := by
  classical
  obtain ⟨ord, wf, ho⟩ := Cardinal.exists_ord_eq_type_lt I
  let good (i : I) (v : Set.Iio i → ℕ → ℕ) (r : ℕ → ℕ) :=
    Tendsto r atTop (atTop ⊓ ⨅ j, map (v j) atTop) ∧ P i r
  let step (i : I) (v : ∀ j, j < i → ℕ → ℕ) :=
    Classical.epsilon (good i (fun j => v j j.property))
  let s := wellFounded_lt.fix (C := fun _ : I => ℕ → ℕ) step
  have ok (i : I) : good i (fun j => s j) (s i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have : Countable (Set.Iio i) :=
        (Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp
          ((Cardinal.mk_Iio_lt i ho).trans_le m))).to_subtype
      let f : Filter ℕ := atTop ⊓ ⨅ j : Set.Iio i, map (s j) atTop
      have : NeBot f := by
        apply tail_inf_neBot (fun j : Set.Iio i => s j)
        · exact fun j => (ih j j.property).1.mono_right inf_le_left
        · intro a b hb
          exact tendsto_iInf.mp (tendsto_inf.mp (ih a a.property).1).2 ⟨b, hb⟩
      obtain ⟨v, hv⟩ := f.exists_seq_tendsto
      obtain ⟨r, hr, hp⟩ := thin i v
      rw [show s i = step i (fun j _ => s j) from wellFounded_lt.fix_eq step i]
      exact Classical.epsilon_spec ⟨v ∘ r, hv.comp hr.tendsto_atTop, hp⟩
  have h := tail_inf_neBot s (fun i => (ok i).1.mono_right inf_le_left)
    (fun i j hj => tendsto_iInf.mp (tendsto_inf.mp (ok i).1).2 ⟨j, hj⟩)
  obtain ⟨p, hp⟩ := exists_ultrafilter_iff.mpr h
  exact ⟨p, hp.trans inf_le_left, fun i =>
    ⟨s i, hp.trans (inf_le_right.trans (iInf_le _ i)), (ok i).2⟩⟩

/-- Any family of at most ℵ₁ sequences in sequentially compact spaces
admits a simultaneous limit along one free ultrafilter on the naturals. -/
theorem common_limits {I : Type} (m : Cardinal.mk I ≤ Cardinal.aleph 1)
    (X : I → Type) [∀ i, TopologicalSpace (X i)] (hc : ∀ i, SeqCompactSpace (X i))
    (u : ∀ i, ℕ → X i) :
    ∃ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop ∧
      ∀ i, ∃ x, Tendsto (u i) (p : Filter ℕ) (nhds x) := by
  let P (i : I) (s : ℕ → ℕ) := ∃ x, Tendsto (u i ∘ s) atTop (nhds x)
  have thin (i : I) (v : ℕ → ℕ) : ∃ r, StrictMono r ∧ P i (v ∘ r) := by
    let := hc i
    obtain ⟨x, r, hr, hx⟩ := SeqCompactSpace.tendsto_subseq (u i ∘ v)
    exact ⟨r, hr, x, hx⟩
  obtain ⟨p, hp, h⟩ := common_refinement m P thin
  refine ⟨p, hp, fun i => ?_⟩
  obtain ⟨s, hs, x, hx⟩ := h i
  exact ⟨x, (tendsto_map' hx).mono_left hs⟩

open Cardinal in
/-- Under CH a single free ultrafilter works for every sequence in every
member of a family of sequentially compact spaces when both the family
and each space have size at most the continuum. No algebraic structure is needed. -/
theorem common_groups (ch : Cardinal.continuum.{0} = Cardinal.aleph 1)
    {I : Type} (m : Cardinal.mk I ≤ Cardinal.continuum)
    (X : I → Type) [∀ i, TopologicalSpace (X i)] (hc : ∀ i, SeqCompactSpace (X i))
    (size : ∀ i, Cardinal.mk (X i) ≤ Cardinal.continuum) :
    ∃ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop ∧
      ∀ i, ∀ v : ℕ → X i, ∃ x, Tendsto v (p : Filter ℕ) (nhds x) := by
  let J := Σ i, ℕ → X i
  have bound : #J ≤ ℵ₁ := by
    calc
      Cardinal.mk J = sum (fun i => #(ℕ → X i)) := mk_sigma _
      _ ≤ sum (fun _ : I => 𝔠) := by
        apply Cardinal.sum_le_sum
        intro i
        simp only [mk_arrow, lift_id, mk_nat]
        exact (power_le_power_right (size i)).trans_eq continuum_power_aleph0
      _ = #I * 𝔠 := sum_const' _ _
      _ ≤ 𝔠 * 𝔠 := mul_le_mul_left m _
      _ = ℵ₁ := continuum_mul_self.trans ch
  obtain ⟨p, hp, h⟩ := common_limits bound (fun j : J => X j.1)
    (fun j => hc j.1) (fun j => j.2)
  exact ⟨p, hp, fun i v => h ⟨i, v⟩⟩

end CHSeq

namespace CHSeq

open Filter Topology Cardinal

/-- For a prescribed array of free filters, one Boolean group and one sequence
suffice. The subsequence is chosen once for the whole row. -/
theorem avoid_rows (ch : continuum.{0} = aleph 1) (P : Requests Ω)
    (free : ∀ i n, (P i n : Filter ℕ) ≤ atTop) :
    ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ T2Space G ∧ SeqCompactSpace G ∧
      TopologicalSpace.SeparableSpace G ∧ Cardinal.mk G ≤ 𝔠 ∧
      (∀ g : G, g ^ 2 = 1) ∧ ∃ u : ℕ → G,
        ∀ i, ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ n, ¬ ∃ x, Tendsto (u ∘ φ) (P i n : Filter ℕ) (𝓝 x) := by
  obtain ⟨R,old,surj⟩ := schedule ch
  obtain ⟨p,hp⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨e,ok⟩ := build (R := R) old hp old_countable free
  let D := system (thinned R e) Set.univ
  let φ := fun j : Ω × ℕ => (e j.1).pull
  have sep (j : Ω × ℕ) (t : Finset (Letter Ω)) :
      ∃ d : D, (∀ i ∈ t, d.val i = 0) ∧
        ∀ᶠ n in (P j.1 j.2 : Filter ℕ), d.val (.inl (φ j n)) = 1 := by
    have ac : probe (P j.1 j.2) (φ j) ∈ tests p P e Set.univ :=
      Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr ⟨j.1, Set.mem_univ _, ⟨j.2,rfl⟩⟩)
    have rich := inherited (R := R) old hp (s := Set.univ)
      (by intro _ _ _ _; trivial) (fun i _ => ok i) ac
    obtain ⟨x,hx,l,z⟩ := rich t (by intro _ _ _ _; trivial)
    exact ⟨⟨x,hx⟩,fun i hi => (z i hi).1,
      (limit_eq _ (sample (φ j) (seed x))).mp l⟩
  obtain ⟨G,g,t,h,h₂,hc,d,m,f,u,b⟩ := assemble (fun j => P j.1 j.2) φ R old surj
    (fun a => (e a).take) (fun a => (ok a).inc) D Subtype.val
    (fun d i => d.property i (Set.mem_univ i)) sep
  refine ⟨G,g,t,h,h₂,hc,d,m.trans_eq ?_,f,u,
    fun i => ⟨_,(ok i).pull_inc,fun n => b (i,n)⟩⟩
  simp only [mk_finset_of_infinite, mk_sum, lift_id, mk_nat, Ω, mk_ord_toType,
    ← ch, aleph0_add_continuum]

/-- Every list of at most continuum many free directions can be defeated
countably many at a time, using subsequences of the same sequence. -/
theorem simultaneous (ch : continuum.{0} = aleph 1)
    (M : Set (Ultrafilter ℕ)) (m : Cardinal.mk M ≤ 𝔠)
    (free : ∀ p ∈ M, (p : Filter ℕ) ≤ atTop) :
    ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ T2Space G ∧ SeqCompactSpace G ∧
      TopologicalSpace.SeparableSpace G ∧ Cardinal.mk G ≤ 𝔠 ∧
      (∀ g : G, g ^ 2 = 1) ∧ ∃ u : ℕ → G,
        ∀ A ⊆ M, A.Countable → ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ∀ p ∈ A, ¬ ∃ x, Tendsto (u ∘ φ) (p : Filter ℕ) (𝓝 x) := by
  classical
  have bound : #(ℕ → M) ≤ #Ω := by
    rw [mk_arrow, lift_id, lift_id, mk_nat, show #Ω = 𝔠 from (mk_ord_toType _).trans ch.symm]
    exact (power_le_power_right m).trans_eq continuum_power_aleph0
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp bound
  obtain ⟨q,hq⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  let F (s : ℕ → M) := fun n => (s n).val
  let P := Function.extend f F (fun _ _ => q)
  have hP (i n) : (P i n : Filter ℕ) ≤ atTop := by
    by_cases hi : ∃ s, f s = i
    · obtain ⟨s,rfl⟩ := hi
      rw [show P (f s) = F s from f.injective.extend_apply _ _ _]
      exact free _ (s n).property
    · rw [show P i = (fun _ => q) from Function.extend_apply' F (fun _ _ => q) i hi]
      exact hq
  obtain ⟨G,g,t,h,h₂,hc,d,c,e,u,b⟩ := avoid_rows ch P hP
  refine ⟨G,g,t,h,h₂,hc,d,c,e,u,?_⟩
  intro A sub cnt
  rcases A.eq_empty_or_nonempty with rfl | ne
  · exact ⟨id,strictMono_id,fun _ hp => hp.elim⟩
  obtain ⟨r,hr⟩ := cnt.exists_eq_range ne
  let s : ℕ → M := fun n => ⟨r n,sub (hr.symm ▸ Set.mem_range_self n)⟩
  obtain ⟨φ,inc,fail⟩ := b (f s)
  rw [show P (f s) = r from f.injective.extend_apply F (fun _ _ => q) s] at fail
  rw [hr]
  exact ⟨φ,inc,Set.forall_mem_range.mpr fail⟩

end CHSeq

theorem Conjectures.BookProblems.UltrafilterDirections : (by
  classical
  exact
    Cardinal.continuum.{0} = Cardinal.aleph 1 →
      (∀ (I : Type), Cardinal.mk I ≤ Cardinal.continuum →
        ∀ (X : I → Type) [∀ i, TopologicalSpace (X i)], (∀ i, SeqCompactSpace (X i)) →
          (∀ i, Cardinal.mk (X i) ≤ Cardinal.continuum) →
            ∃ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ Filter.atTop ∧
              ∀ i, ∀ v : ℕ → X i, ∃ x, Filter.Tendsto v (p : Filter ℕ) (nhds x)) ∧
      (∀ M : Set (Ultrafilter ℕ), Cardinal.mk M ≤ Cardinal.continuum →
        (∀ p ∈ M, (p : Filter ℕ) ≤ Filter.atTop) →
          ∃ (G : Type) (_ : CommGroup G) (_ : TopologicalSpace G),
            IsTopologicalGroup G ∧ T2Space G ∧ SeqCompactSpace G ∧
            TopologicalSpace.SeparableSpace G ∧ Cardinal.mk G ≤ Cardinal.continuum ∧
            (∀ g : G, g ^ 2 = 1) ∧ ∃ u : ℕ → G, ∀ A ⊆ M, A.Countable →
              ∃ φ : ℕ → ℕ, StrictMono φ ∧
                ∀ p ∈ A, ¬ ∃ x, Filter.Tendsto (u ∘ φ) (p : Filter ℕ) (nhds x))) := by
  intro ch
  exact ⟨fun _ => CHSeq.common_groups ch, CHSeq.simultaneous ch⟩
