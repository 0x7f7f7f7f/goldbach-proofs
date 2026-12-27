import Conjectures.Bsd.PortNeutralUnitary.A39

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C08.Approx.CutFacts.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
variable {R : Type*} [Ring R] [Lab R] {U V W : Cut R} {f g : R}

def out (f : R) (U : Cut R) := mass (U.map f)
namespace out

@[simp] theorem im_eq (f g : R) : out f (im g) = rk (f * g) := by simp [out]

theorem mono (f : R) : Monotone (out f) := mass_mono.comp (Cut.map_mono _)

theorem nn (f : R) (U : Cut R) : 0 ≤ out f U := mass_nn _

theorem le (f : R) (U : Cut R) : out f U ≤ mass U := U.mass_map_le _

theorem le_rk (f : R) (U : Cut R) : out f U ≤ rk f :=
  (mass_mono (Cut.map_le_im f U)).trans_eq (mass_im _)

theorem mul (f g : R) (U : Cut R) : out (f * g) U = out f (U.map g) := by
  rw [out, out, Cut.map_map]

theorem mul_le (f g : R) (U : Cut R) : out (f * g) U ≤ out g U := by
  rw [mul]
  exact le _ _

theorem triangle (f g h : R) (U : Cut R) :
    out (f - h) U ≤ out (f - g) U + out (g - h) U := by
  obtain ⟨_, rfl⟩ := U.exists_im
  simp only [im_eq, sub_mul]
  exact rk_triangle ..

theorem symmetry (f g : R) (U : Cut R) : out (f - g) U = out (g - f) U := by
  obtain ⟨_, rfl⟩ := U.exists_im
  simp only [im_eq, sub_mul]
  exact rk_sub_comm ..

theorem congr (h : ∀ x ∈ U, f * x = g * x) : out f U = out g U := by
  obtain ⟨_, rfl⟩ := U.exists_im
  rw [im_eq, im_eq, h _ (mem_im_self _)]

theorem nullity (f : R) (U : Cut R) : mass (U ⊓ ker f) + out f U = mass U := by
  rw [Cut.inf_ker]
  exact U.mass_impose f

theorem vanishes (h : V ≤ U) (hk : V ≤ ker f) : out f U ≤ mass U - mass V :=
  le_sub_iff_add_le'.mpr <|
    (add_le_add (mass_mono (le_inf h hk)) le_rfl).trans (nullity _ _).le

theorem ker_anti (U : Cut R) (h : ker f ≤ ker g) : out g U ≤ out f U := by
  linarith only [nullity f U, nullity g U, mass_mono (inf_le_inf_left U h)]

theorem ker_congr (U : Cut R) (h : ker f = ker g) : out f U = out g U :=
  (ker_anti U h.ge).antisymm (ker_anti U h.le)

theorem cancel (f : R) (h : U.map g ≤ W) :
    out g U ≤ mass (W ⊓ ker f) + out (f * g) U := by
  rw [mul]
  unfold out
  exact (nullity f _).ge.trans
    (add_le_add (mass_mono (inf_le_inf_right _ h)) le_rfl)

theorem lipschitz (f : R) (h : U ≤ V) :
    out f V ≤ out f U + (mass V - mass U) := by
  linarith only [nullity f U, nullity f V, mass_mono (inf_le_inf_right (ker f) h)]

theorem local_mul {s t : Set ℕ} (hU : U.Local s) (hf : On t f) (hd : Disjoint t s) :
    out f U = rk f * mass U := hU.rk_map hf hd

@[simp] theorem move (σ : Equiv.Perm ℕ) (f : R) (U : Cut R) :
    out (ren σ f) (U.move σ) = out f U := by
  rw [out, out, ← Cut.move_map, Cut.mass_move]
end out

theorem Cells.out_of_as {I : Type*} [Fintype I] {j : ℕ} (C : Cells R I j)
    (v : I → R) (h : ∀ i, As (C.cell i) f (v i)) (hv : ∀ i, On {j}ᶜ (v i))
    (hU : U.Local {j}ᶜ) :
    out f U = (Fintype.card I : ℝ)⁻¹ * ∑ i, out (v i) U := by
  obtain ⟨g, hg, rfl⟩ := hU
  simp only [out.im_eq]
  exact C.rk_of_as _
    (fun i => (h i).mul (.refl ((C.loc i).comm hg disjoint_compl_right)))
    (fun i => (hv i).mul hg)
namespace Cut
variable {I : Type*} {w : Finset I} {F : I → Cut R} {x : R}

@[simp] theorem mem_inf_finset : x ∈ w.inf F ↔ ∀ i ∈ w, x ∈ F i := by
  rw [← im_le, Finset.le_inf_iff]
  simp only [im_le]

omit [Lab R] in
theorem sum_mem {g : I → R} (h : ∀ i ∈ w, g i ∈ U) : ∑ i ∈ w, g i ∈ U :=
  Finset.sum_induction _ (· ∈ U) (fun _ _ => add_mem) (zero_mem _) h

theorem map_sup_finset (f : R) (w : Finset I) (F : I → Cut R) :
    map f (w.sup F) = w.sup fun i => map f (F i) := by
  classical
  induction w using Finset.induction_on with
  | empty => simp
  | @insert i w hi ih => rw [Finset.sup_insert, Finset.sup_insert, map_sup, ih]

theorem local_inf_finset {s : Set ℕ} (hs : s.Nonempty) (h : ∀ i ∈ w, (F i).Local s) :
    (w.inf F).Local s := by
  classical
  induction w using Finset.induction_on with
  | empty => exact local_top
  | @insert i w hi ih =>
    rw [Finset.inf_insert]
    exact (h i (Finset.mem_insert_self ..)).inf
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hs

theorem local_sup_finset {s : Set ℕ} (hs : s.Nonempty) (h : ∀ i ∈ w, (F i).Local s) :
    (w.sup F).Local s := by
  classical
  induction w using Finset.induction_on with
  | empty => exact local_bot
  | @insert i w hi ih =>
    rw [Finset.sup_insert]
    exact (h i (Finset.mem_insert_self ..)).sup
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hs

theorem mass_sup_finset_le (w : Finset I) (F : I → Cut R) :
    mass (w.sup F) ≤ ∑ i ∈ w, mass (F i) := by
  classical
  induction w using Finset.induction_on with
  | empty => simp
  | @insert i w hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (mass_sup_le ..).trans (add_le_add le_rfl ih)

theorem mass_inf_kers (U : Cut R) (w : Finset I) (a : I → R) :
    mass U ≤ mass (U ⊓ w.inf (fun i => ker (a i))) + ∑ i ∈ w, out (a i) U := by
  classical
  induction w using Finset.induction_on with
  | empty => simp
  | @insert i w hi ih =>
    rw [Finset.inf_insert, Finset.sum_insert hi, inf_comm (ker (a i)), ← inf_assoc]
    let W := U ⊓ w.inf (fun i => ker (a i))
    have h : W ≤ U := inf_le_left
    linarith only [ih, out.nullity (a i) W, out.mono (a i) h]

def Direct (F : I → Cut R) : Prop :=
  ∀ i, ∃ p, (F i).Fixed p ∧ ∀ j, j ≠ i → F j ≤ ker p

theorem Direct.mono {G : I → Cut R} (h : Direct F) (hg : ∀ i, G i ≤ F i) :
    Direct G := by
  intro i
  obtain ⟨p, hi, hk⟩ := h i
  exact ⟨p, fun _ hx => hi (hg i hx), fun j ne => (hg j).trans (hk j ne)⟩

theorem Direct.mass_sup (h : Direct F) (w : Finset I) :
    mass (w.sup F) = ∑ i ∈ w, mass (F i) := by
  classical
  induction w using Finset.induction_on with
  | empty => simp
  | @insert i w hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    obtain ⟨p, hfix, hk⟩ := h i
    have hk' : w.sup F ≤ ker p :=
      Finset.sup_le fun j hj => hk j (by rintro rfl; contradiction)
    have he : F i ⊓ w.sup F = ⊥ := by
      apply le_bot_iff.mp
      intro x hx
      exact mem_bot.mpr ((hfix hx.1).symm.trans (mem_ker.mp (hk' hx.2)))
    simpa [he, ih] using mass_inf_sup (F i) (w.sup F)

theorem direct_im {a : I → R} (ha : OrthogonalIdempotents a) :
    Direct (fun i => im (a i)) := by
  intro i
  exact ⟨a i, fixed_im.mpr (ha.idem i),
    fun j ne => im_le.mpr (mem_ker.mpr (ha.ortho ne.symm))⟩

theorem cover [Fintype I] {a : I → R} (ha : CompleteOrthogonalIdempotents a)
    (U : Cut R) :
    U ≤ Finset.univ.sup (fun i => map (a i) U) := by
  intro x hx
  have e : x = ∑ i, a i * x := by rw [← Finset.sum_mul, ha.complete, one_mul]
  rw [e]
  exact sum_mem fun i hi => (Finset.le_sup (f := fun j => map (a j) U) hi)
    (mem_map_of_mem _ hx)
end Cut

theorem mass_le_sum_out {I : Type*} [Fintype I] {a : I → R}
    (ha : CompleteOrthogonalIdempotents a) (U : Cut R) :
    mass U ≤ ∑ i, out (a i) U :=
  (mass_mono (Cut.cover ha U)).trans (Cut.mass_sup_finset_le ..)

def leak (f : R) (U : Cut R) :=
  out f U - mass (U.map f ⊓ U)
namespace leak

theorem proj (h : U.Proj g) (f : R) :
    leak f U = out ((1 - g) * f) U := by
  rw [leak, h.inf_eq, out.mul]
  exact sub_eq_of_eq_add' ((U.map f).mass_impose (1 - g)).symm

theorem nn (f : R) (U : Cut R) : 0 ≤ leak f U :=
  sub_nonneg.mpr (mass_mono inf_le_left)

theorem sup (f : R) (U : Cut R) :
    leak f U + mass U = mass (U.map f ⊔ U) := by
  unfold leak out
  linarith only [Cut.mass_inf_sup (U.map f) U]

theorem lower_excess {I : Type*} [Fintype I] {a : I → R}
    (ha : CompleteOrthogonalIdempotents a) (i : I) (U : Cut R) :
    leak (a i) U + mass U ≤ ∑ j, out (a j) U := by
  rw [sup]
  exact (mass_mono (sup_le (Finset.le_sup (f := fun j => U.map (a j))
    (Finset.mem_univ i)) (Cut.cover ha U))).trans (Cut.mass_sup_finset_le ..)

theorem upper_excess {I : Type*} [Fintype I] {a : I → R}
    (ha : OrthogonalIdempotents a) (U : Cut R) :
    ∑ i, out (a i) U ≤ mass U + ∑ i, leak (a i) U := by
  let F := fun i => U.map (a i) ⊓ U
  have hd : Cut.Direct F :=
    (Cut.direct_im ha).mono fun i => inf_le_left.trans (Cut.map_le_im ..)
  have h : Finset.univ.sup F ≤ U := Finset.sup_le fun _ _ => inf_le_right
  unfold leak
  rw [Finset.sum_sub_distrib, ← hd.mass_sup]
  linarith only [mass_mono h]

theorem bound (hf : V.map f ≤ U) (hv : V ≤ U) :
    leak f U ≤ mass U - mass V := by
  obtain ⟨p, hp⟩ := U.exists_proj
  rw [proj hp]
  refine out.vanishes hv ?_
  intro x hx
  rw [mem_ker, mul_assoc]
  exact one_sub_zero.mpr (hp.fix (hf (Cut.mem_map_of_mem _ hx)))
end leak
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Mix.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open scoped BigOperators
open Set
namespace Colors
variable {I : Type} [Finite I] {s t : Set ℕ}

theorem fresh (hs : s.Finite) (I : Type) [Finite I] :
    ∃ f : I → ℕ, Function.Injective f ∧ ∀ i, f i ∉ s := by
  have hi := hs.infinite_compl
  let := hi.to_subtype
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat I
  let f := Infinite.natEmbedding ↥(sᶜ)
  exact ⟨fun i => ↑(f (g i)), Subtype.val_injective.comp (f.injective.comp hg), fun i => (f (g i)).2⟩

theorem extend (hs : s.Finite) {f g : I → ℕ}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfs : ∀ i, f i ∉ s) (hgs : ∀ i, g i ∉ s) :
    ∃ σ : Equiv.Perm ℕ, EqOn σ id s ∧ ∀ i, σ (f i) = g i := by
  let := Fintype.ofFinite I
  let : Fintype {x // x ∈ s} := hs.fintype
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (Sum.elim f (Subtype.val : s → ℕ)) (Sum.elim g Subtype.val)
    (Sum.elim_injective.mpr ⟨hf, Subtype.val_injective,
      fun i b he => hfs i (he.symm ▸ b.2)⟩)
    (Sum.elim_injective.mpr ⟨hg, Subtype.val_injective,
      fun i b he => hgs i (he.symm ▸ b.2)⟩)
  exact ⟨σ, fun i hi => hσ (.inr ⟨i, hi⟩), fun i => hσ (.inl i)⟩

theorem copies (hs : s.Finite) (ht : t.Finite) (hd : Disjoint s t)
    (I : Type) [Finite I] :
    ∃ σ : I → Equiv.Perm ℕ,
      (∀ i, EqOn (σ i) id s) ∧
      (∀ i, Disjoint (s ∪ t) (σ i '' t)) ∧
      Pairwise (fun i j => Disjoint (σ i '' t) (σ j '' t)) := by
  let := ht.fintype
  obtain ⟨g, hg, hn⟩ := fresh (hs.union ht) (I × t)
  have he (i : I) := extend hs (g := fun x => g (i, x)) Subtype.val_injective
    (fun _ _ h => (Prod.mk.inj (hg h)).2)
    (fun x => disjoint_left.mp hd.symm x.2)
    (fun x hh => hn (i, x) (.inl hh))
  choose σ hσ hσg using he
  refine ⟨σ, hσ, ?_, ?_⟩
  · intro i
    rw [disjoint_right]
    rintro _ ⟨x, hx, rfl⟩
    exact (hσg i ⟨x, hx⟩).symm ▸ hn (i, ⟨x, hx⟩)
  · intro i j ne
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact ne (Prod.mk.inj (hg ((hσg i ⟨x, hx⟩).symm.trans
      (he.symm.trans (hσg j ⟨y, hy⟩))))).1
end Colors
variable {R : Type*} [Ring R] [Lab R] {f g : R} {σ : Equiv.Perm ℕ}
  {s t : Set ℕ} {U : Cut R}

theorem Cut.Local.move (h : U.Local s) (hm : MapsTo σ s t) :
    (U.move σ).Local t := by
  obtain ⟨_, hf, rfl⟩ := h
  rw [Cut.move_im]
  exact (hf.move hm).im

@[simp] theorem Cut.move_symm (σ : Equiv.Perm ℕ) (U : Cut R) :
    (U.move σ.symm).move σ = U := by
  obtain ⟨_, rfl⟩ := U.exists_im
  simp

def cm (f g : R) := f*g - g*f

theorem out.cm_symm (f g : R) (U : Cut R) : out (cm f g) U = out (cm g f) U :=
  out.symmetry ..

theorem out.cm_move (σ : Equiv.Perm ℕ) (f g : R) (U : Cut R) :
    out (cm (ren σ f) (ren σ g)) (U.move σ) = out (cm f g) U := by
  simp only [cm, ← map_mul, ← map_sub, out.move]

def Cells.roll {I : Type*} [Fintype I] {j : ℕ} (C : Cells R I j)
    (v : I → R) : R := ∑ i, C.cell i * v i
section
variable {I : Type*} [Fintype I] {j : ℕ}
namespace Cells

structure By (C : Cells R I j) (f : R) (v : I → R) : Prop where
  spec (i) : As (C.cell i) f (v i)
  loc (i) : On {j}ᶜ (v i)
variable {C : Cells R I j} {v w : I → R}

theorem by_roll (C : Cells R I j) (h : ∀ i, On {j}ᶜ (v i)) :
    C.By (C.roll v) v :=
  ⟨fun i => as_sum C.meas _ _ ((C.loc i).comm (h i) disjoint_compl_right), h⟩

theorem by_const (C : Cells R I j) (hf : On {j}ᶜ f) : C.By f (fun _ => f) :=
  ⟨fun i => .refl ((C.loc i).comm hf disjoint_compl_right), fun _ => hf⟩

theorem By.mul (hf : C.By f v) (hg : C.By g w) : C.By (f*g) (fun i => v i * w i) :=
  ⟨fun i => (hf.spec i).mul (hg.spec i), fun i => (hf.loc i).mul (hg.loc i)⟩

theorem By.sub (hf : C.By f v) (hg : C.By g w) : C.By (f-g) (fun i => v i - w i) :=
  ⟨fun i => (hf.spec i).sub (hg.spec i), fun i => (hf.loc i).sub (hg.loc i)⟩

theorem By.cm (hf : C.By f v) (hg : C.By g w) :
    C.By (cm f g) (fun i => cm (v i) (w i)) :=
  (hf.mul hg).sub (hg.mul hf)

theorem By.sum (hf : C.By f v) : C.roll v = f := sum_of_as C.meas _ hf.spec

theorem By.eq (hf : C.By f v) (hg : C.By g w) (h : ∀ i, v i = w i) : f = g := by
  rw [← hf.sum, ← hg.sum, funext h]

theorem By.on (hf : C.By f v) (hj : j ∈ s) (h : ∀ i, On s (v i)) : On s f := by
  rw [← hf.sum]
  exact Lab.on_sum fun i _ => ((C.loc i).mono (singleton_subset_iff.mpr hj)).mul (h i)

theorem By.out (hf : C.By f v) (hU : U.Local {j}ᶜ) :
    out f U = 𝔼 i, out (v i) U := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  exact C.out_of_as v hf.spec hf.loc hU
end Cells
end
variable {I : Type*} [Fintype I]

def Mix (patch : I → Set ℕ) (rand : Set ℕ) (f : R) : Prop :=
  ∀ ⦃U : Cut R⦄, U.Local randᶜ → ∀ ⦃g : R⦄, On randᶜ g → ∀ d : I → ℝ,
    (∀ i, ∀ x : R, On (patch i) x → out (cm x g) U ≤ d i) →
    out (cm f g) U ≤ 𝔼 i, d i
namespace Mix
variable {patch patch' : I → Set ℕ}

theorem mono (hf : Mix patch s f) (hp : ∀ i, patch i ⊆ patch' i) (hs : s ⊆ t) :
    Mix patch' t f := by
  intro U hU g hg d h
  exact hf (hU.mono (compl_subset_compl.mpr hs))
    (hg.mono (compl_subset_compl.mpr hs)) d
    (fun i x hx => h i x (hx.mono (hp i)))

theorem move (hf : Mix patch s f) (hp : ∀ i, MapsTo σ (patch i) (patch' i))
    (hs : MapsTo σ s t) : Mix patch' t (ren σ f) := by
  intro U hU g hg d h
  have hs' : MapsTo σ.symm tᶜ sᶜ := by
    intro x hx hx'
    exact hx (by simpa using hs hx')
  have he (x : R) := out.cm_move σ x (ren σ.symm g) (U.move σ.symm)
  simp only [Lab.ren_symm, Cut.move_symm] at he
  rw [he]
  exact hf (hU.move hs') (hg.move hs') d (fun i x hx => by
    rw [← he]
    exact h i _ (hx.move (hp i)))

theorem selector {j : ℕ} {C : Cells R I j} {v : I → R}
    (hf : C.By f v) (hj : j ∈ s) (hv : ∀ i, On (patch i) (v i)) :
    Mix patch s f := by
  intro U hU g hg d h
  have le : sᶜ ⊆ {j}ᶜ := compl_subset_compl.mpr (singleton_subset_iff.mpr hj)
  rw [(hf.cm (C.by_const (hg.mono le))).out (hU.mono le)]
  exact Finset.expect_le_expect fun i _ => h i _ (hv i)

theorem average {J : Type*} [Fintype J] [Nonempty J] {j : ℕ} {C : Cells R J j} {v : J → R}
    (hf : C.By f v) (hj : j ∈ s) (hv : ∀ i, Mix patch s (v i)) :
    Mix patch s f := by
  intro U hU g hg d h
  have le : sᶜ ⊆ {j}ᶜ := compl_subset_compl.mpr (singleton_subset_iff.mpr hj)
  rw [(hf.cm (C.by_const (hg.mono le))).out (hU.mono le)]
  exact Finset.expect_le Finset.univ_nonempty fun i _ => hv i hU hg d h
open Classical in
theorem cross (hf : Mix patch s f) (hg : Mix patch' t g)
    (hu : U.Local sᶜ) (hu' : U.Local tᶜ)
    (hfg : On sᶜ g) (hp : ∀ i, patch i ⊆ tᶜ) :
    out (cm f g) U ≤
      (𝔼 i, 𝔼 j, if Disjoint (patch i) (patch' j) then (0:ℝ) else 1) * mass U := by
  simp only [Finset.expect_mul]
  apply hf hu hfg
  intro i x hx
  rw [out.cm_symm]
  apply hg hu' (hx.mono (hp i))
  intro j y hy
  split
  · next hd =>
      have he : cm y x = 0 := sub_eq_zero.mpr (hy.comm hx hd.symm).eq
      rw [zero_mul, he]
      exact (out.le_rk ..).trans Lab.rk_zero.le
  · rw [one_mul]
    exact out.le ..
end Mix
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Input.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Set

def Triangle {K L : Type} [MetricSpace K] [Group K]
    {R : Type*} [Ring R] [Lab R]
    (δ α : ℝ) (k : L → K) (a b c : L → R) : Prop :=
  (∀ i j, rk (cm (a i) (b j)) ≤ α) ∧
  (∀ i l, rk (cm (a i) (c l)) ≤ α) ∧
  (∀ j l, rk (cm (b j) (c l)) ≤ α) ∧
  (∀ i j l, δ < dist (k i * k j) (k l) → rk (a i * b j * c l) ≤ α)
variable {K L : Type} [MetricSpace K] [Group K] [Fintype L] {g : Grid K}

structure Input (t : Tune g L) (R : Type*) [Ring R] [Lab R] where
  p : ℕ → ℕ → L → R
  k : L → K
  loc (x y i) : On {x,y} (p x y i)
  rename (σ : Equiv.Perm ℕ) (x y i) : ren σ (p x y i) = p (σ x) (σ y) i
  meas (x y) : CompleteOrthogonalIdempotents (p x y)
  tests {x y z} : x ≠ y → y ≠ z → x ≠ z →
    Triangle g.δ t.α k (p x y) (p y z) (p x z)
variable {R : Type*} [Ring R] [Lab R]

lemma Lab.On.cm {s : Set ℕ} {f g : R} (hf : On s f) (hg : On s g) :
    On s (cm f g) := (hf.mul hg).sub (hg.mul hf)

lemma rk_cm_symm (a b : R) : rk (cm a b) = rk (cm b a) := rk_sub_comm ..

omit [Lab R] in
lemma cm_zero {a b : R} (h : Commute a b) : cm a b = 0 := sub_eq_zero.mpr h

lemma rk_reverse (a b c : R) :
    rk (c*b*a) ≤ rk (a*b*c) + rk (cm a b) + rk (cm a c) + rk (cm b c) := by
  have h₁ : rk (b*a*c) ≤ rk (a*b*c) + rk (cm a b) := by
    rw [show b*a*c = a*b*c - cm a b*c by simp [cm,sub_mul]]
    exact (rk_sub_le ..).trans (add_le_add le_rfl (Lab.mul_le_l ..))
  have h₂ : rk (b*c*a) ≤ rk (a*b*c) + rk (cm a b) + rk (cm a c) := by
    rw [show b*c*a = b*a*c - b*cm a c by simp [cm,mul_sub,mul_assoc]]
    exact (rk_sub_le ..).trans (add_le_add h₁ (Lab.mul_le_r ..))
  rw [show c*b*a = b*c*a - cm b c*a by simp [cm,sub_mul]]
  exact (rk_sub_le ..).trans (add_le_add h₂ (Lab.mul_le_l ..))
namespace Input
variable {t : Tune g L} (E : Input t R) {x y z w : ℕ}

lemma on {s : Set ℕ} (hx : x ∈ s) (hy : y ∈ s) (i : L) :
    On s (E.p x y i) :=
  (E.loc x y i).mono (insert_subset hx (singleton_subset_iff.mpr hy))

lemma same (x y) (i j) : Commute (E.p x y i) (E.p x y j) := by
  rcases eq_or_ne i j with rfl|h
  · rfl
  · exact ((E.meas x y).ortho h).trans ((E.meas x y).ortho h.symm).symm

lemma pair (xy : x ≠ y) (zw : z ≠ w) (no : ¬(x = w ∧ y = z)) (i j) :
    rk (cm (E.p x y i) (E.p z w j)) ≤ t.α := by
  rcases eq_or_ne x z with rfl|xz
  · rcases eq_or_ne y w with rfl|yw
    · rw [cm_zero (E.same ..), Lab.rk_zero]; exact t.hα.le
    · exact (E.tests xy yw zw).2.1 i j
  rcases eq_or_ne y w with rfl|yw
  · exact (E.tests xz.symm xy zw).2.2.1 i j
  rcases eq_or_ne x w with rfl|xw
  · rw [rk_cm_symm]
    exact (E.tests zw xy (fun he ↦ no ⟨rfl,he.symm⟩)).1 j i
  rcases eq_or_ne y z with rfl|yz
  · exact (E.tests xy zw xw).1 i j
  have d : Disjoint ({x,y} : Set ℕ) {z,w} := by
    simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert_iff,
      mem_singleton_iff, not_or]
    exact ⟨⟨xz,xw⟩,yz,yw⟩
  rw [cm_zero ((E.loc ..).comm (E.loc ..) d), Lab.rk_zero]
  exact t.hα.le

lemma square (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (xw : x ≠ w) (wz : w ≠ z) {i j a b}
    (bad : 2*g.δ < dist (E.k i * E.k j) (E.k a * E.k b)) :
    rk (E.p x y i * E.p y z j * E.p w z b * E.p x w a) ≤ t.β := by
  let term l := E.p x y i * E.p y z j * E.p x z l * E.p w z b * E.p x w a
  rw [show E.p x y i * E.p y z j * E.p w z b * E.p x w a = ∑ l, term l by
    simp only [term, ← Finset.sum_mul, ← Finset.mul_sum, (E.meas x z).complete, mul_one]]
  refine (rk_sum_le ..).trans ((size.sum_le ?_).trans t.square)
  intro l
  unfold term
  by_cases h : g.δ < dist (E.k i * E.k j) (E.k l)
  · refine (Lab.mul_le_l ..).trans ((Lab.mul_le_l ..).trans ?_)
    exact ((E.tests xy yz xz).2.2.2 i j l h).trans (by linarith only [t.hα])
  have h' : g.δ < dist (E.k a * E.k b) (E.k l) := by
    rw [dist_comm]
    linarith only [h,bad,dist_triangle (E.k i * E.k j) (E.k l) (E.k a * E.k b)]
  rw [mul_assoc _ (E.p x z l), mul_assoc]
  refine (Lab.mul_le_r ..).trans ((rk_reverse ..).trans ?_)
  have H := E.tests xw wz xz
  linarith only [H.2.2.2 a b l h', H.1 a b, H.2.1 a l, H.2.2.1 b l]
end Input
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Contest.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Split Sheet Ob Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical
variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]
variable {K L : Type} [MetricSpace K] [Group K] [Fintype L]
  {g : Grid K} {t : Tune g L}

structure Contest (C : Sheet) [C.Tensor] [C.Length] (t : Tune g L) where
  X : C.Ob
  pos : 0 < X.rk
  p : L → (X * X).End
  k : L → K
  meas : CompleteOrthogonalIdempotents p
  flat : Flat g.δ t.α X p k
namespace Contest
variable (M : Contest C t)

def atom (x : ℕ) : Letter C := ⟨x, 0, M.X, M.pos⟩

def vertex (x) := Word.single (M.atom x)

omit [C.Rectangle] in
lemma apart {x y} (h : x ≠ y) : Disjoint (M.vertex x).set (M.vertex y).set := by
  simp [vertex, atom, h]

def edge (x y : ℕ) : Word C :=
  (M.vertex x).join (Word.single ⟨y, if x = y then 1 else 0, M.X, M.pos⟩)
    (by by_cases h : x = y <;> simp [vertex, atom, h])

def op (x y : ℕ) : (M.X * M.X).End →+* Cyl C := (M.edge x y).cyl

lemma op_eq {x y} (h : x ≠ y) (f) :
    M.op x y f = ((M.vertex x).join _ (M.apart h)).cyl f :=
  Word.cyl_eq _ _ (by simp [edge,vertex,atom,Word.join,Word.single,h]) rfl
variable [C.Ab] [C.FlatRects] [C.ProductLength] [C.Ranked] [Ready C]
open Word

lemma tests {x y z} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) :
    Triangle g.δ t.α M.k (fun i => M.op x y (M.p i)) (fun i => M.op y z (M.p i))
      (fun i => M.op x z (M.p i)) := by
  let vx := M.vertex x
  let vy := M.vertex y
  let vz := M.vertex z
  let T := (vx.join vy (M.apart xy)).join vz (by
    rw [set_join, Set.disjoint_union_left]; exact ⟨M.apart xz, M.apart yz⟩)
  let R := vx.join (vy.join vz (M.apart yz)) (by
    rw [set_join, Set.disjoint_union_right]; exact ⟨M.apart xy, M.apart xz⟩)
  let S := (vx.join vz (M.apart xz)).join vy (by
    rw [set_join, Set.disjoint_union_left]; exact ⟨M.apart xy, M.apart yz.symm⟩)
  let a (i) : T.ob.End := (Slot.right _ _).op (M.p i)
  let b (i) : T.ob.End := ⟨M.X.id * (M.p i).arr, show (Sheet.Arr.On _ (M.X*M.X*M.X) (M.X*M.X*M.X)) by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul M.X.id (M.p i).arr) (Eq.trans (congrArg (fun x => x * (M.p i).arr.src) (src_id M.X)) (congrArg (fun x => M.X * x) (Hom.src_arr (M.p i))))) (Eq.symm (mul_assoc M.X M.X M.X)), Eq.trans (Eq.trans (tgt_mul M.X.id (M.p i).arr) (Eq.trans (congrArg (fun x => x * (M.p i).arr.tgt) (tgt_id M.X)) (congrArg (fun x => M.X * x) (Hom.tgt_arr (M.p i))))) (Eq.symm (mul_assoc M.X M.X M.X))⟩⟩
  have e (i) : M.op x y (M.p i) = T.cyl (a i) := by
    rw [M.op_eq xy]; exact (cyl_first ..).symm
  have f (i) : M.op y z (M.p i) = T.cyl (b i) := by
    rw [M.op_eq yz]
    trans R.cyl ((Slot.left _ _).op (M.p i))
    · exact (cyl_second ..).symm
    · exact cyl_eq _ _ (List.append_assoc ..).symm (Slot.arr_left_op ..)
  let s := M.X.id * M.X.swap M.X
  have r : path S T s := by
    have h := (path_id vx).mul (path_swap (M.apart yz.symm))
    change Route _ ((_ ++ _) ++ _) ((_ ++ _) ++ _) _
    rw [List.append_assoc, List.append_assoc]
    exact h
  let c (i) : T.ob.End := (Slot.ofIso s (path_on r) r.iso).op (a i)
  have h (i) : M.op x z (M.p i) = T.cyl (c i) := by
    rw [M.op_eq xz]
    trans S.cyl (a i)
    · exact (cyl_first ..).symm
    · exact (cyl_path r (a i)).symm
  have si : s.inv = s := by
    unfold s
    (focus (rewrite [Iso.inv_mul, inv_swap, Split.invIdentity]; rotate_left; exact iso_id M.X; exact iso_swap M.X M.X; try with_reducible rfl))
  have ce (i) : (c i).arr = (Sheet.Arr.comp s ((Sheet.Arr.comp ((a i).arr) s))) := by
    unfold c
    erw [Slot.arr_ofIso_op, si] <;> rfl
  obtain ⟨ab,ac,bc,bad⟩ := M.flat
  have read (z : T.ob.End) : Lab.rk (T.cyl z) ≤ t.α ↔ len z.arr ≤ t.α * T.ob.rk := by
    rw [rk_cyl, div_le_iff₀ T.pos]
  simp only [Triangle, cm, e, f, h, ← map_mul, ← map_sub, read,
    Hom.arr_sub, Hom.arr_mul, ce]
  exact ⟨ab,ac,bc,bad⟩

def input : Input t (Cyl C) where
  p x y i := M.op x y (M.p i)
  k := M.k
  loc x y i := (M.edge x y).on_cyl (by
    simp [colors,edge,vertex,atom, Set.insert_subset_iff]) _
  rename σ x y i := by
    refine ((M.edge x y).ren_cyl σ (M.p i)).trans ?_
    change _ = (M.edge _ _).cyl (M.p i)
    exact cyl_eq _ _ (by simp [Word.move,edge,vertex,atom,join,single,Letter.move]) rfl
  meas x y := M.meas.map (M.op x y)
  tests := M.tests
end Contest
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Chart.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Split Sheet Ob Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical
variable {C : Sheet} [C.Tensor] [C.Length]
variable {X Y Z : C.Ob}

structure Chart (X : C.Ob) where
  word : Word C
  inc : C.Arr
  pr : C.Arr
  i : (Sheet.Arr.On inc X word.ob)
  p : (Sheet.Arr.On pr word.ob X)
  pi : (Sheet.Arr.comp pr inc) = X.id
namespace Chart
variable (x : Chart X)

lemma src_inc : x.inc.src = X := x.i.src

lemma tgt_inc : x.inc.tgt = x.word.ob := x.i.tgt

lemma src_pr : x.pr.src = x.word.ob := x.p.src

lemma tgt_pr : x.pr.tgt = X := x.p.tgt

def move (σ : Equiv.Perm ℕ) : Chart X :=
  ⟨x.word.move σ, x.inc, x.pr, x.i, x.p, x.pi⟩

def full (w : Word C) : Chart w.ob :=
  ⟨w, w.ob.id, w.ob.id, by exact on_iff.mpr ⟨src_id w.ob, tgt_id w.ob⟩, by exact on_iff.mpr ⟨src_id w.ob, tgt_id w.ob⟩, id_comp rfl⟩

def Apart (y : Chart Y) := Disjoint x.word.set y.word.set

def join (y : Chart Y) (d : (Chart.Apart (x) (y))) : Chart (X * Y) :=
  ⟨x.word.join y.word d, x.inc * y.inc, x.pr * y.pr,
    x.i.mul y.i, x.p.mul y.p, by (focus (rewrite [← comp_mul_comp, pi, pi, Ob.id_mul]; rotate_left; exact Eq.trans (tgt_inc x) (Eq.symm (src_pr x)); exact Eq.trans (tgt_inc y) (Eq.symm (src_pr y)); try with_reducible rfl))⟩
section
variable {x} {y : Chart Y} {z : Chart Z}

lemma Apart.symm (d : (Chart.Apart (x) (y))) : (Chart.Apart (y) (x)) := Disjoint.symm d

lemma apart_join_l (d : (Chart.Apart (x) (y))) :
    (Chart.Apart ((Chart.join (x) (y) (by exact d))) (z)) ↔ (Chart.Apart (x) (z)) ∧ (Chart.Apart (y) (z)) := by
  change Disjoint (x.word.join _ d).set _ ↔ _
  erw [Word.set_join, Set.disjoint_union_left]; rfl

lemma apart_join_r (d : (Chart.Apart (x) (y))) :
    (Chart.Apart (z) ((Chart.join (x) (y) (by exact d)))) ↔ (Chart.Apart (z) (x)) ∧ (Chart.Apart (z) (y)) := by
  change Disjoint _ (x.word.join _ d).set ↔ _
  erw [Word.set_join, Set.disjoint_union_right]; rfl

lemma ext (y : Chart X) (l : x.word.ls = y.word.ls) (i : x.inc = y.inc) (p : x.pr = y.pr) :
    x = y := by
  obtain ⟨⟨_,_,_,a⟩, _⟩ := x
  obtain ⟨⟨_,_,_,b⟩, _⟩ := y
  cases l; cases i; cases p; cases a; cases b; rfl

lemma move_join (σ) (d : (Chart.Apart (x) (y))) (e : (Chart.Apart (x.move σ) (y.move σ))) :
    ((Chart.join (x) (y) (by exact d))).move σ = (Chart.join (x.move σ) (y.move σ) (by exact e)) :=
  ext _ List.map_append rfl rfl
end

lemma move_eq {σ τ : Equiv.Perm ℕ} (h : Set.EqOn σ τ x.word.colors) :
    x.move σ = x.move τ :=
  ext _ (List.map_congr_left (fun _ hi => Letter.ext (h ⟨_,hi,rfl⟩) rfl rfl)) rfl rfl

lemma join_full {v w : Word C} (d : (Chart.Apart (full v) (full w))) :
    (Chart.join (full v) (full w) (by exact d)) = full (v.join w d) :=
  ext _ rfl (Ob.id_mul ..).symm (Ob.id_mul ..).symm

def lift : X.End →ₙ+* x.word.ob.End where
  toFun f := ⟨(Sheet.Arr.comp x.inc ((Sheet.Arr.comp f.arr x.pr))), by exact on_iff.mpr ⟨Eq.trans (src_comp x.inc (f.arr.comp x.pr)) (Eq.trans (src_comp f.arr x.pr) (src_pr x)), Eq.trans (tgt_comp x.inc (f.arr.comp x.pr)) (tgt_inc x)⟩⟩
  map_zero' := Hom.ext (show (Sheet.Arr.comp x.inc ((Sheet.Arr.comp (X.zero X) x.pr))) = _ by simp [src_pr, tgt_inc])
  map_add' f g := Hom.ext (show (Sheet.Arr.comp x.inc ((Sheet.Arr.comp ((f.arr + g.arr)) x.pr))) = _ by (focus (rewrite [add_comp, comp_add]; rotate_left; exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_comp f.arr x.pr) (src_pr x)) (Eq.symm (Eq.trans (src_comp g.arr x.pr) (src_pr x))), Eq.trans (Eq.trans (tgt_comp f.arr x.pr) (Hom.tgt_arr f)) (Eq.symm (Eq.trans (tgt_comp g.arr x.pr) (Hom.tgt_arr g)))⟩; exact par_iff.mpr ⟨Eq.trans (Hom.src_arr f) (Eq.symm (Hom.src_arr g)), Eq.trans (Hom.tgt_arr f) (Eq.symm (Hom.tgt_arr g))⟩; try with_reducible rfl)); rfl)
  map_mul' f g := Hom.ext (show (Sheet.Arr.comp x.inc ((Sheet.Arr.comp (((Sheet.Arr.comp f.arr g.arr))) x.pr))) =
    (Sheet.Arr.comp (((Sheet.Arr.comp x.inc ((Sheet.Arr.comp f.arr x.pr))))) ((Sheet.Arr.comp x.inc ((Sheet.Arr.comp g.arr x.pr))))) by
      (focus (rewrite [comp_assoc, comp_assoc x.inc, comp_assoc, ← comp_assoc x.pr, pi, id_comp]; rotate_left; exact Eq.trans (tgt_comp g.arr x.pr) (Hom.tgt_arr g); try with_reducible rfl)))

lemma lift_arr (f) : (x.lift f).arr = (Sheet.Arr.comp x.inc ((Sheet.Arr.comp f.arr x.pr))) := rfl

lemma lift_one : (x.lift 1).arr = (Sheet.Arr.comp x.inc x.pr) := by (focus (rewrite [lift_arr, Hom.arr_one, id_comp]; rotate_left; exact tgt_pr x; try with_reducible rfl))
variable [C.Rectangle]

def op : X.End →ₙ+* Cyl C := x.word.cyl.toNonUnitalRingHom.comp x.lift

def e := x.op 1

lemma op_eq (f) : x.op f = x.word.cyl (x.lift f) := rfl

lemma e_op (f) : x.e * x.op f = x.op f := by rw [e, ← map_mul, one_mul]

lemma op_e (f) : x.op f * x.e = x.op f := by rw [e, ← map_mul, mul_one]

lemma full_op (v : Word C) (f) : (full v).op f = v.cyl f := by
  suffices h : (full v).lift f = f by exact congrArg v.cyl h
  exact Hom.ext (show (Sheet.Arr.comp v.ob.id ((Sheet.Arr.comp f.arr v.ob.id))) = _ by (focus (rewrite [comp_id,id_comp]; rotate_left; exact Hom.tgt_arr f; exact Hom.src_arr f; try with_reducible rfl)))

lemma full_e (v : Word C) : (full v).e = 1 := by rw [e,full_op,map_one]

lemma join_op_right {y : Chart Y} (d : (Chart.Apart (x) (y))) (f) :
    ((Chart.join (x) (y) (by exact d))).op ((Slot.right _ _).op f) = x.op f * y.e := by
  rw [e, op_eq, op_eq, op_eq, Word.cyl_mul d]
  apply congrArg (x.word.join y.word d).cyl
  apply Hom.ext
  change (Sheet.Arr.comp (x.inc * y.inc) ((Sheet.Arr.comp (f.arr * Y.id) (x.pr * y.pr)))) = (x.lift f).arr * (y.lift 1).arr
  (focus (rewrite [← comp_mul_comp, id_comp, ← comp_mul_comp, lift_arr, lift_one]; rotate_left; exact Eq.trans (Eq.trans (tgt_comp f.arr x.pr) (Hom.tgt_arr f)) (Eq.symm (src_inc x)); exact Eq.trans (tgt_pr y) (Eq.symm (src_inc y)); exact tgt_pr y; exact Eq.trans (tgt_pr x) (Eq.symm (Hom.src_arr f)); exact Eq.trans (tgt_pr y) (Eq.symm (src_id Y)); try with_reducible rfl))

lemma join_e {y : Chart Y} (d : (Chart.Apart (x) (y))) :
    ((Chart.join (x) (y) (by exact d))).e = x.e * y.e := by
  simpa [e] using x.join_op_right d 1

def cut : Cut (Cyl C) := im x.e

lemma idem : IsIdempotentElem x.e := x.e_op 1

lemma mem_cut {w} : w ∈ x.cut ↔ x.e * w = w := mem_im_idem x.idem

def Plays (f : X.End) (a : Cyl C) := x.op f = a * x.e

lemma plays_one : x.Plays 1 1 := (one_mul _).symm

lemma plays_zero : x.Plays 0 0 := by simp [Plays]

lemma full_plays (v : Word C) (f) : (full v).Plays f (v.cyl f) := by
  rw [Plays, full_op, full_e, mul_one]
variable {x} {y : Chart Y} {f g : X.End} {a b : Cyl C}

lemma Plays.add (h : x.Plays f a) (k : x.Plays g b) : x.Plays (f+g) (a+b) := by
  rw [Plays, map_add, h, k, add_mul]

lemma Plays.sub (h : x.Plays f a) (k : x.Plays g b) : x.Plays (f-g) (a-b) := by
  rw [Plays, map_sub, h, k, sub_mul]

lemma Plays.mul (h : x.Plays f a) (k : x.Plays g b) : x.Plays (f*g) (a*b) := by
  rw [Plays, map_mul, h, mul_assoc, e_op, k, mul_assoc]

lemma plays_natCast (x : Chart X) (n : ℕ) : x.Plays n n := by
  induction n with
  | zero => rw [Nat.cast_zero,Nat.cast_zero]; exact plays_zero _
  | succ _ ih => rw [Nat.cast_succ,Nat.cast_succ]; exact ih.add x.plays_one

lemma plays_sum {J : Type} {s : Finset J} {f : J → X.End} {a : J → Cyl C}
    (h : ∀ i ∈ s, x.Plays (f i) (a i)) :
    x.Plays (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  erw [Plays,map_sum,Finset.sum_mul]; exact Finset.sum_congr rfl h

lemma realize (ha : a ∈ x.word.has) (h : x.cut.map a ≤ x.cut) :
    ∃ f, x.Plays f a := by
  have k := x.mem_cut.mp (h (Cut.mem_map_of_mem a (show x.e ∈ x.cut from mem_im_self _)))
  obtain ⟨z,rfl⟩ := ha
  refine ⟨⟨(Sheet.Arr.comp x.pr ((Sheet.Arr.comp z.arr x.inc))), by exact on_iff.mpr ⟨Eq.trans (src_comp x.pr (z.arr.comp x.inc)) (Eq.trans (src_comp z.arr x.inc) (src_inc x)), Eq.trans (tgt_comp x.pr (z.arr.comp x.inc)) (tgt_pr x)⟩⟩, Eq.trans ?_ k⟩
  rw [op_eq, e, op_eq]
  erw [← map_mul x.word.cyl, ← map_mul x.word.cyl]
  apply congrArg x.word.cyl
  apply Hom.ext
  rw [Hom.arr_mul, Hom.arr_mul, lift_one]
  change (Sheet.Arr.comp x.inc ((Sheet.Arr.comp (((Sheet.Arr.comp x.pr ((Sheet.Arr.comp z.arr x.inc))))) x.pr))) = _
  simp only [comp_assoc]
variable [C.Ab] [C.FlatRects] [C.ProductLength] [C.Ranked] [Ready C]

lemma join_cut (d : (Chart.Apart (x) (y))) : ((Chart.join (x) (y) (by exact d))).cut = x.cut ⊓ y.cut := by
  have e : Commute x.e y.e := Word.commute_cyl d _ _
  rw [cut, join_e]
  refine le_antisymm (im_le.mpr (Cut.mem_inf.mpr
    ⟨mul_mem_im .., by rw [e.eq]; exact mul_mem_im ..⟩)) ?_
  intro z hz
  obtain ⟨hx,hy⟩ := Cut.mem_inf.mp hz
  exact mem_im.mpr ⟨z, by rw [mul_assoc,y.mem_cut.mp hy,x.mem_cut.mp hx]⟩

lemma move_op (σ) (x : Chart X) (f) : (x.move σ).op f = ren σ (x.op f) :=
  (x.word.ren_cyl ..).symm

lemma move_e (σ) (x : Chart X) : (x.move σ).e = ren σ x.e := move_op ..

lemma Plays.move (σ) (h : x.Plays f a) : (x.move σ).Plays f (ren σ a) := by
  rw [Plays, move_op, h, map_mul, move_e]

lemma Plays.rank (h : x.Plays f a) : out a x.cut = len f.arr / x.word.ob.rk := by
  have i : x.inc.Mono := Mono.of_comp (g := x.pr) (by rw [x.pi]; exact Iso.mono (iso_id X))
  have p : x.pr.Epi := Epi.of_comp (f := x.inc) (by rw [x.pi]; exact Iso.epi (iso_id X))
  (focus (rewrite [cut, out, Cut.map_im, mass_im, ← h, op_eq, Word.rk_cyl, lift_arr, i.len_comp, p.len_comp]; rotate_left; exact Eq.trans (tgt_pr x) (Eq.symm (Hom.src_arr f)); exact Eq.trans (Eq.trans (tgt_comp f.arr x.pr) (Hom.tgt_arr f)) (Eq.symm (src_inc x)); try with_reducible rfl))

lemma mass_cut (x : Chart X) : mass x.cut = X.rk / x.word.ob.rk := by
  have h := x.plays_one.rank
  rwa [cut, out, Cut.map_im, one_mul, Hom.arr_one, len_id] at h
end Chart
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Web.lean
section
section
noncomputable section
open Finset
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Finset
open Finset
open scoped Classical BigOperators
variable {I : Type} {d : ℕ}
namespace Web
variable (G : Web I d)

def patch (s : I → ℕ) (i : I) := s '' (G.nb i : Set I)

lemma patch_self (s : I → ℕ) (i : I) : s i ∈ G.patch s i := ⟨i,G.refl i,rfl⟩

lemma patch_sub (s : I → ℕ) (i : I) : G.patch s i ⊆ Set.range s :=
  Set.image_subset_range _ _

lemma clash [Fintype I] {s : I → ℕ} (inj : Function.Injective s) (i : I) :
    ∑ j, mark (¬Disjoint (G.patch s i) (G.patch s j)) ≤ (d : ℝ)^2 := by
  rw [sum_mark]
  norm_cast
  let t := (G.nb i).biUnion G.nb
  have sub : univ.filter (fun j ↦ ¬Disjoint (G.patch s i) (G.patch s j)) ⊆ t := by
    intro j hj
    obtain ⟨_,⟨k,hk,rfl⟩,l,hl,h⟩ := Set.not_disjoint_iff.mp (mem_filter.mp hj).2
    obtain rfl := inj h
    exact mem_biUnion.mpr ⟨_,hk,G.symm hl⟩
  rw [sq]
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ d (fun j _ ↦ G.degree j)).trans
    (Nat.mul_le_mul_right _ (G.degree i)))
variable [LinearOrder I]

def Arc (i j : I) : Prop := i ≤ j ∧ j ∈ G.nb i

lemma self (i : I) : G.Arc i i := ⟨le_rfl,G.refl i⟩

lemma exists_cover (i : I) :
    ∃ f : Fin d → I, ∀ j, G.Arc i j ↔ ∃ k, f k = j := by
  let t := (G.nb i).filter (i ≤ ·)
  have mem j : G.Arc i j ↔ j ∈ t := and_comm.trans mem_filter.symm
  have : Nonempty ↥t := ⟨⟨i,(mem i).mp (G.self i)⟩⟩
  have h : Fintype.card ↥t ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact (card_filter_le ..).trans (G.degree i)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨fun k ↦ (Function.invFun e k).val, fun j ↦ (mem j).trans ⟨fun hj ↦ ?_, ?_⟩⟩
  · obtain ⟨k,hk⟩ := Function.invFun_surjective e.injective ⟨j,hj⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  · rintro ⟨k,rfl⟩
    exact (Function.invFun e k).property

def nbr (i : I) : Fin d → I := (G.exists_cover i).choose

lemma nbr_arc (i : I) (k) : G.Arc i (G.nbr i k) :=
  ((G.exists_cover i).choose_spec _).mpr ⟨k,rfl⟩

lemma cover {i j} (h : G.Arc i j) : ∃ k, G.nbr i k = j :=
  ((G.exists_cover i).choose_spec j).mp h
variable [Fintype I]

def edges : Finset (I × I) := {e | e.1 < e.2 ∧ e.2 ∈ G.nb e.1}

lemma edge {e : I × I} : e ∈ G.edges ↔ e.1 < e.2 ∧ e.2 ∈ G.nb e.1 := by
  simp [edges]

def ends (s : I → ℕ) (e : I × I) : Set ℕ := {s e.1, s e.2}

lemma remove [Nonempty I] {s : I → ℕ} (inj : Function.Injective s)
    (t : Finset ℕ) :
    ∃ gone : Finset (I × I), gone.card ≤ #t * (2*d) ∧
      ∀ e ∈ G.edges, e ∉ gone → Disjoint (ends s e) (t : Set ℕ) := by
  let inc i := ((G.nb i).image fun j ↦ (i,j)) ∪ ((G.nb i).image fun j ↦ (j,i))
  have count i : #(inc i) ≤ 2*d := by
    rw [two_mul]
    exact (card_union_le ..).trans (Nat.add_le_add
      (card_image_le.trans (G.degree i)) (card_image_le.trans (G.degree i)))
  refine ⟨t.biUnion (fun x ↦ inc (Function.invFun s x)),
    card_biUnion_le_card_mul _ _ _ (fun _ _ ↦ count _), ?_⟩
  rintro ⟨i,j⟩ hij h
  have hj := (G.edge.mp hij).2
  rw [ends, Set.disjoint_insert_left, Set.disjoint_singleton_left]
  constructor
  · intro hi
    refine h (mem_biUnion.mpr ⟨s i,hi,?_⟩)
    rw [Function.leftInverse_invFun inj i]
    exact mem_union_left _ (mem_image.mpr ⟨j,hj,rfl⟩)
  · intro hm
    refine h (mem_biUnion.mpr ⟨s j,hm,?_⟩)
    rw [Function.leftInverse_invFun inj j]
    exact mem_union_right _ (mem_image.mpr ⟨i,G.symm hj,rfl⟩)
end Web
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Rows.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Set
open scoped BigOperators
variable {K L I : Type} [MetricSpace K] [Group K] [Fintype L]
variable {g : Grid K} {t : Tune g L}
variable {R : Type*} [Ring R] [Lab R]
variable {E : Input t R} {G : Web I t.d}

structure Arena (E : Input t R) (G : Web I t.d) where
  label : I → I → K
  self (i) : label i i = 1
namespace Arena
variable (W : Arena E G)

def test (i j : I) (a c b : L) : Prop :=
  dist (E.k a * E.k c) (W.label i j * E.k b) ≤ 2*g.δ
variable [LinearOrder I]
open Classical in
def penalty (s : I → ℕ) (x y : ℕ) (i : I) : Pen L t.d → R
  | .fork a b => cm (E.p (s i) x a) (E.p (s i) y b)
  | .chain a c => cm (E.p (s i) x a) (E.p x y c)
  | .join b c => cm (E.p (s i) y b) (E.p x y c)
  | .bad o a c b =>
    let j := G.nbr i o
    if W.test i j a c b then 0 else
      E.p (s i) x a * E.p x y c * E.p (s j) y b

def row (s : I → ℕ) (x y : ℕ) (i : I) : Sel L t.d → R
  | .inl a => E.p (s i) x a
  | .inr c => W.penalty s x y i c

lemma on {s} {x y} {i} {r : Set ℕ} (hx : x ∈ r) (hy : y ∈ r)
    (h : G.patch s i ⊆ r) (k) :
    On r (W.row s x y i k) := by
  have hi := h (G.patch_self s i)
  cases k with
  | inl _ => exact E.on hi hx _
  | inr c =>
    cases c with
    | fork => exact (E.on hi hx _).cm (E.on hi hy _)
    | chain => exact (E.on hi hx _).cm (E.on hx hy _)
    | join => exact (E.on hi hy _).cm (E.on hx hy _)
    | bad o =>
      have hj := h ⟨_, (G.nbr_arc i o).2, rfl⟩
      simp only [row, penalty]
      split
      · exact Lab.on_zero _
      · exact ((E.on hi hx _).mul (E.on hx hy _)).mul (E.on hj hy _)

lemma ren_row (s x y i k) (σ : Equiv.Perm ℕ) :
    ren σ (W.row s x y i k) = W.row (σ ∘ s) (σ x) (σ y) i k := by
  cases k with
  | inl _ => exact E.rename ..
  | inr c =>
    cases c <;>
      simp [row, penalty, cm, E.rename, apply_ite (ren σ)]

def cost (s : I → ℕ) (x y : ℕ) (U : Cut R) (i : I) :=
  ∑ k, out (W.row s x y i k) U

lemma cost_eq (s x y U i) :
    W.cost s x y U i =
      (∑ a, out (E.p (s i) x a) U) + ∑ c, out (W.penalty s x y i c) U := by
  rw [cost, Fintype.sum_sum_type]
  rfl

lemma ordinary (s x y U i) :
    ∑ a, out (E.p (s i) x a) U ≤ W.cost s x y U i := by
  rw [cost_eq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ out.nn ..)

lemma lower (s x y U i) : mass U ≤ W.cost s x y U i :=
  (mass_le_sum_out (E.meas _ _) U).trans (W.ordinary ..)

lemma leak_bound (s x y U i a) :
    leak (E.p (s i) x a) U ≤ W.cost s x y U i - mass U :=
  le_sub_iff_add_le.mpr ((leak.lower_excess (E.meas _ _) a U).trans (W.ordinary ..))

lemma pen_bound (s x y U i c) :
    out (W.penalty s x y i c) U ≤ W.cost s x y U i - mass U := by
  rw [cost_eq, le_sub_iff_add_le, add_comm _ (mass U)]
  refine add_le_add (mass_le_sum_out (E.meas _ _) U) ?_
  exact Finset.single_le_sum (f := fun c ↦ out (W.penalty s x y i c) U)
    (fun _ _ ↦ out.nn ..) (Finset.mem_univ _)

lemma move_cost (s x y U i) (σ : Equiv.Perm ℕ) :
    W.cost (σ ∘ s) (σ x) (σ y) (U.move σ) i = W.cost s x y U i := by
  simp only [cost, ← W.ren_row, out.move]

lemma feasible {s x y U i}
    (leaks : ∀ a, leak (E.p (s i) x a) U ≤ t.e * mass U)
    (pen : ∀ c, out (W.penalty s x y i c) U ≤ t.e * mass U) :
    W.cost s x y U i ≤ (1 + t.z * t.ξ / 2) * mass U := by
  rw [cost_eq]
  have h := leak.upper_excess (E.meas (s i) x).toOrthogonalIdempotents U
  have gap := mul_le_mul_of_nonneg_right t.gap (mass_nn U)
  rw [size.sel] at gap
  linarith only [h, gap, size.sum_le leaks, size.sum_le pen]
section
variable [Fintype I]

def rows (s : I → ℕ) (x y : ℕ) (k : I × Sel L t.d) :=
  W.row s x y k.1 k.2

def mean (s : I → ℕ) (x y : ℕ) (U : Cut R) :=
  𝔼 k, out (W.rows s x y k) U

lemma cost_mean (s x y U) :
    size (Sel L t.d) * W.mean s x y U = 𝔼 i, W.cost s x y U i := by
  rw [mean, pair_avg, Finset.mul_expect]
  simp only [size.mul_avg]
  rfl

lemma low [Nonempty I] (s x y U) :
    mass U ≤ size (Sel L t.d) * W.mean s x y U := by
  rw [W.cost_mean]
  exact Finset.le_expect Finset.univ_nonempty fun i _ ↦ W.lower ..

lemma high [Nonempty I] [Nonempty L] (s x y U) :
    W.mean s x y U ≤ mass U :=
  Finset.expect_le Finset.univ_nonempty fun _ _ ↦ out.le ..
end
end Arena

structure Away (r : Set ℕ) (x y : ℕ) : Prop where
  left : x ∉ r
  right : y ∉ r
  ne : x ≠ y
namespace Away
variable {r : Set ℕ} {x y : ℕ}

lemma mono (h : Away r x y) {r'} (sub : r' ⊆ r) : Away r' x y :=
  ⟨fun hx ↦ h.left (sub hx), fun hy ↦ h.right (sub hy), h.ne⟩

lemma disj (h : Away r x y) : Disjoint ({x,y} : Set ℕ) r :=
  disjoint_insert_left.mpr ⟨h.left, disjoint_singleton_left.mpr h.right⟩

lemma back {σ : Equiv.Perm ℕ} (h : Away (σ '' r) (σ x) (σ y)) : Away r x y :=
  ⟨fun hx ↦ h.left (mem_image_of_mem _ hx), fun hy ↦ h.right (mem_image_of_mem _ hy),
    fun he ↦ h.ne (congrArg _ he)⟩

lemma extend (hr : r.Finite) {x' y'} (h : Away r x y) (h' : Away r x' y') :
    ∃ σ : Equiv.Perm ℕ, EqOn σ id r ∧ σ x = x' ∧ σ y = y' := by
  let pair (x y : ℕ) (i : Bool) := if i then y else x
  have inj {x y} (h : Away r x y) : Function.Injective (pair x y) := by
    rintro (_|_) (_|_) <;> simp [pair,h.ne,h.ne.symm]
  have out {x y} (h : Away r x y) : ∀ i, pair x y i ∉ r
    | false => h.left
    | true => h.right
  obtain ⟨σ,hσ,he⟩ := Colors.extend hr (inj h) (inj h') (out h) (out h')
  exact ⟨σ,hσ,he false,he true⟩

lemma fresh (hr : r.Finite) : ∃ x y, Away r x y :=
  let ⟨_,inj,h⟩ := Colors.fresh hr Bool
  ⟨_, _, h false, h true, inj.ne (by decide)⟩
end Away
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Condition.lean
section
section
noncomputable section
open Finset
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Finset
open Finset
open scoped Classical
variable {K L I : Type} [MetricSpace K] [Group K] [Fintype L]
variable {g : Grid K} {t : Tune g L}
variable {R : Type*} [Ring R] [Lab R]
variable {G : Web I t.d}
namespace Input
variable (E : Input t R)

def condition (s : I → ℕ) (F : Finset (I × I)) (l : I × I → L) : Cut R :=
  F.inf fun e ↦ im (E.p (s e.1) (s e.2) (l e))

def score (s : I → ℕ) (F : Finset (I × I)) (l : I × I → L) :=
  (2 * size L)^#F * mass (E.condition s F l)
variable [LinearOrder I] [Fintype I]

structure Peak (G : Web I t.d) (s : I → ℕ) where
  inj : Function.Injective s
  F : Finset (I × I)
  l : I × I → L
  sub : F ⊆ G.edges
  max (F') (l') : F' ⊆ G.edges → E.score s F' l' ≤ E.score s F l
variable [Nonempty L] {s : I → ℕ}

lemma peak (G : Web I t.d) (inj : Function.Injective s) : Nonempty (E.Peak G s) := by
  let pool := G.edges.powerset ×ˢ (univ : Finset (I × I → L))
  have mem F l : (F,l) ∈ pool ↔ F ⊆ G.edges := by simp [pool]
  have ne : pool.Nonempty := ⟨_, (mem _ Classical.ofNonempty).mpr (empty_subset _)⟩
  obtain ⟨⟨F,l⟩,h,hmax⟩ := exists_max_image pool (fun a ↦ E.score s a.1 a.2) ne
  exact ⟨⟨inj,F,l,(mem ..).mp h,fun F' l' h' ↦ hmax (F',l') ((mem ..).mpr h')⟩⟩
namespace Peak
variable {E} (P : E.Peak G s)

def U : Cut R := E.condition s P.F P.l

def pin (e : I × I) := E.p (s e.1) (s e.2) (P.l e)

omit [Nonempty L] in
lemma mem {x : R} : x ∈ P.U ↔ ∀ e ∈ P.F, P.pin e * x = x := by
  rw [U, condition, Cut.mem_inf_finset]
  exact forall₂_congr fun e _ ↦ mem_im_idem ((E.meas ..).idem _)

omit [Nonempty L] in
lemma pos : 0 < mass P.U := by
  have h := P.max ∅ P.l (empty_subset _)
  simp only [score, condition, card_empty, pow_zero, inf_empty, mass_top, mul_one] at h
  exact pos_of_mul_pos_right (zero_lt_one.trans_le h)
    (pow_nonneg (mul_nonneg (by norm_num) (size.nn _)) _)

omit [Nonempty L] in
lemma loc [Nonempty I] : P.U.Local (Set.range s) :=
  Cut.local_inf_finset (Set.range_nonempty s) fun _ _ ↦
    (E.on (Set.mem_range_self _) (Set.mem_range_self _) _).im

lemma loss (F : Finset (I × I)) (sub : F ⊆ G.edges) (k : ℕ)
    (count : #P.F ≤ #F + k) :
    mass (E.condition s F P.l) ≤ (2 * size L)^k * mass P.U := by
  have hb : 1 ≤ 2 * size L := by linarith only [size.one_le L]
  refine le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_one.trans_le hb) #F)
  rw [← mul_assoc, ← pow_add]
  exact (P.max F P.l sub).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb count) (mass_nn P.U))
variable [Nonempty I]

lemma control {f : R} (r : Finset ℕ) (small : #r ≤ 4)
    (loc : On ↑r f) (low : rk f ≤ t.β) :
    out f P.U ≤ t.a * mass P.U := by
  obtain ⟨gone,count,away⟩ := G.remove P.inj r
  let F := P.F \ gone
  have sub : F ⊆ P.F := sdiff_subset
  let V := E.condition s F P.l
  have le : P.U ≤ V := Finset.inf_mono sub
  have vl : V.Local (↑r : Set ℕ)ᶜ := by
    apply Cut.local_inf_finset (Set.Finite.infinite_compl r.finite_toSet).nonempty
    intro e he
    have d := away e (P.sub (sub he)) (mem_sdiff.mp he).2
    exact ((E.loc ..).mono (Set.subset_compl_iff_disjoint_right.mpr d)).im
  have few : #P.F ≤ #F + 8*t.d := calc
    P.F.card ≤ #F + gone.card := by
      rw [show #F + gone.card = _ from card_sdiff_add_card P.F gone]
      exact card_le_card subset_union_left
    _ ≤ _ := Nat.add_le_add le_rfl (count.trans (by
      simpa [← mul_assoc] using Nat.mul_le_mul_right (2*t.d) small))
  have loss := P.loss F (sub.trans P.sub) _ few
  refine (out.mono _ le).trans ?_
  rw [out.local_mul vl loc disjoint_compl_right]
  refine (mul_le_mul low loss (mass_nn _) t.hβ.le).trans ?_
  rw [← mul_assoc, mul_comm t.β]
  exact mul_le_mul_of_nonneg_right t.localize P.pos.le

lemma four {f : R} (x y z w : ℕ) (low : rk f ≤ t.β)
    (loc : ∀ r : Set ℕ, x ∈ r → y ∈ r → z ∈ r → w ∈ r → On r f) :
    out f P.U ≤ t.a * mass P.U := by
  refine P.control {x,y,z,w} ?_ (loc _ (by simp) (by simp) (by simp) (by simp)) low
  exact (card_insert_le ..).trans (Nat.succ_le_succ
    ((card_insert_le ..).trans (Nat.succ_le_succ (card_le_two ..))))

lemma edge_comm {x y z w} (xy : x ≠ y) (zw : z ≠ w)
    (no : ¬(x = w ∧ y = z)) (a b) :
    out (cm (E.p x y a) (E.p z w b)) P.U ≤ t.a * mass P.U :=
  P.four x y z w ((E.pair xy zw no a b).trans t.base)
    fun _ hx hy hz hw ↦ (E.on hx hy a).cm (E.on hz hw b)

lemma leakage {x y} (xy : x ≠ y)
    (no : ∀ e ∈ G.edges, ¬(s e.1 = y ∧ s e.2 = x)) (a) :
    leak (E.p x y a) P.U ≤ t.e * mass P.U := by
  let p := E.p x y a
  let c e := cm (P.pin e) p
  obtain ⟨gone,count,away⟩ := G.remove P.inj {x,y}
  let F := gone ∩ P.F
  let V := P.U ⊓ F.inf (fun e ↦ ker (c e))
  have maps : Cut.map p V ≤ P.U := by
    intro _ hw
    obtain ⟨w,hv,rfl⟩ := Cut.mem_map.mp hw
    refine P.mem.mpr fun e he ↦ ?_
    obtain ⟨hu,hk⟩ := Cut.mem_inf.mp hv
    have eq : c e * w = 0 := by
      by_cases h : e ∈ gone
      · exact mem_ker.mp (Cut.mem_inf_finset.mp hk _ (mem_inter.mpr ⟨h,he⟩))
      have hc : Commute (P.pin e) p := (E.loc ..).comm (E.loc ..)
        (by simpa only [Web.ends, coe_insert, coe_singleton] using away e (P.sub he) h)
      rw [show c e = 0 from cm_zero hc, zero_mul]
    rw [show c e = P.pin e * p - p * P.pin e from rfl, sub_mul, mul_assoc,
      mul_assoc, P.mem.mp hu e he] at eq
    exact sub_eq_zero.mp eq
  have count' : #F ≤ 4*t.d := (card_le_card inter_subset_left).trans (count.trans (by
    simpa [← mul_assoc] using Nat.mul_le_mul_right (2*t.d) (show #{x,y} ≤ 2 from card_le_two)))
  refine (leak.bound maps inf_le_left).trans ?_
  refine (sub_le_iff_le_add'.mpr (Cut.mass_inf_kers P.U F c)).trans ?_
  refine (sum_le_card_nsmul _ _ (t.a * mass P.U) ?_).trans ?_
  · intro e he
    have he' := P.sub (mem_inter.mp he).2
    have hlt := (G.edge.mp he').1
    exact P.edge_comm (P.inj.ne hlt.ne) xy (no e he') _ _
  · rw [nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (show (#F : ℝ) ≤ 4*t.d by exact_mod_cast count') t.ha.le).trans
        t.many)
      P.pos.le

lemma complete : G.edges ⊆ P.F := by
  intro e he
  by_contra miss
  let p := E.p (s e.1) (s e.2)
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun a ↦ out (p a) P.U) univ_nonempty
  have large : mass P.U ≤ size L * out (p a) P.U :=
    (mass_le_sum_out (E.meas ..) P.U).trans (size.sum_le fun i ↦ ha i (mem_univ _))
  let V := Cut.map (p a) P.U ⊓ P.U
  have hlt := (G.edge.mp he).1
  have gap : out (p a) P.U - mass V ≤ t.e * mass P.U :=
    P.leakage (P.inj.ne hlt.ne) (fun e' he' ⟨hx,hy⟩ ↦ by
      have h' := (G.edge.mp he').1
      rw [P.inj hx,P.inj hy] at h'
      exact lt_asymm hlt h') a
  have hsize := size.pos L
  have hb := mul_pos (by norm_num : (0:ℝ) < 2) hsize
  have big : mass P.U < 2 * size L * mass V := by
    linarith only [large, mul_le_mul_of_nonneg_left gap hsize.le,
      mul_le_mul_of_nonneg_right t.condition P.pos.le, P.pos]
  let F := insert e P.F
  let l e' := if e' = e then a else P.l e'
  have sub : V ≤ E.condition s F l := by
    refine Finset.le_inf (fun e' he' ↦ ?_)
    rcases mem_insert.mp he' with heq|hold
    · subst e'
      rw [show l e = a from ite_eq_left rfl]
      exact inf_le_left.trans (Cut.map_le_im ..)
    · rw [show l e' = P.l e' from ite_eq_right (fun (h : e' = e) ↦ miss (h ▸ hold))]
      exact inf_le_right.trans (Finset.inf_le hold)
  have hmax := P.max F l (insert_subset he P.sub)
  rw [score, score, show #F = #P.F + 1 from card_insert_of_notMem miss,
    pow_succ, mul_assoc] at hmax
  exact (not_le.mpr big) ((mul_le_mul_of_nonneg_left (mass_mono sub) hb.le).trans
    (le_of_mul_le_mul_left hmax (pow_pos hb _)))

def arena : Arena E G where
  label i j := if i = j then 1 else E.k (P.l (i,j))
  self _ := ite_eq_left rfl
variable {x y : ℕ}

lemma bad_bound (h : Away (Set.range s) x y) {i j} (arc : G.Arc i j) {a c b}
    (bad : ¬ P.arena.test i j a c b) :
    out (E.p (s i) x a * E.p x y c * E.p (s j) y b) P.U ≤ t.a * mass P.U := by
  unfold Arena.test at bad
  push Not at bad
  have ix : s i ≠ x := fun he ↦ h.left ⟨i,he⟩
  have iy : s i ≠ y := fun he ↦ h.right ⟨i,he⟩
  have jy : s j ≠ y := fun he ↦ h.right ⟨j,he⟩
  rcases arc.1.eq_or_lt with rfl|hlt
  · rw [P.arena.self, one_mul] at bad
    have small := (E.tests ix h.ne iy).2.2.2 a c b (by linarith only [bad,g.hδ])
    exact P.four (s i) x y y (small.trans t.base)
      (fun _ hi hx hy _ ↦ ((E.on hi hx _).mul (E.on hx hy _)).mul (E.on hi hy _))
  · have he := P.complete (G.edge (e := (i,j)) |>.mpr ⟨hlt,arc.2⟩)
    rw [show P.arena.label i j = E.k (P.l (i,j)) from ite_eq_right hlt.ne] at bad
    have small := E.square ix h.ne iy (P.inj.ne hlt.ne) jy bad
    have bnd := P.four (s i) x y (s j) small
      (fun _ hi hx hy hj ↦ (((E.on hi hx _).mul (E.on hx hy _)).mul (E.on hj hy _)).mul
        (E.on hi hj _))
    refine le_trans (le_of_eq (out.congr ?_)) bnd
    intro w hw
    have hp : E.p (s i) (s j) (P.l (i,j)) * w = w := P.mem.mp hw (i,j) he
    rw [mul_assoc _ (E.p (s i) (s j) _), hp]

lemma cost_bound (h : Away (Set.range s) x y) (i) :
    P.arena.cost s x y P.U i ≤ (1 + t.z * t.ξ / 2) * mass P.U := by
  have ix : s i ≠ x := fun he ↦ h.left ⟨i,he⟩
  have iy : s i ≠ y := fun he ↦ h.right ⟨i,he⟩
  refine P.arena.feasible (P.leakage ix (fun e _ he ↦ h.left ⟨e.1,he.1⟩)) (fun c ↦ ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right t.one P.pos.le)
  cases c with
  | fork => exact P.edge_comm ix iy (fun he ↦ iy he.1) _ _
  | chain => exact P.edge_comm ix h.ne (fun he ↦ iy he.1) _ _
  | join => exact P.edge_comm iy h.ne (fun he ↦ iy he.1) _ _
  | bad o =>
    simp only [Arena.penalty]
    split
    · exact (out.le_rk ..).trans (by
        rw [Lab.rk_zero]
        exact mul_nonneg t.ha.le P.pos.le)
    · next bad => exact P.bad_bound h (G.nbr_arc i o) bad
end Peak

lemma feasible [Nonempty I] (G : Web I t.d) (inj : Function.Injective s)
    {x y} (h : Away (Set.range s) x y) :
    ∃ (W : Arena E G) (U : Cut R), U.Local ({x,y}ᶜ) ∧ 0 < mass U ∧
      size (Sel L t.d) * W.mean s x y U ≤ (1 + t.z * t.ξ / 2) * mass U := by
  obtain ⟨P⟩ := E.peak G inj
  refine ⟨P.arena, P.U, P.loc.mono (Set.subset_compl_iff_disjoint_right.mpr h.disj.symm),
    P.pos, ?_⟩
  rw [P.arena.cost_mean]
  exact expect_le univ_nonempty fun i _ ↦ P.cost_bound h i
end Input
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Correct.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Set
variable {R : Type*} [Ring R] [Lab R] {U V W : Cut R} {f g : R} {s t : Set ℕ}
namespace Cut

@[simp] theorem move_inf (σ : Equiv.Perm ℕ) (U V : Cut R) :
    move σ (U ⊓ V) = move σ U ⊓ move σ V := by
  apply Cut.ext; intro; simp [mem_move]

omit [Lab R] in
theorem map_sub_le (hf : map f U ≤ V) (hg : map g U ≤ V) : map (f-g) U ≤ V := by
  intro x hx
  obtain ⟨_, hy, rfl⟩ := mem_map.mp hx
  rw [sub_mul]
  exact sub_mem (hf (mem_map_of_mem _ hy)) (hg (mem_map_of_mem _ hy))

omit [Lab R] in
theorem map_mul_le (hf : map f V ≤ W) (hg : map g U ≤ V) : map (f*g) U ≤ W := by
  rw [← map_map]
  exact (map_mono f hg).trans hf

theorem map_inf_le (hu : map f U ≤ U) (hv : map f V ≤ V) :
    map f (U ⊓ V) ≤ U ⊓ V :=
  le_inf ((map_mono _ inf_le_left).trans hu) ((map_mono _ inf_le_right).trans hv)

theorem Local.mass_inf_idem (hu : U.Local s) (hf : On t f)
    (hd : Disjoint s t) (he : IsIdempotentElem f) :
    mass (U ⊓ im f) = rk f * mass U := by
  rw [hu.inf_idem hf hd.symm he]
  exact hu.rk_map hf hd.symm

theorem Local.out_inf_idem (hu : U.Local s) (hf : On t f)
    (hd : Disjoint s t) (he : IsIdempotentElem f) (hg : On s g) :
    out g (U ⊓ im f) = rk f * out g U := by
  rw [hu.inf_idem hf hd.symm he]
  unfold out
  rw [map_map, (hg.comm hf hd).eq, ← map_map]
  exact (hu.map hg).rk_map hf hd.symm

theorem inf_idem_preserved (hf : map f U ≤ U) (he : IsIdempotentElem f) :
    U ⊓ im f = map f U := by
  refine le_antisymm ?_ (le_inf hf (map_le_im ..))
  intro x hx
  exact mem_map.mpr ⟨_, hx.1, (mem_im_idem he).mp hx.2⟩

theorem im_mul (hf : IsIdempotentElem f) (hc : Commute f g) :
    im (f*g) = im f ⊓ im g := by
  rw [← map_im, inf_comm, inf_idem_preserved _ hf]
  rw [map_im, hc.eq]
  exact im_le.mpr (mul_mem_im ..)

theorem Local.inf_idem_local (hu : U.Local s) (hf : On s f)
    (hp : Cut.map f U ≤ U) (he : IsIdempotentElem f) :
    (U ⊓ im f).Local s := by
  rw [inf_idem_preserved hp he]
  exact hu.map hf
end Cut

theorem out.sub_le (f g : R) (U : Cut R) :
    out (f-g) U ≤ out f U + out g U := by
  obtain ⟨_, rfl⟩ := U.exists_im
  rw [out.im_eq, out.im_eq, out.im_eq, sub_mul]
  exact rk_sub_le ..

structure Sound (T : Cut R) (s : Set ℕ) (e u v : R) (κ : ℝ) : Prop where
  idem : IsIdempotentElem e
  loc : On s e
  away : T.Local sᶜ
  kernel (W : Cut R) :
    W.Local sᶜ → mass (W ⊓ im e ⊓ ker u) ≤ κ * mass W
  into_v : T.map v ≤ T

structure Correct (T : Cut R) (s : Set ℕ) (e u v d : R) (κ : ℝ) : Prop
    extends Sound T s e u v κ where
  into_d : T.map d ≤ T ⊓ im e
  error : out (u * (d-v)) T ≤ 2*κ * mass T
variable {T : Cut R} {e u v d : R} {κ : ℝ}

theorem Sound.correct (h : Sound T s e u v κ)
    (hu : On t u) (hv : On t v) (ht : T.Local t) (hs : s ⊆ t) (ne : t.Nonempty)
    (high : out u T ≤ (rk e + κ)*mass T) :
    ∃ d, On t d ∧ Correct T s e u v d κ := by
  let P := T ⊓ im e
  have ploc : P.Local t := ht.inf (h.loc.mono hs).im ne
  obtain ⟨p, lp, hp⟩ := ploc
  obtain ⟨y, ly, hy⟩ := (hu.mul lp).pinv ne
  let d := p * (y * (u * v))
  refine ⟨d, lp.mul (ly.mul (hu.mul hv)), h, ?_, ?_⟩
  · rw [show T ⊓ im e = im p from hp.symm]
    exact (Cut.map_le_im ..).trans (im_le.mpr (mul_mem_im ..))
  let r := u*p*y - 1
  have rz : r * (u*p) = 0 := by unfold r; rw [sub_mul, hy, one_mul, sub_self]
  have er : u * (d-v) = r * (u*v) := by
    simp only [d, r, mul_sub, sub_mul, one_mul, mul_assoc]
  have pe : mass P = rk e * mass T :=
    h.away.mass_inf_idem h.loc disjoint_compl_left h.idem
  rw [er, out.mul, ← Cut.map_map]
  calc
    _ ≤ out r (T.map u) := out.mono _ (Cut.map_mono u h.into_v)
    _ ≤ mass (T.map u) - mass (P.map u) := by
      apply out.vanishes (Cut.map_mono _ inf_le_left)
      rw [← hp, Cut.map_im]
      exact im_le.mpr (mem_ker.mpr rz)
    _ = out u T - out u P := rfl
    _ ≤ _ := by linarith only [high, out.nullity u P, h.kernel T h.away, pe]
namespace Correct

theorem preserve (h : Correct T s e u v d κ) : T.map d ≤ T :=
  h.into_d.trans inf_le_left

theorem residual (h : Correct T s e u v d κ) : T.map (d-v) ≤ T :=
  Cut.map_sub_le h.preserve h.into_v

theorem approx (h : Correct T s e u v d κ) (m : R)
    (hm : On sᶜ m) (hm' : T.map m ≤ T) :
    out (d-m) (T ⊓ im e) ≤ out (u * (v-m)) T + 3*κ*mass T := by
  let P := T ⊓ im e
  have into : P.map (d-m) ≤ P :=
    Cut.map_sub_le ((Cut.map_mono _ inf_le_left).trans h.into_d)
      (Cut.map_inf_le hm' (h.loc.im.preserved hm disjoint_compl_left))
  have e1 := (out.mono (u*(d-m)) (show P ≤ T from inf_le_left))
  rw [mul_sub] at e1
  have e2 := out.cancel u into
  have e3 := h.error
  rw [mul_sub] at e2 e3 ⊢
  linarith only [e1, e2, e3, out.triangle (u*d) (u*v) (u*m) T, h.kernel _ h.away]

theorem extend (h : Correct T s e u v d κ)
    (hu : On t u) (hv : On t v) (hd : On t d) (ht : T.Local t) (hs : s ⊆ t)
    {p : R} (hp : On tᶜ p) (he : IsIdempotentElem p) :
    Correct (T ⊓ im p) s e u v d κ := by
  refine ⟨⟨h.idem, h.loc, ?_, h.kernel, ?_⟩, ?_, ?_⟩
  · exact h.away.inf_idem_local (hp.mono (compl_subset_compl.mpr hs))
      (ht.preserved hp disjoint_compl_left) he
  · exact Cut.map_inf_le h.into_v (hp.im.preserved hv disjoint_compl_right)
  · exact le_inf
      (Cut.map_inf_le h.preserve (hp.im.preserved hd disjoint_compl_right))
      ((Cut.map_mono _ inf_le_left).trans (h.into_d.trans inf_le_right))
  · rw [ht.out_inf_idem hp disjoint_compl_right he (hu.mul (hd.sub hv)),
        ht.mass_inf_idem hp disjoint_compl_right he, mul_left_comm (2 * κ)]
    exact mul_le_mul_of_nonneg_left h.error (Lab.rk_nn _)

theorem move (h : Correct T s e u v d κ) (σ : Equiv.Perm ℕ) :
    Correct (T.move σ) (σ '' s) (ren σ e) (ren σ u) (ren σ v) (ren σ d) κ := by
  have mc : MapsTo σ sᶜ (σ '' s)ᶜ := by
    rintro x hx ⟨y, hy, he⟩
    exact hx (σ.injective he ▸ hy)
  refine ⟨⟨h.idem.map _, h.loc.rename _, h.away.move mc, ?_, ?_⟩, ?_, ?_⟩
  · intro W hw
    have mk : Cut.move σ (ker u) = ker (ren σ u) := by
      apply Cut.ext; intro x
      rw [Cut.mem_move, mem_ker, mem_ker, ← (ren σ).injective.eq_iff,
        map_mul, Lab.ren_symm, map_zero]
    have ms : MapsTo σ.symm (σ '' s)ᶜ sᶜ :=
      fun x hx he => hx ⟨_, he, σ.apply_symm_apply _⟩
    have key := h.kernel _ (hw.move ms)
    rw [Cut.mass_move, ← Cut.mass_move σ, Cut.move_inf, Cut.move_inf,
      Cut.move_symm, Cut.move_im, mk] at key
    exact key
  · rw [← Cut.move_map]; exact Cut.move_mono _ h.into_v
  · rw [← Cut.move_map, ← Cut.move_im, ← Cut.move_inf]; exact Cut.move_mono _ h.into_d
  · rw [← map_sub, ← map_mul, out.move, Cut.mass_move]; exact h.error
variable {e' u' v' d' : R}

theorem cm_into (h : Correct T s e u v d κ) (hp : T.map f ≤ T) (hf : On sᶜ f) :
    T.map (cm d f) ≤ T ⊓ im e :=
  Cut.map_sub_le
    (Cut.map_mul_le h.into_d hp)
    (Cut.map_mul_le
      (Cut.map_inf_le hp (h.loc.im.preserved hf disjoint_compl_left)) h.into_d)

theorem comm (h : Correct T s e u v d κ) (h' : Correct T t e' u' v' d' κ)
    (hd : On tᶜ d) (hd' : On sᶜ d') (hu : On tᶜ u)
    (hc₁ : Commute v d') (hc₂ : Commute d v') (hc₃ : Commute v v')
    (hκ : 0 ≤ κ) :
    out (cm d d') T ≤ out (cm u' u) T + 6*κ*mass T := by
  let D := cm d d'
  have e1 : out D T ≤ κ*mass T + out (u*D) T :=
    (out.cancel u (h.cm_into h'.preserve hd')).trans
      (add_le_add (h.kernel _ h.away) le_rfl)
  have into : T.map D ≤ T ⊓ im e' :=
    Cut.map_sub_le (Cut.map_mul_le (Cut.map_inf_le h.preserve
      (h'.loc.im.preserved hd disjoint_compl_left)) h'.into_d)
      (Cut.map_mul_le h'.into_d h.preserve)
  have iu : T.map (u*D) ≤ T.map u ⊓ im e' := by
    rw [← Cut.map_map]
    exact le_inf (Cut.map_mono u (into.trans inf_le_left))
      ((Cut.map_mono _ (into.trans inf_le_right)).trans
        (h'.loc.im.preserved hu disjoint_compl_left))
  have e2 : out (u*D) T ≤ κ*mass T + out (u'*(u*D)) T :=
    (out.cancel u' iu).trans (add_le_add
      ((h'.kernel _ (h'.away.map hu)).trans
        (mul_le_mul_of_nonneg_left (out.le _ _) hκ)) le_rfl)
  let r := d-v
  let r' := d'-v'
  have de : D = r*r'-r'*r := by
    unfold D cm r r'
    rw [sub_mul, sub_mul, mul_sub, mul_sub, mul_sub, mul_sub, hc₁.eq, hc₂.eq, hc₃.eq]
    abel
  have expand : u' * (u * D) =
      u' * ((u*r) * r') - u * ((u'*r') * r) - (cm u' u) * (r'*r) := by
    rw [de, mul_sub, mul_sub]
    simp only [cm, sub_mul, mul_assoc]
    abel
  have e3 := calc
    out (u' * (u * D)) T ≤
        (out ((u*r)*r') T + out ((u'*r')*r) T) + out ((cm u' u)*(r'*r)) T := by
          rw [expand]
          exact (out.sub_le ..).trans (add_le_add
            ((out.sub_le ..).trans (add_le_add (out.mul_le ..) (out.mul_le ..))) le_rfl)
    _ ≤ (2*κ*mass T + 2*κ*mass T) + out (cm u' u) T := by
          rw [out.mul (u*r), out.mul (u'*r'), out.mul (cm u' u)]
          exact add_le_add
            (add_le_add
              ((out.mono _ h'.residual).trans h.error)
              ((out.mono _ h.residual).trans h'.error))
            (out.mono _ (Cut.map_mul_le h'.residual h.residual))
  linarith only [e1, e2, e3]
end Correct
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Nice.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Set

structure Corner (R : Type*) [Ring R] [Lab R] where
  zone : Set ℕ
  p : R
  fin : zone.Finite
  on : On zone p
  idem : IsIdempotentElem p
  pos : 0 < rk p

lemma out.zero {R : Type*} [Ring R] [Lab R] (U : Cut R) : out 0 U = 0 :=
  le_antisymm ((le_rk ..).trans_eq Lab.rk_zero) (nn ..)
namespace Corner
variable {R : Type*} [Ring R] [Lab R]
theorem ext {x y : Corner R} (hz : x.zone = y.zone) (hp : x.p = y.p) : x = y := by
  cases x
  cases y
  congr

def cut (A : Corner R) := im A.p

lemma mass_pos (A : Corner R) : 0 < mass A.cut := by
  rw [cut,mass_im]; exact A.pos

lemma loc (A : Corner R) : A.cut.Local A.zone := A.on.im

def move (A : Corner R) (σ : Equiv.Perm ℕ) : Corner R :=
  ⟨σ '' A.zone, ren σ A.p, A.fin.image _, A.on.rename _, A.idem.map _,
   by rw [Lab.rk_ren]; exact A.pos⟩

lemma cut_move (A : Corner R) (σ : Equiv.Perm ℕ) :
    (A.move σ).cut = A.cut.move σ := (Cut.move_im ..).symm

def join (A B : Corner R) (d : Disjoint A.zone B.zone) : Corner R :=
  ⟨A.zone ∪ B.zone, A.p*B.p, A.fin.union B.fin,
    (A.on.mono subset_union_left).mul (B.on.mono subset_union_right),
    commute_idem A.idem B.idem (A.on.comm B.on d),
    by rw [A.on.rk_mul B.on d]; exact mul_pos A.pos B.pos⟩
variable {A B : Corner R}

lemma cut_join (d : Disjoint A.zone B.zone) :
    (A.join B d).cut = A.cut ⊓ B.cut :=
  Cut.im_mul A.idem (A.on.comm B.on d)

lemma join_comm (d : Disjoint A.zone B.zone) :
    A.join B d = B.join A d.symm :=
  Corner.ext (union_comm ..) (A.on.comm B.on d)

lemma out_join (d : Disjoint A.zone B.zone) {f : R} (hf : On B.zoneᶜ f) :
    out f (A.join B d).cut = rk B.p * out f A.cut := by
  rw [cut_join]
  exact (A.loc.mono (subset_compl_iff_disjoint_right.mpr d)).out_inf_idem B.on
    disjoint_compl_left B.idem hf

lemma mass_join (d : Disjoint A.zone B.zone) :
    mass (A.join B d).cut = rk B.p * mass A.cut := by
  rw [cut_join]
  exact A.loc.mass_inf_idem B.on d B.idem
end Corner
variable {K L I : Type} [MetricSpace K] [Group K] [Fintype L]
variable {g : Grid K} {t : Tune g L}
variable {R : Type*} [Ring R] [Lab R]
variable {E : Input t R} {G : Web I t.d}
variable [LinearOrder I]

structure Nice (W : Arena E G) (good : I → Prop) (A : Corner R) (s : I → ℕ) : Prop where
  inj : Function.Injective s
  mem : ∀ i, s i ∈ A.zone
  low {x y i} : good i → Away A.zone x y →
    W.cost s x y A.cut i - mass A.cut ≤ t.z * mass A.cut
variable {W : Arena E G} {good : I → Prop} {A B : Corner R}
  {s : I → ℕ} {x y : ℕ} {i : I}

lemma Arena.cost_same (W : Arena E G) (hs : ∀ i, s i ∈ A.zone)
    {x' y'} (h : Away A.zone x y) (h' : Away A.zone x' y') (i) :
    W.cost s x y A.cut i = W.cost s x' y' A.cut i := by
  obtain ⟨σ,hσ,rfl,rfl⟩ := Away.extend A.fin h h'
  conv_lhs => rw [← W.move_cost _ _ _ _ _ σ]
  rw [A.loc.fixed hσ, show σ ∘ s = s from funext fun i ↦ hσ (hs i)]
namespace Nice

lemma patch (h : Nice W good A s) (i) : G.patch s i ⊆ A.zone :=
  (G.patch_sub s i).trans (range_subset_iff.mpr h.mem)

lemma move (h : Nice W good A s) (σ : Equiv.Perm ℕ) :
    Nice W good (A.move σ) (σ ∘ s) where
  inj := σ.injective.comp h.inj
  mem i := mem_image_of_mem _ (h.mem i)
  low := by
    intro x y i hi ha
    obtain ⟨x,rfl⟩ := σ.surjective x
    obtain ⟨y,rfl⟩ := σ.surjective y
    rw [Corner.cut_move, W.move_cost, Cut.mass_move]
    exact h.low hi (Away.back ha)

lemma row_join (h : Nice W good A s) (d : Disjoint A.zone B.zone)
    (ha : Away B.zone x y) (i k) :
    out (W.row s x y i k) (A.join B d).cut = rk B.p * out (W.row s x y i k) A.cut :=
  Corner.out_join d (W.on ha.left ha.right
    ((h.patch i).trans (subset_compl_iff_disjoint_right.mpr d)) k)

lemma mean_join [Fintype I] (h : Nice W good A s) (d : Disjoint A.zone B.zone)
    (ha : Away B.zone x y) :
    W.mean s x y (A.join B d).cut = rk B.p * W.mean s x y A.cut := by
  simp only [Arena.mean, Arena.rows, h.row_join d ha, Finset.mul_expect]

lemma join (h : Nice W good A s) (d : Disjoint A.zone B.zone) :
    Nice W good (A.join B d) s where
  inj := h.inj
  mem i := Or.inl (h.mem i)
  low hi ha := by
    have hb := ha.mono (show B.zone ⊆ _ from subset_union_right)
    rw [Corner.mass_join, mul_left_comm t.z, Arena.cost]
    simp only [h.row_join d hb]
    rw [← Finset.mul_sum, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (h.low hi (ha.mono subset_union_left)) B.pos.le

lemma join_right (h : Nice W good B s) (d : Disjoint A.zone B.zone) :
    Nice W good (A.join B d) s :=
  Corner.join_comm d ▸ h.join d.symm

lemma pen (h : Nice W good A s) (hi : good i) (ha : Away A.zone x y) (c) :
    out (W.penalty s x y i c) A.cut ≤ t.z * mass A.cut :=
  (W.pen_bound ..).trans (h.low hi ha)

lemma leakage (h : Nice W good A s) (hi : good i) (hx : x ∉ A.zone) (a) :
    leak (E.p (s i) x a) A.cut ≤ t.z * mass A.cut := by
  obtain ⟨y,_,ha⟩ := Away.fresh (A.fin.insert x)
  have hy := ha.left
  exact (W.leak_bound s x y ..).trans
    (h.low hi ⟨hx,fun hm ↦ hy (.inr hm), fun he ↦ hy (.inl he.symm)⟩)

lemma link_pair (h : Nice W good A s) (hi : good i) (ha : Away A.zone x y)
    {u} (hu : u ∈ A.zone) (a b) :
    out (cm (E.p (s i) x a) (E.p u y b)) A.cut ≤ t.z * mass A.cut := by
  rcases eq_or_ne (s i) u with rfl|hne
  · exact h.pen hi ha (.fork a b)
  have d : Disjoint ({s i, x} : Set ℕ) {u,y} := by
    simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert_iff,
      mem_singleton_iff, not_or]
    exact ⟨⟨hne, fun he ↦ ha.right (he ▸ h.mem i)⟩, fun he ↦ ha.left (he ▸ hu), ha.ne⟩
  rw [cm_zero ((E.loc ..).comm (E.loc ..) d), out.zero]
  exact mul_nonneg t.hz.le A.mass_pos.le

lemma link_outside (h : Nice W good A s) (hi : good i)
    (ha : Away A.zone x y) (u) (a c) :
    out (cm (E.p (s i) u a) (E.p x y c)) A.cut ≤ t.z * mass A.cut := by
  rcases eq_or_ne u x with rfl|hx
  · exact h.pen hi ha (.chain a c)
  rcases eq_or_ne u y with rfl|hy
  · exact h.pen hi ha (.join a c)
  have d : Disjoint ({s i, u} : Set ℕ) {x,y} := by
    simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert_iff,
      mem_singleton_iff, not_or]
    exact ⟨⟨fun he ↦ ha.left (he ▸ h.mem i), fun he ↦ ha.right (he ▸ h.mem i)⟩, hx, hy⟩
  rw [cm_zero ((E.loc ..).comm (E.loc ..) d), out.zero]
  exact mul_nonneg t.hz.le A.mass_pos.le

lemma bad (h : Nice W good A s) (hi : good i) (ha : Away A.zone x y)
    {j} (arc : G.Arc i j) {a c b} (hb : ¬W.test i j a c b) :
    out (E.p (s i) x a * E.p x y c * E.p (s j) y b) A.cut ≤ t.z * mass A.cut := by
  obtain ⟨o,rfl⟩ := G.cover arc
  simpa only [Arena.penalty, ite_eq_right hb] using h.pen hi ha (.bad o a c b)
end Nice
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end

-- C08.Approx.Plan.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Set
open scoped BigOperators

private lemma grid_min {Y : Type*} (P : Y → Prop) (m f : Y → ℝ)
    (hm : ∀ y, 0 ≤ m y) {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (low : ∀ y, P y → (2*r)*m y ≤ f y)
    {y₀} (p : P y₀) (pos : 0 < m y₀) (high : f y₀ ≤ m y₀) :
    ∃ a : ℝ, r ≤ a ∧
      (∃ n k : ℕ, 0 < k ∧ k ≤ n ∧ 1 ≤ κ^2 * n ∧ k/(n:ℝ) = a) ∧
      (∀ y, P y → a * m y ≤ f y) ∧
      ∃ y, P y ∧ 0 < m y ∧ f y ≤ (a + κ) * m y := by
  classical
  let b := min r (min κ (κ^2))
  have hb : 0 < b := lt_min hr (lt_min hκ (by positivity))
  obtain ⟨n,hn⟩ := exists_nat_gt (1/b)
  have hn' : (0:ℝ) < n := lt_trans (by positivity) hn
  have step : (1:ℝ)/n ≤ b := (div_le_iff₀ hn').mpr ((div_lt_iff₀' hb).mp hn).le
  obtain ⟨sr,hs⟩ := le_min_iff.mp step
  obtain ⟨sk,sk'⟩ := le_min_iff.mp hs
  let q (k : ℕ) := ∃ y, P y ∧ f y < (k/(n:ℝ) + 1/n) * m y
  have qn : q n := by
    refine ⟨y₀,p,lt_of_le_of_lt high ?_⟩
    rw [div_self hn'.ne', add_mul, one_mul]
    exact lt_add_of_pos_right _ (by positivity)
  have ex : ∃ k, q k := ⟨n,qn⟩
  let k := Nat.find ex
  let a := k/(n:ℝ)
  obtain ⟨y,py,fy⟩ := (Nat.find_spec ex : q k)
  have lt := (low y py).trans_lt fy
  have pos' : 0 < m y := (hm y).lt_of_ne (fun he ↦ by
    rw [← he,mul_zero,mul_zero] at lt
    exact lt_irrefl _ lt)
  have ra : r ≤ a := by
    have : 2*r < a + 1/n := (mul_lt_mul_iff_left₀ pos').mp lt
    linarith only [this,sr]
  have kp : 0 < k := by
    by_contra! h
    have : a = 0 := by simp [a, Nat.eq_zero_of_le_zero h]
    exact (hr.trans_le ra).ne' this
  refine ⟨a, ra, ⟨n,k,kp,Nat.find_min' ex qn,(div_le_iff₀ hn').mp sk',rfl⟩,
    fun z pz ↦ ?_, y,py,pos',
    fy.le.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl sk) pos'.le)⟩
  by_contra! bad
  apply Nat.find_min ex (show k-1 < k by omega)
  refine ⟨z,pz,?_⟩
  rw [Nat.cast_sub kp,Nat.cast_one,← add_div,sub_add_cancel]
  exact bad
variable {K L I : Type} [MetricSpace K] [Group K] [Fintype L]
variable {g : Grid K} {t : Tune g L}
variable {R : Type*} [Ring R] [Lab R]
variable {E : Input t R} {G : Web I t.d}
variable [LinearOrder I] [Fintype I]

structure Plan (W : Arena E G) (η : ℝ) where
  hits : G.Hits t.τ
  A : Corner R
  s : I → ℕ
  good : I → Prop
  x : ℕ
  z : ℕ
  away : Away A.zone x z
  nice : Nice W good A s
  most : 𝔼 i, mark (¬good i) ≤ t.ξ
  κ : ℝ
  rate : ℝ
  hκ : 0 < κ
  code : ∃ n k : ℕ, 0 < k ∧ k ≤ n ∧ 1 ≤ κ^2 * n ∧ k/(n:ℝ) = rate
  low (U : Cut R) : U.Local ({x,z}ᶜ) → rate * mass U ≤ W.mean s x z U
  high : W.mean s x z A.cut ≤ (rate + κ) * mass A.cut
  diag : 1 ≤ size I * t.ξ
  sparse : (t.d:ℝ)^2 ≤ size I * κ
  sat : κ + 6*κ ≤ η * rate^2
  ok : 5*g.ρ / size (Sel L t.d) + 3*κ ≤ 20*g.ρ * rate
variable [Nonempty I]

omit [LinearOrder I] in
private lemma enclose (s : I → ℕ) {x z} (h : Away (range s) x z)
    {U : Cut R} (hl : U.Local ({x,z}ᶜ)) (hp : 0 < mass U) :
    ∃ A : Corner R, Away A.zone x z ∧ (∀ i, s i ∈ A.zone) ∧ U = A.cut := by
  have sub : range s ⊆ ({x,z} : Set ℕ)ᶜ :=
    subset_compl_iff_disjoint_right.mpr h.disj.symm
  obtain ⟨p,loc,proj⟩ := hl.proj ((range_nonempty s).mono sub)
  obtain ⟨r,rsub,fin,lr⟩ := Lab.shrink loc
  rw [← proj.im_eq,mass_im] at hp
  have union := union_subset sub rsub
  refine ⟨⟨range s ∪ r, p, (finite_range _).union fin, lr.mono subset_union_right,
    proj.idem, hp⟩,
    ⟨fun hx ↦ union hx (.inl rfl),fun hz ↦ union hz (.inr rfl),h.ne⟩,
    fun i ↦ Or.inl (mem_range_self _), proj.im_eq.symm⟩

private lemma Arena.nice (W : Arena E G)
    {A : Corner R} {s : I → ℕ} (inj : Function.Injective s) (hs : ∀ i, s i ∈ A.zone)
    {x z} (h : Away A.zone x z)
    (small : size (Sel L t.d) * W.mean s x z A.cut ≤ (1 + t.z * t.ξ) * mass A.cut) :
    ∃ good, Nice W good A s ∧ 𝔼 i, mark (¬good i) ≤ t.ξ := by
  let f i := W.cost s x z A.cut i - mass A.cut
  refine ⟨fun i ↦ f i ≤ t.z * mass A.cut,
    ⟨inj,hs,?_⟩, ?_⟩
  · intro u v i hi ha
    rw [W.cost_same hs ha h]
    exact hi
  refine markov (f := f) (mul_pos t.hz A.mass_pos) (fun i ↦ sub_nonneg.mpr (W.lower ..))
    (fun _ hn ↦ (not_le.mp hn).le) ?_
  unfold f
  rw [Finset.expect_sub_distrib, Fintype.expect_const, ← W.cost_mean]
  linarith only [small]
variable [Nonempty L]

private lemma make_plan (E : Input t R) (hits : G.Hits t.τ)
    {η r κ : ℝ} (hη : 0 < η) (hr : 0 < r) (hr' : size (Sel L t.d)*r = 1/2)
    (hκ : 0 < κ)
    (gap : size (Sel L t.d) * κ ≤ t.z * t.ξ / 2)
    (tiny : size (Sel L t.d) * κ ≤ g.ρ)
    (sat : 7*κ ≤ η*r^2)
    (diag : 1 ≤ size I * t.ξ) (sparse : (t.d:ℝ)^2 ≤ size I * κ) :
    ∃ W : Arena E G, Nonempty (Plan W η) := by
  have hs := size.pos (Sel L t.d)
  obtain ⟨s,inj,_⟩ := Colors.fresh finite_empty I
  obtain ⟨x,z,h⟩ := Away.fresh (finite_range s)
  obtain ⟨W,U,loc,pos,feas⟩ := E.feasible G inj h
  have lower V : 2*r * mass V ≤ W.mean s x z V := by
    refine le_of_mul_le_mul_left (le_trans ?_ (W.low ..)) hs
    rw [← mul_assoc, mul_left_comm _ 2, hr']
    exact le_of_eq (by ring)
  obtain ⟨a,ha,code,low,V,lv,pv,high⟩ :=
    grid_min (fun V ↦ Cut.Local V ({x,z}ᶜ)) mass (W.mean s x z) mass_nn hr hκ
      (fun V _ ↦ lower V) loc pos (W.high ..)
  have base : size (Sel L t.d) * a ≤ 1 + t.z * t.ξ / 2 := by
    refine le_of_mul_le_mul_right (le_trans ?_ feas) pos
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (low U loc) hs.le
  obtain ⟨A,away,inside,rfl⟩ := enclose s h lv pv
  obtain ⟨good,nice,most⟩ := W.nice inj inside away (by
    refine (mul_le_mul_of_nonneg_left high hs.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [base,gap]) pv.le)
  refine ⟨W, ⟨⟨hits,A,s,good,x,z,away,nice,most,κ,a,hκ,code,low,high,diag,sparse,?_,?_⟩⟩⟩
  · rw [show κ + 6*κ = 7*κ by ring]
    exact sat.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le ha _) hη.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by have := g.hρ; positivity))
  refine le_of_mul_le_mul_left ?_ hs
  rw [mul_add, mul_div_cancel₀ _ hs.ne', mul_left_comm _ (20*g.ρ), hr']
  linarith only [tiny,g.hρ]

theorem Input.plan (E : Input t R) {η : ℝ} (hη : 0 < η) :
    ∃ (J : Type) (_ : LinearOrder J) (_ : Fintype J) (_ : Nonempty J)
      (G : Web J t.d) (W : Arena E G), Nonempty (Plan W η) := by
  let S := size (Sel L t.d)
  have hs : 0 < S := size.pos _
  let r := (1/2) / S
  have hr : 0 < r := by unfold r; positivity
  have hr' : S*r = 1/2 := mul_div_cancel₀ _ hs.ne'
  have hp : 0 < t.z * t.ξ / 2 := half_pos (mul_pos t.hz t.hξ)
  have hq : 0 < η*r^2 := by positivity
  obtain ⟨κ,hκ,gap,tiny,sat⟩ :=
    ((Tiny.mul S hp).and ((Tiny.mul S g.hρ).and (Tiny.mul 7 hq))).pick
  obtain ⟨n,hn⟩ := exists_nat_gt (max (1/t.ξ) ((t.d:ℝ)^2 / κ))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn.le
  have : 0 < (n:ℝ) := lt_of_lt_of_le (div_pos zero_lt_one t.hξ) h₁
  let : Nonempty (Fin n) := ⟨⟨0, Nat.cast_pos.mp this⟩⟩
  obtain ⟨G,hits⟩ := t.web (Fin n)
  refine ⟨Fin n, inferInstance, inferInstance, inferInstance, G,
    make_plan E hits hη hr hr' hκ gap tiny sat ?_ ?_⟩
  · simpa [size] using (div_le_iff₀ t.hξ).mp h₁
  · simpa [size] using (div_le_iff₀ hκ).mp h₂
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end
