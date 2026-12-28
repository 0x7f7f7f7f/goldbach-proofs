import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_01_Det

open Conjectures.Bsd

namespace E159Aux

def zoneTr {r : SeedC03.RP} (S : RadcomMegaC07C08.Zone r) : RadcomMegaC04C06.Zone r :=
  ⟨S.carrier, S.field⟩

theorem zoneTr_top {r : SeedC03.RP} : zoneTr (⊤ : RadcomMegaC07C08.Zone r) = ⊤ := rfl

theorem zoneTr_bot {r : SeedC03.RP} : zoneTr (⊥ : RadcomMegaC07C08.Zone r) = ⊥ := rfl

theorem zoneTr_inf {r : SeedC03.RP} (S T : RadcomMegaC07C08.Zone r) :
    zoneTr (S ⊓ T) = zoneTr S ⊓ zoneTr T := rfl

theorem zoneTr_sup {r : SeedC03.RP} (S T : RadcomMegaC07C08.Zone r) :
    zoneTr (S ⊔ T) = zoneTr S ⊔ zoneTr T := rfl

theorem zoneTr_weight {r : SeedC03.RP} (S : RadcomMegaC07C08.Zone r) :
    (zoneTr S).weight = S.weight := rfl

theorem zoneTr_mono {r : SeedC03.RP} {S T : RadcomMegaC07C08.Zone r}
    (h : S ≤ T) : zoneTr S ≤ zoneTr T := h

theorem zoneTr_disjoint {r : SeedC03.RP} {S T : RadcomMegaC07C08.Zone r}
    (h : Disjoint S T) : Disjoint (zoneTr S) (zoneTr T) := by
  rw [disjoint_iff_inf_le] at h ⊢
  rw [← zoneTr_inf, ← zoneTr_bot]
  exact zoneTr_mono h

noncomputable def kit07 (W : SeedC03.Coh) [inst04 : RadcomMegaC04C06.Coords W] :
    @RadcomMegaC07C08.ZoneKit W inst04.toZonal.toHere where
  pr S A := inst04.toZonal.kit.pr (zoneTr S) A
  on S A := inst04.toZonal.kit.on (zoneTr S) A
  natural S hA hB hf := inst04.toZonal.kit.natural (zoneTr S) hA hB hf
  left S hA B := inst04.toZonal.kit.left (zoneTr S) hA B
  right S hB A := inst04.toZonal.kit.right (zoneTr S) hB A
  top hA := by
    show inst04.toZonal.kit.pr (zoneTr ⊤) _ = _
    rw [zoneTr_top]
    exact inst04.toZonal.kit.top hA
  bot hA := by
    show inst04.toZonal.kit.pr (zoneTr ⊥) _ = _
    rw [zoneTr_bot]
    exact inst04.toZonal.kit.bot hA
  inf S T hA := by
    show inst04.toZonal.kit.pr (zoneTr (S ⊓ T)) _ = _
    rw [zoneTr_inf]
    exact inst04.toZonal.kit.inf (zoneTr S) (zoneTr T) hA
  sup hA hdis := by
    show inst04.toZonal.kit.pr (zoneTr (_ ⊔ _)) _ = _
    rw [zoneTr_sup]
    exact inst04.toZonal.kit.sup hA (zoneTr_disjoint hdis)
  charge_tape S hh hnn := by
    show W.charge.eval (inst04.toZonal.kit.pr (zoneTr S) _).im = S.weight * _
    rw [← zoneTr_weight S]
    exact inst04.toZonal.kit.charge_tape (zoneTr S) hnn

noncomputable def zonal07 (W : SeedC03.Coh) [inst04 : RadcomMegaC04C06.Coords W] :
    RadcomMegaC07C08.Zonal W :=
  @RadcomMegaC07C08.Zonal.mk W inst04.toZonal.toHere (kit07 W)



noncomputable def moldTr : RadcomMegaC07C08.Mold → RadcomMegaC04C06.Mold
  | .one => .one
  | .block => .block
  | .atom k n e => .atom k n e
  | .add X Y => .add (moldTr X) (moldTr Y)
  | .mul X Y => .mul (moldTr X) (moldTr Y)

def billTr (d : RadcomMegaC07C08.Bill) : RadcomMegaC04C06.Bill :=
  ⟨d.fn, d.cofinite, d.field⟩

noncomputable def ixEquiv : (X : RadcomMegaC07C08.Mold) → (D : ℕ) →
    X.ix D ≃ (moldTr X).ix D
  | .one, _ => Equiv.refl _
  | .block, _ => Equiv.refl _
  | .atom _ _ _, _ => Equiv.refl _
  | .add X Y, D => Equiv.sumCongr (ixEquiv X D) (ixEquiv Y D)
  | .mul X Y, D => Equiv.prodCongr (ixEquiv X D) (ixEquiv Y D)

noncomputable def matTr {X Y : RadcomMegaC07C08.Mold} (A : X.Mat Y) :
    (moldTr X).Mat (moldTr Y) :=
  fun D => Matrix.reindex (ixEquiv Y D) (ixEquiv X D) (A D)

theorem moldTr_one : moldTr 1 = 1 := rfl

theorem moldTr_add (X Y : RadcomMegaC07C08.Mold) :
    moldTr (X + Y) = moldTr X + moldTr Y := rfl

theorem moldTr_mul (X Y : RadcomMegaC07C08.Mold) :
    moldTr (X * Y) = moldTr X * moldTr Y := rfl

theorem grade_moldTr (X : RadcomMegaC07C08.Mold) :
    (moldTr X).grade = X.grade := by
  induction X with
  | one => rfl
  | block => rfl
  | atom k n e => rfl
  | add X Y ihX ihY => exact ihX
  | mul X Y ihX ihY =>
      show (moldTr X).grade + (moldTr Y).grade = X.grade + Y.grade
      rw [ihX, ihY]

theorem billTr_zero : billTr 0 = 0 := rfl

theorem billTr_add (d e : RadcomMegaC07C08.Bill) :
    billTr (d + e) = billTr d + billTr e := rfl

theorem billTr_smul (t : ℝ) (d : RadcomMegaC07C08.Bill) :
    billTr (t • d) = t • billTr d := rfl

theorem billTr_sup (d e : RadcomMegaC07C08.Bill) :
    billTr (d ⊔ e) = billTr d ⊔ billTr e := rfl

theorem billTr_deg (d : RadcomMegaC07C08.Bill) :
    (billTr d).deg = d.deg := rfl

theorem billTr_atRP (r : SeedC03.RP) :
    billTr (RadcomMegaC07C08.Bill.atRP r) =
      RadcomMegaC04C06.Bill.atRP r := rfl

theorem billTr_le {d e : RadcomMegaC07C08.Bill} (h : d ≤ e) :
    billTr d ≤ billTr e := h

theorem billTr_zone_bill {r : SeedC03.RP} (S : RadcomMegaC07C08.Zone r) :
    billTr Sᶜ.bill = (zoneTr S)ᶜ.bill := rfl

theorem over_billTr {d : RadcomMegaC07C08.Bill} {g : SeedC03.Ground}
    (h : d.Over g) : (billTr d).Over g := h

theorem pays_billTr {d : RadcomMegaC07C08.Bill} {s : ℕ → Set SeedC03.KB}
    (h : RadcomMegaC07C08.Budget.Pays d s) :
    RadcomMegaC04C06.Budget.Pays (billTr d) s := by
  intro ε hε
  filter_upwards [h ε hε] with D hD
  obtain ⟨e, he0, hedeg, hecov⟩ := hD
  refine ⟨billTr e, he0, by rw [billTr_deg]; exact hedeg, fun x hx => ?_⟩
  rw [← billTr_add, ← billTr_smul]
  exact hecov x hx

theorem good_moldTr {g : SeedC03.Ground} {X : RadcomMegaC07C08.Mold}
    (h : RadcomMegaC07C08.Mold.Good g X) :
    RadcomMegaC04C06.Mold.Good g (moldTr X) := by
  induction X with
  | one => exact h
  | block => exact h
  | atom k n e =>
      obtain ⟨hfit, hbased, hpays, hidem⟩ := h
      refine ⟨hfit, hbased, ?_, hidem⟩
      have := pays_billTr hpays
      rwa [billTr_zero] at this
  | add X Y ihX ihY =>
      obtain ⟨hX, hY, hgrade⟩ := h
      exact ⟨ihX hX, ihY hY, by rw [grade_moldTr, grade_moldTr]; exact hgrade⟩
  | mul X Y ihX ihY =>
      obtain ⟨hX, hY⟩ := h
      exact ⟨ihX hX, ihY hY⟩

theorem entries_matTr {X Y : RadcomMegaC07C08.Mold} (A : X.Mat Y) :
    RadcomMegaC04C06.Budget.entries (matTr A) =
      RadcomMegaC07C08.Budget.entries A := by
  funext D
  ext x
  constructor
  · rintro ⟨i, j, hij⟩
    exact ⟨(ixEquiv Y D).symm i, (ixEquiv X D).symm j, hij⟩
  · rintro ⟨i, j, hij⟩
    exact ⟨ixEquiv Y D i, ixEquiv X D j, by
      show matTr A D (ixEquiv Y D i) (ixEquiv X D j) = x
      simp [matTr, Matrix.reindex_apply, hij]⟩

theorem rate_matTr {X Y : RadcomMegaC07C08.Mold} (A : X.Mat Y) (D : ℕ) :
    (matTr A).rate D = A.rate D := by
  show ((matTr A D).rank : ℝ) / RadcomMegaC04C06.Budget.dsq D ^ (moldTr X).grade =
    (A D).rank / RadcomMegaC07C08.Budget.dsq D ^ X.grade
  rw [grade_moldTr]
  congr 1
  exact_mod_cast Matrix.rank_reindex (ixEquiv Y D) (ixEquiv X D) (A D)

theorem matTr_add {X Y : RadcomMegaC07C08.Mold} (A B : X.Mat Y) :
    matTr (A + B) = matTr A + matTr B := rfl

theorem matTr_num (f : ℕ → SeedC03.KB) :
    matTr (RadcomMegaC07C08.Mold.num f) =
      RadcomMegaC04C06.Mold.num f := rfl

theorem matTr_comp {X Y Z : RadcomMegaC07C08.Mold}
    (B : Y.Mat Z) (A : X.Mat Y) :
    matTr (B.comp A) = (matTr B).comp (matTr A) := by
  funext D
  ext i k
  simp only [matTr, Matrix.reindex, Matrix.submatrix, Matrix.of_apply,
    Matrix.mul_apply, RadcomMegaC07C08.Mold.Mat.comp,
    RadcomMegaC04C06.Mold.Mat.comp]
  exact (Equiv.sum_comp (ixEquiv Y D).symm _).symm

theorem matTr_ten {X Y Z T : RadcomMegaC07C08.Mold}
    (A : X.Mat Y) (B : Z.Mat T) :
    matTr (A.ten B) = (matTr A).ten (matTr B) := by
  funext D
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [matTr, RadcomMegaC07C08.Mold.Mat.ten, RadcomMegaC04C06.Mold.Mat.ten,
    Matrix.kroneckerMap_apply, Matrix.reindex, Matrix.submatrix, Matrix.of_apply, ixEquiv, Equiv.prodCongr] <;> rfl

theorem matTr_id (X : RadcomMegaC07C08.Mold) :
    matTr X.id = (moldTr X).id := by
  induction X with
  | one => rfl
  | block => rfl
  | atom k n e => rfl
  | add X Y ihX ihY =>
      funext D
      show Matrix.reindex ((ixEquiv X D).sumCongr (ixEquiv Y D))
          ((ixEquiv X D).sumCongr (ixEquiv Y D))
          (Matrix.fromBlocks (X.id D) 0 0 (Y.id D)) =
        Matrix.fromBlocks ((moldTr X).id D) 0 0 ((moldTr Y).id D)
      ext (i | i) (j | j) <;>
        simp [matTr, ixEquiv, Matrix.reindex, Matrix.submatrix, Matrix.of_apply,
          Matrix.fromBlocks, Equiv.sumCongr, ← congrFun ihX D, ← congrFun ihY D]
  | mul X Y ihX ihY =>
      funext D
      show Matrix.reindex ((ixEquiv X D).prodCongr (ixEquiv Y D))
          ((ixEquiv X D).prodCongr (ixEquiv Y D))
          (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (X.id D) (Y.id D)) =
        Matrix.kroneckerMap (fun x1 x2 => x1 * x2)
          ((moldTr X).id D) ((moldTr Y).id D)
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp [matTr, ixEquiv, Matrix.reindex, Matrix.submatrix, Matrix.of_apply,
        Matrix.kroneckerMap_apply, Equiv.prodCongr, ← congrFun ihX D,
        ← congrFun ihY D]

theorem matTr_fst (X Y : RadcomMegaC07C08.Mold) :
    matTr (X.fst Y) = (moldTr X).fst (moldTr Y) := by
  funext D
  ext i (j | j) <;>
    simp [matTr, ixEquiv, Matrix.reindex, Matrix.submatrix, Matrix.of_apply, Equiv.sumCongr, RadcomMegaC07C08.Mold.fst,
      RadcomMegaC04C06.Mold.fst, RadcomMegaC07C08.Mold.Mat.copair,
      Matrix.fromCols, ← congrFun (matTr_id X) D] <;> rfl

theorem matTr_snd (X Y : RadcomMegaC07C08.Mold) :
    matTr (X.snd Y) = (moldTr X).snd (moldTr Y) := by
  funext D
  ext i (j | j) <;>
    simp [matTr, ixEquiv, Matrix.reindex, Matrix.submatrix, Matrix.of_apply, Equiv.sumCongr, RadcomMegaC07C08.Mold.snd,
      RadcomMegaC04C06.Mold.snd, RadcomMegaC07C08.Mold.Mat.copair,
      Matrix.fromCols, ← congrFun (matTr_id Y) D] <;> rfl

theorem matTr_swap (X Y : RadcomMegaC07C08.Mold) :
    matTr (X.swap Y) = (moldTr X).swap (moldTr Y) := by
  funext D
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [matTr, ixEquiv, Matrix.reindex, Matrix.submatrix, Matrix.of_apply, Equiv.prodCongr, ← moldTr_mul, ← moldTr_one, RadcomMegaC07C08.Mold.swap,
    RadcomMegaC04C06.Mold.swap, RadcomMegaC07C08.Mold.Mat.perm,
    RadcomMegaC04C06.Mold.Mat.perm, Equiv.prodComm, ← congrFun (matTr_id (X * Y)) D] <;> rfl

theorem matTr_lunit (X : RadcomMegaC07C08.Mold) :
    matTr X.lunit = (moldTr X).lunit := by
  funext D
  ext i ⟨j₁, j₂⟩
  simp [matTr, ixEquiv, Matrix.reindex, Matrix.submatrix, Matrix.of_apply, Equiv.prodCongr, ← moldTr_mul, ← moldTr_one, RadcomMegaC07C08.Mold.lunit,
    RadcomMegaC04C06.Mold.lunit, RadcomMegaC07C08.Mold.Mat.perm,
    RadcomMegaC04C06.Mold.Mat.perm, Equiv.punitProd, ← congrFun (matTr_id (1 * X)) D] <;> rfl

theorem matTr_runit (X : RadcomMegaC07C08.Mold) :
    matTr X.runit = (moldTr X).runit := by
  funext D
  ext i ⟨j₁, j₂⟩
  simp [matTr, ixEquiv, Matrix.reindex, Matrix.submatrix, Matrix.of_apply, Equiv.prodCongr, ← moldTr_mul, ← moldTr_one, RadcomMegaC07C08.Mold.runit,
    RadcomMegaC04C06.Mold.runit, RadcomMegaC07C08.Mold.Mat.perm,
    RadcomMegaC04C06.Mold.Mat.perm, Equiv.prodPUnit, ← congrFun (matTr_id (X * 1)) D] <;> rfl

theorem matTr_assoc (X Y Z : RadcomMegaC07C08.Mold) :
    matTr (X.assoc Y Z) = (moldTr X).assoc (moldTr Y) (moldTr Z) := by
  funext D
  ext ⟨i₁, i₂, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
  simp [matTr, ixEquiv, Matrix.reindex, Matrix.submatrix, Matrix.of_apply, Equiv.prodCongr, ← moldTr_mul, ← moldTr_one, RadcomMegaC07C08.Mold.assoc,
    RadcomMegaC04C06.Mold.assoc, RadcomMegaC07C08.Mold.Mat.perm,
    RadcomMegaC04C06.Mold.Mat.perm, Equiv.prodAssoc, ← congrFun (matTr_id (X * Y * Z)) D] <;> rfl

theorem matGood_matTr {g : SeedC03.Ground} {X Y : RadcomMegaC07C08.Mold}
    {A : X.Mat Y} (h : RadcomMegaC07C08.Mold.Mat.Good g A) :
    RadcomMegaC04C06.Mold.Mat.Good g (matTr A) := by
  refine ⟨good_moldTr h.src, good_moldTr h.tgt, ?_, ?_, ?_, ?_⟩
  · rw [grade_moldTr, grade_moldTr]; exact h.grade
  · rw [entries_matTr]; exact h.based
  · filter_upwards [h.left] with D hD
    show (moldTr Y).id D * matTr A D = matTr A D
    rw [← congrFun (matTr_id Y) D]
    show (matTr Y.id).comp (matTr A) D = matTr A D
    rw [← matTr_comp]
    show matTr (Y.id.comp A) D = matTr A D
    simp [matTr, RadcomMegaC07C08.Mold.Mat.comp, hD]
  · filter_upwards [h.right] with D hD
    show matTr A D * (moldTr X).id D = matTr A D
    rw [← congrFun (matTr_id X) D]
    show (matTr A).comp (matTr X.id) D = matTr A D
    rw [← matTr_comp]
    show matTr (A.comp X.id) D = matTr A D
    simp [matTr, RadcomMegaC07C08.Mold.Mat.comp, hD]

theorem global_matTr {g : SeedC03.Ground} {X Y : RadcomMegaC07C08.Mold}
    {A : X.Mat Y} (h : RadcomMegaC07C08.Mold.Mat.Global g A) :
    RadcomMegaC04C06.Mold.Mat.Global g (matTr A) := by
  refine ⟨matGood_matTr h.toGood, ?_⟩
  obtain ⟨d, hd⟩ := h.paid
  exact ⟨billTr d, by rw [entries_matTr]; exact pays_billTr hd⟩

noncomputable def cohLinear07 (W : SeedC03.Coh)
    [inst04 : RadcomMegaC04C06.Coords W] :
    RadcomMegaC07C08.CohLinear W SeedC03.KB where
  c := inferInstance
  g := inferInstance
  c_compatible := inferInstance
  g_compatible := inferInstance
  η_linear := inferInstance

noncomputable def lit07 (W : SeedC03.Coh)
    [inst04 : RadcomMegaC04C06.Coords W] :
    RadcomMegaC07C08.Lit W ⊤ where
  obj X := (RadcomMegaC04C06.lit W).obj (moldTr X)
  obj_one := (RadcomMegaC04C06.lit W).obj_one
  obj_add X Y := (RadcomMegaC04C06.lit W).obj_add (moldTr X) (moldTr Y)
  obj_mul X Y := (RadcomMegaC04C06.lit W).obj_mul (moldTr X) (moldTr Y)
  neutral h := (RadcomMegaC04C06.lit W).neutral (good_moldTr h)
  map A := (RadcomMegaC04C06.lit W).map (matTr A)
  map_on A := (RadcomMegaC04C06.lit W).map_on (matTr A)
  map_id h := by
    show (RadcomMegaC04C06.lit W).map (matTr _) = _
    rw [matTr_id]
    exact (RadcomMegaC04C06.lit W).map_id (good_moldTr h)
  map_add hA hB := by
    show (RadcomMegaC04C06.lit W).map (matTr (_ + _)) = _
    rw [matTr_add]
    exact (RadcomMegaC04C06.lit W).map_add (global_matTr hA) (global_matTr hB)
  map_comp hB hA := by
    show (RadcomMegaC04C06.lit W).map (matTr (RadcomMegaC07C08.Mold.Mat.comp _ _)) = _
    rw [matTr_comp]
    exact (RadcomMegaC04C06.lit W).map_comp (global_matTr hB) (global_matTr hA)
  map_ten hA hB := by
    show (RadcomMegaC04C06.lit W).map (matTr (RadcomMegaC07C08.Mold.Mat.ten _ _)) = _
    rw [matTr_ten]
    exact (RadcomMegaC04C06.lit W).map_ten (global_matTr hA) (global_matTr hB)
  map_fst hX hY hgrade := by
    show (RadcomMegaC04C06.lit W).map (matTr (RadcomMegaC07C08.Mold.fst _ _)) = _
    rw [matTr_fst]
    exact (RadcomMegaC04C06.lit W).map_fst (good_moldTr hX) (good_moldTr hY)
      (by rw [grade_moldTr, grade_moldTr]; exact hgrade)
  map_snd hX hY hgrade := by
    show (RadcomMegaC04C06.lit W).map (matTr (RadcomMegaC07C08.Mold.snd _ _)) = _
    rw [matTr_snd]
    exact (RadcomMegaC04C06.lit W).map_snd (good_moldTr hX) (good_moldTr hY)
      (by rw [grade_moldTr, grade_moldTr]; exact hgrade)
  map_swap hX hY := by
    show (RadcomMegaC04C06.lit W).map (matTr (RadcomMegaC07C08.Mold.swap _ _)) = _
    rw [matTr_swap]
    exact (RadcomMegaC04C06.lit W).map_swap (good_moldTr hX) (good_moldTr hY)
  map_lunit hX := by
    show (RadcomMegaC04C06.lit W).map (matTr (RadcomMegaC07C08.Mold.lunit _)) = _
    rw [matTr_lunit]
    exact (RadcomMegaC04C06.lit W).map_lunit (good_moldTr hX)
  map_runit hX := by
    show (RadcomMegaC04C06.lit W).map (matTr (RadcomMegaC07C08.Mold.runit _)) = _
    rw [matTr_runit]
    exact (RadcomMegaC04C06.lit W).map_runit (good_moldTr hX)
  map_assoc hX hY hZ := by
    show (RadcomMegaC04C06.lit W).map (matTr (RadcomMegaC07C08.Mold.assoc _ _ _)) = _
    rw [matTr_assoc]
    exact (RadcomMegaC04C06.lit W).map_assoc (good_moldTr hX)
      (good_moldTr hY) (good_moldTr hZ)
  ultra := (RadcomMegaC04C06.lit W).ultra
  ultra_le := (RadcomMegaC04C06.lit W).ultra_le
  rank hA := by
    have h := (RadcomMegaC04C06.lit W).rank (global_matTr hA)
    convert h using 2
    funext D
    exact (rate_matTr _ D).symm
  line d := (RadcomMegaC04C06.lit W).line (billTr d)
  isLine h := (RadcomMegaC04C06.lit W).isLine (over_billTr h)
  line_zero := by
    show (RadcomMegaC04C06.lit W).line (billTr 0) = 1
    rw [billTr_zero]
    exact (RadcomMegaC04C06.lit W).line_zero
  line_add hd he := by
    show (RadcomMegaC04C06.lit W).line (billTr (_ + _)) = _
    rw [billTr_add]
    exact (RadcomMegaC04C06.lit W).line_add (over_billTr hd) (over_billTr he)
  monotone hd he hle :=
    (RadcomMegaC04C06.lit W).monotone (over_billTr hd) (over_billTr he)
      (billTr_le hle)
  d_line hd := by
    show W.d ((RadcomMegaC04C06.lit W).line (billTr _)) = _
    rw [← billTr_deg]
    exact (RadcomMegaC04C06.lit W).d_line (over_billTr hd)
  cover hd he hsup := by
    show (W.incl ((RadcomMegaC04C06.lit W).line (billTr _)) 1).im ⊔
      (W.incl ((RadcomMegaC04C06.lit W).line (billTr _)) 1).im = _
    exact (RadcomMegaC04C06.lit W).cover (over_billTr hd) (over_billTr he)
      (by rw [← billTr_sup, hsup, billTr_zero])
  integral hA hd hpay :=
    (RadcomMegaC04C06.lit W).integral (matGood_matTr hA) (over_billTr hd)
      (by rw [entries_matTr]; exact pays_billTr hpay)

noncomputable def agrees07 (W : SeedC03.Coh)
    [inst04 : RadcomMegaC04C06.Coords W] :
    @RadcomMegaC07C08.LitAgrees W (zonal07 W) (cohLinear07 W).c
      (cohLinear07 W).g (lit07 W) := by
  letI := zonal07 W
  letI := (cohLinear07 W).c
  letI := (cohLinear07 W).g
  exact {
  line := fun r t => by
    show (RadcomMegaC04C06.lit W).line
      (billTr (t • RadcomMegaC07C08.Bill.atRP r)) = _
    rw [billTr_smul, billTr_atRP]
    exact inst04.agrees.line r t
  project := fun S hh hle => by
    show (@RadcomMegaC04C06.project W inst04.toZonal _ (zoneTr S)
      ((W.place _).tape hh)).im =
      W.bandCut ((W.place _).line (-hh)) 1
        ((RadcomMegaC04C06.lit W).line (billTr (-hh • Sᶜ.bill)))
    rw [billTr_smul, billTr_zone_bill]
    exact inst04.agrees.project (zoneTr S) hle
  scalar := fun x => by
    show (RadcomMegaC04C06.lit W).map
      (matTr (RadcomMegaC07C08.Mold.num fun _ => x)) = _
    rw [matTr_num]
    exact inst04.agrees.scalar x }

noncomputable def coords07 (W : SeedC03.Coh)
    [inst04 : RadcomMegaC04C06.Coords W] :
    RadcomMegaC07C08.Coords W :=
  @RadcomMegaC07C08.Coords.mk W (zonal07 W) (cohLinear07 W) (lit07 W)
    (agrees07 W)

end E159Aux

theorem Conjectures.Bsd.W28Coords07Of04 : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [inst04 : Conjectures.Bsd.RadcomMegaC04C06.Coords W], ∃ inst07 : Conjectures.Bsd.RadcomMegaC07C08.Coords W, inst07.toZonal.toHere = inst04.toZonal.toHere ∧ (∀ t w : ℝ, @Conjectures.Bsd.RadcomMegaC07C08.CohExt.unary W inst07 t w = @Conjectures.Bsd.RadcomMegaC04C06.cohUnary W inst04 t w) ∧ ∀ {P : Conjectures.Bsd.SeedC04.GoodSet} [hreg07 : @Conjectures.Bsd.RadcomC06Faithful.RRegular W inst07.toZonal.toHere P] [hreg04 : @Conjectures.Bsd.RadcomC06Faithful.RRegular W inst04.toZonal.toHere P] {E : Conjectures.Bsd.SeedEcTower.Curve} (q07 : @Conjectures.Bsd.RadcomC06Faithful.PacketRF W inst07.toZonal.toHere P hreg07 E) (q04 : @Conjectures.Bsd.RadcomC06Faithful.PacketRF W inst04.toZonal.toHere P hreg04 E), q07 ≍ q04 → (∀ A : Conjectures.Bsd.SeedC03.HMat ℕ, @Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.rf W inst07.toZonal.toHere P hreg07 E q07 A = @Conjectures.Bsd.RadcomMegaC04C06.pktRf W P E inst04.toZonal.toHere hreg04 q04 A) ∧ @Conjectures.Bsd.RadcomC06Faithful.PacketRF.cut W inst07.toZonal.toHere P hreg07 E q07 = @Conjectures.Bsd.RadcomC06Faithful.PacketRF.cut W inst04.toZonal.toHere P hreg04 E q04) := by
  intro W inst04
  refine ⟨E159Aux.coords07 W, rfl, fun t w => rfl, ?_⟩
  intro P hreg07 hreg04 E q07 q04 hq
  have hqq : q07 = q04 := eq_of_heq hq
  subst hqq
  exact ⟨fun A => rfl, rfl⟩
