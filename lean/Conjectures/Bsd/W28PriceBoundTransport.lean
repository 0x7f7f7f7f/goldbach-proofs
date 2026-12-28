import Conjectures.Bsd.ClosureExportRadcomMegaC07C08

open scoped Quaternion
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open scoped Quaternion
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.RadcomC06Faithful
open scoped Quaternion
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.RadcomMegaC07C08.CohExt
open scoped Quaternion
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem Conjectures.Bsd.W28PriceBoundTransport : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC07C08.Coords W] [Conjectures.Bsd.RadcomMegaC07C08.Coords V] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [Conjectures.Bsd.RadcomC06Faithful.RRegular V P] {E : Conjectures.Bsd.SeedEcTower.Curve} {ys : Finset ℕ} {c K : ℝ} (f : W.Strong V) [Conjectures.Bsd.RadcomMegaC07C08.MapCoords f.toMap] (q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (q' : Conjectures.Bsd.RadcomC06Faithful.PacketRF V P E), Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.Basic q ys c → (∀ A, Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.rf q' A = f.c.table (Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.rf q A)) → (∀ A B w x g b, q'.cut A B w x g b = f.g.cut (q.cut A B w x g b)) → (∀ t w, Conjectures.Bsd.RadcomMegaC07C08.CohExt.unary V t w = f.c.ob (Conjectures.Bsd.RadcomMegaC07C08.CohExt.unary W t w)) → (∀ t w g z, Conjectures.Bsd.RadcomMegaC07C08.CohExt.jet V E t w g z = f.g.cut (Conjectures.Bsd.RadcomMegaC07C08.CohExt.jet W E t w g z)) → (∀ g : Conjectures.Bsd.RadcomMegaC07C08.GridTest E, Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.gridPrice q' ys g ≤ Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.gridPrice q ys g) → Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.PriceBound q ys c K → Conjectures.Bsd.RadcomMegaC07C08.PacketRFExt.PriceBound q' ys c K) := by
  intro W V _ _ P _ _ E ys c K f _ q q' hbasic hrf hqcut hunary hjet hgrid hprice
  have hmul_ob : ∀ {C D : Sheet} [C.Tensor] [D.Tensor] [C.Ab] [D.Ab] [C.Tag]
      [D.Tag] (F : C.Map D) [F.Total] [F.PP] [F.Sym] [F.Strict] (X Y : C.Ob),
      F.ob (X * Y) = F.ob X * F.ob Y := by
    intro C D _ _ _ _ _ _ F _ _ _ _ X Y
    have h1 := (inferInstance : F.Sym).toSplits.split_on X Y
    have hsid : (inferInstance : F.Sym).toSplits.split X Y =
        (F.ob X * F.ob Y).id :=
      Map.StrictMul.split_id (F := F) X Y (Map.Total.all X) (Map.Total.all Y)
    rw [hsid] at h1
    have hsrc := h1.src
    rw [Ob.src_id] at hsrc
    exact hsrc.symm
  have hmul_arr : ∀ {C D : Sheet} [C.Tensor] [D.Tensor] [C.Ab] [D.Ab] [C.Tag]
      [D.Tag] (F : C.Map D) [F.Total] [F.PP] [F.Sym] [F.Strict] (a b : C.Arr),
      F.arr (a * b) = F.arr a * F.arr b := by
    intro C D _ _ _ _ _ _ F _ _ _ _ a b
    have h1 := Map.Sym.natural (F := F) a b (Map.Total.all a.src) (Map.Total.all a.tgt)
      (Map.Total.all b.src) (Map.Total.all b.tgt)
    have hs1 : (inferInstance : F.Sym).toSplits.split a.src b.src =
        (F.ob a.src * F.ob b.src).id :=
      Map.StrictMul.split_id (F := F) a.src b.src (Map.Total.all _) (Map.Total.all _)
    have hs2 : (inferInstance : F.Sym).toSplits.split a.tgt b.tgt =
        (F.ob a.tgt * F.ob b.tgt).id :=
      Map.StrictMul.split_id (F := F) a.tgt b.tgt (Map.Total.all _) (Map.Total.all _)
    rw [hs1, hs2,
      show (F.ob a.src * F.ob b.src).id = (F.arr a * F.arr b).src.id from by
        rw [Tensor.src_mul, F.src_arr, F.src_arr],
      arr_comp_id_right,
      show (F.ob a.tgt * F.ob b.tgt).id = (F.arr (a * b)).tgt.id from by
        rw [F.tgt_arr, Tensor.tgt_mul, hmul_ob],
      arr_comp_id_left] at h1
    exact h1.symm
  have hsub_ob : ∀ {C D : Sheet} [C.Tensor] [D.Tensor] [C.Ab] [D.Ab] [C.Tag]
      [D.Tag] (F : C.Map D) [F.Total] [F.PP] [F.Sym] [F.Strict] (X : C.Ob)
      (U : C.Cut), U ≤ X.full → F.ob (X.sub U) = (F.ob X).sub (F.cut U) := by
    intro C D _ _ _ _ _ _ F _ _ _ _ X U hU
    have hincl := Map.StrictSub.incl (F := F) X U (Map.Total.all X)
      (Map.Total.all (X.sub U)) hU
    have h1 := congrArg Arr.src hincl
    rwa [F.src_arr, Ob.src_incl, Ob.src_incl] at h1
  have hcut_mul : ∀ {C D : Sheet} [C.Tensor] [D.Tensor] [C.Ab] [D.Ab] [C.Tag]
      [D.Tag] [C.Rectangle] [D.Rectangle] (F : C.Map D) [F.Total] [F.PP]
      [F.Sym] [F.Strict] {X Y : C.Ob} {U V' : C.Cut}, U ≤ X.full →
      V' ≤ Y.full → F.cut (U * V') = F.cut U * F.cut V' := by
    intro C D _ _ _ _ _ _ _ _ F _ _ _ _ X Y U V' hU hV
    have himU : (X.incl U).im = U := by rw [ob_incl_im, inf_of_le_left hU]
    have himV : (Y.incl V').im = V' := by rw [ob_incl_im, inf_of_le_left hV]
    have him_mul : ∀ (x y : C.Arr), (x * y).im = x.im * y.im := by
      intro x y
      show (x * y).map (x * y).src.full = x.im * y.im
      rw [Tensor.src_mul, Rectangle.full_mul, Rectangle.map_mul le_rfl le_rfl,
        show x.map x.src.full = x.im from rfl,
        show y.map y.src.full = y.im from rfl]
    have him_mul' : ∀ (x y : D.Arr), (x * y).im = x.im * y.im := by
      intro x y
      show (x * y).map (x * y).src.full = x.im * y.im
      rw [Tensor.src_mul, Rectangle.full_mul, Rectangle.map_mul le_rfl le_rfl,
        show x.map x.src.full = x.im from rfl,
        show y.map y.src.full = y.im from rfl]
    calc F.cut (U * V') = F.cut ((X.incl U) * (Y.incl V')).im := by
          rw [him_mul, himU, himV]
      _ = (F.arr ((X.incl U) * (Y.incl V'))).im := pp_cut_im F _
      _ = (F.arr (X.incl U) * F.arr (Y.incl V')).im := by rw [hmul_arr]
      _ = F.cut U * F.cut V' := by
          rw [him_mul', ← pp_cut_im, ← pp_cut_im, himU, himV]
          rfl
  have hlen_cut : ∀ {X : W.G.Ob} {U : W.G.Cut}, U ≤ X.full →
      len (f.g.cut U) = len U := by
    intro X U hU
    have h1 : (f.g.ob X).sub (f.g.cut U) = f.g.ob (X.sub U) :=
      (hsub_ob f.g X U hU).symm
    have h2 := Ob.rk_sub (f.g.ob X) (f.g.cut U)
      ((pp_cut_mono f.g hU).trans_eq (pp_cut_full f.g X))
    have h3 := Ob.rk_sub X U hU
    rw [h1, f.toMap.rk] at h2
    rw [← h2, ← h3]
  have hcut_full : ∀ X : W.G.Ob, f.g.cut X.full = (f.g.ob X).full :=
    fun X => pp_cut_full f.g X
  have hcut_sup : ∀ U V' : W.G.Cut, f.g.cut (U ⊔ V') = f.g.cut U ⊔ f.g.cut V' :=
    fun U V' => pp_cut_sup f.g U V'
  have hcut_inf : ∀ {U V' : W.G.Cut} {X : W.G.Ob}, U ≤ X.full → V' ≤ X.full →
      f.g.cut (U ⊓ V') = f.g.cut U ⊓ f.g.cut V' :=
    fun hU hV => pp_cut_inf f.g hU hV
  have hmul_le : ∀ {U U' V' V'' : W.G.Cut}, U ≤ U' → V' ≤ V'' →
      U * V' ≤ U' * V'' := by
    intro U U' V' V'' hU hV
    have h1 : U * V' ≤ U' * V' := by
      have h2 : (U ⊔ U') * V' = U' * V' := by rw [sup_eq_right.mpr hU]
      rw [Rectangle.sup_mul] at h2
      exact le_sup_left.trans_eq h2
    have h3 : U' * V' ≤ U' * V'' := by
      have h4 : U' * (V' ⊔ V'') = U' * V'' := by rw [sup_eq_right.mpr hV]
      rw [Rectangle.mul_sup] at h4
      exact le_sup_left.trans_eq h4
    exact h1.trans h3
  have htag : ∀ (X : W.C.Ob) (r : ℝ), f.c.ob (X.tag r) = (f.c.ob X).tag r := by
    intro X r
    have h1 := congrArg Arr.tgt (Map.StrictTag.enter (F := f.c) X r (Map.Total.all X))
    have ht1 : (X.enter r).tgt = X.tag r := (Tag.enter_on X r).tgt
    have ht2 : ((f.c.ob X).enter r).tgt = (f.c.ob X).tag r :=
      (Tag.enter_on (f.c.ob X) r).tgt
    rw [f.c.tgt_arr, ht1, ht2] at h1
    exact h1
  have hS : ∀ A B w, PacketRFExt.S q' A B w = f.c.ob (PacketRFExt.S q A B w) := by
    intro A B w
    show Table.S (PacketRFExt.rf q' A) B w = f.c.ob (Table.S (PacketRFExt.rf q A) B w)
    rw [hrf]
    rfl
  intro r hr
  cases r with
  | grid g =>
      exact (hgrid g).trans (hprice hr)
  | db d =>
      have hvalid : d.Valid ys := hr
      have hX : ∀ B w, W.η.ob (PacketRFExt.S q d.A B w) =
          PacketRFExt.gS q d.A B w := fun B w => rfl
      have hker : ∀ (B : Box) (u w : ℝ),
          (W.η.arr (Table.res (PacketRFExt.rf q d.A) B (B.box u) w)).ker ≤
            (W.η.ob (PacketRFExt.S q d.A B w)).full := by
        intro B u w
        have h1 := Arr.ker_le_full
          (W.η.arr (Table.res (PacketRFExt.rf q d.A) B (B.box u) w))
        have hisrf : (PacketRFExt.rf q d.A).IsRF P :=
          ((rack W P).range _).mp ⟨q.X d.A, rfl⟩
        have hsrc : (Table.res (PacketRFExt.rf q d.A) B (B.box u) w).src =
            PacketRFExt.S q d.A B w :=
          (hisrf.valid (.res B (B.box u) w)).src
        rwa [W.η.src_arr, hsrc] at h1
      have hσ : ∀ (x : DiagBound.Test (curveDyadic E)),
          PacketRFExt.packet q d.A d.v d.B d.w x.g x.y ≤
            (W.η.ob (PacketRFExt.S q d.A d.B d.w)).full := by
        intro x
        show q.cut d.A d.B d.w d.v x.g x.y ≤ _
        rw [hX]
        exact hbasic.le hvalid.valid hvalid.row d.B d.w x.g x.y
      have hjet_le : ∀ (g : curveDyadic E) (z : ℝ),
          CohExt.jet W E 0 d.c g z ≤ (W.η.ob (CohExt.unary W 0 d.c)).full := by
        intro g z
        have h1 := Arr.map_le_full
          (W.η.arr (((lit W).obj (Mold.unary d.c)).enter 0))
          ((lit W).map (Classical.epsilon
            (CohExt.CurveJet.JetSpec E d.c g (min d.c z)))).ker
        have htgt : (W.η.arr (((lit W).obj (Mold.unary d.c)).enter 0)).tgt =
            W.η.ob (CohExt.unary W 0 d.c) := by
          rw [W.η.tgt_arr]
          congr 1
          exact (Tag.enter_on ((lit W).obj (Mold.unary d.c)) 0).tgt
        rwa [htgt] at h1
      have hamb : dbAmbientH (PacketRFExt.rf q' d.A) d.B d.w d.c =
          f.g.ob (dbAmbientH (PacketRFExt.rf q d.A) d.B d.w d.c) := by
        show V.η.ob (Table.S (PacketRFExt.rf q' d.A) d.B d.w) *
            V.η.ob (CohExt.unary V 0 d.c) =
          f.g.ob (W.η.ob (Table.S (PacketRFExt.rf q d.A) d.B d.w) *
            W.η.ob (CohExt.unary W 0 d.c))
        rw [hmul_ob f.g, ← f.toMap.eta_ob, ← f.toMap.eta_ob, ← hS, ← hunary]
      have hker' : ∀ (B : Box) (u w : ℝ),
          (V.η.arr (Table.res (PacketRFExt.rf q' d.A) B (B.box u) w)).ker =
            f.g.cut (W.η.arr
              (Table.res (PacketRFExt.rf q d.A) B (B.box u) w)).ker := by
        intro B u w
        rw [hrf]
        show (V.η.arr ((f.c.table (PacketRFExt.rf q d.A)).arr (SlotE.res B (B.box u) w))).ker = f.g.cut (W.η.arr ((PacketRFExt.rf q d.A).arr (SlotE.res B (B.box u) w))).ker
        rw [Map.arr_table, f.toMap.eta_arr, ← pp_cut_ker]
        rfl
      have hpref : dbPrefH (PacketRFExt.rf q' d.A) d.B d.w d.c d.u =
          f.g.cut (dbPrefH (PacketRFExt.rf q d.A) d.B d.w d.c d.u) := by
        show (V.η.arr (Table.res (PacketRFExt.rf q' d.A) d.B (d.B.box d.u)
              d.w)).ker * (V.η.ob (CohExt.unary V 0 d.c)).full =
            f.g.cut ((W.η.arr (Table.res (PacketRFExt.rf q d.A) d.B
              (d.B.box d.u) d.w)).ker *
              (W.η.ob (CohExt.unary W 0 d.c)).full)
        rw [hker', hunary, f.toMap.eta_ob, ← hcut_full,
          ← hcut_mul f.g (hker d.B d.u d.w) le_rfl]
      have hrect : ∀ x : DiagBound.Test (curveDyadic E),
          dbRectH (PacketRFExt.rf q' d.A) (PacketRFExt.packet q' d.A d.v)
              d.B d.w d.c x.h x.g x.y x.z =
            f.g.cut (dbRectH (PacketRFExt.rf q d.A)
              (PacketRFExt.packet q d.A d.v) d.B d.w d.c x.h x.g x.y x.z) := by
        intro x
        show obCross (V.η.ob (Table.S (PacketRFExt.rf q' d.A) d.B d.w))
              (V.η.ob (CohExt.unary V 0 d.c))
              ((V.η.arr (Table.res (PacketRFExt.rf q' d.A) d.B
                (d.B.box x.h) d.w)).ker ⊔
                PacketRFExt.packet q' d.A d.v d.B d.w x.g x.y)
              (CohExt.jet V E 0 d.c x.g x.z) =
            f.g.cut (obCross (W.η.ob (Table.S (PacketRFExt.rf q d.A) d.B d.w))
              (W.η.ob (CohExt.unary W 0 d.c))
              ((W.η.arr (Table.res (PacketRFExt.rf q d.A) d.B
                (d.B.box x.h) d.w)).ker ⊔
                PacketRFExt.packet q d.A d.v d.B d.w x.g x.y)
              (CohExt.jet W E 0 d.c x.g x.z))
        have hσ' : PacketRFExt.packet q' d.A d.v d.B d.w x.g x.y =
            f.g.cut (PacketRFExt.packet q d.A d.v d.B d.w x.g x.y) :=
          hqcut d.A d.B d.w d.v x.g x.y
        show ((V.η.arr (Table.res (PacketRFExt.rf q' d.A) d.B
                (d.B.box x.h) d.w)).ker ⊔
              PacketRFExt.packet q' d.A d.v d.B d.w x.g x.y) *
            (V.η.ob (CohExt.unary V 0 d.c)).full ⊔
            (V.η.ob (Table.S (PacketRFExt.rf q' d.A) d.B d.w)).full *
              CohExt.jet V E 0 d.c x.g x.z =
          f.g.cut (((W.η.arr (Table.res (PacketRFExt.rf q d.A) d.B
                (d.B.box x.h) d.w)).ker ⊔
              PacketRFExt.packet q d.A d.v d.B d.w x.g x.y) *
            (W.η.ob (CohExt.unary W 0 d.c)).full ⊔
            (W.η.ob (Table.S (PacketRFExt.rf q d.A) d.B d.w)).full *
              CohExt.jet W E 0 d.c x.g x.z)
        rw [hker', hσ', ← hcut_sup, hunary, f.toMap.eta_ob,
          ← hcut_full, ← hcut_mul f.g
            (sup_le (hker d.B x.h d.w) (hσ x)) le_rfl, hjet,
          show Table.S (PacketRFExt.rf q' d.A) d.B d.w =
              f.c.ob (Table.S (PacketRFExt.rf q d.A) d.B d.w) from hS d.A d.B d.w,
          f.toMap.eta_ob, ← hcut_full,
          ← hcut_mul f.g le_rfl (hjet_le x.g x.z), ← hcut_sup]
      have hpref_le : dbPrefH (PacketRFExt.rf q d.A) d.B d.w d.c d.u ≤
          (dbAmbientH (PacketRFExt.rf q d.A) d.B d.w d.c).full := by
        show (W.η.arr (Table.res (PacketRFExt.rf q d.A) d.B (d.B.box d.u)
              d.w)).ker * (W.η.ob (CohExt.unary W 0 d.c)).full ≤
            (W.η.ob (Table.S (PacketRFExt.rf q d.A) d.B d.w) *
              W.η.ob (CohExt.unary W 0 d.c)).full
        rw [Rectangle.full_mul]
        exact hmul_le (hker d.B d.u d.w) le_rfl
      have hrect_le : ∀ x : DiagBound.Test (curveDyadic E),
          dbRectH (PacketRFExt.rf q d.A) (PacketRFExt.packet q d.A d.v)
              d.B d.w d.c x.h x.g x.y x.z ≤
            (dbAmbientH (PacketRFExt.rf q d.A) d.B d.w d.c).full := by
        intro x
        show ((W.η.arr (Table.res (PacketRFExt.rf q d.A) d.B
                (d.B.box x.h) d.w)).ker ⊔
              PacketRFExt.packet q d.A d.v d.B d.w x.g x.y) *
            (W.η.ob (CohExt.unary W 0 d.c)).full ⊔
            (W.η.ob (Table.S (PacketRFExt.rf q d.A) d.B d.w)).full *
              CohExt.jet W E 0 d.c x.g x.z ≤
          (W.η.ob (Table.S (PacketRFExt.rf q d.A) d.B d.w) *
            W.η.ob (CohExt.unary W 0 d.c)).full
        rw [Rectangle.full_mul]
        apply sup_le
        · exact hmul_le
            (sup_le (hker d.B x.h d.w) (hσ x)) le_rfl
        · exact hmul_le le_rfl (hjet_le x.g x.z)
      have hfmeet_le : ∀ (s : Finset (DiagBound.Test (curveDyadic E))),
          fmeet (dbPrefH (PacketRFExt.rf q d.A) d.B d.w d.c d.u) s
              (fun x => dbRectH (PacketRFExt.rf q d.A)
                (PacketRFExt.packet q d.A d.v) d.B d.w d.c x.h x.g x.y x.z) ≤
            (dbAmbientH (PacketRFExt.rf q d.A) d.B d.w d.c).full := by
        intro s
        classical
        induction s using Finset.induction with
        | empty =>
            show dbPrefH (PacketRFExt.rf q d.A) d.B d.w d.c d.u ≤ _
            exact hpref_le
        | insert a s ha ih =>
            rw [fmeet, Finset.fold_insert ha]
            exact inf_le_right.trans ih
      have hdbcut : PacketRFExt.dbCut q' d = f.g.cut (PacketRFExt.dbCut q d) := by
        show fmeet (dbPrefH (PacketRFExt.rf q' d.A) d.B d.w d.c d.u) d.tests
              (fun x => dbRectH (PacketRFExt.rf q' d.A)
                (PacketRFExt.packet q' d.A d.v) d.B d.w d.c x.h x.g x.y x.z) =
            f.g.cut (fmeet (dbPrefH (PacketRFExt.rf q d.A) d.B d.w d.c d.u)
              d.tests (fun x => dbRectH (PacketRFExt.rf q d.A)
                (PacketRFExt.packet q d.A d.v) d.B d.w d.c x.h x.g x.y x.z))
        rw [hpref]
        have hgen : ∀ s : Finset (DiagBound.Test (curveDyadic E)),
            fmeet (f.g.cut (dbPrefH (PacketRFExt.rf q d.A) d.B d.w d.c d.u)) s
                (fun x => dbRectH (PacketRFExt.rf q' d.A)
                  (PacketRFExt.packet q' d.A d.v) d.B d.w d.c x.h x.g x.y x.z) =
              f.g.cut (fmeet (dbPrefH (PacketRFExt.rf q d.A) d.B d.w d.c d.u) s
                (fun x => dbRectH (PacketRFExt.rf q d.A)
                  (PacketRFExt.packet q d.A d.v) d.B d.w d.c x.h x.g x.y x.z)) := by
          intro s
          classical
          induction s using Finset.induction with
          | empty => rfl
          | insert a s ha ih =>
              have e1 : fmeet (f.g.cut (dbPrefH (PacketRFExt.rf q d.A) d.B d.w
                    d.c d.u)) (insert a s)
                  (fun x => dbRectH (PacketRFExt.rf q' d.A)
                    (PacketRFExt.packet q' d.A d.v) d.B d.w d.c x.h x.g x.y
                    x.z) =
                  dbRectH (PacketRFExt.rf q' d.A)
                    (PacketRFExt.packet q' d.A d.v) d.B d.w d.c a.h a.g a.y
                    a.z ⊓
                  fmeet (f.g.cut (dbPrefH (PacketRFExt.rf q d.A) d.B d.w
                    d.c d.u)) s
                  (fun x => dbRectH (PacketRFExt.rf q' d.A)
                    (PacketRFExt.packet q' d.A d.v) d.B d.w d.c x.h x.g x.y
                    x.z) := by
                rw [fmeet, Finset.fold_insert ha]
                rfl
              have e2 : fmeet (dbPrefH (PacketRFExt.rf q d.A) d.B d.w d.c d.u)
                    (insert a s)
                  (fun x => dbRectH (PacketRFExt.rf q d.A)
                    (PacketRFExt.packet q d.A d.v) d.B d.w d.c x.h x.g x.y
                    x.z) =
                  dbRectH (PacketRFExt.rf q d.A)
                    (PacketRFExt.packet q d.A d.v) d.B d.w d.c a.h a.g a.y
                    a.z ⊓
                  fmeet (dbPrefH (PacketRFExt.rf q d.A) d.B d.w d.c d.u) s
                  (fun x => dbRectH (PacketRFExt.rf q d.A)
                    (PacketRFExt.packet q d.A d.v) d.B d.w d.c x.h x.g x.y
                    x.z) := by
                rw [fmeet, Finset.fold_insert ha]
                rfl
              rw [e1, hrect a, ih, e2, hcut_inf (hrect_le a) (hfmeet_le s)]
        exact hgen d.tests
      have hdb : PacketRFExt.dbPrice q' d = PacketRFExt.dbPrice q d := by
        show len (dbAmbientH (PacketRFExt.rf q' d.A) d.B d.w d.c).full -
              len (PacketRFExt.dbCut q' d) =
            len (dbAmbientH (PacketRFExt.rf q d.A) d.B d.w d.c).full -
              len (PacketRFExt.dbCut q d)
        rw [hamb, ← hcut_full, hlen_cut le_rfl, hdbcut,
          hlen_cut (X := dbAmbientH (PacketRFExt.rf q d.A) d.B d.w d.c) (U := PacketRFExt.dbCut q d) (hfmeet_le d.tests)]
      show PacketRFExt.dbPrice q' d ≤ c * d.target ys
      rw [hdb]
      exact hprice hr
