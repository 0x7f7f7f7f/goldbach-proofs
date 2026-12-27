import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.W28ActionsCompatTransport

open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.RadcomC06Faithful
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.RadcomMegaC07C08.CohExt

theorem Conjectures.Bsd.W28ActionsTransport : (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} [T.CoreBridge] {h : Conjectures.Bsd.SeedEcTower.Color} {W V : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC07C08.Coords W] [Conjectures.Bsd.RadcomMegaC07C08.Coords V] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [Conjectures.Bsd.RadcomC06Faithful.RRegular V P] {ys : Finset ℕ} (f : W.Strong V) [f.toMap.Here] [Conjectures.Bsd.RadcomMegaC07C08.MapCoords f.toMap] (v : Conjectures.Bsd.RadcomMegaC07C08.VMark T h W P), v.Actions ys → ((∀ A, Conjectures.Bsd.RadcomMegaC07C08.hmatDP A ys → ∀ i, i ∈ ys → ∀ B w g b, v.yKer B w i g b A ≤ (((v.vertical B w).push W.η).obj A).full) ∧ (∀ A, Conjectures.Bsd.RadcomMegaC07C08.hmatDP A ys → ∀ i, i ∈ ys → ∀ r : ℚ, 0 < r → ∀ B w g b, v.yKer B w i g b (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i}) ≤ (((v.vertical B w).push W.η).obj (A + r • Conjectures.Bsd.SeedEcTower.HMat.diagId {i})).full)) → ∃ Φ : (Conjectures.Bsd.RadcomC06Faithful.R W P).Map (Conjectures.Bsd.RadcomC06Faithful.R V P), ∃ v' : Conjectures.Bsd.RadcomMegaC07C08.VMark T h V P, (∀ X, Conjectures.Bsd.RadcomC06Faithful.rf V (Φ.ob X) = f.c.table (Conjectures.Bsd.RadcomC06Faithful.rf W X)) ∧ (∀ (g : (Conjectures.Bsd.RadcomC06Faithful.R W P).Arr) (i : Conjectures.Bsd.SeedC04.SlotV), (Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict V P i).arr (Φ.arr g) = f.c.arr ((Conjectures.Bsd.RadcomMegaC07C08.CohExt.rVertexStrict W P i).arr g)) ∧ v'.V = v.V.push Φ ∧ (∀ A, v'.q.X A = Φ.ob (v.q.X A)) ∧ (∀ p A, v'.q.d p A = Φ.arr (v.q.d p A)) ∧ (∀ A B w x g b, v'.q.cut A B w x g b = f.g.cut (v.q.cut A B w x g b)) ∧ v'.Actions ys) := by
  intro T _ h W V _ _ P _ _ ys f _ _ v hv hcut
  obtain ⟨Φ, v', hrf, hvert, hV, hqX, hqd, hqcut, hCompat, hsupp, hdom, hlin⟩ :=
    Conjectures.Bsd.W28ActionsCompatTransport (P := P) f v hv hcut
  have hobplus : ∀ {C D : Sheet} (F : C.Map D) [F.Total] [F.StrictAdd] (X Y : C.Ob),
      F.ob (X.plus Y) = (F.ob X).plus (F.ob Y) := by
    intro C D F _ _ X Y
    have h := congrArg Arr.src
      (Map.StrictAdd.fst (F := F) X Y (Map.Total.all X) (Map.Total.all Y))
    simpa [F.src_arr, Ob.src_fst] using h
  have harrzero : ∀ {C D : Sheet} (F : C.Map D) [F.Total] (X Y : C.Ob),
      F.arr (X.zero Y) = (F.ob X).zero (F.ob Y) := by
    intro C D F _ X Y
    apply Arr.extA
    · rw [F.src_arr, Ob.src_zero, Ob.src_zero]
    · rw [F.tgt_arr, Ob.tgt_zero, Ob.tgt_zero]
    · intro x
      have h := F.arr_add' (X.zero Y) (X.zero Y) ⟨rfl, rfl⟩
        (Map.Total.all _) (Map.Total.all _)
      rw [Arr.add_zero_arr] at h
      have hx := congrArg (fun h : D.Arr => h x) h
      rw [Arr.add_apply ⟨rfl, rfl⟩] at hx
      have h0 : F.arr (X.zero Y) x = 0 := add_eq_left.mp hx.symm
      rw [h0]
      rfl
  have hneg : ∀ {C D : Sheet} (F : C.Map D) [F.Total] (a : C.Arr),
      F.arr (-a) = -F.arr a := by
    intro C D F _ a
    have h1 : F.arr a + F.arr (-a) = F.arr a + (-F.arr a) := by
      rw [← F.arr_add' a (-a) ⟨rfl, rfl⟩ (Map.Total.all _) (Map.Total.all _),
        Arr.add_neg_arr, harrzero F a.src a.tgt, Arr.add_neg_arr, F.src_arr, F.tgt_arr]
    apply Arr.extA
    · rw [F.src_arr, Arr.src_neg, Arr.src_neg, F.src_arr]
    · rw [F.tgt_arr, Arr.tgt_neg, Arr.tgt_neg, F.tgt_arr]
    · intro x
      have hx := congrArg (fun h : D.Arr => h x) h1
      rw [Arr.add_apply (f := F.arr a) (g := F.arr (-a))
          (show (F.arr a).Par (F.arr (-a)) from
            ⟨by rw [F.src_arr, F.src_arr, Arr.src_neg],
             by rw [F.tgt_arr, F.tgt_arr, Arr.tgt_neg]⟩) x,
        Arr.add_apply (f := F.arr a) (g := -F.arr a) ⟨rfl, rfl⟩ x] at hx
      exact add_left_cancel hx
  have hpair : ∀ {C D : Sheet} (F : C.Map D) [F.Total] [F.StrictAdd] {a b : C.Arr},
      a.src = b.src → F.arr (Arr.pair a b) = Arr.pair (F.arr a) (F.arr b) := by
    intro C D F _ _ a b hsrc
    have hsndcomp : (a.tgt.snd b.tgt).comp (Arr.pair a b) = b := by
      apply Arr.extA
      · rw [Arr.src_comp, Arr.src_pair]
        exact hsrc
      · rw [Arr.tgt_comp, Ob.tgt_snd]
      · intro x
        rw [Arr.comp_apply, Arr.pair_apply hsrc, Ob.snd_zip,
          Ob.id_apply (b.apply_mem x)]
    apply Arr.extA
    · simp only [F.src_arr, Arr.src_pair]
    · simp only [F.tgt_arr, Arr.tgt_pair, hobplus]
    · intro x
      have hfst : (F.ob a.tgt).fst (F.ob b.tgt) ((F.arr (Arr.pair a b)) x) =
          F.arr a x := by
        have h2 : (F.arr (a.tgt.fst b.tgt)).comp (F.arr (Arr.pair a b)) =
            F.arr a := by
          rw [← F.arr_comp' _ _ rfl (Map.Total.all _) (Map.Total.all _)
            (Map.Total.all _), Arr.fst_comp_pair]
        have h3 := congrArg (fun h : D.Arr => h x) h2
        rwa [Arr.comp_apply,
          Map.StrictAdd.fst (F := F) a.tgt b.tgt (Map.Total.all _)
            (Map.Total.all _)] at h3
      have hsnd : (F.ob a.tgt).snd (F.ob b.tgt) ((F.arr (Arr.pair a b)) x) =
          F.arr b x := by
        have h2 : (F.arr (a.tgt.snd b.tgt)).comp (F.arr (Arr.pair a b)) =
            F.arr b := by
          rw [← F.arr_comp' _ _ rfl (Map.Total.all _) (Map.Total.all _)
            (Map.Total.all _), hsndcomp]
        have h3 := congrArg (fun h : D.Arr => h x) h2
        rwa [Arr.comp_apply,
          Map.StrictAdd.snd (F := F) a.tgt b.tgt (Map.Total.all _)
            (Map.Total.all _)] at h3
      have hmem : (F.arr (Arr.pair a b)) x ∈
          ((F.ob a.tgt).plus (F.ob b.tgt)).full := by
        have h := (F.arr (Arr.pair a b)).apply_mem x
        rwa [F.tgt_arr, Arr.tgt_pair, hobplus] at h
      calc (F.arr (Arr.pair a b)) x =
            (F.ob a.tgt).zip (F.ob b.tgt)
              ((F.ob a.tgt).fst (F.ob b.tgt) ((F.arr (Arr.pair a b)) x))
              ((F.ob a.tgt).snd (F.ob b.tgt) ((F.arr (Arr.pair a b)) x)) :=
          (Ob.unzip _ hmem).symm
        _ = (F.ob a.tgt).zip (F.ob b.tgt) (F.arr a x) (F.arr b x) := by
          rw [hfst, hsnd]
        _ = Arr.pair (F.arr a) (F.arr b) x := by
          rw [Arr.pair_apply (by rw [F.src_arr, F.src_arr, hsrc]),
            F.tgt_arr, F.tgt_arr]
  have hinl_eq : ∀ {C : Sheet} (X Y : C.Ob),
      Arr.pair X.id (X.zero Y) = X.inl Y := by
    intro C X Y
    apply Arr.extA
    · rw [Arr.src_pair, Ob.src_id, Ob.src_inl]
    · rw [Arr.tgt_pair, Ob.tgt_id, Ob.tgt_zero, Ob.tgt_inl]
    · intro x
      rw [Arr.pair_apply (f := X.id) (g := X.zero Y) rfl, Ob.zero_apply, Ob.zip_zero_right,
        Ob.tgt_id, Ob.tgt_zero, Arr.apply_id (Ob.src_inl X Y)]
  have hinr_eq : ∀ {C : Sheet} (X Y : C.Ob),
      Arr.pair (Y.zero X) Y.id = X.inr Y := by
    intro C X Y
    apply Arr.extA
    · rw [Arr.src_pair, Ob.src_zero, Ob.src_inr]
    · rw [Arr.tgt_pair, Ob.tgt_zero, Ob.tgt_id, Ob.tgt_inr]
    · intro x
      rw [Arr.pair_apply (f := Y.zero X) (g := Y.id) rfl, Ob.zero_apply, Ob.zip_zero_left,
        Ob.tgt_zero, Ob.tgt_id, Arr.apply_id (Ob.src_inr X Y)]
  have harrinl : ∀ {C D : Sheet} (F : C.Map D) [F.Total] [F.StrictAdd]
      (X Y : C.Ob), F.arr (X.inl Y) = (F.ob X).inl (F.ob Y) := by
    intro C D F _ _ X Y
    rw [← hinl_eq, hpair F (a := X.id) (b := X.zero Y) rfl, F.arr_id' X (Map.Total.all X),
      harrzero F X Y, hinl_eq]
  have harrinr : ∀ {C D : Sheet} (F : C.Map D) [F.Total] [F.StrictAdd]
      (X Y : C.Ob), F.arr (X.inr Y) = (F.ob X).inr (F.ob Y) := by
    intro C D F _ _ X Y
    rw [← hinr_eq, hpair F (a := Y.zero X) (b := Y.id) rfl, harrzero F Y X,
      F.arr_id' Y (Map.Total.all Y), hinr_eq]
  have hcop_inl : ∀ {C : Sheet} {a b : C.Arr}, a.tgt = b.tgt → ∀ x : C.El,
      Arr.copair a b (a.src.inl b.src x) = a x := by
    intro C a b htgt x
    show (a.comp (a.src.fst b.src) + b.comp (a.src.snd b.src))
        (a.src.inl b.src x) = a x
    rw [Arr.add_apply (f := a.comp (a.src.fst b.src))
        (g := b.comp (a.src.snd b.src)) ⟨rfl, htgt⟩ _, Arr.comp_apply,
      Arr.comp_apply, Ob.fst_inl_apply, Ob.snd_inl_apply, Arr.apply_id rfl,
      map_zero, add_zero]
  have hcop_inr : ∀ {C : Sheet} {a b : C.Arr}, a.tgt = b.tgt → ∀ x : C.El,
      Arr.copair a b (a.src.inr b.src x) = b x := by
    intro C a b htgt x
    show (a.comp (a.src.fst b.src) + b.comp (a.src.snd b.src))
        (a.src.inr b.src x) = b x
    rw [Arr.add_apply (f := a.comp (a.src.fst b.src))
        (g := b.comp (a.src.snd b.src)) ⟨rfl, htgt⟩ _, Arr.comp_apply,
      Arr.comp_apply, Ob.fst_inr_apply, Ob.snd_inr_apply, map_zero,
      Arr.apply_id rfl, zero_add]
  have hcopcomp_inl : ∀ {C : Sheet} {a b : C.Arr}, a.tgt = b.tgt →
      (Arr.copair a b).comp (a.src.inl b.src) = a := by
    intro C a b htgt
    apply Arr.extA
    · rw [Arr.src_comp, Ob.src_inl]
    · rfl
    · intro x
      rw [Arr.comp_apply]
      exact hcop_inl htgt x
  have hcopcomp_inr : ∀ {C : Sheet} {a b : C.Arr}, a.tgt = b.tgt →
      (Arr.copair a b).comp (a.src.inr b.src) = b := by
    intro C a b htgt
    apply Arr.extA
    · rw [Arr.src_comp, Ob.src_inr]
    · rw [Arr.tgt_comp]
      exact htgt
    · intro x
      rw [Arr.comp_apply]
      exact hcop_inr htgt x
  have hadd : ∀ {C : Sheet} (h : C.Arr) (x y : C.El),
      h (x + y) = h x + h y :=
    fun h x y => map_add h.run x y
  have hcopair : ∀ {C D : Sheet} (F : C.Map D) [F.Total] [F.StrictAdd]
      {a b : C.Arr}, a.tgt = b.tgt →
      F.arr (Arr.copair a b) = Arr.copair (F.arr a) (F.arr b) := by
    intro C D F _ _ a b htgt
    have hsrc : (F.arr (Arr.copair a b)).src =
        (Arr.copair (F.arr a) (F.arr b)).src := by
      rw [F.src_arr]
      show F.ob (a.src.plus b.src) = (F.arr a).src.plus (F.arr b).src
      rw [hobplus, F.src_arr, F.src_arr]
    have htgt' : (F.arr (Arr.copair a b)).tgt =
        (Arr.copair (F.arr a) (F.arr b)).tgt := by
      rw [F.tgt_arr]
      show F.ob a.tgt = (F.arr a).tgt
      rw [F.tgt_arr]
    apply Arr.ext_mem ⟨hsrc, htgt'⟩
    intro z hz
    have hz' : z ∈ ((F.ob a.src).plus (F.ob b.src)).full := by
      have h := hz
      rwa [F.src_arr, show (Arr.copair a b).src = a.src.plus b.src from rfl,
        hobplus] at h
    set w1 := (F.ob a.src).fst (F.ob b.src) z with hw1
    set w2 := (F.ob a.src).snd (F.ob b.src) z with hw2
    have hdecomp : z = (F.ob a.src).inl (F.ob b.src) w1 +
        (F.ob a.src).inr (F.ob b.src) w2 := by
      rw [← Ob.unzip z hz', Ob.zip]
    have key_inl : ∀ w : D.El,
        F.arr (Arr.copair a b) ((F.ob a.src).inl (F.ob b.src) w) =
          F.arr a w := by
      intro w
      rw [← harrinl F a.src b.src, ← Arr.comp_apply,
        ← F.arr_comp' _ _ rfl (Map.Total.all _) (Map.Total.all _)
          (Map.Total.all _), hcopcomp_inl htgt]
    have key_inr : ∀ w : D.El,
        F.arr (Arr.copair a b) ((F.ob a.src).inr (F.ob b.src) w) =
          F.arr b w := by
      intro w
      rw [← harrinr F a.src b.src, ← Arr.comp_apply,
        ← F.arr_comp' _ _ rfl (Map.Total.all _) (Map.Total.all _)
          (Map.Total.all _), hcopcomp_inr htgt]
    calc F.arr (Arr.copair a b) z =
          F.arr (Arr.copair a b)
            ((F.ob a.src).inl (F.ob b.src) w1 +
              (F.ob a.src).inr (F.ob b.src) w2) := by rw [hdecomp]
      _ = F.arr a w1 + F.arr b w2 := by
        rw [hadd, key_inl, key_inr]
      _ = Arr.copair (F.arr a) (F.arr b) z := by
        rw [hdecomp, hadd]
        congr 1
        · have h := hcop_inl (a := F.arr a) (b := F.arr b)
            (by rw [F.tgt_arr, F.tgt_arr, htgt]) w1
          rw [F.src_arr, F.src_arr] at h
          exact h.symm
        · have h := hcop_inr (a := F.arr a) (b := F.arr b)
            (by rw [F.tgt_arr, F.tgt_arr, htgt]) w2
          rw [F.src_arr, F.src_arr] at h
          exact h.symm
  have hfcadd : f.c.StrictAdd := by infer_instance
  haveI : f.c.StrictAdd := hfcadd
  have hlen : ∀ {X : (R V P).Ob} {U U' : (R V P).Cut}, U ≤ X.full → U' ≤ X.full →
      Map.PP.cut (F := rVertexStrict V P (.tape 1)) U =
        Map.PP.cut (F := rVertexStrict V P (.tape 1)) U' →
      (rpack V P).length.toCharge.eval U =
        (rpack V P).length.toCharge.eval U' := by
    intro X U U' hU hU' hcut
    have key : ∀ U : (R V P).Cut, U ≤ X.full →
        (rVertexStrict V P (.tape 1)).ob (X.sub U) =
          ((rVertexStrict V P (.tape 1)).ob X).sub
            (Map.PP.cut (F := rVertexStrict V P (.tape 1)) U) := by
      intro U hU
      have hincl := @Map.StrictSub.incl _ _ _ _ _ _
        ((rack V P).sub (.tape 1)) X U
        (@Map.Total.all _ _ _ ((rack V P).total (.tape 1)) X)
        (@Map.Total.all _ _ _ ((rack V P).total (.tape 1)) (X.sub U)) hU
      have h := congrArg Arr.src hincl
      rwa [((rack V P).pt (.tape 1)).src_arr, Ob.src_incl, Ob.src_incl] at h
    letI : (R V P).Length := (rpack V P).length
    have h1 : (rpack V P).length.toCharge.eval U =
        @Sheet.Ob.rk (R V P) (rpack V P).length (X.sub U) :=
      (Ob.rk_sub X U hU).symm
    have h2 : (rpack V P).length.toCharge.eval U' =
        @Sheet.Ob.rk (R V P) (rpack V P).length (X.sub U') :=
      (Ob.rk_sub X U' hU').symm
    have hr1 : @Sheet.Ob.rk (R V P) (rpack V P).length (X.sub U) =
        ((rack V P).table (X.sub U)).ρ := (rpack V P).rho _
    have hr2 : @Sheet.Ob.rk (R V P) (rpack V P).length (X.sub U') =
        ((rack V P).table (X.sub U')).ρ := (rpack V P).rho _
    rw [h1, h2, hr1, hr2]
    show V.r ((rVertexStrict V P (.tape 1)).ob (X.sub U)) =
      V.r ((rVertexStrict V P (.tape 1)).ob (X.sub U'))
    rw [key U hU, key U' hU', hcut]
  refine ⟨Φ, v', hrf, hvert, hV, hqX, hqd, hqcut,
    { toCompat := hCompat, pd := ?_, pd_supp := hsupp, pd_dom := hdom,
      pd_linear := hlin }⟩
  intro u d s t hu hdOn hdStep hpen
  have hu' : u ∈ v.V.dom := by
    rw [hV] at hu
    exact hu
  have hdOn' : d.On v.V.supp := by
    rw [hsupp] at hdOn
    rwa [hv.pd_supp]
  obtain ⟨hmono, hexact, hepi⟩ := hv.pd hu' hdOn' hdStep hpen
  set a := v.V.map u (u + d) s with ha
  set b := v.V.map u (u + d) t with hb
  set c := v.V.map (u + d) (u + d + d) t with hc
  set e := v.V.map (u + d) (u + d + d) s with he
  have hcol : v'.V.col u d s t = Arr.pair (Φ.arr a) (Φ.arr b) := by
    rw [hV]
    rfl
  have hrow : v'.V.row u d s t = Arr.copair (-Φ.arr c) (Φ.arr e) := by
    rw [hV]
    rfl
  have hsrcab : a.src = b.src := by
    rw [ha, hb, TowerUnified.Pen.src_map, TowerUnified.Pen.src_map]
  have htgtce : (-c).tgt = e.tgt := by
    rw [Arr.tgt_neg, hc, he, TowerUnified.Pen.tgt_map,
      TowerUnified.Pen.tgt_map]
  have hvertexcol : ∀ i : SlotV, (rVertexStrict V P i).arr (v'.V.col u d s t) =
      f.c.arr ((rVertexStrict W P i).arr (v.V.col u d s t)) := by
    intro i
    haveI : (rVertexStrict V P i).StrictAdd := (rack V P).add i
    haveI : (rVertexStrict W P i).StrictAdd := (rack W P).add i
    have h1 : (rVertexStrict V P i).arr (v'.V.col u d s t) =
        Arr.pair (f.c.arr ((rVertexStrict W P i).arr a))
          (f.c.arr ((rVertexStrict W P i).arr b)) := by
      rw [hcol, hpair (rVertexStrict V P i) (by rw [Φ.src_arr, Φ.src_arr, hsrcab]),
        hvert, hvert]
    rw [h1, ← hpair f.c (by rw [(rVertexStrict W P i).src_arr,
        (rVertexStrict W P i).src_arr, hsrcab]),
      ← hpair (rVertexStrict W P i) hsrcab]
    rfl
  have hvertexrow : ∀ i : SlotV, (rVertexStrict V P i).arr (v'.V.row u d s t) =
      f.c.arr ((rVertexStrict W P i).arr (v.V.row u d s t)) := by
    intro i
    haveI : (rVertexStrict V P i).StrictAdd := (rack V P).add i
    haveI : (rVertexStrict W P i).StrictAdd := (rack W P).add i
    have h1 : (rVertexStrict V P i).arr (v'.V.row u d s t) =
        Arr.copair (f.c.arr ((rVertexStrict W P i).arr (-c)))
          (f.c.arr ((rVertexStrict W P i).arr e)) := by
      rw [hrow, hcopair (rVertexStrict V P i)
        (by rw [Arr.tgt_neg, Φ.tgt_arr, Φ.tgt_arr, hc, he,
          TowerUnified.Pen.tgt_map, TowerUnified.Pen.tgt_map]),
        hneg, hvert, hvert, ← hneg, ← hneg]
    rw [h1, ← hcopair f.c (by rw [(rVertexStrict W P i).tgt_arr,
        (rVertexStrict W P i).tgt_arr, Arr.tgt_neg, hc, he,
        TowerUnified.Pen.tgt_map, TowerUnified.Pen.tgt_map]),
      ← hcopair (rVertexStrict W P i) htgtce]
    rfl
  have hcutker : Map.PP.cut (F := rVertexStrict V P (.tape 1))
      (v'.V.col u d s t).ker = ⊥ := by
    rw [pp_cut_ker, hvertexcol, ← pp_cut_ker, ← pp_cut_ker,
      show (v.V.col u d s t).ker = ⊥ from hmono, pp_cut_bot, pp_cut_bot]
  have hcuteq : Map.PP.cut (F := rVertexStrict V P (.tape 1))
        (v'.V.col u d s t).im =
      Map.PP.cut (F := rVertexStrict V P (.tape 1)) (v'.V.row u d s t).ker := by
    rw [pp_cut_im, hvertexcol, ← pp_cut_im, ← pp_cut_im, hexact.eq,
      pp_cut_ker (rVertexStrict V P (.tape 1)) (v'.V.row u d s t), hvertexrow,
      ← pp_cut_ker, ← pp_cut_ker]
  have hcutim : Map.PP.cut (F := rVertexStrict V P (.tape 1))
        (v'.V.row u d s t).im =
      Map.PP.cut (F := rVertexStrict V P (.tape 1))
        (v'.V.row u d s t).tgt.full := by
    have htgt : (rVertexStrict V P (.tape 1)).ob (v'.V.row u d s t).tgt =
        f.c.ob ((rVertexStrict W P (.tape 1)).ob (v.V.row u d s t).tgt) := by
      have h := congrArg Arr.tgt (hvertexrow (.tape 1))
      rwa [(rVertexStrict V P (.tape 1)).tgt_arr, f.c.tgt_arr,
        (rVertexStrict W P (.tape 1)).tgt_arr] at h
    rw [pp_cut_im, hvertexrow, ← pp_cut_im, ← pp_cut_im,
      show (v.V.row u d s t).im = (v.V.row u d s t).tgt.full from hepi,
      pp_cut_full, pp_cut_full, pp_cut_full, htgt]
  have hmid : (v'.V.col u d s t).tgt = (v'.V.row u d s t).src := by
    rw [hcol, hrow]
    show (Φ.arr a).tgt.plus (Φ.arr b).tgt =
      (-Φ.arr c).src.plus (Φ.arr e).src
    rw [Φ.tgt_arr, Φ.tgt_arr, Arr.src_neg, Φ.src_arr, Φ.src_arr, ha, hb, hc, he,
      TowerUnified.Pen.tgt_map, TowerUnified.Pen.tgt_map,
      TowerUnified.Pen.src_map, TowerUnified.Pen.src_map]
  have himle : (v'.V.col u d s t).im ≤ (v'.V.row u d s t).ker := by
    have hcomp : (v'.V.row u d s t).comp (v'.V.col u d s t) =
        (v'.V.col u d s t).src.zero (v'.V.row u d s t).tgt := by
      apply (rack V P).faithful
      · rw [Arr.src_comp, Ob.src_zero]
      · rw [Arr.tgt_comp, Ob.tgt_zero]
      · intro i
        haveI : (rVertexStrict V P i).Total := (rack V P).total i
        haveI : (rVertexStrict W P i).Total := (rack W P).total i
        have hsrcob : (rVertexStrict V P i).ob (v'.V.col u d s t).src =
            f.c.ob ((rVertexStrict W P i).ob (v.V.col u d s t).src) := by
          have h := congrArg Arr.src (hvertexcol i)
          rwa [(rVertexStrict V P i).src_arr, f.c.src_arr,
            (rVertexStrict W P i).src_arr] at h
        have htgtob : (rVertexStrict V P i).ob (v'.V.row u d s t).tgt =
            f.c.ob ((rVertexStrict W P i).ob (v.V.row u d s t).tgt) := by
          have h := congrArg Arr.tgt (hvertexrow i)
          rwa [(rVertexStrict V P i).tgt_arr, f.c.tgt_arr,
            (rVertexStrict W P i).tgt_arr] at h
        calc (rVertexStrict V P i).arr
              ((v'.V.row u d s t).comp (v'.V.col u d s t)) =
            ((rVertexStrict V P i).arr (v'.V.row u d s t)).comp
              ((rVertexStrict V P i).arr (v'.V.col u d s t)) :=
            (rVertexStrict V P i).arr_comp' _ _ hmid (Map.Total.all _)
              (Map.Total.all _) (Map.Total.all _)
          _ = (f.c.arr ((rVertexStrict W P i).arr (v.V.row u d s t))).comp
              (f.c.arr ((rVertexStrict W P i).arr (v.V.col u d s t))) := by
            rw [hvertexrow i, hvertexcol i]
          _ = f.c.arr (((rVertexStrict W P i).arr (v.V.row u d s t)).comp
              ((rVertexStrict W P i).arr (v.V.col u d s t))) :=
            (f.c.arr_comp' _ _
              (by rw [(rVertexStrict W P i).tgt_arr,
                (rVertexStrict W P i).src_arr, hexact.mid])
              (Map.Total.all _) (Map.Total.all _) (Map.Total.all _)).symm
          _ = f.c.arr ((rVertexStrict W P i).arr
              ((v.V.row u d s t).comp (v.V.col u d s t))) := by
            rw [(rVertexStrict W P i).arr_comp' _ _ hexact.mid
              (Map.Total.all _) (Map.Total.all _) (Map.Total.all _)]
          _ = f.c.arr ((rVertexStrict W P i).arr
              ((v.V.col u d s t).src.zero (v.V.row u d s t).tgt)) := by
            rw [Arr.Exact.comp hexact]
          _ = (rVertexStrict V P i).arr
              ((v'.V.col u d s t).src.zero (v'.V.row u d s t).tgt) := by
            rw [harrzero (rVertexStrict W P i), harrzero f.c,
              harrzero (rVertexStrict V P i), hsrcob, htgtob]
    exact (Arr.comp_eq_zero_iff hmid).mp hcomp
  letI : (R V P).Length := (rpack V P).length
  letI : (R V P).Ranked := (rpack V P).ranked
  refine ⟨?_, ⟨hmid, ?_⟩, ?_⟩
  · by_contra hne
    have hlt : (⊥ : (R V P).Cut) < (v'.V.col u d s t).ker :=
      lt_of_le_of_ne bot_le (Ne.symm hne)
    have hlen' := hlen (X := (v'.V.col u d s t).src)
      (v'.V.col u d s t).ker_le_full bot_le
      (by rw [hcutker, pp_cut_bot])
    exact (Sheet.Ranked.strict hlt).ne hlen'.symm
  · apply le_antisymm himle
    by_contra hne
    have hlt : (v'.V.col u d s t).im < (v'.V.row u d s t).ker :=
      lt_of_le_of_ne himle (fun heq => hne heq.ge)
    have hlen' := hlen (X := (v'.V.col u d s t).tgt)
      (v'.V.col u d s t).im_le_full
      (by rw [hmid]; exact (v'.V.row u d s t).ker_le_full) hcuteq
    exact (Sheet.Ranked.strict hlt).ne hlen'
  · by_contra hne
    have hlt : (v'.V.row u d s t).im < (v'.V.row u d s t).tgt.full :=
      lt_of_le_of_ne (v'.V.row u d s t).im_le_full hne
    have hlen' := hlen (X := (v'.V.row u d s t).tgt)
      (v'.V.row u d s t).im_le_full le_rfl hcutim
    exact (Sheet.Ranked.strict hlt).ne hlen'
