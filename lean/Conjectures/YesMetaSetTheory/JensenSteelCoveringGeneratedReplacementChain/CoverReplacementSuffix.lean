import Conjectures.YesMetaSetTheory.JensenSteelCoveringReplacementReverseFactor.CoverReplacementReverse
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.SetTheory.InnerModel.Recursion.LocalExtend
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Tuple

/-! # 替换链终点入腿的内部后缀

下标沿原替换链从初始原型下降到终止原型。超幂入腿从终点向下标较小处延伸。
在每个已构造的位置保存上下入腿及其共同复合图。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate Js_replacement_leg_d / js_replacement_leg_m
    (ω c₀ d₀ X₀ Y₀ χ₀ N i s) in M using Z, Z.1, (ZF.modelsKP Z), (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∃ p c d χ X R Y S f g h,
    rd_entry0_sat_l(i, p, N) ∧ rd_triple0_sat_l(p, c, d, χ) ∧
    Smem_d(c, X, R) ∧ Smem_d(d, Y, S) ∧ rd_triple0_sat_l(s, f, g, h) ∧
    smap_sat_l(ω, c₀, c, X₀, X, f) ∧ smap_sat_l(ω, d₀, d, Y₀, Y, g) ∧
    smap_sat_l(ω, c₀, d, X₀, Y, h) ∧ it_comp_sat_l(f, χ, h) ∧ it_comp_sat_l(χ₀, g, h)⟫

variable (ext : Extensional M) in
set_predicate Js_replacement_link_d / js_replacement_link_m (J J' i s t) in M using ext :=
  ⟪∃ f g h f' g' h', rd_triple0_sat_l(s, f, g, h) ∧ rd_triple0_sat_l(t, f', g', h') ∧
    ∀ j j', rd_entry0_sat_l(i, j, J) → rd_entry0_sat_l(i, j', J') →
      it_comp_sat_l(f', j, f) ∧ it_comp_sat_l(g', j', g)⟫

set_predicate Js_replacement_suffix_d / js_replacement_suffix_m
    (ω n m N J J' c₀ d₀ X₀ Y₀ χ₀ base i A) in M using Z, Z.1, (ZF.modelsKP Z), (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪esp_function(A) ∧
    (∀ t, (∃ s, rd_entry0_sat_l(t, s, A)) ↔ t ∈ n ∧ t ∉ i) ∧
    rd_entry0_sat_l(m, base, A) ∧
    (∀ t s, rd_entry0_sat_l(t, s, A) → Js_replacement_leg_d(ω, c₀, d₀, X₀, Y₀, χ₀, N, t, s)) ∧
    (∀ t u s v, KP.succ0_sat_l(u, t) → rd_entry0_sat_l(t, s, A) → rd_entry0_sat_l(u, v, A) →
      Js_replacement_link_d(J, J', t, s, v))⟫

/-- 在实际函数图的未使用下标加入一行。 -/
private theoremₛ js_replacement_insert_l {A i s : M.Domain}
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) A) (fresh : ∀ t, ¬ Rd_entry_d i t A) :
    ∃ H, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) H ∧
      ∀ j t, Rd_entry_d j t H ↔ Rd_entry_d j t A ∨ (j = i ∧ t = s) := by
  obtain_dep ⟨p, hp⟩ := (kp_pair_l (ZF.modelsKP Z)).total i s
  obtain_dep ⟨H, insert⟩ := KP.exists_insert (ZF.modelsKP Z) A p
  have entry := rd_entry_insert_l insert hp
  refine ⟨H, ⟨?_, ?_⟩, entry⟩
  · intro q hq
    rcases (insert q).mp hq with hq | rfl
    · exact fn.1 q hq
    · exact ⟨i, s, hp⟩
  · intro j t u jt ju
    rcases (entry j t).mp jt with jt | ⟨ji, ts⟩
    · rcases (entry j u).mp ju with ju | ⟨ji, _⟩
      · exact fn.2 j t u jt ju
      · exact (fresh t (ji ▸ jt)).elim
    · subst j
      rcases (entry i u).mp ju with iu | ⟨_, us⟩
      · exact (fresh u iu).elim
      · exact ts.trans us.symm

/-- 终止原型的指定入腿组成单行后缀。 -/
theoremₛ js_replacement_suffix_terminal_l
    {ω n m N J J' c₀ d₀ X₀ Y₀ χ₀ base : M.Domain}
    (last : M.SuccessorOf n m)
    (leg : Js_replacement_leg_d Z ω c₀ d₀ X₀ Y₀ χ₀ N m base) :
    ∃ A, Js_replacement_suffix_d Z ω n m N J J' c₀ d₀ X₀ Y₀ χ₀ base m A := by
  obtain_dep ⟨e, empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  have noRow i s : ¬ Rd_entry_d i s e := fun ⟨p, _, hp⟩ => empty p hp
  have emptyFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) e := ⟨fun p hp => (empty p hp).elim,
    fun i s _ is _ => (noRow i s is).elim⟩
  obtain_dep ⟨A, fn, rows⟩ := js_replacement_insert_l Z emptyFunction (noRow m)
  have row i s : Rd_entry_d i s A ↔ i = m ∧ s = base :=
    (rows i s).trans ⟨fun h => h.elim (fun h => (noRow i s h).elim) id, Or.inr⟩
  refine ⟨A, fn, ?_, (row m base).mpr ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro i
    constructor
    · rintro ⟨s, is⟩
      have im := ((row i s).mp is).1
      subst i
      exact ⟨last.predecessor_mem, KP.mem_irrefl_d (ZF.modelsKP Z) m⟩
    · rintro ⟨inN, notEarlier⟩
      have eq := Z.1.eq_of_same_members i m (((last i).mp inN).resolve_left notEarlier)
      exact ⟨base, (row i base).mpr ⟨eq, rfl⟩⟩
  · intro i s is
    obtain ⟨rfl, rfl⟩ := (row i s).mp is
    exact leg
  · intro i j s t succ is jt
    have im := ((row i s).mp is).1
    have jm := ((row j t).mp jt).1
    subst i j
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) m succ.predecessor_mem).elim

/-- 将一条实际相邻边的新入腿追加到后缀的第一行前。 -/
theoremₛ js_replacement_suffix_extend_l
    {ω n m N J J' c₀ d₀ X₀ Y₀ χ₀ base i j A s t : M.Domain}
    (on : M.IsOrdinal n) (ij : M.SuccessorOf j i) (inn : M.mem i n)
    (old : Js_replacement_suffix_d Z ω n m N J J' c₀ d₀ X₀ Y₀ χ₀ base j A)
    (jt : Rd_entry_d j t A) (leg : Js_replacement_leg_d Z ω c₀ d₀ X₀ Y₀ χ₀ N i s)
    (link : Js_replacement_link_d J J' i s t) :
    ∃ H, Js_replacement_suffix_d Z ω n m N J J' c₀ d₀ X₀ Y₀ χ₀ base i H := by
  obtain ⟨fn, domain, terminal, typed, past⟩ := old
  have fresh r (ir : Rd_entry_d i r A) : False := ((domain i).mp ⟨r, ir⟩).2 ij.predecessor_mem
  obtain_dep ⟨H, fnH, row⟩ := js_replacement_insert_l Z fn fresh
  refine ⟨H, fnH, ?_, (row m base).mpr (Or.inl terminal), ?_, ?_⟩
  · intro a
    constructor
    · rintro ⟨v, av⟩
      rcases (row a v).mp av with av | ⟨ai, _⟩
      · obtain ⟨an, no⟩ := (domain a).mp ⟨v, av⟩
        exact ⟨an, fun ai => no ((ij a).mpr (Or.inl ai))⟩
      · subst a
        exact ⟨inn, KP.mem_irrefl_d (ZF.modelsKP Z) i⟩
    · rintro ⟨an, no⟩
      rcases on.compare_eq_l Z.1 an inn with same | ai | ia
      · exact ⟨s, (row a s).mpr (Or.inr ⟨same, rfl⟩)⟩
      · exact (no ai).elim
      · have nj : ¬ M.mem a j := fun aj => ((ij a).mp aj).elim no
          (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) i ((Z.1.eq_of_same_members a i eq) ▸ ia))
        obtain_dep ⟨v, av⟩ := (domain a).mpr ⟨an, nj⟩
        exact ⟨v, (row a v).mpr (Or.inl av)⟩
  · intro a v av
    rcases (row a v).mp av with av | ⟨rfl, rfl⟩
    · exact typed a v av
    · exact leg
  · intro a b v w ab av bw
    rcases (row a v).mp av with av | ⟨ai, vs⟩
    · rcases (row b w).mp bw with bw | ⟨bi, _⟩
      · exact past a b v w ab av bw
      · subst b
        exact (((domain a).mp ⟨v, av⟩).2 ((ij a).mpr (Or.inl ab.predecessor_mem))).elim
    · subst a v
      have eq := Structure.SuccessorOf.eq Z.1 ab ij
      subst b
      rcases (row j w).mp bw with bw | ⟨ji, _⟩
      · exact fn.2 j t w jt bw ▸ link
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (ji ▸ ij.predecessor_mem)).elim

/-- 若每条相邻边可延伸现有后缀，内部有限性使构造覆盖到表的所有位置。 -/
theoremₛ js_replacement_suffix_all_l
    {ω n m N J J' c₀ d₀ X₀ Y₀ χ₀ base : M.Domain}
    (hw : M.IsOmega ω) (finite : M.mem n ω) (last : M.SuccessorOf n m)
    (terminal : Js_replacement_leg_d Z ω c₀ d₀ X₀ Y₀ χ₀ N m base)
    (extend : ∀ i j A, M.mem i n → M.mem j n → M.SuccessorOf j i →
      Js_replacement_suffix_d Z ω n m N J J' c₀ d₀ X₀ Y₀ χ₀ base j A →
      ∃ H, Js_replacement_suffix_d Z ω n m N J J' c₀ d₀ X₀ Y₀ χ₀ base i H) :
    ∃ A, ∃ z, (∀ x, ¬ M.mem x z) ∧
      Js_replacement_suffix_d Z ω n m N J J' c₀ d₀ X₀ Y₀ χ₀ base z A := by
  classical
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  have on := ow.mem finite
  have mn := last.predecessor_mem
  have mw := ow.transitive n finite m mn
  have start := js_replacement_suffix_terminal_l (J := J) (J' := J') Z last terminal
  obtainₛ D, read := ⟪i ∈ n | ¬ ∃ A, Js_replacement_suffix_d(ω, n, m, N, J, J', c₀, d₀, X₀, Y₀, χ₀, base, i, A)⟫
  have sub : M.MemberSubset D n := fun i h => ((read i).mp h).1
  have bound : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω n := ⟨n, finite, ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (source := n) (fun _ h => h)⟩
  have empty i (id : M.mem i D) : False := by
    obtain_dep ⟨a, aD, max⟩ := ZF.finite_max_l (kp_pair_l (ZF.modelsKP Z)) Z hw on (ZF.finite_subset_l (kp_pair_l (ZF.modelsKP Z)) Z bound sub) sub ⟨i, id⟩
    obtain ⟨an, bad⟩ := (read a).mp aD
    rcases (last a).mp an with am | eq
    · have aw := ow.transitive n finite a an
      obtain_dep ⟨b, ab, bw⟩ := hw.1.2 a aw
      have bn : M.mem b n := by
        rcases ow.compare_eq_l Z.1 bw mw with bm | bm | mb
        · exact bm.symm ▸ mn
        · exact on.transitive m mn b bm
        · rcases (ab m).mp mb with ma | eq
          · exact (KP.mem_irrefl_d (ZF.modelsKP Z) a ((ow.mem aw).transitive m ma a am)).elim
          · exact (KP.mem_irrefl_d (ZF.modelsKP Z) a ((Z.1.eq_of_same_members m a eq) ▸ am)).elim
      have good : ∃ H, Js_replacement_suffix_d Z ω n m N J J' c₀ d₀ X₀ Y₀ χ₀ base b H := by
        apply Classical.byContradiction
        intro bad'
        have bD := (read b).mpr ⟨bn, bad'⟩
        rcases max b bD with ba | eq
        · exact KP.mem_irrefl_d (ZF.modelsKP Z) a ((ow.mem aw).transitive b ba a ab.predecessor_mem)
        · exact KP.mem_irrefl_d (ZF.modelsKP Z) a (eq ▸ ab.predecessor_mem)
      obtain ⟨A, old⟩ := good
      exact bad (extend a b A an bn ab old)
    · exact bad ((Z.1.eq_of_same_members a m eq).symm ▸ start)
  obtain_dep ⟨z, ze, zw⟩ := hw.1.1
  have zn : M.mem z n := by
    rcases ow.compare_eq_l Z.1 zw mw with eq | zm | mz
    · exact eq.symm ▸ mn
    · exact (last z).mpr (Or.inl zm)
    · exact (ze m mz).elim
  have good : ∃ H, Js_replacement_suffix_d Z ω n m N J J' c₀ d₀ X₀ Y₀ χ₀ base z H := by
    apply Classical.byContradiction
    intro bad
    exact empty z ((read z).mpr ⟨zn, bad⟩)
  obtain ⟨A, cert⟩ := good
  exact ⟨A, z, ze, cert⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
