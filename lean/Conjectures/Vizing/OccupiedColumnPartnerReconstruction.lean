import Mathlib
open Finset
noncomputable section
namespace SesameViz
open scoped Classical
def cover {V : Type} (G : SimpleGraph V) (A : Finset V) :=
  ∀ x : V, ∃ y ∈ A, y = x ∨ G.Adj y x
def cheap {V : Type} (G : SimpleGraph V) (h : ℕ) :=
  ∃ A : Finset V, A.card ≤ h ∧ cover G A
def large {V : Type} (G : SimpleGraph V) (h : ℕ) :=
  ∀ A : Finset V, cover G A → h ≤ A.card

def cond {V : Type} [Fintype V] (G : SimpleGraph V) (h m : ℕ) (k : ℕ)
    (J : SimpleGraph (Fin k)) (P : Finset (V × Fin k)) (F : Finset (Finset (Fin k))) :=
    P.card = m ∧ cover (G.boxProd J) P ∧
        (∀ y : Fin k, ∃ x : V, (x, y) ∈ P) ∧ F.card ≤ 2 ^ (m - Fintype.card V) ∧
        (∀ T ∈ F, ∃ pick : V → Fin k,
          (∀ x : V, (x, pick x) ∈ P) ∧ T = Finset.univ.image pick) ∧
        ∀ (A : Finset (Fin k)) (B : Finset (Finset (Fin k))), B ⊆ F →
          (∀ T ∈ F, ∃ y ∈ A, y ∈ T) →
          (∀ y : Fin k, (∃ z ∈ A, z = y ∨ J.Adj z y) ∨ ∃ T ∈ B, y ∈ T) →
          h ≤ A.card + B.card
end SesameViz
end

open Finset
noncomputable section
namespace SesameViz
open scoped Classical
variable {V W : Type} [Fintype V]

def row (P : Finset (V × W)) (x : V) := P.filter (fun z => z.1 = x)

theorem rowsum (P : Finset (V × W)) :
    ∑ x, (row P x).card = P.card := by
  simpa [row] using sum_card_fiberwise_eq_card_filter P univ Prod.fst

theorem pick_bound [DecidableEq W] (P : Finset (V × W)) (F : Finset (Finset W))
    (hf : ∀ T ∈ F, ∃ f : V → W, (∀ x, (x,f x) ∈ P) ∧ T = univ.image f) :
    F.card ≤ 2 ^ (P.card - Fintype.card V) := by
  by_cases hF : F.Nonempty
  · obtain ⟨T,hT⟩ := hF
    obtain ⟨f,hf0,-⟩ := hf T hT
    have hpos (x : V) : 1 ≤ (row P x).card :=
      card_pos.mpr ⟨(x,f x),mem_filter.mpr ⟨hf0 x,rfl⟩⟩
    let R := (x : V) → ↥(row P x)
    have hsub : F ⊆ univ.image (fun p : R => univ.image (fun x => (p x).val.2)) := by
      intro T ht
      obtain ⟨f,hf1,rfl⟩ := hf T ht
      exact mem_image.mpr ⟨fun x => ⟨(x,f x),mem_filter.mpr ⟨hf1 x,rfl⟩⟩,mem_univ _,rfl⟩
    calc
      _ ≤ (univ : Finset R).card := (card_le_card hsub).trans card_image_le
      _ = ∏ x, (row P x).card := by simp [R,Fintype.card_pi]
      _ ≤ ∏ x, 2 ^ ((row P x).card - 1) := by
        apply prod_le_prod
        intro x _
        have ht := @Nat.lt_two_pow_self ((row P x).card - 1)
        have := hpos x
        omega
      _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum, sum_tsub_distrib univ (fun x _ => hpos x),rowsum]
        simp
  · simp [not_nonempty_iff_eq_empty.mp hF]

theorem short_row (P : Finset (V × W)) (hn : 0 < Fintype.card V) :
    ∃ x, (row P x).card ≤ P.card / Fintype.card V := by
  by_contra! hb
  have hi : (P.card / Fintype.card V + 1) * Fintype.card V ≤ P.card := by
    calc
      _ = ∑ _x : V, (P.card / Fintype.card V + 1) := by simp [mul_comm]
      _ ≤ ∑ x, (row P x).card := sum_le_sum (fun x _ => hb x)
      _ = _ := rowsum P
  exact (Nat.not_succ_le_self _) ((Nat.le_div_iff_mul_le hn).mpr hi)
end SesameViz
end

open Finset
noncomputable section
namespace SesameViz
open scoped Classical
variable {W : Type} [Fintype W]
theorem interpolate (H : SimpleGraph W) (h : ℕ) (hh : 0 < h)
    (hn : Nonempty W) (hl : large H h) :
    ∃ K : SimpleGraph W, H ≤ K ∧ IsLeast {a : ℕ | ∃ A : Finset W, A.card = a ∧ cover K A} h := by
  let s := {K : SimpleGraph W | H ≤ K ∧ large K h}
  obtain ⟨K,⟨hHK,hK⟩,hm⟩ := s.toFinite.exists_maximal ⟨H,le_rfl,hl⟩
  change H ≤ K at hHK
  change large K h at hK
  refine ⟨K,hHK,?_,?_⟩
  · suffices cheap K h by
      obtain ⟨A,ha,hc⟩ := this
      exact ⟨A,le_antisymm ha (hK A hc),hc⟩
    by_cases hfull : ∀ x y : W, x ≠ y → K.Adj x y
    · obtain ⟨w⟩ := hn
      refine ⟨{w},by rw [card_singleton]; omega,fun x => ⟨w,by simp,?_⟩⟩
      exact or_iff_not_imp_left.mpr (hfull w x)
    push Not at hfull
    obtain ⟨x,y,hne,hnk⟩ := hfull
    let L := K ⊔ SimpleGraph.edge x y
    have hKL : K ≤ L := le_sup_left
    have hnl : ¬large L h := by
      intro hz
      exact hnk (hm (show L ∈ s from ⟨hHK.trans hKL,hz⟩) hKL
        (show L.Adj x y from Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,hne⟩)))
    unfold large at hnl
    push Not at hnl
    obtain ⟨A,ha,hs⟩ := hnl
    let w := if x ∈ A then y else x
    refine ⟨insert w A,(card_insert_le ..).trans hs,?_⟩
    intro z
    obtain ⟨t,ht,he⟩ := ha z
    rcases he with he | he | he
    · exact ⟨t,mem_insert_of_mem ht,Or.inl he⟩
    · exact ⟨t,mem_insert_of_mem ht,Or.inr he⟩
    rcases ((SimpleGraph.edge_adj ..).mp he).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,mem_insert_self ..,Or.inl (by simp [w,ht])⟩
    · by_cases hx : z ∈ A
      · exact ⟨_,mem_insert_of_mem hx,Or.inl rfl⟩
      · exact ⟨_,mem_insert_self ..,Or.inl (by simp [w,hx])⟩
  · rintro _ ⟨A,rfl,hA⟩
    exact hK A hA
end SesameViz
end

open Finset
noncomputable section
namespace SesameViz
open scoped Classical
variable {V : Type} [Fintype V] {k : ℕ}
abbrev Cloud (F : Finset (Finset (Fin k))) (c : ℕ) := Fin k ⊕ (↥F × Fin c)
def lifted (J : SimpleGraph (Fin k)) (F : Finset (Finset (Fin k))) (c : ℕ) :
    SimpleGraph (Cloud F c) where
  Adj
    | .inl i, .inl j => J.Adj i j
    | .inl i, .inr t => i ∈ t.1.val
    | .inr t, .inl i => i ∈ t.1.val
    | .inr _, .inr _ => False
  symm := by
    constructor
    rintro (i|t) (j|u) h
    · exact SimpleGraph.Adj.symm h
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    rintro (i|t)
    · exact J.loopless.irrefl i
    · exact id

theorem lift_large (G : SimpleGraph V) (hn : 0 < Fintype.card V) {h m : ℕ}
    {J : SimpleGraph (Fin k)} {P : Finset (V × Fin k)} {F : Finset (Finset (Fin k))}
    (hp : cond G h m k J P F) :
    large (lifted J F (min h (m / Fintype.card V + 1))) h := by
  obtain ⟨rfl,_,_,_,hpick,hcost⟩ := hp
  let c := min h (P.card / Fintype.card V + 1)
  intro Z hz
  let A := Z.toLeft
  let R := Z.toRight
  let proj : ↥F × Fin c → Finset (Fin k) := fun z => z.1.val
  let B := R.image proj
  have eq : A.card + R.card = Z.card := card_toLeft_add_card_toRight
  have sub : B ⊆ F := by
    intro U hU
    obtain ⟨t,_,rfl⟩ := mem_image.mp hU
    exact t.1.property
  have cov (y : Fin k) : (∃ z ∈ A, z = y ∨ J.Adj z y) ∨ ∃ T ∈ B, y ∈ T := by
    obtain ⟨z,hz',hzy⟩ := hz (.inl y)
    rcases z with i|t
    · exact Or.inl ⟨i,mem_toLeft.mpr hz',hzy.imp_left Sum.inl.inj⟩
    · exact Or.inr ⟨proj t,mem_image_of_mem proj (mem_toRight.mpr hz'),
        hzy.resolve_left (by simp)⟩
  by_cases hm : ∀ T ∈ F, ∃ y ∈ A, y ∈ T
  · exact (hcost A B sub hm cov).trans ((Nat.add_le_add_left card_image_le _).trans_eq eq)
  push Not at hm
  obtain ⟨T,hT,hm⟩ := hm
  let X := univ.image (fun j : Fin c => ((⟨T,hT⟩ : ↥F),j))
  have hX : X ⊆ R := by
    intro t ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    obtain ⟨z,hz',hzz⟩ := hz (.inr (⟨T,hT⟩,j))
    rcases z with i|t
    · exact (hm i (mem_toLeft.mpr hz') (hzz.resolve_left (by simp))).elim
    · exact mem_toRight.mpr ((hzz.resolve_right (fun e => e)) ▸ hz')
  have cX : X.card = c := by
    rw [show X = _ from rfl, card_image_of_injective _ (by intro a b h; exact (Prod.mk.inj h).2)]
    simp
  have hB : B.card + c ≤ R.card + 1 := by
    have subB : B ⊆ insert T ((R \ X).image proj) := by
      intro U hU
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hU
      by_cases hx : t ∈ X
      · obtain ⟨j,_,rfl⟩ := mem_image.mp hx
        exact mem_insert_self ..
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_sdiff.mpr ⟨ht,hx⟩))
    have ha := (card_le_card subB).trans ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1))
    have hb := card_sdiff_add_card_eq_card hX
    omega
  by_cases hc : h ≤ c
  · have := card_le_card hX
    omega
  obtain ⟨x,hx⟩ := short_row P hn
  let Y := (row P x).image Prod.snd
  have hs : Y.card ≤ P.card / Fintype.card V := card_image_le.trans hx
  have hc' : c = P.card / Fintype.card V + 1 := min_eq_right (by unfold c at hc; omega)
  have hcst : h ≤ (A ∪ Y).card + B.card := by
    apply hcost _ _ sub
    · intro U hU
      obtain ⟨f,hf,rfl⟩ := hpick U hU
      exact ⟨f x,mem_union_right _ (mem_image.mpr ⟨(x,f x),mem_filter.mpr ⟨hf x,rfl⟩,rfl⟩),
        mem_image_of_mem f (mem_univ _)⟩
    · intro y
      rcases cov y with ⟨z,ht,hz1⟩|hb
      · exact Or.inl ⟨z,mem_union_left _ ht,hz1⟩
      exact Or.inr hb
  have := card_union_le A Y
  omega
end SesameViz
end

open Finset
noncomputable section
namespace SesameViz
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W] {h m : ℕ}
theorem profile_from (G : SimpleGraph V) (H : SimpleGraph W) (hm : 0 < m)
    (hl : large H h) (D : Finset (V × W)) (hd : D.card = m) (hc : cover (G.boxProd H) D) :
    ∃ k : ℕ, 0 < k ∧ k ≤ m ∧
      ∃ (J : SimpleGraph (Fin k)) (P : Finset (V × Fin k)) (F : Finset (Finset (Fin k))),
        cond G h m k J P F := by
  let O := D.image Prod.snd
  let k := Fintype.card ↥O
  have hk : k = O.card := Fintype.card_coe O
  have hkp : 0 < k := by
    obtain ⟨z,hz⟩ := card_pos.mp (hd.symm ▸ hm : 0 < D.card)
    rw [hk]
    exact card_pos.mpr ⟨z.2,mem_image_of_mem _ hz⟩
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hkp
  let e := (Fintype.equivFin ↥O).symm
  let f : Fin k → W := fun i => (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  let g : W → Fin k := Function.invFun f
  have gf (i) : g (f i) = i := Function.leftInverse_invFun hf i
  have fg (w : W) (hw : w ∈ O) : f (g w) = w := by
    have h : f (e.symm ⟨w,hw⟩) = w := by simp [f]
    rw [← h,gf]
  let J := H.comap f
  let a : V × W → V × Fin k := fun z => (z.1,g z.2)
  let P := D.image a
  have ha (x w) (hx : (x,w) ∈ D) : (x,g w) ∈ P := mem_image_of_mem a hx
  have mem (z) (hz : z ∈ D) : z.2 ∈ O := mem_image_of_mem _ hz
  have hp : P.card = m := by
    refine (card_image_of_injOn ?_).trans hd
    rintro ⟨x,w⟩ hx ⟨y,v⟩ hy hxy
    obtain ⟨rfl,he⟩ := Prod.mk.inj hxy
    have hw := fg w (mem _ hx)
    have hv := fg v (mem _ hy)
    rw [he,hv] at hw
    exact Prod.ext rfl hw.symm
  have hcov : cover (G.boxProd J) P := by
    rintro ⟨x,i⟩
    obtain ⟨⟨y,w⟩,hy,he⟩ := hc (x,f i)
    refine ⟨(y,g w),ha _ _ hy,?_⟩
    rcases he with he | ⟨hey,hew⟩ | ⟨hew,hey⟩
    · obtain ⟨rfl,hw⟩ := Prod.mk.inj he
      exact Or.inl (Prod.ext rfl ((congrArg g hw).trans (gf i)))
    · exact Or.inr (Or.inl ⟨hey,(congrArg g hew).trans (gf i)⟩)
    · refine Or.inr (Or.inr ⟨?_,hey⟩)
      change H.Adj (f (g w)) (f i)
      rwa [fg w (mem _ hy)]
  have hcols (i : Fin k) : ∃ x, (x,i) ∈ P := by
    obtain ⟨⟨x,w⟩,hx,hw⟩ := mem_image.mp (show f i ∈ O from (e i).property)
    change w = f i at hw
    subst w
    exact ⟨x,by simpa only [gf] using ha x (f i) hx⟩
  let U := {w : W // w ∉ O}
  have aux (w : U) (x : V) : ∃ i, (x,i) ∈ P ∧ H.Adj (f i) w.val := by
    obtain ⟨⟨y,z⟩,hz,he⟩ := hc (x,w.val)
    have hn : z ≠ w.val := fun h => w.property (h ▸ (show z ∈ O from mem _ hz))
    rcases he with he|⟨_,he⟩|⟨he,hx⟩
    · exact (hn (Prod.mk.inj he).2).elim
    · exact (hn he).elim
    · change y = x at hx
      subst y
      exact ⟨g z,ha _ _ hz,by rwa [fg _ (mem _ hz)]⟩
  choose p hpick hadj using aux
  let t : U → Finset (Fin k) := fun w => univ.image (p w)
  let F := univ.image t
  have hfam (T) (hT : T ∈ F) : ∃ pick : V → Fin k,
          (∀ x, (x, pick x) ∈ P) ∧ T = univ.image pick := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp hT
    exact ⟨p w,hpick w,rfl⟩
  refine ⟨k,hkp,hk.le.trans (card_image_le.trans hd.le),J,P,F,hp,hcov,hcols,
    hp ▸ pick_bound P F hfam,hfam,?_⟩
  intro A B hB hit hall
  have reps (T) (hT : T ∈ B) : ∃ w : U, t w = T := by
    obtain ⟨w,_,hw⟩ := mem_image.mp (hB hT)
    exact ⟨w,hw⟩
  choose rep hrep using reps
  let Q := B.attach.image (fun T => (rep T.val T.property).val)
  have cq : Q.card ≤ B.card := card_image_le.trans card_attach.le
  refine (hl (A.image f ∪ Q) ?_).trans
      ((card_union_le ..).trans (Nat.add_le_add card_image_le cq))
  intro w
  by_cases hw : w ∈ O
  · obtain h1|h2 := hall (g w)
    · obtain ⟨z,hz,he⟩ := h1
      refine ⟨f z,mem_union_left _ (mem_image_of_mem f hz),?_⟩
      rw [← fg w hw]
      exact he.imp (congrArg f) id
    · obtain ⟨T,hT,hg⟩ := h2
      rw [← hrep T hT] at hg
      obtain ⟨x,_,hx⟩ := mem_image.mp hg
      refine ⟨(rep T hT).val,mem_union_right _ (mem_image.mpr ⟨⟨T,hT⟩,mem_attach _ _,rfl⟩),Or.inr ?_⟩
      have he := hadj (rep T hT) x
      rw [hx,fg w hw] at he
      exact he.symm
  · let u : U := ⟨w,hw⟩
    obtain ⟨y,hy,hyt⟩ := hit (t u) (mem_image_of_mem _ (mem_univ _))
    obtain ⟨x,_,rfl⟩ := mem_image.mp hyt
    exact ⟨_,mem_union_left _ (mem_image_of_mem f hy),Or.inr (hadj u x)⟩
end SesameViz
end

open SesameViz

theorem Conjectures.Vizing.OccupiedColumnPartnerReconstruction : (by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    0 < Fintype.card V → ∀ h m : ℕ, 0 < h → 0 < m →
    let n := Fintype.card V
    let c := min h (m / n + 1)
    let r := 2 ^ (m - n)
    let covers {U : Type} (K : SimpleGraph U) (S : Finset U) : Prop :=
      ∀ v : U, ∃ u ∈ S, u = v ∨ K.Adj u v
    let witness (W : Type) (H : SimpleGraph W) : Prop :=
      IsLeast {a : ℕ | ∃ Z : Finset W, Z.card = a ∧ covers H Z} h ∧
      ∃ D : Finset (V × W), D.card = m ∧ covers (G.boxProd H) D
    let profile : Prop :=
      ∃ k : ℕ, 0 < k ∧ k ≤ m ∧
      ∃ (J : SimpleGraph (Fin k)) (P : Finset (V × Fin k)) (F : Finset (Finset (Fin k))),
        P.card = m ∧ covers (G.boxProd J) P ∧
        (∀ y : Fin k, ∃ x : V, (x, y) ∈ P) ∧ F.card ≤ r ∧
        (∀ T ∈ F, ∃ pick : V → Fin k,
          (∀ x : V, (x, pick x) ∈ P) ∧ T = Finset.univ.image pick) ∧
        ∀ (A : Finset (Fin k)) (B : Finset (Finset (Fin k))), B ⊆ F →
          (∀ T ∈ F, ∃ y ∈ A, y ∈ T) →
          (∀ y : Fin k, (∃ z ∈ A, z = y ∨ J.Adj z y) ∨ ∃ T ∈ B, y ∈ T) →
          h ≤ A.card + B.card
    ((∃ (W : Type) (_fw : Fintype W) (H : SimpleGraph W), witness W H) → profile) ∧
    (profile → ∃ (W : Type) (fw : Fintype W) (H : SimpleGraph W),
      @Fintype.card W fw ≤ m + c * r ∧ witness W H)) := by
  classical
  intro V inst G hn h m hh hm n c r covers witness profile
  constructor
  · rintro ⟨W,fw,H,hmin,D,hd,hc⟩
    exact profile_from G H hm (h := h) (fun Z hZ => hmin.2 (show Z.card ∈
      {a : ℕ | ∃ S : Finset W, S.card = a ∧ covers H S} from ⟨Z,rfl,hZ⟩)) D hd hc
  · rintro ⟨k,hk,hkm,J,P,F,hp⟩
    have hcond : cond G h m k J P F := hp
    let H := lifted J F c
    have hl : large H h := lift_large G hn hcond
    obtain ⟨K,hK,hleast⟩ := interpolate H h hh ⟨.inl ⟨0,hk⟩⟩ hl
    obtain ⟨hp,hcov,_,hf,hpick,_⟩ := hcond
    let a : V × Fin k → V × Cloud F c := fun p => (p.1,.inl p.2)
    refine ⟨Cloud F c,inferInstance,K,?_,hleast,P.image a,?_,?_⟩
    · simp only [Cloud,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
      rw [mul_comm c]
      exact Nat.add_le_add hkm (Nat.mul_le_mul_right c hf)
    · have inj : Function.Injective a := by
        rintro ⟨x,i⟩ ⟨y,j⟩ he
        exact Prod.ext (Prod.mk.inj he).1 (Sum.inl.inj (Prod.mk.inj he).2)
      exact (card_image_of_injective _ inj).trans hp
    · rintro ⟨x,i|t⟩
      · obtain ⟨⟨y,j⟩,hy,he⟩ := hcov (x,i)
        refine ⟨a (y,j),mem_image_of_mem a hy,?_⟩
        rcases he with he | ⟨hyx,hij⟩ | ⟨hij,hyx⟩
        · exact Or.inl (congrArg a he)
        · exact Or.inr (Or.inl ⟨hyx,congrArg Sum.inl hij⟩)
        · exact Or.inr (Or.inr ⟨hK (show H.Adj (.inl j) (.inl i) from hij),hyx⟩)
      · obtain ⟨p,hp,he⟩ := hpick t.1.val t.1.property
        have hmem : p x ∈ t.1.val := he.symm ▸ mem_image_of_mem p (mem_univ x)
        exact ⟨a (x,p x),mem_image_of_mem a (hp x),
          Or.inr (Or.inr ⟨hK (show H.Adj (.inl (p x)) (.inr t) from hmem),rfl⟩)⟩
