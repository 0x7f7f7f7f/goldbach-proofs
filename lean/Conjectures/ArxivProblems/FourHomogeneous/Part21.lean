import Conjectures.ArxivProblems.FourHomogeneous.Part01
import Conjectures.ArxivProblems.FourHomogeneous.Part03
import Conjectures.ArxivProblems.FourHomogeneous.Part04
import Conjectures.ArxivProblems.FourHomogeneous.Part05
import Conjectures.ArxivProblems.FourHomogeneous.Part06
import Conjectures.ArxivProblems.FourHomogeneous.Part11
import Conjectures.ArxivProblems.FourHomogeneous.Part12
import Conjectures.ArxivProblems.FourHomogeneous.Part16

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- PairDelete -/
section
/-! Two top endpoints have no edge between them, and either may be
deleted while leaving the other as a top port. -/
namespace Chroma.Frame
open Finset

variable {V : Type} {G : Frame V} {x y : V} {c : V → Hue} {s t : Hue}

theorem BothTop.swap (h : G.BothTop x y) : G.BothTop y x := by
  intro s t hs ht
  obtain ⟨d,hd,hx,hy⟩ := h t s ht hs
  exact ⟨d,hd.swap,hy,hx⟩

theorem BothTop.nonadj (h : G.BothTop x y) : y ∉ G.nb x := by
  obtain ⟨d,hd,hx,hy⟩ := h 0 0 (by decide) (by decide)
  exact fun e => hd.proper e (hx.trans hy.symm)

theorem BiRooted.valid (h : G.BiRooted c x y s t)
    (hx : (G.nb x).card = 2) (hy : (G.nb y).card = 2) : G.Valid c := by
  refine ⟨h.proper,fun z hz he => ?_⟩
  have hc := h.rest z hz (by rintro rfl; omega) (by rintro rfl; omega)
  rwa [Local,ite_eq_left he] at hc

variable [DecidableEq V]

theorem BiRooted.delete_top (h : G.BiRooted c x y s t) (hc : c x = topHue)
    (hne : x ≠ y) (hy : (G.nb y).card = 2) : (G.minus x).Rooted c y t := by
  have near {z : V} (he : x ∈ G.nb z) :
      insert topHue (((G.minus x).nb z).image c) = (G.nb z).image c := by
    rw [G.minus_nb (G.ne he),← hc,← image_insert,insert_erase he]
  refine ⟨fun _ _ he => h.proper (minus_mem.mp he).2.1,⟨h.right.1,?_⟩,?_⟩
  · have hr := h.right.2
    rw [ite_eq_left hy] at hr
    by_cases he : x ∈ G.nb y
    · have hd : ((G.minus x).nb y).card ≠ 2 := by
        rw [G.minus_nb hne.symm,card_erase_of_mem he,hy]
        decide
      rw [ite_eq_right hd,near he]
      exact ⟨by rw [← hc]; exact h.proper he,hr⟩
    · rw [G.minus_nb hne.symm,erase_eq_of_notMem he,ite_eq_left hy]
      exact hr
  · intro z hz hzy
    rw [G.minus_verts] at hz
    obtain ⟨hzx,hz⟩ := mem_erase.mp hz
    have hl := h.rest z hz hzx hzy
    by_cases he : x ∈ G.nb z
    · have hm := G.minus_port (G.symm he)
      rw [Local,ite_eq_right (by omega : ((G.minus x).nb z).card ≠ 3),near he]
      refine ⟨by rw [← hc]; exact h.proper he,?_⟩
      rw [Local,← near he,insert_idem] at hl
      rw [← near he]
      split at hl
      · exact hl
      · exact hl.2
    · rw [Local,G.minus_nb hzx,erase_eq_of_notMem he]
      exact hl

theorem BothTop.minus (h : G.BothTop x y) (hne : x ≠ y)
    (hy : (G.nb y).card = 2) : (G.minus x).TopRoot y := by
  obtain ⟨d,hd,hx,hy'⟩ := h 0 0 (by decide) (by decide)
  exact ⟨d,0,by decide,hy',hd.delete_top hx hne hy⟩

theorem Shade.bothTop_iff_block (p : (G.minus x).Shade)
    (hl : (G.minus x).Linked 1) (hb : ¬ (G.minus x).Filled) (hne : x ≠ y)
    (hx : (G.nb x).card = 2) (hy : (G.nb y).card = 2) :
    G.BothTop x y ↔ ¬ (G.minus x).Block {y} := by
  constructor
  · intro h
    have hr := h.minus hne hy
    exact (p.filled_erase_iff hl hb hr.degree).mp hr.filled_erase
  · intro hn
    have hmy : y ∈ (G.minus x).verts := by
      obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (G.nb y).card by omega)
      rw [G.minus_verts]
      exact mem_erase.mpr ⟨hne.symm,G.src hz⟩
    have hd : ((G.minus x).nb y).card ≤ 2 :=
      (card_le_card (G.restrict_sub _ _)).trans hy.le
    obtain ⟨T,⟨ht,hyt⟩,_⟩ := (G.minus x).unique_block hmy
    have hc : 1 < T.card := by
      by_contra hc
      have := card_pos.mpr ht.1
      obtain ⟨w,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
      obtain rfl := mem_singleton.mp hyt
      exact hn ht
    exact bothTop_of_minus (p.topRoot_of_block hl hb ht hc hyt hd) hne hx hy

end Chroma.Frame
end

/- PairFit -/
section
/-! Compatibility of two independent two-port assignments. -/
namespace Chroma.Frame

variable {V : Type} {G H : Frame V} {x y z w : V} {c : V → Hue} {m n : ℕ}

def PairFit (G H : Frame V) (x y z w : V) (m n : ℕ) : Prop :=
  ∃ c d s t p q, G.BiRooted c x y s t ∧ H.BiRooted d z w p q ∧
    ArmFit m (c x) s (d z) p ∧ ArmFit n (c y) t (d w) q

theorem PairFit.swap (h : G.PairFit H x y z w m n) : G.PairFit H y x w z n m := by
  obtain ⟨c,d,s,t,p,q,hg,hh,hm,hn⟩ := h
  exact ⟨c,d,t,s,q,p,hg.swap,hh.swap,hn,hm⟩

theorem PairFit.reverse (h : G.PairFit H x y z w m n) : H.PairFit G z w x y m n := by
  obtain ⟨c,d,s,t,p,q,hg,hh,hm,hn⟩ := h
  exact ⟨d,c,p,q,s,t,hh,hg,hm.symm,hn.symm⟩

theorem PairFit.of_rep (h : G.PairFit H x y z w (armRep m) (armRep n)) :
    G.PairFit H x y z w m n := by
  obtain ⟨c,d,s,t,p,q,hg,hh,hm,hn⟩ := h
  exact ⟨c,d,s,t,p,q,hg,hh,armFit_rep.mp hm,armFit_rep.mp hn⟩

theorem Local.arm_top (h : H.Local c z) (hp : H.Proper c) (hz : (H.nb z).card = 2)
    (m : ℕ) : ∃ p s, H.Front c z p ∧ s ≠ topHue ∧ ArmFit m (c z) p topHue s := by
  have ht := h.front_top hz.le
  by_cases he : m = 0
  · subst m
    exact ⟨topHue,c z,ht,ht.1,armFit_zero.mpr ⟨ht.1,rfl,rfl⟩⟩
  obtain ⟨p,hp',hf⟩ := hp.front_finite ht.1 hz.le
  obtain ⟨s,_,hs,_,_,ha⟩ := arm_alternate ht.1 hp' hf.1 m
  exact ⟨p,s,hf,hs,ha he⟩

theorem top_to_top {p : Hue} (hp : p ≠ topHue) (hm : 2 ≤ m) :
    ∃ s, s ≠ topHue ∧ ArmFit m topHue s topHue p := by
  by_cases he : m % 2 = 0
  · obtain ⟨s,hs,hne⟩ : ∃ s : Hue, s ≠ topHue ∧ s ≠ p := by
      by_cases h : p = 0
      · exact ⟨1,by decide,by rw [h]; decide⟩
      · exact ⟨0,by decide,Ne.symm h⟩
    exact ⟨s,hs,(armFit_even (by omega) he).mpr
      ⟨hs.symm,hp.symm,hs,hp,hne,.inr rfl,.inr rfl⟩⟩
  exact ⟨p,hp,(armFit_odd (by omega) (by omega)).mpr
    ⟨hp.symm,hp.symm,hp,hp,rfl,.inl rfl⟩⟩

theorem BothTop.long_fit (h : G.BothTop x y) (hz : H.TopRoot z) (hne : z ≠ w)
    (hw : (H.nb w).card = 2) (hm : 2 ≤ m) (n : ℕ) : G.PairFit H x y z w m n := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (H.nb w).card by omega)
  obtain ⟨d,p,hp,hd,hc,hf,hr⟩ := hz
  obtain ⟨s,hs,h₁⟩ := top_to_top hp hm
  obtain ⟨q,t,fq,ht,h₂⟩ := (hr w (H.src hi) hne.symm).arm_top hc hw n
  obtain ⟨c,hg,hx,hy⟩ := h s t hs ht
  exact ⟨c,d,s,t,p,q,hg,⟨hc,hf,fq,fun v hv hn _ => hr _ hv hn⟩,
    by rw [hx,hd]; exact h₁,by rw [hy]; exact h₂.symm⟩

theorem pair_of_soft (h : G.TopSoft x y ∨ (G.BothTop x y ∧ n ≠ 0)) (hw : H.Soft w)
    (hne : z ≠ w) (hz : (H.nb z).card = 2) (m : ℕ) : G.PairFit H x y z w m n := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (H.nb z).card by omega)
  obtain ⟨d,q,hq,hd,hc,hf,hr⟩ := hw
  obtain ⟨p,s,fp,hs,h₁⟩ := (hr z (H.src hi) hne).arm_top hc hz m
  have hh : H.BiRooted d z w p q := ⟨hc,fp,hf,fun v hv _ hn => hr _ hv hn⟩
  obtain ⟨t,u,ht,hu,h₂,h₃⟩ := arm_alternate hd hq hf.1 n
  rcases h with h|⟨h,hn⟩
  · obtain ⟨c,hg,hx,hy⟩ := h s t u hs ht hu h₂.2.1
    exact ⟨c,d,s,t,p,q,hg,hh,by rw [hx]; exact h₁.symm,by rw [hy]; exact h₂.symm⟩
  · obtain ⟨c,hg,hx,hy⟩ := h s t hs ht
    exact ⟨c,d,s,t,p,q,hg,hh,by rw [hx]; exact h₁.symm,by rw [hy]; exact (h₃ hn).symm⟩

variable [DecidableEq V] {R : G.Routes} {S : Finset V} {a b : V}

theorem CutBad.no_pair (h : CutBad R) (hc : R.TwoCut S x y a b) :
    ¬ (G.restrict (R.zone S)).PairFit (G.restrict (R.zone (G.joints \ S)))
      x y (R.dst x a) (R.dst y b) (R.width x a) (R.width y b) := by
  rintro ⟨_,_,_,_,_,_,hx,hz,hm,hn⟩
  exact h.bad (hc.glue h.linked h.size hx hz hm hn)

end Chroma.Frame
end

/- ShoreLinked -/
section
/-! A bridge on the bad shore would cut off a bad leaf block.
Cutting off just this block gives a good opposite shore containing a
proper two-cut zone that has lost an exit. This contradicts the
bridgelessness of a good shore. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {S T D : Finset V} {x y a b u v z c : V}

theorem cross_restrict_lt_of_exit (hs : S ⊆ T) (hx : x ∈ S) (hy : y ∉ T)
    (he : y ∈ G.nb x) : (G.restrict T).cross S < G.cross S := by
  rw [cross_eq_card,cross_eq_card]
  apply card_lt_card
  constructor
  · rintro ⟨q,w⟩ h
    obtain ⟨hq,hw⟩ := mem_sigma.mp h
    obtain ⟨hw,hn⟩ := mem_sdiff.mp hw
    exact mem_sigma.mpr ⟨hq,mem_sdiff.mpr ⟨G.restrict_sub T q hw,hn⟩⟩
  · intro h
    have hm : (⟨x,y⟩ : Σ _ : V, V) ∈ S.sigma (fun q => G.nb q \ S) :=
      mem_sigma.mpr ⟨hx,mem_sdiff.mpr ⟨he,fun e => hy (hs e)⟩⟩
    exact hy (G.restrict_mem.mp (mem_sdiff.mp (mem_sigma.mp (h hm)).2).1).2.2

theorem Routes.zone_mono (R : G.Routes) (hs : S ⊆ T) : R.zone S ⊆ R.zone T := by
  intro w hw
  rcases R.zone_mem.mp hw with h|⟨p,hp,q,hq,hd,hw⟩
  · exact R.zone_in (hs h)
  · exact R.zone_mem.mpr (.inr ⟨p,hs hp,q,hq,hs hd,hw⟩)

namespace Routes.TwoCut
variable (hc : R.TwoCut S x y a b)
include hc

theorem opposite_loses_exit (hd : R.TwoCut D x z a c) (hs : D ⊆ S) (hy : y ∉ D) :
    ¬ (G.restrict (R.zone (G.joints \ D))).Linked 2 := by
  intro hl
  have hm : G.joints \ S ⊆ G.joints \ D := fun q hq =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp hq).1,fun e => (mem_sdiff.mp hq).2 (hs e)⟩
  have ht := R.zone_mono hm
  have hp : R.zone (G.joints \ S) ⊂ (G.restrict (R.zone (G.joints \ D))).verts := by
    rw [G.restrict_verts (R.zone_sub hd.reverse.sub)]
    refine ⟨ht,fun e => ?_⟩
    have hy' := R.zone_in (mem_sdiff.mpr ⟨hc.sub hc.right,hy⟩)
    exact (mem_sdiff.mp ((R.zone_joint hc.reverse.sub (hc.sub hc.right)).mp (e hy'))).2 hc.right
  have hx := R.zone_in hc.reverse.left
  have he := cross_restrict_lt_of_exit ht hx hd.reverse.first_out hc.reverse.first
  rw [hc.reverse.cross] at he
  exact he.not_ge (hl _ hp ⟨_,hx⟩)

theorem cut_leaf (hl : G.Linked 2) (ht : (G.restrict (R.zone S)).Block T)
    (hb : (G.restrict (R.zone S)).Bridge T u v) (hx : x ∈ T) :
    ∃ z c, R.TwoCut (T ∩ S) x z a c ∧ R.zone (T ∩ S) = T := by
  have hs : S ⊂ G.joints :=
    ⟨hc.sub,fun h => hc.out₁ (h (R.dst_joint (hc.sub hc.left) hc.first))⟩
  have hT : T ⊆ R.zone S := hb.sub.trans inter_subset_right
  have hv := mem_sdiff.mp hb.dst
  have hG := hT.trans hc.shore_ssub.1
  have hcross : G.cross T = 2 := by
    have h₁ := hl _ ⟨hG,fun e => hc.shore_ssub.2 (e.trans hT)⟩ ht.1
    have h₂ := hl (R.zone S \ T)
      ⟨sdiff_subset.trans hc.shore_ssub.1,fun e => hc.shore_ssub.2 (e.trans sdiff_subset)⟩
      ⟨v,mem_sdiff.mpr ⟨(mem_inter.mp hv.1).2,hv.2⟩⟩
    have hw := G.cross_partition hc.shore_ssub.1 hT
    rw [hb.cross_eq_one,hc.cross] at hw
    omega
  have hn : 1 < T.card := by
    by_contra hn
    have he := eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
      (by rw [card_singleton]; omega)
    rw [← he,G.cross_single,mem_joints.mp (hc.sub hc.left)] at hcross
    contradiction
  have ht' : (G.restrict T).Linked 2 := by
    rw [← G.restrict_restrict hT]
    exact ht.2.2.1
  have hdeg (w : V) (hw : w ∈ T) : 2 ≤ ((G.restrict T).nb w).card :=
    ht'.degree (by rw [G.restrict_verts hG]; omega) (by rwa [G.restrict_verts hG])
  have hx' : x ∈ T ∩ S := mem_inter.mpr ⟨hx,hc.left⟩
  have he := R.zone_eq_of_two hl hs hT ⟨x,hx'⟩ hdeg hcross
  have hD : T ∩ S ⊆ G.joints := inter_subset_right.trans hc.sub
  have hcount : R.crossing (T ∩ S) = 2 := by rw [← R.zone_cross hD,he,hcross]
  obtain ⟨p,q,c,d,hp,hq,hc',hd,ho₁,ho₂,hsrc,hdst⟩ :=
    R.crossing_two (R.stable hl) hD hcount
  have hr : R.TwoCut (T ∩ S) p q c d :=
    ⟨hD,hcount,hp,hq,hc',hd,ho₁,ho₂,hsrc,hdst⟩
  rcases hr.only hx' hc.first (fun e => hc.out₁ (mem_inter.mp e).2) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,_,hr,he⟩
  · exact ⟨_,_,hr.swap,he⟩

end Routes.TwoCut

namespace CutBad
variable (h : CutBad R) (kc : G.Below) (hc : R.TwoCut S x y a b)
include h kc hc

theorem shore_linked : (G.restrict (R.zone S)).Linked 2 := by
  by_contra hn
  have hb : ¬ (G.restrict (R.zone S)).Filled := fun hf => hn (h.linked_of_good kc hc hf)
  obtain ⟨T,u,v,ht,he,hx,hy⟩ := hc.first_leaf h.linked hn
  have ht' := he.not_filled (hc.linked h.linked) (h.shade_of_cut kc hc).live hb
  rw [G.restrict_restrict (he.sub.trans inter_subset_right)] at ht'
  obtain ⟨z,c,hd,heq⟩ := hc.cut_leaf h.linked ht he hx
  have hz : (G.restrict (R.zone (G.joints \ (T ∩ S)))).Filled := by
    apply (h.good_iff_other_bad kc hd.reverse).mpr
    rwa [Finset.sdiff_sdiff_eq_self hd.sub,heq]
  exact hc.opposite_loses_exit hd inter_subset_right (fun e => hy (mem_inter.mp e).1)
    (h.linked_of_good kc hd.reverse hz)

theorem shore_listed (hb : ¬ (G.restrict (R.zone S)).Filled) :
    (G.restrict (R.zone S)).Listed := by
  have p := h.shade_of_cut kc hc
  have hx := R.zone_in hc.left
  have hy := R.zone_in hc.right
  have hn : 1 < (G.restrict (R.zone S)).verts.card := by
    rw [G.restrict_verts hc.shore_ssub.1]
    exact one_lt_card_iff.mpr ⟨x,y,hx,hy,hc.src_ne⟩
  have hl := h.shore_linked kc hc
  exact p.kc hl (hl.three_of_two hn) p.p3
    (lt_of_lt_of_le (by decide) (p.holes (card_pos.mp (by omega)))) hb

end CutBad
end Chroma.Frame
end

/- DirectPair -/
section
/-! With two direct crossing edges, a finite rooted colouring at the
second port of the deletion is incompatible with a finite rooted
colouring on the opposite shore of a bad cut. -/
namespace Chroma.Frame
open Finset

variable {V : Type} {G H : Frame V} {x y z w : V} {c : V → Hue} {s t a b : Hue}

private theorem finite_choices : ∀ a b d t : Hue,
    a ≠ topHue → b ≠ topHue → d ≠ topHue → t ≠ topHue →
    a ≠ b → d ≠ a → d ≠ b → d ≠ t → t = a ∨ t = b := by decide +kernel

/-- If the top hue does not work, both finite alternatives do. -/
theorem Valid.front_other (h : G.Valid c) (hd : (G.nb y).card = 2)
    (hc : c y ≠ topHue) (hb : ¬ G.Front c y topHue)
    (ht : t ≠ topHue) (hne : c y ≠ t) : G.Front c y t := by
  obtain ⟨a,b,hab,ha,hb'⟩ := two_allow h y
  have fa : G.Front c y a := ⟨ha.1,by rw [ite_eq_left hd]; exact ha.2 hd⟩
  have fb : G.Front c y b := ⟨hb'.1,by rw [ite_eq_left hd]; exact hb'.2 hd⟩
  have h₁ : a ≠ topHue := fun e => hb (e ▸ fa)
  have h₂ : b ≠ topHue := fun e => hb (e ▸ fb)
  rcases finite_choices a b (c y) t h₁ h₂ hc ht hab ha.1 hb'.1 hne with e|e
  · exact e.symm ▸ fa
  · exact e.symm ▸ fb

theorem Rooted.front_other (h : G.Rooted c y s) (hb : ¬ G.Filled)
    (hd : (G.nb y).card = 2) (hc : c y ≠ topHue) (ht : t ≠ topHue) (hne : c y ≠ t) :
    G.Front c y t := by
  have hh : G.BiRooted c y y s s := ⟨h.1,h.2.1,h.2.1,fun z hz hn _ => h.2.2 z hz hn⟩
  apply (hh.valid hd hd).front_other hd hc _ ht hne
  intro he
  have hr : G.Rooted c y topHue := ⟨h.1,he,h.2.2⟩
  exact hb ⟨c,hr.marked_top hd.le⟩

private theorem third_finite : ∀ a b : Hue, ∃ d : Hue,
    d ≠ topHue ∧ a ≠ d ∧ b ≠ d := by decide +kernel

/-- Permute two finite prescribed colours. The first must be allowed
at a top port and the second must avoid one fixed finite colour. -/
theorem Valid.match_top_left (h : G.Valid c) (hd : (G.nb x).card = 2)
    (hx : c x = topHue) (ha : a ≠ topHue) (hb : b ≠ topHue) (t : Hue) :
    ∃ e : Equiv.Perm Hue, e topHue = topHue ∧ G.Front c x (e a) ∧ t ≠ e b := by
  obtain ⟨p,q,hpq,hp,hq⟩ := two_allow h x
  have fp : G.Front c x p := ⟨hp.1,by rw [ite_eq_left hd]; exact hp.2 hd⟩
  have fq : G.Front c x q := ⟨hq.1,by rw [ite_eq_left hd]; exact hq.2 hd⟩
  have hp' : p ≠ topHue := fun e => hp.1 (hx.trans e.symm)
  have hq' : q ≠ topHue := fun e => hq.1 (hx.trans e.symm)
  by_cases he : a = b
  · subst b
    obtain ⟨v,hv,hf,hne⟩ : ∃ v, v ≠ topHue ∧ G.Front c x v ∧ t ≠ v := by
      by_cases ht : t = p
      · exact ⟨q,hq',fq,ht.symm ▸ hpq⟩
      · exact ⟨p,hp',fp,ht⟩
    refine ⟨Equiv.swap a v,Equiv.swap_apply_of_ne_of_ne ha.symm hv.symm,?_⟩
    rw [Equiv.swap_apply_left]
    exact ⟨hf,hne⟩
  obtain ⟨v,hv,hpv,htv⟩ := third_finite p t
  obtain ⟨e,he',h₁,h₂⟩ := move_finite_pair ha hb hp' hv he hpv
  exact ⟨e,he',by rw [h₁]; exact fp,by rw [h₂]; exact htv⟩

/-- Restore a deleted port at the top hue. The other port retains all
finite alternatives, since accepting the top hue would fill the deletion. -/
theorem Soft.restore_finite [DecidableEq V] (h : (G.minus x).Soft y)
    (hb : ¬ (G.minus x).Filled) (hne : x ≠ y)
    (hx : (G.nb x).card = 2) (hy : (G.nb y).card = 2) :
    ∃ c, G.Valid c ∧ c x = topHue ∧ c y ≠ topHue ∧
      (∀ t, t ≠ topHue → c y ≠ t → G.Front c y t) ∧
      ∀ v ∈ G.verts, v ≠ x → v ≠ y → G.Local c v := by
  obtain ⟨d,_,_,hd,hr⟩ := h
  obtain ⟨c,hc,ha,hp,_,hl⟩ := hr.restore_top hne hy
  have hc' : c y ≠ topHue := by rw [ha y hne.symm]; exact hd
  have hv : G.Valid c := by
    refine ⟨hp,fun v hm he => ?_⟩
    have hh := hl v hm (by rintro rfl; omega) (by rintro rfl; omega)
    rwa [Local,ite_eq_left he] at hh
  have hf : ¬ G.Front c y topHue := by
    intro he
    apply hb
    apply TopRoot.filled_erase
    apply topRoot_of_proper hp hc _ hx
    intro v hm hn
    by_cases e : v = y
    · subst v
      exact he.local_top hy.le
    exact hl v hm hn e
  exact ⟨c,hv,hc,hc',fun _ => hv.front_other hy hc' hf,hl⟩

theorem direct_pair_of_soft [DecidableEq V] (h : (G.minus x).Soft y) (hb : ¬ (G.minus x).Filled)
    (hs : H.Soft w) (hh : ¬ H.Filled) (hne : x ≠ y) (hne' : z ≠ w)
    (hx : (G.nb x).card = 2) (hy : (G.nb y).card = 2)
    (hz : (H.nb z).card = 2) (hw : (H.nb w).card = 2) : G.PairFit H x y z w 0 0 := by
  obtain ⟨c,hv,hcx,hcy,hf,hl⟩ := h.restore_finite hb hne hx hy
  obtain ⟨d,q,_,hd,hr⟩ := hs
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (H.nb z).card by omega)
  have hdz := ((hr.2.2 z (H.src hi) hne').front_top hz.le).1
  obtain ⟨e,he,fx,hne''⟩ := hv.match_top_left hx hcx hdz hd (c y)
  have hu : (e ∘ d) w ≠ topHue := he ▸ e.injective.ne hd
  have hr' := hr.permute e he
  have fw := hr'.front_other hh hw hu hcy hne''.symm
  have fz := (hr'.2.2 z (H.src hi) hne').front_top hz.le
  exact ⟨c,e ∘ d,e (d z),e (d w),topHue,c y,
    ⟨hv.1,fx,hf _ hu hne'',hl⟩,
    ⟨hr'.1,fz,fw,fun v hm _ hn => hr'.2.2 v hm hn⟩,
    armFit_zero.mpr ⟨fx.1,hcx,rfl⟩,armFit_zero.mpr ⟨hne'',rfl,rfl⟩⟩

end Chroma.Frame
end

/- ShoreCases -/
section
/-! The two-arm cut now has a good first shore and a bad second shore.
On a nontrivial root block both crossing arms are short. A noncycle
second shore forces both arms to be direct, and both root blocks on
the first shore to be odd cycles. -/
namespace Chroma.Frame
open Finset Board

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {S T : Finset V} {x y a b : V}

theorem Shade.ring_or_special (p : G.Shade) (h : G.Listed) (hl : G.Linked 2)
    (hn : 3 ≤ G.verts.card) : G.OddRing ∨ ∃ r : G.Routes, Special r := by
  rcases h with ho|⟨r,hs|ht⟩
  · exact .inl ho
  · exact .inr ⟨r,hs⟩
  · have := holes_two ht hl hn (card_pos.mp (by rw [board_joint_count ht]; decide))
    have := p.holes (card_pos.mp (by omega))
    omega

namespace CutBad
variable (h : CutBad R) (kc : G.Below) (hc : R.TwoCut S x y a b)
include h kc hc

theorem shore_three : 3 ≤ (G.restrict (R.zone S)).verts.card := by
  apply (h.shore_linked kc hc).three_of_two
  rw [G.restrict_verts hc.shore_ssub.1]
  exact one_lt_card_iff.mpr ⟨x,y,R.zone_in hc.left,R.zone_in hc.right,hc.src_ne⟩

theorem shore_cases (hb : ¬ (G.restrict (R.zone S)).Filled) :
    (G.restrict (R.zone S)).OddRing ∨ ∃ r : (G.restrict (R.zone S)).Routes, Special r :=
  (h.shade_of_cut kc hc).ring_or_special (h.shore_listed kc hc hb)
    (h.shore_linked kc hc) (h.shore_three kc hc)

theorem shore_topRoot (hb : ¬ (G.restrict (R.zone S)).Filled) :
    (G.restrict (R.zone S)).TopRoot x :=
  (topRoot_iff_restrict_erase hc.shore_ssub.1 hc.port_card).mpr (h.good_erase_of_bad kc hc hb)

theorem shore_soft (hb : ¬ (G.restrict (R.zone S)).Filled)
    (hn : ¬ (G.restrict (R.zone S)).OddRing) : (G.restrict (R.zone S)).Soft x := by
  obtain ⟨r,hr⟩ := (h.shore_cases kc hc hb).resolve_left hn
  exact hr.soft (h.shore_linked kc hc) (h.shore_three kc hc) x
    (by rw [G.restrict_verts hc.shore_ssub.1]; exact R.zone_in hc.left) hc.port_card.le

theorem minus_shade : ((G.restrict (R.zone S)).minus x).Shade :=
  (h.shade_of_cut kc hc).restrict (erase_subset x _)

variable (hf : (G.restrict (R.zone S)).Filled)
include hf

theorem bad_minus : ¬ ((G.restrict (R.zone S)).minus x).Filled := by
  rw [hc.minus_eq]
  exact (h.good_iff_bad_erase kc hc).mp hf

theorem bothTop_iff : (G.restrict (R.zone S)).BothTop x y ↔
    ¬ (G.restrict ((R.zone S).erase x)).Block {y} := by
  rw [← hc.minus_eq]
  exact (h.minus_shade kc hc).bothTop_iff_block (hc.minus_connected h.linked)
    (h.bad_minus kc hc hf) hc.src_ne hc.port_card hc.swap.port_card

theorem singleton_swap : (G.restrict ((R.zone S).erase x)).Block {y} ↔
    (G.restrict ((R.zone S).erase y)).Block {x} := by
  constructor
  · intro e
    by_contra he
    exact (h.bothTop_iff kc hc hf).mp ((h.bothTop_iff kc hc.swap hf).mpr he).swap e
  · intro e
    by_contra he
    exact (h.bothTop_iff kc hc.swap hf).mp ((h.bothTop_iff kc hc hf).mpr he).swap e

theorem bothTop_of_block (ht : (G.restrict ((R.zone S).erase x)).Block T)
    (hy : y ∈ T) (hs : 1 < T.card) : (G.restrict (R.zone S)).BothTop x y := by
  apply (h.bothTop_iff kc hc hf).mpr
  intro he
  rw [ht.eq_of_mem he hy (mem_singleton_self y),card_singleton] at hs
  contradiction

theorem width_of_bothTop (hp : (G.restrict (R.zone S)).BothTop x y) :
    R.width x a ≤ 1 ∧ R.width y b ≤ 1 := by
  have hb := (h.good_iff_other_bad kc hc).mp hf
  constructor
  · by_contra! hn
    exact h.no_pair hc (hp.long_fit (h.shore_topRoot kc hc.reverse hb)
      hc.dst_ne hc.reverse.swap.port_card (by omega) _)
  · by_contra! hn
    exact h.no_pair hc.swap (hp.swap.long_fit (h.shore_topRoot kc hc.reverse.swap hb)
      hc.dst_ne.symm hc.reverse.port_card (by omega) _)

theorem width_of_block (ht : (G.restrict ((R.zone S).erase x)).Block T)
    (hy : y ∈ T) (hs : 1 < T.card) : R.width x a ≤ 1 ∧ R.width y b ≤ 1 :=
  h.width_of_bothTop kc hc hf (h.bothTop_of_block kc hc hf ht hy hs)

variable (hn : ¬ (G.restrict (R.zone (G.joints \ S))).OddRing)
include hn

theorem nonring_bothTop : (G.restrict (R.zone S)).BothTop x y := by
  have hs := h.shore_soft kc hc.reverse.swap ((h.good_iff_other_bad kc hc).mp hf) hn
  refine (h.shore_states kc hc (h.shore_linked kc hc)
    ((h.good_iff_bad_erase kc hc).mp hf)).resolve_right fun he => ?_
  exact h.no_pair hc (pair_of_soft (.inl he) hs hc.dst_ne hc.reverse.port_card _)

theorem nonring_zero : R.width y b = 0 := by
  have hs := h.shore_soft kc hc.reverse.swap ((h.good_iff_other_bad kc hc).mp hf) hn
  by_contra he
  exact h.no_pair hc (pair_of_soft (.inr ⟨h.nonring_bothTop kc hc hf hn,he⟩)
    hs hc.dst_ne hc.reverse.port_card _)

theorem nonring_width : R.width x a = 0 ∧ R.width y b = 0 :=
  ⟨h.nonring_zero kc hc.swap hf hn,h.nonring_zero kc hc hf hn⟩

theorem nonring_no_soft : ¬ ((G.restrict (R.zone S)).minus x).Soft y := by
  intro hs
  have hb := (h.good_iff_other_bad kc hc).mp hf
  have hw := h.shore_soft kc hc.reverse.swap hb hn
  obtain ⟨hm,hn'⟩ := h.nonring_width kc hc hf hn
  apply h.no_pair hc
  rw [hm,hn']
  exact direct_pair_of_soft hs (h.bad_minus kc hc hf) hw hb hc.src_ne hc.dst_ne
    hc.port_card hc.swap.port_card hc.reverse.port_card hc.reverse.swap.port_card

theorem nonring_root (ht : (G.restrict ((R.zone S).erase x)).Block T) (hy : y ∈ T) :
    (G.restrict T).OddRing := by
  rw [← hc.minus_eq] at ht
  have hm := hc.minus_connected h.linked
  have hp := h.minus_shade kc hc
  have hd : (((G.restrict (R.zone S)).minus x).nb y).card ≤ 2 :=
    (card_le_card ((G.restrict (R.zone S)).restrict_sub _ _)).trans hc.swap.port_card.le
  have hr : (((G.restrict (R.zone S)).minus x).restrict T).OddRing := by
    by_contra he
    have hs := hp.nonring hm (h.bad_minus kc hc hf) ht he
    apply h.nonring_no_soft kc hc hf hn
    exact hm.soft_of_block hp.live ht hy hd (hs y (mem_inter.mpr ⟨ht.2.1 hy,hy⟩)
      ((card_le_card (((G.restrict (R.zone S)).minus x).restrict_sub _ _)).trans hd))
  rw [hc.minus_eq] at ht hr
  rwa [G.restrict_restrict (ht.2.1.trans inter_subset_right)] at hr

end CutBad
end Chroma.Frame
end

/- FakePair -/
section
/-! Replace a chain of marks by a shore that realizes each of its port states. -/
namespace Chroma

/-- Cutting between two consecutive colours splits an arm at any prescribed
index. One piece may have zero marks, in which case it is an edge. -/
theorem ArmFit.split {i m : ℕ} {a b c d : Hue} (h : ArmFit (i + m) a b c d) :
    ∃ u v, ArmFit i a b u v ∧ ArmFit m v u c d := by
  induction i generalizing a b with
  | zero =>
    rw [zero_add] at h
    exact ⟨b,a,armFit_zero.mpr ⟨h.1,rfl,rfl⟩,h⟩
  | succ i ih =>
    rw [Nat.succ_add,armFit_succ] at h
    obtain ⟨hab,hb,e,hae,hr⟩ := h
    obtain ⟨u,v,hu,hv⟩ := ih hr
    exact ⟨u,v,armFit_succ.mpr ⟨hab,hb,e,hae,hu⟩,hv⟩

namespace Frame
variable {V : Type} {G H : Frame V} {x y z w : V} {k : ℕ}

/-- A shore simulates the internal part of a chain of k marks. -/
def Fake (G : Frame V) (x y : V) (k : ℕ) : Prop :=
  ∀ a s b t : Hue, ArmFit k s a t b →
    ∃ c, G.BiRooted c x y s t ∧ c x = a ∧ c y = b

theorem Fake.swap (h : G.Fake x y k) : G.Fake y x k := by
  intro a s b t hf
  obtain ⟨c,hc,hx,hy⟩ := h b t a s hf.symm
  exact ⟨c,hc.swap,hy,hx⟩

theorem Fake.pairFit (h : G.Fake x y k)
    (hc : ∀ m > 0, ∃ d p q, H.BiRooted d z w p q ∧ ArmFit m (d z) p (d w) q)
    (hk : 0 < k) (i j : ℕ) : G.PairFit H x y z w i j := by
  obtain ⟨d,p,q,hd,hfit⟩ := hc (i + (k + j)) (by omega)
  obtain ⟨a,s,hi,hr⟩ := hfit.split
  obtain ⟨t,b,hk',hj⟩ := hr.split
  obtain ⟨c,hc',hx,hy⟩ := h a s b t hk'
  exact ⟨c,d,s,t,p,q,hc',hd,by rw [hx]; exact hi.symm,by rw [hy]; exact hj⟩

end Frame
end Chroma
end

/- FakeBasis -/
section
/-! A finite basis for the one-mark and two-mark simulations. -/
namespace Chroma.Frame
open Finset

variable {V : Type} {G : Frame V} {x y : V} {a s b t : Hue}

/-- The port colours and their outer sightings, in left-to-right pairs. -/
def PortState (G : Frame V) (x y : V) (a s b t : Hue) : Prop :=
  ∃ c, G.BiRooted c x y s t ∧ c x = a ∧ c y = b

theorem PortState.permute (h : G.PortState x y a s b t) (e : Equiv.Perm Hue)
    (he : e topHue = topHue) : G.PortState x y (e a) (e s) (e b) (e t) := by
  obtain ⟨c,hc,hx,hy⟩ := h
  exact ⟨e ∘ c,hc.permute e he,congrArg e hx,congrArg e hy⟩

/-- At a single mark at least one of the outer colours must be finite.
All finite outer colours coincide. -/
theorem Fake.one_iff (ha : a ≠ topHue) (hb : b ≠ topHue) (hab : a ≠ b) :
    G.Fake x y 1 ↔ G.PortState x y a b a b ∧ G.PortState x y a topHue a b ∧
      G.PortState x y a b a topHue := by
  constructor
  · intro h
    refine ⟨h _ _ _ _ (armFit_one.mpr ⟨hab.symm,hab.symm,ha,ha,rfl,?_⟩),
      h _ _ _ _ (armFit_one.mpr ⟨ha.symm,hab.symm,ha,ha,rfl,?_⟩),
      h _ _ _ _ (armFit_one.mpr ⟨hab.symm,ha.symm,ha,ha,rfl,?_⟩)⟩
    · exact (armCardTwo hb).mpr (.inl rfl)
    · exact (armCardTwo hb).mpr (.inr rfl)
    · rw [pair_comm b topHue,insert_idem,card_pair hb.symm]
  rintro ⟨h₁,h₂,h₃⟩ u s v t h
  obtain ⟨hs,ht,hu,_,rfl,hc⟩ := armFit_one.mp h
  change G.PortState x y u s u t
  by_cases htop : t = topHue
  · subst t
    have hst : s ≠ topHue := by
      rintro rfl
      simp at hc
    obtain ⟨e,he,h₀,h₁'⟩ := move_finite_pair ha hb hu hst hab hs.symm
    simpa only [he,h₀,h₁'] using h₃.permute e he
  obtain ⟨e,he,h₀,h₁'⟩ := move_finite_pair ha hb hu htop hab ht.symm
  rcases (armCardTwo htop).mp hc with rfl | rfl
  · simpa only [he,h₀,h₁'] using h₁.permute e he
  · simpa only [he,h₀,h₁'] using h₂.permute e he

/-- For two marks the outer colours can be chosen independently,
each either top or the opposite mark's finite colour. -/
theorem Fake.two_iff (ha : a ≠ topHue) (hb : b ≠ topHue) (hab : a ≠ b) :
    G.Fake x y 2 ↔ G.PortState x y a b b a ∧ G.PortState x y a topHue b a ∧
      G.PortState x y a b b topHue ∧ G.PortState x y a topHue b topHue := by
  constructor
  · intro h
    have give (s t : Hue) (hs : s = b ∨ s = topHue) (ht : t = a ∨ t = topHue) :
        G.PortState x y a s b t := by
      refine h _ _ _ _ ((armFit_even (by decide) (by decide)).mpr ⟨?_,?_,ha,hb,hab,hs,ht⟩)
      · rcases hs with rfl | rfl
        · exact hab.symm
        · exact ha.symm
      · rcases ht with rfl | rfl
        · exact hab
        · exact hb.symm
    exact ⟨give _ _ (.inl rfl) (.inl rfl),give _ _ (.inr rfl) (.inl rfl),
      give _ _ (.inl rfl) (.inr rfl),give _ _ (.inr rfl) (.inr rfl)⟩
  rintro ⟨h₁,h₂,h₃,h₄⟩ u s v t h
  obtain ⟨_,_,hu,hv,huv,hs,ht⟩ := (armFit_even (by decide) (by decide)).mp h
  obtain ⟨e,he,h₀,h₁'⟩ := move_finite_pair ha hb hu hv hab huv
  change G.PortState x y u s v t
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · simpa only [he,h₀,h₁'] using h₁.permute e he
  · simpa only [he,h₀,h₁'] using h₃.permute e he
  · simpa only [he,h₀,h₁'] using h₂.permute e he
  · simpa only [he,h₀,h₁'] using h₄.permute e he

end Chroma.Frame
end

/- FivePorts -/
section
/-! Two families of boundary colours for the five arms with lengths 00011. -/
namespace Chroma.Frame

variable {V : Type}

def FivePorts (G : Frame V) (x y : V) : Prop :=
  (∀ s t : Hue, (s = 2 ∨ s = topHue) → (t = 0 ∨ t = topHue) → G.PortState x y 0 s 1 t) ∧
  (∀ s t : Hue, (s = 1 ∨ s = 2) → (t = 0 ∨ t = 2) → G.PortState x y topHue s 1 t)

end Chroma.Frame
end

/- OppositeRing -/
section
/-! A cycle block containing one port after the other is deleted
contains both ends of every bridge in the opposite deletion. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {S T U W : Finset V} {x y u v : V}

theorem Linked.minus_of_port (hl : G.Linked 2) (hd : (G.nb x).card = 2) :
    (G.minus x).Linked 1 := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (G.nb x).card by omega)
  apply hl.restrict_small_cross (erase_subset _ _)
  rw [← sdiff_singleton_eq_erase,G.cross_compl (singleton_subset_iff.mpr (G.src hz)),
    G.cross_single,hd]
  decide

theorem Block.contains_linked (hw : G.Block W) (ht : T ⊆ G.verts)
    (hl : (G.restrict T).Linked 2) (hu : u ∈ T) (hu' : u ∈ W) : T ⊆ W := by
  have he := linked_union hw.2.1 ht hw.2.2.1 hl hu' hu
  have hm := hw.2.2.2 _ (union_subset hw.2.1 ht) subset_union_left he
  exact hm ▸ (show T ⊆ W ∪ T from subset_union_right)

/-- Both neighbours of x are in W. A bridge in the deletion separates
those neighbours. The connected frame W minus x therefore uses the bridge. -/
theorem Linked.bridge_in_block (hl : G.Linked 2) (hd : (G.nb x).card = 2)
    (hw : (G.restrict W).Linked 2) (hdw : ((G.restrict W).nb x).card = 2)
    (h : (G.minus x).Bridge S u v) : u ∈ W ∧ v ∈ W := by
  obtain ⟨p,hp,hp'⟩ := hl.neighbor_in_bridge h
  obtain ⟨q,hq,hq'⟩ := hl.neighbor_in_bridge h.swap
  let H := (G.restrict W).minus x
  have he : (G.restrict W).nb x = G.nb x :=
    eq_of_subset_of_card_le (G.restrict_sub _ _) (by omega)
  have hm {z : V} (hz : z ∈ G.nb x) : z ∈ H.verts := by
    unfold H
    rw [(G.restrict W).minus_verts]
    exact mem_erase.mpr ⟨(G.ne hz).symm,(G.restrict W).sub (he.symm ▸ hz)⟩
  have hs : S ∩ H.verts ⊂ H.verts :=
    ⟨inter_subset_right,fun e => (mem_sdiff.mp hq).2 (mem_inter.mp (e (hm hq'))).1⟩
  obtain ⟨i,hi,j,hij,hj⟩ := (hw.minus_of_port hdw).exists_exit hs
    ⟨p,mem_inter.mpr ⟨hp,hm hp'⟩⟩
  have hj' : j ∉ S := fun e => hj (mem_inter.mpr ⟨e,H.sub hij⟩)
  obtain ⟨hix,hij',hjx⟩ := minus_mem.mp hij
  obtain ⟨rfl,rfl⟩ := h.only (mem_inter.mp hi).1 hj'
    (minus_mem.mpr ⟨hix,G.restrict_sub _ _ hij',hjx⟩)
  exact ⟨(G.restrict_mem.mp hij').1,(G.restrict_mem.mp hij').2.2⟩

theorem Linked.single_outside_ring (hl : G.Linked 2) (hd : (G.nb x).card = 2)
    (hw : (G.minus y).Block W) (hxw : x ∈ W) (hr : (G.restrict W).OddRing)
    (ht : (G.minus x).Block T) (hy : y ∉ T) (hmy : y ∈ (G.minus x).verts) :
    T.card = 1 := by
  by_contra hn
  have hc : 2 ≤ T.card := by have := card_pos.mpr ht.1; omega
  have ht' : T ⊆ G.verts.erase x := ht.2.1.trans inter_subset_right
  have hg : T ⊆ G.verts := ht'.trans (erase_subset _ _)
  have hty : T ⊆ G.verts.erase y :=
    fun z hz => mem_erase.mpr ⟨fun e => hy (e ▸ hz),hg hz⟩
  have hw' : W ⊆ G.verts.erase y := hw.2.1.trans inter_subset_right
  have hW := hw.2.2.1
  have hT := ht.2.2.1
  rw [minus,G.restrict_restrict hw'] at hW
  rw [minus,G.restrict_restrict ht'] at hT
  obtain ⟨S,u,v,h,hu,hs⟩ := (hl.minus_of_port hd).bridge_at_block ht (fun e => hy (e.symm ▸ hmy))
  have hwdeg (w : V) (hw : w ∈ W) : ((G.restrict W).nb w).card = 2 :=
    (hr.topRoot (mem_inter.mpr ⟨(mem_erase.mp (hw' hw)).2,hw⟩)).degree
  obtain ⟨huw,hvw⟩ := hl.bridge_in_block hd hW (hwdeg _ hxw) h
  have htw : T ⊆ W := hw.contains_linked
    (by rw [G.minus_verts]; exact hty) (by rw [minus,G.restrict_restrict hty]; exact hT) hu huw
  have hv : v ∉ T := fun e => (mem_sdiff.mp h.dst).2 (hs e)
  have hnb : (G.restrict T).nb u ⊂ (G.restrict W).nb u := by
    refine ⟨fun z hz => G.restrict_mem.mpr ⟨huw,G.restrict_sub _ _ hz,
      htw (G.restrict_mem.mp hz).2.2⟩,fun e => hv ?_⟩
    exact (G.restrict_mem.mp (e (G.restrict_mem.mpr
      ⟨huw,(minus_mem.mp h.edge).2.1,hvw⟩))).2.2
  have h₁ := hT.degree (by rwa [G.restrict_verts hg]) (mem_inter.mpr ⟨hg hu,hu⟩)
  have h₂ := card_lt_card hnb
  rw [hwdeg u huw] at h₂
  omega

end Chroma.Frame
end

/- FiveHeads -/
section
/-! The five specified arms exhaust every exit on the shore. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {S : Finset V} {x y u v a b : V} {L N T P Q : List V}

private theorem five_head_mem (hc : R.TwoCut S x y a b) (hu : u ∈ S) (p : G.Arm x u L) :
    L.headD u ∈ (G.restrict (R.zone S)).nb x := by
  refine G.restrict_mem.mpr ⟨R.zone_in hc.left,p.head_mem,?_⟩
  rwa [R.zone_touch hc.sub hc.left p.head_mem,(R.of_arm p).1]

private theorem five_pair (hc : R.TwoCut S x y a b)
    (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) (p : G.Arm x u P) (q : G.Arm x v Q) :
    (G.restrict (R.zone S)).nb x = {P.headD u,Q.headD v} := by
  have hn : P.headD u ≠ Q.headD v := fun e => hne (p.unique q e).1
  exact (eq_of_subset_of_card_le (insert_subset (five_head_mem hc hu p)
    (singleton_subset_iff.mpr (five_head_mem hc hv q))) (by rw [hc.port_card,card_pair hn])).symm

private theorem five_triple (p : G.Arm x u P) (q : G.Arm x v Q) (r : G.Arm x y L)
    (huv : u ≠ v) (huy : u ≠ y) (hvy : v ≠ y) :
    G.nb x = {P.headD u,Q.headD v,L.headD y} := by
  have h₁ : P.headD u ≠ Q.headD v := fun e => huv (p.unique q e).1
  have h₂ : P.headD u ≠ L.headD y := fun e => huy (p.unique r e).1
  have h₃ : Q.headD v ≠ L.headD y := fun e => hvy (q.unique r e).1
  symm
  refine eq_of_subset_of_card_le (insert_subset p.head_mem
    (insert_subset q.head_mem (singleton_subset_iff.mpr r.head_mem))) ?_
  rw [card_insert_of_notMem (by rw [mem_insert,mem_singleton,not_or]; exact ⟨h₁,h₂⟩),card_pair h₃]
  exact G.bound _

namespace FiveArms
variable (p : G.FiveArms x y u v L N T P Q) (hc : R.TwoCut S x y a b)
  (he : S = {x,u,v,y})
include p hc he

theorem heads :
    (G.restrict (R.zone S)).nb x = {P.headD u,Q.headD v} ∧
    (G.restrict (R.zone S)).nb y = {N.reverse.headD v,T.headD u} ∧
    (G.restrict (R.zone S)).nb u = {L.headD v,T.reverse.headD y,P.reverse.headD x} ∧
    (G.restrict (R.zone S)).nb v = {L.reverse.headD u,N.headD y,Q.reverse.headD x} := by
  have hu : u ∈ S := by simp [he]
  have hv : v ∈ S := by simp [he]
  refine ⟨five_pair hc hu hv p.uv.ne p.xu p.xv,
    five_pair hc.swap hv hu p.uv.ne.symm p.vy.reverse p.yu,?_,?_⟩
  · rw [hc.off_nb hu p.xu.ne.symm p.yu.ne.symm]
    exact five_triple p.uv p.yu.reverse p.xu.reverse p.vy.ne p.xv.ne.symm hc.src_ne.symm
  · rw [hc.off_nb hv p.xv.ne.symm p.vy.ne]
    exact five_triple p.uv.reverse p.vy p.xv.reverse p.yu.ne.symm p.xu.ne.symm hc.src_ne.symm

/-- It suffices to check a symmetric test on the five recorded arms. -/
theorem test {H : V → V → ℕ → Prop} (hs : ∀ ⦃i j m⦄, H i j m → H j i m)
    (hl : H u v L.length) (hn : H v y N.length) (ht : H y u T.length)
    (hp : H x u P.length) (hq : H x v Q.length)
    ⦃i j : V⦄ ⦃m : List V⦄ (q : G.Arm i j m) (hi : i ∈ S) (hj : j ∈ S) :
    H i j m.length := by
  obtain ⟨hx,hy,hu,hv⟩ := p.heads hc he
  have hh : m.headD j ∈ (G.restrict (R.zone S)).nb i := by
    refine G.restrict_mem.mpr ⟨R.zone_in hi,q.head_mem,?_⟩
    rwa [R.zone_touch hc.sub hi q.head_mem,(R.of_arm q).1]
  have use_arm {w : V} {k : List V} (r : G.Arm i w k)
      (eq : m.headD j = k.headD w) (h : H i w k.length) : H i j m.length := by
    obtain ⟨e,d⟩ := q.unique r eq
    rwa [e,d]
  rw [he,mem_insert,mem_insert,mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · rw [hx,mem_insert,mem_singleton] at hh
    exact hh.elim (fun e => use_arm p.xu e hp) (fun e => use_arm p.xv e hq)
  · rw [hu,mem_insert,mem_insert,mem_singleton] at hh
    rcases hh with e | e | e
    · exact use_arm p.uv e hl
    · exact use_arm p.yu.reverse e (by rw [List.length_reverse]; exact hs ht)
    · exact use_arm p.xu.reverse e (by rw [List.length_reverse]; exact hs hp)
  · rw [hv,mem_insert,mem_insert,mem_singleton] at hh
    rcases hh with e | e | e
    · exact use_arm p.uv.reverse e (by rw [List.length_reverse]; exact hs hl)
    · exact use_arm p.vy e hn
    · exact use_arm p.xv.reverse e (by rw [List.length_reverse]; exact hs hq)
  · rw [hy,mem_insert,mem_singleton] at hh
    rcases hh with e | e
    · exact use_arm p.vy.reverse e (by rw [List.length_reverse]; exact hs hn)
    · exact use_arm p.yu e ht

theorem marked (hp3 : G.P3) : 0 < L.length + N.length + T.length + P.length + Q.length := by
  by_contra hn
  have direct := p.test hc he (H := fun _ _ m => m = 0)
    (fun _ _ _ h => h) (by omega) (by omega) (by omega) (by omega) (by omega)
  have outside : R.zone S ⊆ S := by
    intro w hw
    rcases R.zone_mem.mp hw with h | ⟨i,hi,c,hc',hj,hm⟩
    · exact h
    have hn' := direct (R.arm (hc.sub hi) hc') hi hj
    rw [List.length_eq_zero_iff.mp hn'] at hm
    contradiction
  have hsub : S ⊂ G.joints :=
    ⟨hc.sub,fun h => hc.out₁ (h (R.dst_joint (hc.sub hc.left) hc.first))⟩
  have hb := hp3 _ (R.zone_ssub hsub) ⟨x,R.zone_in hc.left⟩
  rw [G.boundary_eq,R.zone_cross hc.sub,hc.count,
    sum_eq_zero (fun i hi => by rw [mem_joints.mp (hc.sub (outside hi))]; decide)] at hb
  contradiction

end FiveArms
end Chroma.Frame
end

/- ChannelDef -/
section
/-! Two channels meet a root block. A channel is either one arm, or
two arms with an intervening two-port shore. In the latter case the
arms are directed out of that shore. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V}

def DirectTo (G : Frame V) (u x : V) (D : Finset V) : Prop :=
  ∀ ⦃z : V⦄ ⦃l : List V⦄, z ∈ insert x D → G.Arm u z l → l = []

namespace Routes

def Channel (R : G.Routes) (x u : V) (D : Finset V) : Prop :=
  (D = ∅ ∧ ∃ L : List V, G.Arm x u L ∧ L.length ≤ 1) ∨
  ∃ (p q : V) (L M : List V), R.TwoCut D p q (L.headD x) (M.headD u) ∧
    G.Arm p x L ∧ G.Arm q u M ∧ L.length ≤ 1 ∧ M.length ≤ 1 ∧
    ¬ (G.restrict (R.zone D)).Filled

structure BridgesAt (R : G.Routes) (S U : Finset V) (x y u v : V) (D E : Finset V) : Prop where
  left : R.Channel x u D
  right : R.Channel x v E
  cover : S = insert x ((U ∩ S) ∪ D ∪ E)
  zone : R.zone (U ∩ S) = U
  hu : u ∈ U ∩ S
  hv : v ∈ U ∩ S
  hy : y ∈ U ∩ S
  outside : x ∉ U ∪ D ∪ E
  disj : Disjoint U D ∧ Disjoint U E ∧ Disjoint D E
  shape : (U = {y} ∧ u = y ∧ v = y ∧ (D.Nonempty ∨ E.Nonempty)) ∨ [u,v,y].Nodup
  direct : ¬ (G.restrict U).OddRing → G.DirectTo u x D ∧ G.DirectTo v x E
  single : U = {y} → G.DirectTo x u D ∧ G.DirectTo x v E

end Routes
end Chroma.Frame
end

/- RingArcs -/
section
/-! Split a cycle at two vertices and colour its two arcs independently. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {x y : V} {l r : List V}

/-- The lists run in the same direction, from x towards y, without the ends. -/
structure RingArcs (G : Frame V) (x y : V) (l r : List V) : Prop where
  left : G.Line y x l
  right : G.Line y x r
  ndl : (x :: (l ++ [y])).Nodup
  ndr : (x :: (r ++ [y])).Nodup
  disj : List.Disjoint l r
  cover : ∀ v ∈ G.verts, v ≠ x → v ≠ y → v ∈ l ∨ v ∈ r
  src : G.nb x = {l.headD y,r.headD y}
  dst : G.nb y = {l.reverse.headD x,r.reverse.headD x}
  dx : (G.nb x).card = 2
  dy : (G.nb y).card = 2

theorem RingArcs.swap (p : G.RingArcs x y l r) : G.RingArcs x y r l :=
  ⟨p.right,p.left,p.ndr,p.ndl,p.disj.symm,fun _ h e f => (p.cover _ h e f).symm,
    p.src.trans (pair_comm _ _),p.dst.trans (pair_comm _ _),p.dx,p.dy⟩

omit [DecidableEq V] in
private theorem ring_nodup (hne : x ≠ y) (hn : l.Nodup) (hx : x ∉ l) (hy : y ∉ l) :
    (x :: (l ++ [y])).Nodup := by
  refine List.nodup_cons.mpr ⟨by simp [hx,hne],List.nodup_append.mpr ⟨hn,by simp,?_⟩⟩
  intro v hv w hw he
  exact hy ((he.trans (List.mem_singleton.mp hw)) ▸ hv)

theorem Circle.arcs (p : G.Circle l) (hc : l.toFinset = G.verts)
    (hx : x ∈ G.verts) (hy : y ∈ G.verts) (hne : x ≠ y) :
    ∃ L R, G.RingArcs x y L R ∧ L.length + R.length + 2 = l.length := by
  have dx := p.degree (List.mem_toFinset.mp (hc.symm ▸ hx))
  have dy := p.degree (List.mem_toFinset.mp (hc.symm ▸ hy))
  obtain ⟨m,q,hf,hlen⟩ := p.reroot (List.mem_toFinset.mp (hc.symm ▸ hx))
  have hr : (x :: m).Nodup ∧ G.Line x x m ∧ G.nb x = {m.headD x,m.reverse.headD x} := by
    obtain ⟨u,v,t,e,_,nd,h,hnb⟩ := q
    rcases List.cons.inj e with ⟨rfl,rfl⟩
    refine ⟨nd,h,?_⟩
    rw [tube_lastD,List.getLastD]
    exact hnb
  obtain ⟨nd,line,hnb⟩ := hr
  have hcov := hf.trans hc
  have hym : y ∈ m := (List.mem_cons.mp (List.mem_toFinset.mp (hcov.symm ▸ hy))).resolve_left hne.symm
  obtain ⟨L,R,rfl⟩ := List.append_of_mem hym
  obtain ⟨pL,hy',_,pR⟩ := line.split_at
  obtain ⟨hnx,hn⟩ := List.nodup_cons.mp nd
  obtain ⟨hl,hrs,hd⟩ := List.nodup_append.mp hn
  obtain ⟨hyR,hr⟩ := List.nodup_cons.mp hrs
  have hxL : x ∉ L := fun h => hnx (List.mem_append_left _ h)
  have hxR : x ∉ R := fun h => hnx (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hyL : y ∉ L := fun h => hd y h y (List.mem_cons_self ..) rfl
  refine ⟨L,R.reverse,⟨pL,pR.reverse,ring_nodup hne hl hxL hyL,
    ring_nodup hne (List.nodup_reverse.mpr hr) (by simpa using hxR) (by simpa using hyR),
    ?_,?_,?_,?_,dx,dy⟩,?_⟩
  · exact fun {v} h k => hd v h v (List.mem_cons_of_mem _ (List.mem_reverse.mp k)) rfl
  · intro v hv hvx hvy
    rw [← hcov,List.mem_toFinset,List.mem_cons,List.mem_append,List.mem_cons] at hv
    exact (hv.resolve_left hvx).imp id (fun h => List.mem_reverse.mpr (h.resolve_left hvy))
  · rw [splitArm_head,splitArm_last] at hnb
    exact hnb
  · rwa [List.reverse_reverse]
  · rw [List.length_reverse,← hlen,List.length_cons,List.length_append,List.length_cons]
    omega

theorem OddRing.arcs (h : G.OddRing) (hx : x ∈ G.verts) (hy : y ∈ G.verts) (hne : x ≠ y) :
    ∃ L R, G.RingArcs x y L R ∧ L.length % 2 = 1 ∧ R.length % 2 = 0 := by
  obtain ⟨l,p,hc,ho⟩ := h
  obtain ⟨L,R,q,hl⟩ := p.arcs hc hx hy hne
  rw [Nat.odd_iff] at ho
  by_cases he : L.length % 2 = 0
  · exact ⟨R,L,q.swap,by omega,he⟩
  · exact ⟨L,R,q,by omega,by omega⟩

omit [DecidableEq V] in
private theorem ring_out (h : (x :: (l ++ [y])).Nodup) :
    x ∉ l ∧ y ∉ l ∧ x ≠ y := by
  obtain ⟨hx,hn⟩ := List.nodup_cons.mp h
  exact ⟨fun e => hx (List.mem_append_left _ e),
    fun e => (List.nodup_append.mp hn).2.2 y e y (List.mem_singleton.mpr rfl) rfl,
    fun e => hx (List.mem_append_right _ (List.mem_singleton.mpr e))⟩

omit [DecidableEq V] in
private theorem ring_head_out (h : List.Disjoint l r) (hy : y ∉ r) : l.headD y ∉ r := by
  cases l with
  | nil => exact hy
  | cons v l => exact h (List.mem_cons_self ..)

/-- The colours of the first and last vertices on each arc determine both
port conditions. In particular an empty arc gives the opposite endpoint. -/
theorem RingArcs.paint (h : G.RingArcs x y l r) {a b c d p q s t : Hue}
    (hl : ArmFit l.length a b c d) (hr : ArmFit r.length a p c q)
    (hs : a ≠ s) (ht : c ≠ t)
    (hsc : ({s,b,p} : Finset Hue).card = 2) (htc : ({t,d,q} : Finset Hue).card = 2) :
    ∃ f, G.BiRooted f x y s t ∧ f x = a ∧ f y = c := by
  obtain ⟨hxl,hyl,hxy⟩ := ring_out h.ndl
  obtain ⟨hxr,hyr,_⟩ := ring_out h.ndr
  let f : V → Hue := fun v => if v = x then a else c
  have fx : f x = a := ite_eq_left rfl
  have fy : f y = c := ite_eq_right hxy.symm
  have fitl : ArmFit l.length (f x) b (f y) d := by rw [fx,fy]; exact hl
  obtain ⟨g,hg,gb,gd,gi⟩ := h.left.realize h.ndl fitl
  have gx := (hg x hxl).trans fx
  have gy := (hg y hyl).trans fy
  have fitr : ArmFit r.length (g x) p (g y) q := by rw [gx,gy]; exact hr
  obtain ⟨k,hk,kp,kq,ki⟩ := h.right.realize h.ndr fitr
  have kx := (hk x hxr).trans gx
  have ky := (hk y hyr).trans gy
  have kb := (hk _ (ring_head_out h.disj hyr)).trans gb
  have hd : List.Disjoint l.reverse r := fun _ hw => h.disj (List.mem_reverse.mp hw)
  have kd := (hk _ (ring_head_out hd hxr)).trans gd
  have kj := gi.congr_line h.left (hk x hxr) (hk y hyr) (fun z hz => hk z (h.disj hz))
  have rest (v : V) (hv : v ∈ G.verts) (hvx : v ≠ x) (hvy : v ≠ y) :
      (∀ w ∈ G.nb v, k v ≠ k w) ∧ G.Local k v := by
    rcases h.cover v hv hvx hvy with he | he
    · rw [Local,h.left.degree he,ite_eq_right (by decide : 2 ≠ 3)]
      exact kj v he
    · rw [Local,h.right.degree he,ite_eq_right (by decide : 2 ≠ 3)]
      exact ki v he
  refine ⟨k,⟨?_,?_,?_,fun v hv hvx hvy => (rest v hv hvx hvy).2⟩,kx,ky⟩
  · intro v w hw
    by_cases hvx : v = x
    · subst v
      rw [h.src,mem_insert,mem_singleton] at hw
      rw [kx]
      rcases hw with rfl | rfl
      · rw [kb]; exact hl.1
      · rw [kp]; exact hr.1
    by_cases hvy : v = y
    · subst v
      rw [h.dst,mem_insert,mem_singleton] at hw
      rw [ky]
      rcases hw with rfl | rfl
      · rw [kd]; exact hl.2.1
      · rw [kq]; exact hr.2.1
    exact (rest v (G.src hw) hvx hvy).1 _ hw
  · rw [Front,ite_eq_left h.dx,h.src,image_insert,image_singleton,kx,kb,kp]
    exact ⟨hs,hsc⟩
  · rw [Front,ite_eq_left h.dy,h.dst,image_insert,image_singleton,ky,kd,kq]
    exact ⟨ht,htc⟩

end Chroma.Frame
end

/- FiveInner -/
section
/-! Realizing a two-port state by specifying the colours at the joints
and the two sightings along each internal arm. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {S : Finset V} {x y a b : V} {f : V → Hue} {r : V → V → Hue} {s t : Hue}

theorem Routes.TwoCut.port_inside (hc : R.TwoCut S x y a b)
    (fit : ∀ ⦃i j : V⦄ ⦃m : List V⦄, G.Arm i j m → i ∈ S → j ∈ S →
      ArmFit m.length (f i) (r i j) (f j) (r j i))
    (hs : f x ≠ s) (ht : f y ≠ t)
    (hx : (insert s (((G.restrict (R.zone S)).nb x).image (fun z => r x (R.dst x z)))).card = 2)
    (hy : (insert t (((G.restrict (R.zone S)).nb y).image (fun z => r y (R.dst y z)))).card = 2)
    (other : ∀ i ∈ S, i ≠ x → i ≠ y →
      (((G.restrict (R.zone S)).nb i).image (fun z => r i (R.dst i z))).card = 2) :
    (G.restrict (R.zone S)).PortState x y (f x) s (f y) t := by
  obtain ⟨g,hg,hp⟩ := R.realize_inside fit
  have fixed (i : V) (hi : i ∈ S) : g i = f i := hg i (.inr (hc.sub hi))
  have sight (i : V) (hi : i ∈ S) (z : V) (hz : z ∈ (G.restrict (R.zone S)).nb i) :
      g z = r i (R.dst i z) ∧ g i ≠ g z := by
    obtain ⟨_,he,hm⟩ := G.restrict_mem.mp hz
    have hj := (R.zone_touch hc.sub hi he).mp hm
    have p := R.arm (hc.sub hi) he
    have e := (hp p hi hj).1
    rw [R.head (hc.sub hi) he] at e
    exact ⟨e,by rw [fixed i hi,e]; exact (fit p hi hj).1⟩
  have image_eq (i : V) (hi : i ∈ S) :
      ((G.restrict (R.zone S)).nb i).image g =
        ((G.restrict (R.zone S)).nb i).image (fun z => r i (R.dst i z)) :=
    image_congr fun z hz => (sight i hi z hz).1
  have mark (v : V) (hv : v ∈ R.zone S) (hn : v ∉ S) :
      (∀ z ∈ G.nb v, g v ≠ g z) ∧ (G.restrict (R.zone S)).Local g v := by
    obtain ⟨i,hi,c,he,hj,hm⟩ := (R.zone_mem.mp hv).resolve_left hn
    have p := R.arm (hc.sub hi) he
    rw [Local,G.restrict_nb hv,inter_eq_left.mpr (R.zone_inside hc.sub hv hn),
      p.degree hm,ite_eq_right (by decide : 2 ≠ 3)]
    exact (hp p hi hj).2 v hm
  refine ⟨g,⟨?_,?_,?_,?_⟩,fixed x hc.left,fixed y hc.right⟩
  · intro i z hz
    by_cases hi : i ∈ S
    · exact (sight i hi z hz).2
    exact (mark i (G.restrict_mem.mp hz).1 hi).1 z (G.restrict_mem.mp hz).2.1
  · rw [Front,ite_eq_left hc.port_card,fixed x hc.left,image_eq x hc.left]
    exact ⟨hs,hx⟩
  · rw [Front,ite_eq_left hc.swap.port_card,fixed y hc.right,image_eq y hc.right]
    exact ⟨ht,hy⟩
  · intro v hv hvx hvy
    by_cases hi : v ∈ S
    · have hd : ((G.restrict (R.zone S)).nb v).card = 3 := by
        rw [hc.off_nb hi hvx hvy,mem_joints.mp (hc.sub hi)]
      rw [Local,ite_eq_left hd,image_eq v hi]
      exact other v hi hvx hvy
    exact (mark v (mem_inter.mp hv).2 hi).2

end Chroma.Frame
end

/- FivePaint -/
section
/-! The five-arm calculation needs a direct edge, a single mark for any
odd width, and two marks for any positive even width. -/
namespace Chroma.Frame
open Finset

def fiveLength (m : ℕ) : ℕ := if m = 0 then 0 else if m % 2 = 0 then 2 else 1

private theorem five_stretch {m : ℕ} {a b c d : Hue} (h : ArmFit (fiveLength m) a b c d) :
    ArmFit m a b c d := by
  by_cases hz : m = 0
  · subst m; exact h
  by_cases he : m % 2 = 0
  · rw [fiveLength,ite_eq_right hz,ite_eq_left he] at h
    exact (armFit_even (by omega) he).mpr ((armFit_even (by decide) (by decide)).mp h)
  rw [fiveLength,ite_eq_right hz,ite_eq_right he] at h
  by_cases ho : m = 1
  · subst m; exact h
  obtain ⟨hab,hcd,hb,hd,hbd,hac⟩ := armFit_one.mp h
  refine (armFit_odd (by omega) (by omega)).mpr ⟨hab,hcd,hb,hd,hbd,?_⟩
  by_cases hc : c = topHue
  · exact .inr (.inr hc)
  exact ((armCardTwo hc).mp hac).imp id Or.inl

/-- The four joint colours are listed in order x,u,v,y. Next come the
pairs of sightings along uv,vy,yu,xu,xv in their stated orientations. -/
def FiveColors (m n t p q : ℕ) (A B C D l l' i i' j j' k k' w w' : Hue) : Prop :=
  ArmFit m B l C l' ∧ ArmFit n C i D i' ∧ ArmFit t D j B j' ∧
  ArmFit p A k B k' ∧ ArmFit q A w C w' ∧
  ({l,j',k'} : Finset Hue).card = 2 ∧ ({l',i,w'} : Finset Hue).card = 2

instance (m n t p q : ℕ) (A B C D l l' i i' j j' k k' w w' : Hue) :
    Decidable (FiveColors m n t p q A B C D l l' i i' j j' k k' w w') := by
  unfold FiveColors
  infer_instance

def FiveFront (A k w s : Hue) : Prop := A ≠ s ∧ ({s,k,w} : Finset Hue).card = 2

instance (A k w s : Hue) : Decidable (FiveFront A k w s) := by
  unfold FiveFront
  infer_instance

variable {V : Type} {G : Frame V} {x y u v a b : V}

def FiveSolves (G : Frame V) (x y : V) (m n t p q : ℕ) : Prop :=
  ∀ A B C D l l' i i' j j' k k' w w' : Hue,
    FiveColors m n t p q A B C D l l' i i' j j' k k' w w' →
    ∀ s z, FiveFront A k w s → FiveFront D i' j z → G.PortState x y A s D z

variable [DecidableEq V] {R : G.Routes} {S : Finset V} {L N T P Q : List V}

theorem FiveArms.solve (p : G.FiveArms x y u v L N T P Q) (hc : R.TwoCut S x y a b)
    (he : S = {x,u,v,y}) :
    (G.restrict (R.zone S)).FiveSolves x y (fiveLength L.length)
      N.length T.length P.length Q.length := by
  intro A B C D l l' i i' j j' k k' w w' h s z hs hz
  obtain ⟨hl,hn,ht,hp,hq,hu,hv⟩ := h
  obtain ⟨mx,my,mu,mv⟩ := p.heads hc he
  let f (e : V) := if e = x then A else if e = y then D else if e = u then B else C
  let r (e d : V) :=
    if e = x then if d = u then k else w
    else if e = y then if d = v then i' else j
    else if e = u then if d = v then l else if d = y then j' else k'
    else if d = u then l' else if d = y then i else w'
  have fx : f x = A := by simp [f]
  have fy : f y = D := by simp [f,hc.src_ne.symm]
  have fu : f u = B := by simp [f,p.xu.ne.symm,p.yu.ne.symm]
  have fv : f v = C := by simp [f,p.xv.ne.symm,p.vy.ne,p.uv.ne.symm]
  have rxu : r x u = k := by simp [r]
  have rxv : r x v = w := by simp [r,p.uv.ne.symm]
  have ryu : r y u = j := by simp [r,hc.src_ne.symm,p.uv.ne]
  have ryv : r y v = i' := by simp [r,hc.src_ne.symm]
  have rux : r u x = k' := by simp [r,p.xu.ne.symm,p.yu.ne.symm,p.xv.ne,hc.src_ne]
  have ruy : r u y = j' := by simp [r,p.xu.ne.symm,p.yu.ne.symm,p.vy.ne.symm]
  have ruv : r u v = l := by simp [r,p.xu.ne.symm,p.yu.ne.symm]
  have rvx : r v x = w' := by
    simp [r,p.xv.ne.symm,p.vy.ne,p.uv.ne.symm,p.xu.ne,hc.src_ne]
  have rvy : r v y = i := by simp [r,p.xv.ne.symm,p.vy.ne,p.uv.ne.symm,p.yu.ne]
  have rvu : r v u = l' := by simp [r,p.xv.ne.symm,p.vy.ne,p.uv.ne.symm]
  rw [← fx,← fy]
  refine hc.port_inside (r := r) ?_ (by rw [fx]; exact hs.1) (by rw [fy]; exact hz.1) ?_ ?_ ?_
  · exact p.test hc he (H := fun e d m => ArmFit m (f e) (r e d) (f d) (r d e))
      (fun _ _ _ h => h.symm)
      (by rw [fu,ruv,fv,rvu]; exact five_stretch hl)
      (by rw [fv,rvy,fy,ryv]; exact hn)
      (by rw [fy,ryu,fu,ruy]; exact ht)
      (by rw [fx,rxu,fu,rux]; exact hp)
      (by rw [fx,rxv,fv,rvx]; exact hq)
  · rw [mx,image_insert,image_singleton,(R.of_arm p.xu).1,(R.of_arm p.xv).1,rxu,rxv]
    exact hs.2
  · rw [my,image_insert,image_singleton,(R.of_arm p.vy.reverse).1,(R.of_arm p.yu).1,ryv,ryu]
    exact hz.2
  · intro e hm hex hey
    rw [he,mem_insert,mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact (hex rfl).elim
    · rw [mu,image_insert,image_insert,image_singleton,(R.of_arm p.uv).1,
        (R.of_arm p.yu.reverse).1,(R.of_arm p.xu.reverse).1,ruv,ruy,rux]
      exact hu
    · rw [mv,image_insert,image_insert,image_singleton,(R.of_arm p.uv.reverse).1,
        (R.of_arm p.vy).1,(R.of_arm p.xv.reverse).1,rvu,rvy,rvx]
      exact hv
    · exact (hey rfl).elim

end Chroma.Frame
end

/- BlockDegree -/
section
/-! Deleting a vertex of degree two leaves a chain of blocks. Each
block has exactly two edges to its complement in the original frame. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {S T U : Finset V} {x y a b : V}

theorem Linked.cross_block_minus (hl : G.Linked 2) (hd : (G.nb x).card = 2)
    (ht : (G.minus x).Block T) : G.cross T = 2 := by
  let H := G.minus x
  have hmx : H.verts = G.verts.erase x := G.minus_verts x
  have hs (U : Finset V) (hu : U ∈ H.blocks) : U ⊆ G.verts.erase x := by
    rw [← hmx]
    exact (mem_blocks.mp hu).2.1
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (G.nb x).card by omega)
  have hx := G.src hq
  have hn : H.verts.Nonempty := ht.1.mono ht.2.1
  have h₁ (U : Finset V) (hu : U ∈ H.blocks) : 2 ≤ G.cross U :=
    hl U ⟨(hs U hu).trans (erase_subset _ _),fun e => notMem_erase _ _ (hs U hu (e hx))⟩
      (mem_blocks.mp hu).1
  have h₂ : ∑ U ∈ H.blocks, G.boundary U = H.holes + 2 * (H.blocks.card - 1) := by
    rw [← (show H.Linked 1 from hl.minus_of_port hd).sum_boundary_blocks hn]
    exact sum_congr rfl (fun U hu => (G.boundary_restrict (hs U hu)).symm)
  have h₃ : H.holes = 2 + ∑ w ∈ H.verts, (3 - (G.nb w).card) := by
    rw [hmx]
    change (G.restrict (G.verts.erase x)).holes = _
    rw [G.holes_restrict (erase_subset _ _),G.boundary_eq,← sdiff_singleton_eq_erase,
      G.cross_compl (singleton_subset_iff.mpr hx),G.cross_single,hd]
  have he : ∑ U ∈ H.blocks, G.cross U = ∑ _ ∈ H.blocks, 2 := by
    simp_rw [G.boundary_eq] at h₂
    rw [sum_add_distrib,H.sum_blocks] at h₂
    have := card_pos.mpr (H.blocks_nonempty hn)
    rw [sum_const,smul_eq_mul]
    omega
  have htm : T ∈ H.blocks := mem_blocks.mpr ht
  by_contra h
  have lt : ∑ _ ∈ H.blocks, 2 < ∑ U ∈ H.blocks, G.cross U :=
    sum_lt_sum h₁ ⟨T,htm,lt_of_le_of_ne (h₁ T htm) (Ne.symm h)⟩
  exact lt.ne he.symm

namespace Routes.TwoCut

variable (hc : R.TwoCut S x y a b)
include hc

theorem inner_nb {q : V} (hq : q ∈ R.zone S) (hx : q ≠ x) (hy : q ≠ y) :
    (G.restrict (R.zone S)).nb q = G.nb q := by
  by_cases h : q ∈ S
  · exact hc.off_nb h hx hy
  · rw [G.restrict_nb hq,inter_eq_left.mpr (R.zone_inside hc.sub hq h)]

theorem erased_block_cross (hl : (G.restrict (R.zone S)).Linked 2)
    (ht : (G.restrict ((R.zone S).erase x)).Block T) :
    G.cross T = 2 + if y ∈ T then 1 else 0 := by
  have hT : T ⊆ (R.zone S).erase x := ht.2.1.trans inter_subset_right
  have hs := hT.trans (erase_subset _ _)
  have le (q : V) (hq : q ∈ T) :
      (G.nb q \ T).card = (((G.restrict (R.zone S)).nb q) \ T).card +
        (if q = y then 1 else 0) := by
    by_cases hy : q = y
    · subst q
      have ho : b ∉ T := fun h => hc.swap.first_out (hs h)
      have he : b ∉ (G.restrict (R.zone S)).nb y \ T :=
        fun h => hc.swap.first_out (G.restrict_mem.mp (mem_sdiff.mp h).1).2.2
      rw [hc.swap.port_nb,insert_sdiff_of_notMem _ ho,card_insert_of_notMem he,ite_eq_left rfl]
    rw [hc.inner_nb (hs hq) (mem_erase.mp (hT hq)).1 hy,ite_eq_right hy,add_zero]
  have hx := hl.cross_block_minus hc.port_card (T := T) (by rwa [hc.minus_eq])
  rw [Frame.cross,sum_congr rfl le,sum_add_distrib,sum_ite_eq']
  change (G.restrict (R.zone S)).cross T + _ = _
  rw [hx]

theorem nonroot_block_size (hl : (G.restrict (R.zone S)).Linked 2)
    (ht : (G.restrict ((R.zone S).erase x)).Block T) (hy : y ∉ T)
    {q : V} (hq : q ∈ T) (hs : q ∈ S) : 1 < T.card := by
  by_contra hn
  have he := eq_of_subset_of_card_le (singleton_subset_iff.mpr hq)
    (by rw [card_singleton]; omega)
  have hd := hc.erased_block_cross hl ht
  rw [ite_eq_right hy,← he,G.cross_single,mem_joints.mp (hc.sub hs)] at hd
  contradiction

end Routes.TwoCut
end Chroma.Frame
end

/- CoupleFake -/
section
/-! Restoring a deleted vertex joins two ports of a three-port colouring.
The remaining port is disjoint from the restored vertex and its neighbours.
The two sets of normalized trials realize one mark or two consecutive marks. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {x y u v : V}

private theorem trial_restore_zero {s b t : Hue}
    (h : (G.minus x).Trial ![y,u,v] 0 s b t) (hs : (0 : Hue) ≠ s)
    (hx : (G.nb x).card = 2) (hne : x ≠ y) (hxy : y ∉ G.nb x) (hn : G.nb x = {u,v}) :
    ∃ d, G.BiRooted d x y s t ∧ d x = 0 ∧ d y = b := by
  obtain ⟨p,⟨c,hc⟩,hb,ht,hf,hcard⟩ := h
  have hu : u ∈ G.nb x := by rw [hn]; simp
  have hv : v ∈ G.nb x := by rw [hn]; simp
  let d := Function.update c x (0 : Hue)
  have dx : d x = 0 := Function.update_self _ _ _
  have da (z : V) (hz : z ≠ x) : d z = c z := Function.update_of_ne hz _ _
  have same (z : V) : ((G.minus x).nb z).image d = ((G.minus x).nb z).image c :=
    image_congr fun w hw => da w (minus_mem.mp hw).2.2
  have far {z : V} (hz : z ≠ x) (he : x ∉ G.nb z) : (G.minus x).nb z = G.nb z := by
    rw [G.minus_nb hz,erase_eq_of_notMem he]
  have near {z : V} (he : x ∈ G.nb z) : (G.minus x).Front c z 0 := by
    have hz := G.symm he
    rw [hn,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (hc.test 1 0).mpr (hf 1 (by decide))
    · exact (hc.test 2 0).mpr (hf 2 (by decide))
  refine ⟨d,⟨?_,?_,?_,?_⟩,dx,(da y hne.symm).trans ((hc.hue 0).trans hb)⟩
  · intro i j he
    by_cases hi : i = x
    · subst i
      rw [dx,da j (G.ne he).symm]
      exact (near (G.symm he)).1.symm
    by_cases hj : j = x
    · subst j
      rw [da i hi,dx]
      exact (near he).1
    rw [da i hi,da j hj]
    exact hc.proper (minus_mem.mpr ⟨hi,he,hj⟩)
  · have ep : (univ : Finset (Fin 3)).erase 0 = {1,2} := by decide
    rw [ep,image_insert,image_singleton] at hcard
    rw [Front,dx,ite_eq_left hx,hn,image_insert,image_singleton,
      da u (G.ne hu).symm,da v (G.ne hv).symm,show c u = (p 1).1 from hc.hue 1,
      show c v = (p 2).1 from hc.hue 2]
    exact ⟨hs,hcard⟩
  · rw [Front,da y hne.symm,← far hne.symm (fun e => hxy (G.symm e)),same]
    exact (hc.test 0 t).mpr ht
  · intro z hz hzx hzy
    by_cases he : x ∈ G.nb z
    · have eq : G.nb z = insert x ((G.minus x).nb z) := by
        rw [G.minus_nb hzx,insert_erase he]
      have hd : ((G.minus x).nb z).card = 2 ↔ (G.nb z).card = 3 := by
        rw [G.minus_nb hzx,card_erase_of_mem he]
        omega
      have him : (G.nb z).image d = insert 0 (((G.minus x).nb z).image c) := by
        rw [eq,image_insert,dx,same]
      have ha := (near he).2
      simp only [hd] at ha
      rw [Local,da z hzx,him,insert_comm topHue]
      exact ha
    · rw [Local,da z hzx,← far hzx he,same]
      refine hc.localize z (by rw [G.minus_verts]; exact mem_erase.mpr ⟨hzx,hz⟩) ?_
      intro i
      fin_cases i
      · exact hzy
      · exact fun e => he (G.symm ((show z = u from e).symm ▸ hu))
      · exact fun e => he (G.symm ((show z = v from e).symm ▸ hv))

/-- At the first port the two lists of trials are complete up to a permutation
of the three finite colours. Restoring the vertex realizes a whole list. -/
theorem PairChoice.fake (h : (G.minus x).PairChoice ![y,u,v])
    (hx : (G.nb x).card = 2) (hne : x ≠ y) (hxy : y ∉ G.nb x) (hn : G.nb x = {u,v}) :
    G.Fake x y 1 ∨ G.Fake x y 2 := by
  have use {r i j a s b t : Hue} (hh : (G.minus x).Trial ![y,u,v] 0 r i j)
      (hsa : s ≠ a) {e : Equiv.Perm Hue} (he : e topHue = topHue) (ha : e 0 = a)
      (hs : e r = s) (hb : e i = b) (ht : e j = t) :
      ∃ d, G.BiRooted d x y s t ∧ d x = a ∧ d y = b := by
    have hr : (0 : Hue) ≠ r := fun h' => hsa (by rw [← hs,← ha,h'])
    obtain ⟨d,hd,hdx,hdy⟩ := trial_restore_zero hh hr hx hne hxy hn
    have hd' := hd.permute e he
    rw [hs,ht] at hd'
    exact ⟨_,hd',by rw [Function.comp_apply,hdx,ha],by rw [Function.comp_apply,hdy,hb]⟩
  have move {a b : Hue} (ha : a ≠ topHue) (hb : b ≠ topHue) (hab : a ≠ b) :
      ∃ e : Equiv.Perm Hue, e topHue = topHue ∧ e 0 = a ∧ e 1 = b :=
    move_finite_pair (a := 0) (b := 1) (by decide) (by decide) ha hb (by decide) hab
  rcases h 0 with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃,h₄⟩
  · left
    intro a s b t hf
    obtain ⟨hsa,htb,ha,_,rfl,hc⟩ := armFit_one.mp hf
    by_cases ht : t = topHue
    · subst t
      have hs : s ≠ topHue := by rintro rfl; simp at hc
      obtain ⟨e,he,h0,h1⟩ := move ha hs hsa.symm
      exact use h₂ hsa he h0 h1 h0 he
    obtain ⟨e,he,h0,h1⟩ := move ha ht htb.symm
    rcases (armCardTwo ht).mp hc with rfl | rfl
    · exact use h₁ hsa he h0 h1 h0 h1
    · exact use h₃ hsa he h0 he h0 h1
  · right
    intro a s b t hf
    obtain ⟨hsa,_,ha,hb,hab,hs,ht⟩ := (armFit_even (m := 2) (by decide) (by decide)).mp hf
    obtain ⟨e,he,h0,h1⟩ := move ha hb hab
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact use h₁ hsa he h0 h1 h1 h0
    · exact use h₂ hsa he h0 h1 h1 he
    · exact use h₃ hsa he h0 he h1 h0
    · exact use h₄ hsa he h0 he h1 he

end Chroma.Frame
end

/- DoubleRing -/
section
/-! A bridgeless shore in which both deletions have an odd root cycle
has exactly two internal joints. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {U W : Finset V} {x y : V}

theorem Linked.holes_of_ring_block (hl : G.Linked 1) (hu : G.Block U)
    (hr : (G.restrict U).OddRing) (hs : ∀ T, G.Block T → T ≠ U → T.card = 1) :
    G.holes = G.verts.card := by
  have he : G.boundary U = U.card := by
    have eq (w : V) (hw : w ∈ U) : 3 - (G.nb w ∩ U).card = 1 := by
      rw [← G.restrict_nb hw,(hr.topRoot (mem_inter.mpr ⟨hu.2.1 hw,hw⟩)).degree]
    rw [boundary,sum_congr rfl eq,sum_const,smul_eq_mul,mul_one]
  have h (T : Finset V) (ht : T ∈ G.blocks) :
      G.boundary T = T.card + (if T ≠ U then 2 else 0) := by
    by_cases htu : T = U
    · subst T
      simp [he]
    rw [ite_eq_left htu]
    obtain ⟨v,rfl⟩ := card_eq_one.mp (hs T (mem_blocks.mp ht) htu)
    rw [G.boundary_single,card_singleton]
  have hn := hu.1.mono hu.2.1
  have hh := hl.sum_boundary_blocks hn
  have hf : G.blocks.filter (fun T => T ≠ U) = G.blocks.erase U := by
    ext T
    simp [and_comm]
  rw [sum_congr rfl h,sum_add_distrib,G.sum_card_blocks,← sum_filter,hf,
    sum_const,smul_eq_mul,card_erase_of_mem (mem_blocks.mpr hu)] at hh
  omega

theorem double_ring_joints (hl : G.Linked 2) (hne : x ≠ y)
    (hx : (G.nb x).card = 2) (hy : (G.nb y).card = 2)
    (hu : (G.minus x).Block U) (hyu : y ∈ U) (hru : (G.restrict U).OddRing)
    (hw : (G.minus y).Block W) (hxw : x ∈ W) (hrw : (G.restrict W).OddRing) :
    G.joints.card = 2 := by
  have hm := hl.minus_of_port hx
  have hmy := hu.2.1 hyu
  have hx' : x ∈ G.verts := (mem_inter.mp (hw.2.1 hxw)).1
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (G.nb y).card by omega)
  have hy' := G.src hq
  have hn := hl.three_of_two (one_lt_card_iff.mpr ⟨x,y,hx',hy',hne⟩)
  have hcount := hl.card_eq_holes_add_joints hn
  have hh := hm.holes_of_ring_block hu
    (by rwa [minus,G.restrict_restrict (hu.2.1.trans inter_subset_right)])
    (fun _ ht htu => hl.single_outside_ring hx hw hxw hrw ht
      (fun e => htu (ht.eq_of_mem hu e hyu)) hmy)
  have h := G.boundary_compl (singleton_subset_iff.mpr hx')
  rw [G.boundary_single,G.cross_single,hx,sdiff_singleton_eq_erase] at h
  rw [minus,G.holes_restrict (erase_subset _ _),G.restrict_verts (erase_subset _ _),
    card_erase_of_mem hx'] at hh
  omega

theorem Linked.leaves_of_one_block (hl : G.Linked 1) (hu : G.Block U)
    (hs : ∀ T, G.Block T → T ≠ U → T.card = 1) (hi : G.NoAdjacentSingletons) :
    ∀ z ∈ G.verts \ U, ∃ q ∈ U, G.nb z = {q} := by
  refine leaves_of_exits (by rwa [G.restrict_self]) (Subset.refl _) hu.1 hu.2.1 ?_
  intro q hq w hw he
  rw [G.restrict_self] at hw
  obtain ⟨S,h⟩ := hl.bridge_of_exit hu hq hw he
  apply h.swap.nb_of_small hi
  rintro ⟨T,ht,hc,hsub⟩
  have hne : T ≠ U := by
    rintro rfl
    exact (mem_sdiff.mp (hsub hq)).2 h.src
  exact hc.ne' (hs T ht hne)

end Chroma.Frame
end

/- BlockZone -/
section
/-! Each block of a deleted shore meets its original joints in a set
whose full zone is exactly that block, provided the set is nonempty. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {S T U : Finset V} {x y a b u v q : V}

/-- A subframe of minimum degree two contains both ends of every
arm whose interior it meets. Here we follow the arm back to its start. -/
theorem Line.start_of_two {l : List V} (p : G.Line y x l)
    (hd : ∀ w ∈ T, 2 ≤ ((G.restrict T).nb w).card) (hv : v ∈ l) (ht : v ∈ T) :
    x ∈ T := by
  induction l generalizing x with
  | nil => simp at hv
  | cons w l ih =>
    have hw : w ∈ T := (List.mem_cons.mp hv).elim (fun e => e ▸ ht)
      (ih p.2.2.2)
    have he := eq_of_subset_of_card_le (G.restrict_sub T w)
      ((p.degree (List.mem_cons_self ..)).le.trans (hd w hw))
    exact (G.restrict_mem.mp (show x ∈ (G.restrict T).nb w by
      rw [he]; exact G.symm p.1)).2.2

/-- If a set of minimum degree two inside a zone has at most three exits, it
already contains the full zone on its own joints. Indeed, any extra
vertices in that zone would force at least four exits. -/
theorem Routes.zone_eq_of_three (R : G.Routes) (hl : G.Linked 2)
    (hs : S ⊂ G.joints) (ht : T ⊆ R.zone S) (hn : (T ∩ S).Nonempty)
    (hd : ∀ w ∈ T, 2 ≤ ((G.restrict T).nb w).card) (hc : G.cross T ≤ 3) :
    R.zone (T ∩ S) = T := by
  have hD : T ∩ S ⊂ G.joints :=
    ⟨inter_subset_right.trans hs.1,fun h => hs.2 (h.trans inter_subset_right)⟩
  have hU := R.zone_ssub hD
  have hsub : T ⊆ R.zone (T ∩ S) := by
    intro w hw
    rcases R.zone_mem.mp (ht hw) with h | ⟨i,hi,c,hc,hj,h⟩
    · exact R.zone_in (mem_inter.mpr ⟨hw,h⟩)
    have p := R.arm (hs.1 hi) hc
    exact R.zone_mem.mpr (.inr ⟨i,mem_inter.mpr ⟨p.line.start_of_two hd h hw,hi⟩,c,hc,
      mem_inter.mpr ⟨p.reverse.line.start_of_two hd (List.mem_reverse.mpr h) hw,hj⟩,h⟩)
  refine Subset.antisymm ?_ hsub
  by_contra hn'
  obtain ⟨w,hw,hwt⟩ := not_subset.mp hn'
  let A := R.zone (T ∩ S)
  have hex : (G.restrict A).cross T = G.cross (A \ T) := by
    rw [← (G.restrict A).cross_compl (show T ⊆ (G.restrict A).verts by
      rw [G.restrict_verts hU.1]; exact hsub),G.restrict_verts hU.1]
    refine sum_congr rfl ?_
    intro z hz
    obtain ⟨hz,he⟩ := mem_sdiff.mp hz
    rw [G.restrict_nb hz,inter_eq_left.mpr
      (R.zone_inside hD.1 hz (fun h => he (mem_inter.mp h).1))]
  have h₁ : 2 ≤ G.cross A := hl _ hU (hn.mono R.zone_in)
  have h₂ : 2 ≤ G.cross (A \ T) :=
    hl _ ⟨sdiff_subset.trans hU.1,fun h => hU.2 (h.trans sdiff_subset)⟩
      ⟨w,mem_sdiff.mpr ⟨hw,hwt⟩⟩
  have he : G.cross T + G.cross (A \ T) = 2 * (G.restrict A).cross T + G.cross A :=
    G.cross_partition hU.1 hsub
  omega

theorem Block.inside_degree (h : (G.restrict S).Block T) (hc : 1 < T.card)
    (hw : v ∈ T) : 2 ≤ ((G.restrict T).nb v).card := by
  have h₁ := h.2.2.1
  rw [G.restrict_restrict (h.2.1.trans inter_subset_right)] at h₁
  have hs : T ⊆ G.verts := h.2.1.trans inter_subset_left
  exact h₁.degree (by rw [G.restrict_verts hs]; omega) (mem_inter.mpr ⟨hs hw,hw⟩)

theorem Routes.zone_single_joint (R : G.Routes) (hq : q ∈ G.joints) : R.zone {q} = {q} := by
  refine Subset.antisymm ?_ R.zone_in
  intro v hv
  rcases R.zone_mem.mp hv with h|⟨i,hi,c,he,hj,_⟩
  · exact h
  · obtain rfl := mem_singleton.mp hi
    exact ((R.arm hq he).ne (mem_singleton.mp hj).symm).elim

namespace Routes.TwoCut
variable (hc : R.TwoCut S x y a b)
include hc

theorem block_zone (hl : G.Linked 2) (hX : (G.restrict (R.zone S)).Linked 2)
    (ht : (G.restrict ((R.zone S).erase x)).Block T) (hn : (T ∩ S).Nonempty) :
    R.zone (T ∩ S) = T := by
  by_cases hs : 1 < T.card
  · have hh : S ⊂ G.joints :=
      ⟨hc.sub,fun e => hc.out₁ (e (R.dst_joint (hc.sub hc.left) hc.first))⟩
    refine R.zone_eq_of_three hl hh
      ((ht.2.1.trans inter_subset_right).trans (erase_subset _ _)) hn
      (fun _ hv => ht.inside_degree hs hv) ?_
    rw [hc.erased_block_cross hX ht]
    split <;> decide
  have := card_pos.mpr ht.1
  obtain ⟨z,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
  obtain ⟨q,hq⟩ := hn
  obtain ⟨he,hm⟩ := mem_inter.mp hq
  obtain rfl := mem_singleton.mp he
  rw [inter_eq_left.mpr (singleton_subset_iff.mpr hm),R.zone_single_joint (hc.sub hm)]

theorem block_two (hl : G.Linked 2) (hX : (G.restrict (R.zone S)).Linked 2)
    (ht : (G.restrict ((R.zone S).erase x)).Block T) (hn : (T ∩ S).Nonempty)
    (hy : y ∉ T) : R.crossing (T ∩ S) = 2 := by
  rw [← R.zone_cross (inter_subset_right.trans hc.sub),hc.block_zone hl hX ht hn,
    hc.erased_block_cross hX ht,ite_eq_right hy]

theorem root_three (hl : G.Linked 2) (hX : (G.restrict (R.zone S)).Linked 2)
    (hu : (G.restrict ((R.zone S).erase x)).Block U) (hy : y ∈ U) :
    R.crossing (U ∩ S) = 3 := by
  rw [← R.zone_cross (inter_subset_right.trans hc.sub),
    hc.block_zone hl hX hu ⟨y,mem_inter.mpr ⟨hy,hc.right⟩⟩,
    hc.erased_block_cross hX hu,ite_eq_left hy]

theorem block_cut (hl : G.Linked 2) (hX : (G.restrict (R.zone S)).Linked 2)
    (ht : (G.restrict ((R.zone S).erase x)).Block T) (hn : (T ∩ S).Nonempty)
    (hy : y ∉ T) : ∃ p q c d, R.TwoCut (T ∩ S) p q c d := by
  have hs : T ∩ S ⊆ G.joints := inter_subset_right.trans hc.sub
  have he := hc.block_two hl hX ht hn hy
  obtain ⟨p,q,c,d,hp,hq,hc',hd,ho₁,ho₂,hsrc,hdst⟩ := R.crossing_two (R.stable hl) hs he
  exact ⟨p,q,c,d,hs,he,hp,hq,hc',hd,ho₁,ho₂,hsrc,hdst⟩

end Routes.TwoCut
end Chroma.Frame
end

/- FiveRows -/
section
/-! The local colour words of ease/SHORE.md, §5. The pairs following the
first four colours are first and last sightings, also for a direct edge.
The two orders of the inner joints are included in the odd case. -/
namespace Chroma.Frame
variable {V : Type} {G : Frame V} {x y : V} {m n t p q : ℕ}

theorem FiveSolves.first (h : G.FiveSolves x y 0 0 0 1 1) : G.FivePorts x y := by
  constructor
  · have k := h 0 0 3 1 3 0 1 3 0 1 1 1 1 1 (by decide)
    rintro s t (rfl | rfl) (rfl | rfl) <;> exact k _ _ (by decide) (by decide)
  · have k := h 3 0 2 1 2 0 1 2 0 1 2 2 1 1 (by decide)
    rintro s t (rfl | rfl) (rfl | rfl) <;> exact k _ _ (by decide) (by decide)

private theorem five_one {k w i j : Hue}
    (h : ∀ s z, FiveFront 0 k w s → FiveFront 0 i j z → G.PortState x y 0 s 0 z)
    (v : FiveFront 0 k w 2 ∧ FiveFront 0 k w topHue ∧
      FiveFront 0 i j 2 ∧ FiveFront 0 i j topHue) : G.Fake x y 1 := by
  obtain ⟨u,a,b,c⟩ := v
  exact (Fake.one_iff (a := 0) (b := 2) (by decide) (by decide) (by decide)).mpr
    ⟨h _ _ u b,h _ _ a b,h _ _ u c⟩

private theorem five_two_odd
    (h : G.FiveSolves x y 1 0 1 0 1 ∨ G.FiveSolves x y 1 1 0 1 0) : G.Fake x y 2 := by
  apply (Fake.two_iff (a := 0) (b := 1) (by decide) (by decide) (by decide)).mpr
  rcases h with h | h
  · have u := h 0 1 3 1 2 2 1 3 0 0 1 0 1 1 (by decide)
    have v := h 0 1 3 1 2 2 1 3 0 0 1 0 2 2 (by decide)
    exact ⟨v _ _ (by decide) (by decide),u _ _ (by decide) (by decide),
      v _ _ (by decide) (by decide),u _ _ (by decide) (by decide)⟩
  · have u := h 0 3 1 1 2 2 0 0 3 1 1 1 1 0 (by decide)
    have v := h 0 3 1 1 2 2 0 0 3 1 2 2 1 0 (by decide)
    exact ⟨v _ _ (by decide) (by decide),u _ _ (by decide) (by decide),
      v _ _ (by decide) (by decide),u _ _ (by decide) (by decide)⟩

private theorem five_two_even
    (h : G.FiveSolves x y 2 1 1 0 0 ∨ G.FiveSolves x y 2 0 0 1 1) : G.Fake x y 2 := by
  rcases h with h | h
  · have u := h 0 2 3 2 1 2 0 0 0 0 2 0 3 0 (by decide)
    have v := h 0 2 3 2 1 2 0 0 1 1 2 0 3 0 (by decide)
    exact (Fake.two_iff (a := 0) (b := 2) (by decide) (by decide) (by decide)).mpr
      ⟨v _ _ (by decide) (by decide),v _ _ (by decide) (by decide),
        u _ _ (by decide) (by decide),u _ _ (by decide) (by decide)⟩
  · have u := h 2 2 3 0 1 2 0 3 2 0 0 0 0 0 (by decide)
    have v := h 2 2 3 0 1 2 0 3 2 0 1 1 0 0 (by decide)
    exact (Fake.two_iff (a := 2) (b := 0) (by decide) (by decide) (by decide)).mpr
      ⟨v _ _ (by decide) (by decide),u _ _ (by decide) (by decide),
        v _ _ (by decide) (by decide),u _ _ (by decide) (by decide)⟩

theorem FiveSolves.rows (h : G.FiveSolves x y m n t p q) (hm : m ≤ 2)
    (short : n ≤ 1 ∧ t ≤ 1 ∧ p ≤ 1 ∧ q ≤ 1) (hy : (m+n+t) % 2 = 0)
    (hx : (m+p+q) % 2 = 0) (pos : 0 < m+n+t+p+q) :
    G.Fake x y 1 ∨ G.Fake x y 2 ∨
      (m = 0 ∧ n = 0 ∧ t = 0 ∧ p = 1 ∧ q = 1) ∨
      (m = 0 ∧ n = 1 ∧ t = 1 ∧ p = 0 ∧ q = 0) := by
  have ev (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (he : (a+b) % 2 = 0) :
      (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) := by omega
  have od (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (he : (1+a+b) % 2 = 0) :
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
  obtain ⟨hn,ht,hp,hq⟩ := short
  interval_cases m
  · rcases ev n t hn ht (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases ev p q hp hq (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · contradiction
    · exact .inr (.inr (.inl (by decide)))
    · exact .inr (.inr (.inr (by decide)))
    · exact .inl (five_one (h 0 3 0 0 0 3 1 1 1 1 1 1 1 1 (by decide)) (by decide))
  · rcases od n t hn ht hy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases od p q hp hq hx with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inr (.inl (five_two_odd (.inl h)))
    · exact .inl (five_one (h 0 0 3 0 1 1 0 3 2 2 2 2 3 0 (by decide)) (by decide))
    · exact .inl (five_one (h 0 3 0 0 1 1 2 2 3 0 3 0 2 2 (by decide)) (by decide))
    · exact .inr (.inl (five_two_odd (.inr h)))
  · rcases ev n t hn ht (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases ev p q hp hq (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl (five_one (h 0 2 3 0 1 2 0 3 2 0 2 0 3 0 (by decide)) (by decide))
    · exact .inr (.inl (five_two_even (.inr h)))
    · exact .inr (.inl (five_two_even (.inl h)))
    · exact .inl (five_one (h 0 0 3 0 2 0 1 1 1 1 1 1 1 1 (by decide)) (by decide))

end Chroma.Frame
end

/- ShortPort -/
section
/-! An arm meeting a deleted port cannot leave two consecutive
singleton blocks in the bad deletion. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {S : Finset V} {x y a b u v : V} {l m p q : List V}

theorem NoAdjacentSingletons.full_neighbor (h : G.NoAdjacentSingletons) (hx : G.Block {x})
    (he : y ∈ G.nb x) : (G.nb y).card = 3 := by
  obtain ⟨T,⟨ht,hy⟩,_⟩ := G.unique_block (G.sub he)
  have hc : 1 < T.card := by
    by_contra hn
    have := card_pos.mpr ht.1
    obtain ⟨w,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
    obtain rfl := mem_singleton.mp hy
    exact h hx ht he
  have hnx : x ∉ T := by
    intro hxt
    rw [ht.eq_of_mem hx hxt (mem_singleton_self x),card_singleton] at hc
    contradiction
  have hn := ht.three hc
  have hd := ht.2.2.1.degree (by omega) (mem_inter.mpr ⟨G.sub he,hy⟩)
  have hs : (G.restrict T).nb y ⊂ G.nb y :=
    ⟨G.restrict_sub T y,fun e => hnx (G.restrict_mem.mp (e (G.symm he))).2.2⟩
  have := card_lt_card hs
  have := G.bound y
  omega

theorem Arm.short_of_deletion (p : G.Arm x u l) (hx : x ∉ S)
    (hi : ∀ z ∈ l, z ∈ S) (hs : (G.restrict S).NoAdjacentSingletons) : l.length ≤ 1 := by
  cases l with
  | nil => simp
  | cons a l =>
    cases l with
    | nil => simp
    | cons b l =>
      have ha : a ∈ a :: b :: l := List.mem_cons_self ..
      have hb : b ∈ a :: b :: l := List.mem_cons_of_mem _ (List.mem_cons_self ..)
      have he : G.nb a = {x,b} := p.line.2.1
      have ha' : (G.restrict S).Block {a} := by
        apply block_singleton (mem_inter.mpr ⟨p.in_verts ha,hi a ha⟩)
        have hw : (G.restrict S).nb a ⊆ {b} := by
          intro w hw
          obtain ⟨_,hw,hm⟩ := G.restrict_mem.mp hw
          rw [he,mem_insert] at hw
          exact hw.resolve_left (fun e => hx (e ▸ hm))
        exact (card_le_card hw).trans (card_singleton b).le
      have h := hs.full_neighbor ha'
        (G.restrict_mem.mpr ⟨hi a ha,show b ∈ G.nb a by rw [he]; simp,hi b hb⟩)
      rw [G.restrict_full h,p.degree hb] at h
      contradiction

theorem CutBad.short_arm (h : CutBad R) (kc : G.Below) (hc : R.TwoCut S x y a b)
    (hf : (G.restrict (R.zone S)).Filled) (p : G.Arm x u l) (hu : u ∈ S) : l.length ≤ 1 := by
  have hb := (h.good_iff_bad_erase kc hc).mp hf
  have hp := h.minus_shade kc hc
  rw [hc.minus_eq] at hp
  apply p.short_of_deletion (notMem_erase _ _) _ ((hc.erase_linked h.linked).noAdjacentSingletons hp.live hb)
  exact fun z hz => mem_erase.mpr ⟨fun e => p.left_notMem (e ▸ hz),
    (R.arm_mem_zone_iff hc.sub p hz).mpr ⟨hc.left,hu⟩⟩

theorem Arm.only_third (hx : G.Arm u x l) (hy : G.Arm u y m)
    (hxy : x ≠ y) (hxv : x ≠ v) (hyv : y ≠ v)
    (hp : G.Arm u v p) (hq : G.Arm u v q) : p = q := by
  have hn := Board.SmallCore.full hx.head_mem hy.head_mem hp.head_mem
    (fun e => hxy (hx.unique hy e).1) (fun e => hxv (hx.unique hp e).1)
    (fun e => hyv (hy.unique hp e).1)
  have he := hq.head_mem
  rw [hn,mem_insert,mem_insert,mem_singleton] at he
  rcases he with h|h|h
  · exact (hxv (hx.unique hq h.symm).1).elim
  · exact (hyv (hy.unique hq h.symm).1).elim
  · exact (hp.unique hq h.symm).2

end Chroma.Frame
end

/- RingComplete -/
section
/-! An odd cycle with two ports can absorb an extra arm of any positive
width. The even arc needs a third finite hue when both arcs have marks
and the outer neighbour repeats the last hue on the odd arc. -/
namespace Chroma.Frame
open Finset

private theorem ring_third_hue : ∀ a b : Hue, ∃ d : Hue, d ≠ topHue ∧ a ≠ d ∧ b ≠ d :=
  by decide +kernel

private theorem ring_odd_fit {m : ℕ} {a b : Hue} (ha : a ≠ topHue) (hb : b ≠ topHue)
    (hab : a ≠ b) (ho : m % 2 = 1) : ArmFit m topHue b a b := by
  by_cases he : m = 1
  · rw [he,armFit_one]
    exact ⟨hb.symm,hab,hb,hb,rfl,by rw [insert_idem,card_pair ha.symm]⟩
  exact (armFit_odd (by omega) ho).mpr ⟨hb.symm,hab,hb,hb,rfl,.inr (.inl rfl)⟩

variable {V : Type} [DecidableEq V] {G : Frame V} {x y : V}

/-- With top at x and finite a at y, one can let x see a or b and y see
top or b. If the two ports are nonadjacent, y may see any colour except a. -/
theorem OddRing.ports (h : G.OddRing) (hx : x ∈ G.verts) (hy : y ∈ G.verts) (hne : x ≠ y)
    {a b s t : Hue} (ha : a ≠ topHue) (hb : b ≠ topHue) (hab : a ≠ b)
    (hs : s = a ∨ s = b) (ht : t = topHue ∨ t = b ∨ (x ∉ G.nb y ∧ t ≠ a)) :
    ∃ c, G.BiRooted c x y s t ∧ c x = topHue ∧ c y = a := by
  obtain ⟨l,r,p,ho,he⟩ := h.arcs hx hy hne
  have hs' : topHue ≠ s := by rcases hs with rfl | rfl <;> exact Ne.symm (by assumption)
  have ht' : a ≠ t := by
    rcases ht with rfl | rfl | h
    · exact ha
    · exact hab
    · exact h.2.symm
  have hs2 : ({s,b,a} : Finset Hue).card = 2 := by
    have hm : s ∈ ({b,a} : Finset Hue) := mem_insert.mpr (hs.symm.imp id mem_singleton.mpr)
    rw [insert_eq_of_mem hm,card_pair hab.symm]
  have fit := ring_odd_fit ha hb hab ho
  by_cases hz : r.length = 0
  · have hxy : x ∈ G.nb y := by
      have hr := p.right.reverse.head_mem
      rwa [List.length_eq_zero_iff.mp hz,List.reverse_nil,List.headD_nil] at hr
    have hr : ArmFit r.length topHue a a topHue := by
      rw [hz,armFit_zero]
      exact ⟨ha.symm,rfl,rfl⟩
    refine p.paint fit hr hs' ht' hs2 ?_
    have hm : t ∈ ({b,topHue} : Finset Hue) := by
      rw [mem_insert,mem_singleton]
      exact ht.elim Or.inr (fun u => .inl (u.resolve_right (fun z => z.1 hxy)))
    rw [insert_eq_of_mem hm,card_pair hb]
  have even_fit {d : Hue} (hd : d ≠ topHue) (had : a ≠ d) :
      ArmFit r.length topHue a a d :=
    (armFit_even (Nat.pos_of_ne_zero hz) he).mpr ⟨ha.symm,had,ha,hd,had,.inr rfl,.inl rfl⟩
  by_cases htb : t = b
  · obtain ⟨d,hd,had,hbd⟩ := ring_third_hue a b
    refine p.paint fit (even_fit hd had) hs' ht' hs2 ?_
    rw [htb,insert_idem,card_pair hbd]
  · refine p.paint fit (even_fit hb hab) hs' ht' hs2 ?_
    rw [insert_eq_of_mem (mem_singleton_self b),card_pair htb]

theorem OddRing.complete (h : G.OddRing) (hx : x ∈ G.verts) (hy : y ∈ G.verts)
    (hne : x ≠ y) (m : ℕ) (hm : 0 < m) :
    ∃ c s t, G.BiRooted c x y s t ∧ ArmFit m (c x) s (c y) t := by
  obtain ⟨s,hs,hfit⟩ : ∃ s : Hue, (s = 0 ∨ s = 1) ∧ ArmFit m topHue s 0 1 := by
    by_cases he : m % 2 = 0
    · exact ⟨0,.inl rfl,(armFit_even hm he).mpr (by decide)⟩
    · exact ⟨1,.inr rfl,ring_odd_fit (by decide) (by decide) (by decide) (by omega)⟩
  obtain ⟨c,hc,hcx,hcy⟩ := h.ports hx hy hne (by decide) (by decide) (by decide)
    hs (.inr (.inl rfl))
  exact ⟨c,s,1,hc,by rw [hcx,hcy]; exact hfit⟩

end Chroma.Frame
end

/- RingJoints -/
section
/-! Locate the two internal joints on both root cycles. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {S U W : Finset V} {x y a b : V}

theorem Linked.joints_in_ring (hl : G.Linked 2) (hj : G.joints.card = 2)
    (hs : U ⊂ G.verts) (hn : U.Nonempty) (hr : (G.restrict U).OddRing) : G.joints ⊆ U := by
  have hc (q : V) (h : q ∈ U) : (G.nb q \ U).card = if q ∈ G.joints then 1 else 0 := by
    have hd := (hr.topRoot (mem_inter.mpr ⟨hs.1 h,h⟩)).degree
    rw [G.restrict_nb h] at hd
    have := G.bound q
    have := card_sdiff_add_card_inter (G.nb q) U
    simp only [mem_joints]
    split <;> omega
  have he : G.cross U = (U ∩ G.joints).card := by
    rw [cross,sum_congr rfl hc,← sum_filter,sum_const,smul_eq_mul,mul_one]
    congr 1
  have h := hl _ hs hn
  rw [he,← hj] at h
  have eq := eq_of_subset_of_card_le inter_subset_right h
  exact eq ▸ (show U ∩ G.joints ⊆ U from inter_subset_left)

namespace Routes.TwoCut
variable (hc : R.TwoCut S x y a b)
include hc

theorem inner_joints : (G.restrict (R.zone S)).joints = S \ {x,y} := by
  ext q
  constructor
  · intro hq
    have hn := mem_joints.mp hq
    have hg : q ∈ G.joints := mem_joints.mpr ((congrArg Finset.card (G.restrict_full hn).symm).trans hn)
    refine mem_sdiff.mpr ⟨(R.zone_joint hc.sub hg).mp (mem_inter.mp (mem_filter.mp hq).1).2,?_⟩
    rw [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · rw [hc.port_card] at hn
      contradiction
    · rw [hc.swap.port_card] at hn
      contradiction
  · intro hq
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hq
    rw [mem_insert,mem_singleton,not_or] at hn
    rw [mem_joints,hc.off_nb hs hn.1 hn.2]
    exact mem_joints.mp (hc.sub hs)

theorem inner_set (hj : (G.restrict (R.zone S)).joints.card = 2) :
    ∃ u v, (G.restrict (R.zone S)).joints = {u,v} ∧ S = {x,u,v,y} ∧ [x,u,v,y].Nodup := by
  obtain ⟨u,v,huv,he⟩ := card_eq_two.mp hj
  have hu : u ∈ S \ {x,y} := by rw [← hc.inner_joints,he]; simp
  have hv : v ∈ S \ {x,y} := by rw [← hc.inner_joints,he]; simp
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hu hv
  refine ⟨u,v,he,?_,?_⟩
  · ext w
    rw [mem_insert,mem_insert,mem_insert,mem_singleton]
    constructor
    · intro h
      by_cases h' : w ∈ ({x,y} : Finset V)
      · rw [mem_insert,mem_singleton] at h'
        exact h'.elim Or.inl (fun e => .inr (.inr (.inr e)))
      have h'' := mem_sdiff.mpr ⟨h,h'⟩
      rw [← hc.inner_joints,he,mem_insert,mem_singleton] at h''
      exact .inr (h''.imp_right Or.inl)
    · rintro (rfl|rfl|rfl|rfl)
      · exact hc.left
      · exact hu.1
      · exact hv.1
      · exact hc.right
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
      List.nodup_nil,not_or]
    grind [src_ne]

theorem ring_on_shore (ht : (G.restrict ((R.zone S).erase x)).Block U)
    (hr : (G.restrict U).OddRing) : ((G.restrict (R.zone S)).restrict U).OddRing := by
  rw [← hc.minus_eq] at ht
  have hs : U ⊆ R.zone S := (ht.2.1.trans inter_subset_left).trans inter_subset_right
  rwa [G.restrict_restrict hs]

theorem inner_subset (hl : (G.restrict (R.zone S)).Linked 2)
    (hj : (G.restrict (R.zone S)).joints.card = 2)
    (ht : (G.restrict ((R.zone S).erase x)).Block U)
    (hr : (G.restrict U).OddRing) : (G.restrict (R.zone S)).joints ⊆ U := by
  apply hl.joints_in_ring hj _ ht.1 (hc.ring_on_shore ht hr)
  have hU : U ⊆ (R.zone S).erase x := ht.2.1.trans inter_subset_right
  rw [G.restrict_verts hc.shore_ssub.1]
  exact ⟨hU.trans (erase_subset _ _),fun e => notMem_erase _ _ (hU (e (R.zone_in hc.left)))⟩

end Routes.TwoCut

theorem CutBad.double_ring_inner (h : CutBad R) (kc : G.Below) (hc : R.TwoCut S x y a b)
    (hu : (G.restrict ((R.zone S).erase x)).Block U) (hyu : y ∈ U) (hru : (G.restrict U).OddRing)
    (hw : (G.restrict ((R.zone S).erase y)).Block W) (hxw : x ∈ W) (hrw : (G.restrict W).OddRing) :
    ∃ u v, S = {x,u,v,y} ∧ [x,u,v,y].Nodup ∧ u ∈ U ∧ v ∈ U ∧ u ∈ W ∧ v ∈ W := by
  have hl := h.shore_linked kc hc
  have hj := double_ring_joints hl hc.src_ne hc.port_card hc.swap.port_card
    (by rwa [hc.minus_eq]) hyu (hc.ring_on_shore hu hru)
    (by rwa [hc.swap.minus_eq]) hxw (hc.swap.ring_on_shore hw hrw)
  obtain ⟨u,v,he,hs,hd⟩ := hc.inner_set hj
  have h₁ := hc.inner_subset hl hj hu hru
  have h₂ := hc.swap.inner_subset hl hj hw hrw
  rw [he] at h₁ h₂
  exact ⟨u,v,hs,hd,h₁ (by simp),h₁ (by simp),h₂ (by simp),h₂ (by simp)⟩

end Chroma.Frame
end

/- RingThree -/
section
/-! Split an induced odd cycle containing exactly three original joints
into its three original arms. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {U : Finset V}
  {x y u v : V} {l : List V}

theorem Line.of_restrict (h : (G.restrict U).Line v u l)
    (hj : ∀ z ∈ l, z ∉ G.joints) : G.Line v u l := by
  induction l generalizing u with
  | nil => exact G.restrict_sub _ _ h
  | cons z l ih =>
    have hd := h.degree (List.mem_cons_self ..)
    have hn : (G.nb z).card ≠ 3 := fun e => hj z (List.mem_cons_self ..) (mem_joints.mpr e)
    have he : (G.restrict U).nb z = G.nb z :=
      eq_of_subset_of_card_le (G.restrict_sub U z) (by have := G.bound z; omega)
    rw [Line] at h ⊢
    exact ⟨G.restrict_sub _ _ h.1,he.symm.trans h.2.1,h.2.2.1,
      ih h.2.2.2 (fun w hw => hj w (List.mem_cons_of_mem _ hw))⟩

omit [DecidableEq V] in
private theorem ends_out (h : (u :: (l ++ [v])).Nodup) : u ∉ l ∧ v ∉ l := by
  obtain ⟨hu,hn⟩ := List.nodup_cons.mp h
  exact ⟨fun e => hu (List.mem_append_left _ e),
    fun e => (List.nodup_append.mp hn).2.2 v e v (List.mem_singleton.mpr rfl) rfl⟩

private theorem arc_arm (h : (G.restrict U).Line v u l) (hd : (u :: (l ++ [v])).Nodup)
    (hu : u ∈ G.joints) (hv : v ∈ G.joints) (hy : y ∉ l)
    (hj : ∀ z ∈ U, z ∈ G.joints → z = u ∨ z = v ∨ z = y) : G.Arm u v l := by
  refine ⟨mem_joints.mp hu,mem_joints.mp hv,hd,h.of_restrict ?_⟩
  intro z hz he
  obtain ⟨h₁,h₂⟩ := ends_out hd
  rcases hj z (mem_inter.mp (h.in_verts hz)).2 he with h|h|h
  · exact h₁ (h ▸ hz)
  · exact h₂ (h ▸ hz)
  · exact hy (h ▸ hz)

theorem OddRing.three_arms (h : (G.restrict U).OddRing)
    (hu : u ∈ U) (hv : v ∈ U) (hy : y ∈ U) (huv : u ≠ v) (huy : u ≠ y) (hvy : v ≠ y)
    (ju : u ∈ G.joints) (jv : v ∈ G.joints) (jy : y ∈ G.joints)
    (hj : ∀ z ∈ U, z ∈ G.joints → z = u ∨ z = v ∨ z = y) :
    ∃ L P Q : List V, G.Arm u v L ∧ G.Arm y u P ∧ G.Arm y v Q ∧
      (L.length + P.length + Q.length) % 2 = 0 := by
  have hm {q : V} (hq : q ∈ U) (hjq : q ∈ G.joints) : q ∈ (G.restrict U).verts :=
    mem_inter.mpr ⟨(mem_filter.mp hjq).1,hq⟩
  obtain ⟨L,R,p,hyr,ho⟩ : ∃ L R, (G.restrict U).RingArcs u v L R ∧ y ∈ R ∧
      (L.length + R.length) % 2 = 1 := by
    obtain ⟨L,R,p,h₁,h₂⟩ := h.arcs (hm hu ju) (hm hv jv) huv
    rcases p.cover y (hm hy jy) huy.symm hvy.symm with he|he
    · exact ⟨R,L,p.swap,he,by omega⟩
    · exact ⟨L,R,p,he,by omega⟩
  obtain ⟨P,Q,rfl⟩ := List.append_of_mem hyr
  obtain ⟨hP,_,_,hQ⟩ := p.right.split_at
  obtain ⟨hu',hv'⟩ := ends_out p.ndr
  have ndP : (u :: (P ++ [y])).Nodup := by
    have hd : ((u :: (P ++ [y])) ++ (Q ++ [v])).Nodup := by
      simpa only [List.cons_append,List.append_assoc,List.nil_append] using p.ndr
    exact (List.nodup_append.mp hd).1
  have ndQ : (y :: (Q ++ [v])).Nodup := by
    have hd := (List.nodup_cons.mp p.ndr).2
    rw [List.append_assoc,List.cons_append] at hd
    exact (List.nodup_append.mp hd).2.1
  have hp := arc_arm hP ndP ju jy (show v ∉ P from fun e => hv' (List.mem_append_left _ e))
    (fun z hz h' => (hj z hz h').imp_right Or.symm)
  have hq := arc_arm hQ ndQ jy jv
    (show u ∉ Q from fun e => hu' (List.mem_append_right _ (List.mem_cons_of_mem _ e)))
    (fun z hz h' => by rcases hj z hz h' with he|he|he
                       · exact .inr (.inr he)
                       · exact .inr (.inl he)
                       · exact .inl he)
  refine ⟨L,P.reverse,Q,arc_arm p.left p.ndl ju jv (fun e => p.disj e hyr) hj,
    hp.reverse,hq,?_⟩
  rw [List.length_append,List.length_cons] at ho
  rw [List.length_reverse]
  omega

end Chroma.Frame
end

/- CoupleSelect -/
section
/-! The other open port and the two neighbours of the deleted port are
three distinct vertices of degree two in a bridgeless deletion. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {x y : V}

theorem selected_of_minus (hne : x ≠ y) (hx : (G.nb x).card = 2)
    (hy : (G.nb y).card = 2) (hl : (G.minus x).Linked 2)
    (hj : (G.minus x).joints.Nonempty) (hp : (G.minus x).P3) (hb : ¬ (G.minus x).Filled) :
    y ∉ G.nb x ∧ ∃ u v, G.nb x = {u,v} ∧ (G.minus x).Selected ![y,u,v] := by
  have sub : G.nb x ⊆ (G.minus x).verts := by
    rw [G.minus_verts]
    exact fun _ e => mem_erase.mpr ⟨(G.ne e).symm,G.sub e⟩
  have hs : 2 ≤ (G.minus x).verts.card := hx ▸ card_le_card sub
  have port {z : V} (hz : z ∈ G.nb x) : ((G.minus x).nb z).card = 2 :=
    le_antisymm (G.minus_port hz) (hl.degree hs (sub hz))
  have hxy : y ∉ G.nb x := by
    intro e
    have eq := port e
    rw [G.minus_nb hne.symm,card_erase_of_mem (G.symm e),hy] at eq
    contradiction
  obtain ⟨u,v,huv,hn⟩ := card_eq_two.mp hx
  have hu : u ∈ G.nb x := by rw [hn]; simp
  have hv : v ∈ G.nb x := by rw [hn]; simp
  have hyu : y ≠ u := fun e => hxy (e.symm ▸ hu)
  have hyv : y ≠ v := fun e => hxy (e.symm ▸ hv)
  refine ⟨hxy,u,v,hn,hl,hj,hp,hb,?_,?_⟩
  · intro i j e
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hyu e).elim
    · exact (hyv e).elim
    · exact (hyu e.symm).elim
    · rfl
    · exact (huv e).elim
    · exact (hyv e.symm).elim
    · exact (huv e.symm).elim
    · rfl
  · intro i
    fin_cases i
    · change ((G.minus x).nb y).card = 2
      rw [G.minus_nb hne.symm,erase_eq_of_notMem (fun e => hxy (G.symm e)),hy]
    · exact port hu
    · exact port hv

theorem fake_of_minus (hne : x ≠ y) (hx : (G.nb x).card = 2)
    (hy : (G.nb y).card = 2) (hl : (G.minus x).Linked 2)
    (hj : (G.minus x).joints.Nonempty) (hp : (G.minus x).P3) (hb : ¬ (G.minus x).Filled)
    (pairs : ∀ t, (G.minus x).Selected t → (G.minus x).PairChoice t) :
    G.Fake x y 1 ∨ G.Fake x y 2 := by
  obtain ⟨hxy,u,v,hn,hsel⟩ := selected_of_minus hne hx hy hl hj hp hb
  exact (pairs _ hsel).fake hx hne hxy hn

end Chroma.Frame
end

/- FiveCases -/
section
/-! Apart from a one-mark or two-mark simulation, the only surviving
shore has a triangle at one end and two single marks at the other. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {S : Finset V} {x y a b u v : V} {L N T P Q : List V}

private theorem five_length_info (m : ℕ) :
    fiveLength m ≤ 2 ∧ fiveLength m % 2 = m % 2 ∧ (fiveLength m = 0 ↔ m = 0) := by
  by_cases hz : m = 0
  · subst m; decide
  by_cases he : m % 2 = 0
  · rw [fiveLength,ite_eq_right hz,ite_eq_left he,he]
    exact ⟨by decide,rfl,iff_of_false (by decide) hz⟩
  rw [fiveLength,ite_eq_right hz,ite_eq_right he]
  exact ⟨by decide,by omega,iff_of_false (by decide) hz⟩

theorem CutBad.five_cases (h : CutBad R) (hc : R.TwoCut S x y a b)
    (he : S = {x,u,v,y}) (p : G.FiveArms x y u v L N T P Q) :
    (G.restrict (R.zone S)).Fake x y 1 ∨ (G.restrict (R.zone S)).Fake x y 2 ∨
      ((∃ i j, G.FiveArms x y u v [] [] [] [i] [j]) ∧ (G.restrict (R.zone S)).FivePorts x y) ∨
      ((∃ i j, G.FiveArms y x u v [] [] [] [i] [j]) ∧ (G.restrict (R.zone S)).FivePorts y x) := by
  obtain ⟨hm,hr,hz⟩ := five_length_info L.length
  have hy := p.evenY
  have hx := p.evenX
  have pos := p.marked hc he h.p3
  have full := (p.solve hc he).rows hm p.short (by omega) (by omega) (by omega)
  rcases full with h₁ | h₂ | ⟨hl,hn,ht,hp,hq⟩ | ⟨hl,hn,ht,hp,hq⟩
  · exact .inl h₁
  · exact .inr (.inl h₂)
  · obtain rfl := List.length_eq_zero_iff.mp (hz.mp hl)
    obtain rfl := List.length_eq_zero_iff.mp hn
    obtain rfl := List.length_eq_zero_iff.mp ht
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hp
    obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp hq
    exact .inr (.inr (.inl ⟨⟨i,j,p⟩,(p.solve hc he).first⟩))
  · obtain rfl := List.length_eq_zero_iff.mp (hz.mp hl)
    obtain rfl := List.length_eq_zero_iff.mp hp
    obtain rfl := List.length_eq_zero_iff.mp hq
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hn
    obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp ht
    have p' : G.FiveArms y x u v [] [] [] [j] [i] := by
      refine ⟨?_,p.uv,p.xv.reverse,p.xu,p.yu,p.vy.reverse,by simp,rfl,by norm_num⟩
      simp [hc.src_ne.symm,p.yu.ne,p.vy.ne.symm,p.uv.ne,p.xu.ne.symm,p.xv.ne.symm]
    have he' : S = {y,u,v,x} := by
      rw [he]
      ext z
      simp only [mem_insert,mem_singleton]
      tauto
    exact .inr (.inr (.inr ⟨⟨j,i,p'⟩,(p'.solve hc.swap he').first⟩))

end Chroma.Frame
end

/- ChannelBlock -/
section
/-! The blocks away from the root cannot be consecutive on an arm
chain. Two such blocks joined by an arm would themselves form a
two-cut shore, and therefore would belong to just one block. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {S T U W : Finset V} {x y a b p c : V}

theorem Routes.TwoCut.below_cut (hc : R.TwoCut S x y a b) (hs : T ⊆ S) :
    T ⊂ G.joints :=
  ⟨hs.trans hc.sub,fun e => hc.out₁ (hs (e (R.dst_joint (hc.sub hc.left) hc.first)))⟩

theorem Routes.TwoCut.block_not_first (hc : R.TwoCut S x y a b)
    (ht : (G.restrict ((R.zone S).erase x)).Block T) : x ∉ T := by
  rw [← hc.minus_eq] at ht
  exact fun he => (mem_erase.mp (mem_inter.mp (ht.2.1 he)).2).1 rfl

namespace CutBad
variable (h : CutBad R) (kc : G.Below) (hc : R.TwoCut S x y a b)
include h kc hc

theorem blocks_separate (ht : (G.restrict ((R.zone S).erase x)).Block T)
    (hw : (G.restrict ((R.zone S).erase x)).Block W) (hty : y ∉ T) (hwy : y ∉ W)
    (hne : T ≠ W) (hp : p ∈ T ∩ S) (ha : c ∈ G.nb p) : R.dst p c ∉ W ∩ S := by
  intro hz
  let D := T ∩ S ∪ W ∩ S
  have hd : Disjoint (T ∩ S) (W ∩ S) :=
    (ht.disjoint hw hne).mono inter_subset_left inter_subset_left
  have hs : D ⊆ S := union_subset inter_subset_right inter_subset_right
  have hj := hc.below_cut hs
  have he : R.crossing D = 2 := by
    have h₁ := R.stable h.linked D hj ⟨p,mem_union_left _ hp⟩
    have h₂ := R.union_bound_of_arm hd (inter_subset_right.trans hc.sub) hp ha hz
    rw [hc.block_two h.linked (h.shore_linked kc hc) ht ⟨p,hp⟩ hty,
      hc.block_two h.linked (h.shore_linked kc hc) hw ⟨_,hz⟩ hwy] at h₂
    exact Nat.le_antisymm (by unfold D; omega) h₁
  obtain ⟨i,j,e,f,hi,hj',he',hf,ho₁,ho₂,hsrc,hdst⟩ :=
    R.crossing_two (R.stable h.linked) hj.1 he
  have hcut : R.TwoCut D i j e f := ⟨hj.1,he,hi,hj',he',hf,ho₁,ho₂,hsrc,hdst⟩
  have hnx : x ∉ D := by
    intro hm
    rcases mem_union.mp hm with ht'|hw'
    · exact hc.block_not_first ht (mem_inter.mp ht').1
    · exact hc.block_not_first hw (mem_inter.mp hw').1
  have hm : R.zone D ⊆ (R.zone S).erase x := fun q hq => mem_erase.mpr
    ⟨fun e => hnx ((R.zone_joint hj.1 (hc.sub hc.left)).mp (e ▸ hq)),R.zone_mono hs hq⟩
  have hl := h.shore_linked kc hcut
  rw [← G.restrict_restrict hm] at hl
  have hT : R.zone D ⊆ T := ht.contains_linked (subset_inter (R.zone_sub hj.1) hm) hl
    (R.zone_in (mem_union_left _ hp)) (mem_inter.mp hp).1
  exact hne (ht.eq_of_mem hw (hT (R.zone_in (mem_union_right _ hz))) (mem_inter.mp hz).1)

theorem block_target (hu : (G.restrict ((R.zone S).erase x)).Block U) (hy : y ∈ U)
    (ht : (G.restrict ((R.zone S).erase x)).Block T) (hty : y ∉ T)
    (hp : p ∈ T ∩ S) (ha : c ∈ G.nb p) (ho : R.dst p c ∉ T ∩ S) :
    R.dst p c = x ∨ R.dst p c ∈ U ∩ S := by
  have hz : R.dst p c ∈ S := by
    by_contra hn
    obtain ⟨hpt,hps⟩ := mem_inter.mp hp
    rcases hc.only hps ha hn with ⟨e,_⟩|⟨e,_⟩
    · exact hc.block_not_first ht (e ▸ hpt)
    · exact hty (e ▸ hpt)
  by_cases he : R.dst p c = x
  · exact .inl he
  have hm : R.dst p c ∈ (G.restrict ((R.zone S).erase x)).verts :=
    mem_inter.mpr ⟨(mem_filter.mp (hc.sub hz)).1,mem_erase.mpr ⟨he,R.zone_in hz⟩⟩
  obtain ⟨W,⟨hw,hz'⟩,_⟩ := (G.restrict ((R.zone S).erase x)).unique_block hm
  have hne : T ≠ W := fun e => ho (mem_inter.mpr ⟨e.symm ▸ hz',hz⟩)
  have hy' : y ∈ W := by_contra fun hn =>
    h.blocks_separate kc hc ht hw hty hn hne hp ha (mem_inter.mpr ⟨hz',hz⟩)
  exact .inr (mem_inter.mpr ⟨(hw.eq_of_mem hu hy' hy) ▸ hz',hz⟩)

/-- Orient a nonroot block towards the deleted port and the root. -/
theorem block_links (hu : (G.restrict ((R.zone S).erase x)).Block U) (hy : y ∈ U)
    (ht : (G.restrict ((R.zone S).erase x)).Block T) (hty : y ∉ T)
    (hn : (T ∩ S).Nonempty) :
    ∃ p q c d, R.TwoCut (T ∩ S) p q c d ∧ R.dst p c = x ∧ R.dst q d ∈ U ∩ S := by
  have hl := h.shore_linked kc hc
  obtain ⟨p,q,c,d,hd⟩ := hc.block_cut h.linked hl ht hn hty
  have hp := h.block_target kc hc hu hy ht hty hd.left hd.first hd.out₁
  have hq := h.block_target kc hc hu hy ht hty hd.right hd.second hd.out₂
  have hne : T ≠ U := fun e => hty (e.symm ▸ hy)
  have he := hd.miss_three (R.stable h.linked)
    ((ht.disjoint hu hne).mono inter_subset_left inter_subset_left)
    (hc.below_cut (union_subset inter_subset_right inter_subset_right))
    (hc.root_three h.linked hl hu hy)
  rcases hp with e|e
  · exact ⟨_,_,_,_,hd,e,hq.resolve_left (fun t => hd.dst_ne (e.trans t.symm))⟩
  · exact ⟨_,_,_,_,hd.swap,hq.resolve_right (he.resolve_left (not_not.mpr e)),e⟩

theorem block_bad (hf : (G.restrict (R.zone S)).Filled)
    (ht : (G.restrict ((R.zone S).erase x)).Block T) (hn : (T ∩ S).Nonempty) :
    ¬ (G.restrict (R.zone (T ∩ S))).Filled := by
  rw [hc.block_zone h.linked (h.shore_linked kc hc) ht hn]
  have hp := h.minus_shade kc hc
  rw [hc.minus_eq] at hp
  intro he
  exact (h.good_iff_bad_erase kc hc).mp hf ((hc.erase_linked h.linked).filled_of_block hp.live ht
    (by rwa [G.restrict_restrict (ht.2.1.trans inter_subset_right)]))

end CutBad
end Chroma.Frame
end

/- FiveEnd -/
section
/-! End of the five-arm case. The finite port colours constrain the
parities even for long crossing arms. The second assignment then rules
out long arms in the only surviving parity class. -/
namespace Chroma.Frame
open Finset

variable {V : Type} {G H : Frame V} {x y z w : V} {m n : ℕ}

theorem PortState.swap {a s b t : Hue} (h : G.PortState x y a s b t) :
    G.PortState y x b t a s := by
  obtain ⟨c,hc,hx,hy⟩ := h
  exact ⟨c,hc.swap,hy,hx⟩

theorem PortState.pairFit {a s b t c p d q : Hue}
    (hg : G.PortState x y a s b t) (hh : H.PortState z w c p d q)
    (hf : ArmFit m a s c p) (hk : ArmFit n b t d q) : G.PairFit H x y z w m n := by
  obtain ⟨u,hu,rfl,rfl⟩ := hg
  obtain ⟨v,hv,rfl,rfl⟩ := hh
  exact ⟨u,v,s,t,p,q,hu,hv,hf,hk⟩

private theorem five_even (hn : n % 2 = 0) : ArmFit n 1 0 0 1 := by
  by_cases e : n = 0
  · rw [e]; decide
  exact ArmFit.extend_even (by decide) (Nat.pos_of_ne_zero e) hn

/-- On two direct arms a finite root at w suffices. Prescribe its colour
and its outer neighbour. If z is also zero, interchange zero and two. -/
private theorem five_soft_fit (h : G.FivePorts x y) (hs : H.Soft w)
    (hz : z ∈ H.verts) (hc : (H.nb z).card ≤ 2) (hne : z ≠ w) :
    G.PairFit H x y z w 0 0 := by
  obtain ⟨d,hd,hw⟩ := hs.retarget (p := 1) (q := 0) (by decide) (by decide) (by decide)
  have hf := (hd.2.2 z hz hne).front_top hc
  have hp : H.PortState z w (d z) topHue 0 1 :=
    ⟨d,⟨hd.1,hf,hd.2.1,fun v hv _ hn => hd.2.2 v hv hn⟩,rfl,hw⟩
  by_cases e : d z = 0
  · rw [e] at hp
    have hp' : H.PortState z w 2 topHue 2 1 := hp.permute (Equiv.swap 0 2) (by decide)
    exact (h.2 2 2 (.inr rfl) (.inr rfl)).pairFit hp' (by decide) (by decide)
  have pick : ∀ i : Hue, i ≠ topHue → i ≠ 0 → i = 1 ∨ i = 2 := by decide
  exact (h.2 (d z) 0 (pick _ hf.1 e) (.inl rfl)).pairFit hp
    (armFit_zero.mpr ⟨hf.1.symm,rfl,rfl⟩) (by decide)

variable [DecidableEq V]

/-- Two sightings from the finite assignment force the crossing arms
to have odd and even widths respectively, and the ring ports to touch. -/
theorem OddRing.forces_parity (hr : H.OddRing) (hz : z ∈ H.verts) (hw : w ∈ H.verts)
    (hne : z ≠ w) (h₀ : G.PortState x y 0 topHue 1 0) (h₂ : G.PortState x y 0 2 1 0)
    (hno : ¬ G.PairFit H x y z w m n) : m % 2 = 1 ∧ n % 2 = 0 ∧ w ∈ H.nb z := by
  have hm : m % 2 = 1 := by
    by_contra hm
    obtain ⟨s,hx,ha⟩ : ∃ s, G.PortState x y 0 s 1 0 ∧ ArmFit m 0 s topHue 0 := by
      by_cases e : m = 0
      · exact ⟨topHue,h₀,by rw [e]; decide⟩
      exact ⟨2,h₂,ArmFit.extend_even (by decide) (Nat.pos_of_ne_zero e) (by omega)⟩
    by_cases hn : n % 2 = 0
    · have hp : H.PortState z w topHue 0 0 1 :=
        hr.ports hz hw hne (b := 1) (by decide) (by decide) (by decide) (.inl rfl) (.inr (.inl rfl))
      exact hno (hx.pairFit hp ha (five_even hn))
    have hp : H.PortState z w topHue 0 1 0 :=
      hr.ports hz hw hne (b := 0) (by decide) (by decide) (by decide) (.inr rfl) (.inr (.inl rfl))
    exact hno (hx.pairFit hp ha (ArmFit.extend_odd (by decide) (by omega)))
  have hn : n % 2 = 0 := by
    by_contra hn
    have hp : H.PortState w z topHue 0 0 2 :=
      hr.ports hw hz hne.symm (b := 2) (by decide) (by decide) (by decide) (.inl rfl) (.inr (.inl rfl))
    exact hno (h₂.pairFit hp.swap (ArmFit.extend_odd (by decide) hm)
      (ArmFit.extend_odd (by decide) (by omega)))
  refine ⟨hm,hn,?_⟩
  by_contra ht
  have hp : H.PortState z w topHue 2 0 1 :=
    hr.ports hz hw hne (b := 2) (by decide) (by decide) (by decide) (.inr rfl)
      (.inr (.inr ⟨fun e => ht (H.symm e),by decide⟩))
  exact hno (h₂.pairFit hp (ArmFit.extend_odd (by decide) hm) (five_even hn))

theorem OddRing.five_width (hr : H.OddRing) (hz : z ∈ H.verts) (hw : w ∈ H.verts)
    (hne : z ≠ w) (h : G.FivePorts x y) (hno : ¬ G.PairFit H x y z w m n) :
    w ∈ H.nb z ∧ m = 1 ∧ n = 0 := by
  obtain ⟨hm,hn,ha⟩ := hr.forces_parity hz hw hne (h.1 _ _ (.inr rfl) (.inl rfl))
    (h.1 _ _ (.inl rfl) (.inl rfl)) hno
  have hx := h.2 1 0 (.inl rfl) (.inl rfl)
  refine ⟨ha,?_,?_⟩
  · by_contra e
    have hp : H.PortState z w topHue 1 0 1 :=
      hr.ports hz hw hne (b := 1) (by decide) (by decide) (by decide) (.inr rfl) (.inr (.inl rfl))
    exact hno (hx.pairFit hp ((armFit_odd (by omega) hm).mpr (by decide)) (five_even hn))
  · by_contra e
    have hp : H.PortState w z topHue 1 0 1 :=
      hr.ports hw hz hne.symm (b := 1) (by decide) (by decide) (by decide) (.inr rfl) (.inr (.inl rfl))
    exact hno (hx.pairFit hp.swap (ArmFit.extend_odd (by decide) hm)
      (ArmFit.extend_even (by decide) (Nat.pos_of_ne_zero e) hn))

theorem CutBad.five_end {R : G.Routes} {S : Finset V} {a b : V}
    (h : CutBad R) (kc : G.Below) (hc : R.TwoCut S x y a b)
    (hf : (G.restrict (R.zone S)).Filled) (hs : (G.restrict (R.zone S)).FivePorts x y) :
    (G.restrict (R.zone (G.joints \ S))).OddRing ∧
    R.dst y b ∈ (G.restrict (R.zone (G.joints \ S))).nb (R.dst x a) ∧
    R.width x a = 1 ∧ R.width y b = 0 := by
  let Z := G.restrict (R.zone (G.joints \ S))
  have hz : R.dst x a ∈ Z.verts := mem_inter.mpr ⟨G.src hc.reverse.first,R.zone_in hc.reverse.left⟩
  have hw : R.dst y b ∈ Z.verts := mem_inter.mpr ⟨G.src hc.reverse.second,R.zone_in hc.reverse.right⟩
  have hr : Z.OddRing := by
    by_contra hn
    have ht := h.shore_soft kc hc.reverse.swap ((h.good_iff_other_bad kc hc).mp hf) hn
    obtain ⟨hi,hj⟩ := h.nonring_width kc hc hf hn
    apply h.no_pair hc
    rw [hi,hj]
    exact five_soft_fit hs ht hz hc.reverse.port_card.le hc.dst_ne
  exact ⟨hr,hr.five_width hz hw hc.dst_ne hs (h.no_pair hc)⟩

end Chroma.Frame
end

/- FiveCut -/
section
/-! Two odd root cycles yield a labelled five-arm shore. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {S U W : Finset V} {x y a b u v : V}

theorem Routes.TwoCut.root_paths (hc : R.TwoCut S x y a b)
    (ht : (G.restrict ((R.zone S).erase x)).Block U) (hy : y ∈ U) (hr : (G.restrict U).OddRing)
    (hs : S = {x,u,v,y}) (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v) (huy : u ≠ y) (hvy : v ≠ y) :
    ∃ L P Q : List V, G.Arm u v L ∧ G.Arm y u P ∧ G.Arm y v Q ∧
      (L.length + P.length + Q.length) % 2 = 0 := by
  refine hr.three_arms hu hv hy huv huy hvy (hc.sub (by rw [hs]; simp))
    (hc.sub (by rw [hs]; simp)) (hc.sub hc.right) ?_
  intro z hz hj
  obtain ⟨hne,hm⟩ := mem_erase.mp (mem_inter.mp (ht.2.1 hz)).2
  have he := (R.zone_joint hc.sub hj).mp hm
  rw [hs,mem_insert,mem_insert,mem_insert,mem_singleton] at he
  exact he.resolve_left hne

namespace CutBad
variable (h : CutBad R) (kc : G.Below) (hc : R.TwoCut S x y a b)
  (hf : (G.restrict (R.zone S)).Filled)
include h kc hc hf

theorem five_arms
    (hu : (G.restrict ((R.zone S).erase x)).Block U) (hyu : y ∈ U) (hru : (G.restrict U).OddRing)
    (hw : (G.restrict ((R.zone S).erase y)).Block W) (hxw : x ∈ W) (hrw : (G.restrict W).OddRing) :
    ∃ u v L N T P Q, S = {x,u,v,y} ∧ G.FiveArms x y u v L N T P Q := by
  obtain ⟨u,v,hs,hd,hu₁,hv₁,hu₂,hv₂⟩ := h.double_ring_inner kc hc hu hyu hru hw hxw hrw
  have hs' : S = {y,u,v,x} := by
    ext z
    simp only [hs,mem_insert,mem_singleton]
    tauto
  have hne : (x ≠ u ∧ x ≠ v ∧ x ≠ y) ∧ (u ≠ v ∧ u ≠ y) ∧ v ≠ y := by
    simpa only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
      List.nodup_nil,not_or,and_true] using hd
  obtain ⟨⟨hxu,hxv,hxy⟩,⟨huv,huy⟩,hvy⟩ := hne
  obtain ⟨L,T,N,uv,yu,yv,heY⟩ := hc.root_paths hu hyu hru hs hu₁ hv₁ huv huy hvy
  obtain ⟨L',P,Q,uv',xu,xv,heX⟩ :=
    hc.swap.root_paths hw hxw hrw hs' hu₂ hv₂ huv hxu.symm hxv.symm
  have he := xu.reverse.only_third yu.reverse hxy hxv hvy.symm uv uv'
  have hu' : u ∈ S := by rw [hs]; simp
  have hv' : v ∈ S := by rw [hs]; simp
  refine ⟨u,v,L,N.reverse,T,P,Q,hs,hd,uv,yv.reverse,yu,xu,xv,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · rw [List.length_reverse]
    exact h.short_arm kc hc.swap hf yv hv'
  · exact h.short_arm kc hc.swap hf yu hu'
  · exact h.short_arm kc hc hf xu hu'
  · exact h.short_arm kc hc hf xv hv'
  · rw [List.length_reverse]
    omega
  · rwa [he]

theorem five_of_nonring (hn : ¬ (G.restrict (R.zone (G.joints \ S))).OddRing) :
    ∃ u v L N T P Q, S = {x,u,v,y} ∧ G.FiveArms x y u v L N T P Q := by
  have hm : y ∈ (G.restrict ((R.zone S).erase x)).verts :=
    mem_inter.mpr ⟨G.src hc.second,mem_erase.mpr ⟨hc.src_ne.symm,R.zone_in hc.right⟩⟩
  have hm' : x ∈ (G.restrict ((R.zone S).erase y)).verts :=
    mem_inter.mpr ⟨G.src hc.first,mem_erase.mpr ⟨hc.src_ne,R.zone_in hc.left⟩⟩
  obtain ⟨U,⟨hu,hyu⟩,_⟩ := (G.restrict ((R.zone S).erase x)).unique_block hm
  obtain ⟨W,⟨hw,hxw⟩,_⟩ := (G.restrict ((R.zone S).erase y)).unique_block hm'
  exact h.five_arms kc hc hf hu hyu (h.nonring_root kc hc hf hn hu hyu)
    hw hxw (h.nonring_root kc hc.swap hf hn hw hxw)

end CutBad
end Chroma.Frame
end

/- ChannelFit -/
section
namespace Chroma.Frame.Routes
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V}

/-- A prescribed colour at each end of a channel, each accompanied
by the colour received from the channel. -/
def Link (R : G.Routes) (x u : V) (D : Finset V) (a b c d : Hue) : Prop :=
  (D = ∅ ∧ ∃ l, G.Arm x u l ∧ ArmFit l.length a b c d) ∨
    ∃ p q, ∃ l m : List V, R.TwoCut D p q (l.headD x) (m.headD u) ∧
      G.Arm p x l ∧ G.Arm q u m ∧
      ∃ f s t, (G.restrict (R.zone D)).BiRooted f p q s t ∧
        ArmFit l.length a b (f p) s ∧ ArmFit m.length c d (f q) t

def Junction (R : G.Routes) (x : V) (u : Fin 3 → V) (D : Fin 3 → Finset V)
    (p : Border 3) : Prop :=
  ∃ a : Hue, ∃ b d : Fin 3 → Hue,
    ({b 0,b 1,b 2} : Finset Hue).card = 2 ∧
      ∀ i, p.Accepts i (d i) ∧ R.Link x (u i) (D i) a (b i) (p i).1 (d i)

end Chroma.Frame.Routes
end

/- ChannelLength -/
section
/-! Intermediate marks on an arm between different blocks are
singleton blocks. At a noncycle block such an arm is direct. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {S T U D : Finset V} {x y a b u z q : V} {l : List V}

theorem no_single_ring (G : Frame V) (x : V) : ¬ (G.restrict {x}).OddRing := by
  intro hr
  obtain ⟨w,hw⟩ : (G.restrict {x}).verts.Nonempty := by
    obtain ⟨L,p,h,_⟩ := hr
    rw [← h]
    obtain ⟨v,w,t,rfl,_⟩ := p
    exact ⟨v,by simp⟩
  have hs := (hr.topRoot hw).degree
  have ht := card_le_card (((G.restrict {x}).nb_sub w).trans inter_subset_right)
  rw [card_singleton] at ht
  omega

namespace Routes.TwoCut
variable (hc : R.TwoCut S x y a b)
include hc

theorem inside_mark (p : G.Arm u z l) (hu : u ∈ S) (hz : z ∈ S) (hq : q ∈ l) :
    q ∈ (R.zone S).erase x :=
  mem_erase.mpr ⟨fun e => by
    have h := p.degree hq
    rw [e,mem_joints.mp (hc.sub hc.left)] at h
    contradiction,(R.arm_mem_zone_iff hc.sub p hq).mpr ⟨hu,hz⟩⟩

theorem between_single (ht : (G.restrict ((R.zone S).erase x)).Block U)
    (hu : u ∈ U ∩ S) (hz : z ∈ S) (hzu : z ∉ U) (p : G.Arm u z l) (hq : q ∈ l) :
    (G.restrict ((R.zone S).erase x)).Block {q} := by
  have hm : q ∈ (G.restrict ((R.zone S).erase x)).verts :=
    mem_inter.mpr ⟨p.in_verts hq,hc.inside_mark p (mem_inter.mp hu).2 hz hq⟩
  obtain ⟨T,⟨ht',hq'⟩,_⟩ := (G.restrict ((R.zone S).erase x)).unique_block hm
  by_cases hn : 1 < T.card
  · have hd := fun w hw => ht'.inside_degree hn (v := w) hw
    have hu' := p.line.start_of_two hd hq hq'
    have hz' := p.reverse.line.start_of_two hd (List.mem_reverse.mpr hq) hq'
    exact (hzu (ht'.eq_of_mem ht hu' (mem_inter.mp hu).1 ▸ hz')).elim
  have := card_pos.mpr ht'.1
  obtain ⟨w,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
  obtain rfl := mem_singleton.mp hq'
  exact ht'

end Routes.TwoCut

namespace CutBad

variable (h : CutBad R) (kc : G.Below) (hc : R.TwoCut S x y a b)
  (hf : (G.restrict (R.zone S)).Filled)
include h kc hc hf

theorem between_short (ht : (G.restrict ((R.zone S).erase x)).Block U)
    (hu : u ∈ U ∩ S) (hz : z ∈ S) (hzu : z ∉ U) (p : G.Arm u z l) : l.length ≤ 1 := by
  cases l with
  | nil => simp
  | cons i l =>
    cases l with
    | nil => simp
    | cons j l =>
      have hi : i ∈ i :: j :: l := List.mem_cons_self ..
      have hj : j ∈ i :: j :: l := List.mem_cons_of_mem _ (List.mem_cons_self ..)
      have hi' := hc.inside_mark p (mem_inter.mp hu).2 hz hi
      have hj' := hc.inside_mark p (mem_inter.mp hu).2 hz hj
      have he : j ∈ G.nb i := p.line.2.2.2.head_mem
      have hm := hc.minus_connected h.linked
      have hn := hm.noAdjacentSingletons (h.minus_shade kc hc).live (h.bad_minus kc hc hf)
      rw [hc.minus_eq] at hn
      exact (hn (hc.between_single ht hu hz hzu p hi) (hc.between_single ht hu hz hzu p hj)
        (G.restrict_mem.mpr ⟨hi',he,hj'⟩)).elim

theorem between_direct (ht : (G.restrict ((R.zone S).erase x)).Block U)
    (hu : u ∈ U ∩ S) (hz : z ∈ S) (hzu : z ∉ U) (p : G.Arm u z l)
    (hn : ¬ (G.restrict U).OddRing) : l = [] := by
  cases l with
  | nil => rfl
  | cons i l =>
    have hi : i ∈ i :: l := List.mem_cons_self ..
    have ht' := hc.between_single ht hu hz hzu p hi
    have hi' := hc.inside_mark p (mem_inter.mp hu).2 hz hi
    have hu' := (mem_inter.mp hu).1
    have hne : U ≠ {i} := fun e => p.left_notMem
      ((mem_singleton.mp (e ▸ hu' : u ∈ ({i} : Finset V))).symm ▸ hi)
    have hp := h.minus_shade kc hc
    rw [hc.minus_eq] at hp
    have h₁ : ∀ W, W ⊆ (R.zone S).erase x →
        (G.restrict ((R.zone S).erase x)).restrict W = G.restrict W :=
      fun _ hs => G.restrict_restrict hs
    have ho := hp.odd_neighbor (hc.erase_linked h.linked) ((h.good_iff_bad_erase kc hc).mp hf)
      ht ht' hne hu' (mem_singleton_self i)
      (G.restrict_mem.mpr ⟨(mem_inter.mp (ht.2.1 hu')).2,p.head_mem,hi'⟩)
      (by rwa [h₁ U (ht.2.1.trans inter_subset_right)])
    rw [h₁ {i} (singleton_subset_iff.mpr hi')] at ho
    exact (no_single_ring G i ho).elim

theorem direct_to (ht : (G.restrict ((R.zone S).erase x)).Block U)
    (hu : u ∈ U ∩ S) (hd : D ⊆ S) (hD : Disjoint U D) (hn : ¬ (G.restrict U).OddRing) :
    G.DirectTo u x D := by
  intro z l hz p
  rcases mem_insert.mp hz with rfl|hz
  · exact h.between_direct kc hc hf ht hu hc.left (hc.block_not_first ht) p hn
  · exact h.between_direct kc hc hf ht hu (hd hz) (fun e => disjoint_left.mp hD e hz) p hn

end CutBad
end Chroma.Frame
end

/- ChannelTag -/
section
/-! A channel is selected by the first neighbour of the deleted port.
Its nonempty middle set is the full set of original joints of one
nonroot block. -/
namespace Chroma.Frame
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {S U T D E : Finset V} {x y a b i j u v : V}

namespace Routes

structure Tagged (R : G.Routes) (S U : Finset V) (x y i u : V) (D : Finset V) : Prop where
  channel : R.Channel x u D
  port : u ∈ U ∩ S
  target : (D = ∅ ∧ R.dst x i = u) ∨ (R.dst x i ∈ D ∧ ∃ T,
    (G.restrict ((R.zone S).erase x)).Block T ∧ y ∉ T ∧ D = T ∩ S)

theorem TwoCut.unique_into (hc : R.TwoCut D u v a b) (hx : x ∈ G.joints) (ho : x ∉ D)
    (hi : i ∈ G.nb x) (hj : j ∈ G.nb x) (hd : R.dst x i ∈ D) (he : R.dst x j ∈ D) :
    i = j := by
  have hm := mem_sdiff.mpr ⟨hx,ho⟩
  have h₁ := hc.reverse.only hm hi (fun e => (mem_sdiff.mp e).2 hd)
  have h₂ := hc.reverse.only hm hj (fun e => (mem_sdiff.mp e).2 he)
  rcases h₁ with ⟨e,f⟩|⟨e,f⟩ <;> rcases h₂ with ⟨g,k⟩|⟨g,k⟩
  · exact f.trans k.symm
  · exact (hc.dst_ne (e.symm.trans g)).elim
  · exact (hc.dst_ne (g.symm.trans e)).elim
  · exact f.trans k.symm

namespace Tagged
variable (ht : R.Tagged S U x y i u D)
include ht

theorem sub : D ⊆ S := by
  rcases ht.target with ⟨rfl,_⟩|⟨_,T,_,_,rfl⟩
  · exact empty_subset _
  · exact inter_subset_right

theorem outside : x ∉ D := by
  rcases ht.target with ⟨rfl,_⟩|⟨_,T,hb,_,rfl⟩
  · exact notMem_empty _
  · exact fun e => (mem_erase.mp (mem_inter.mp (hb.2.1 (mem_inter.mp e).1)).2).1 rfl

theorem disjoint (hu : (G.restrict ((R.zone S).erase x)).Block U) (hy : y ∈ U) :
    Disjoint U D := by
  rcases ht.target with ⟨rfl,_⟩|⟨_,T,hb,hn,rfl⟩
  · simp
  · exact (hu.disjoint hb (fun e => hn (e ▸ hy))).mono_right inter_subset_left

theorem contains (hu : (G.restrict ((R.zone S).erase x)).Block U) (hy : y ∈ U)
    (hb : (G.restrict ((R.zone S).erase x)).Block T) (hn : y ∉ T) (hm : R.dst x i ∈ T) :
    T ∩ S ⊆ D := by
  rcases ht.target with ⟨_,he⟩|⟨hd,W,hw,_,rfl⟩
  · have eq := hu.eq_of_mem hb (mem_inter.mp ht.port).1 (he ▸ hm)
    exact (hn (eq ▸ hy)).elim
  · rw [hb.eq_of_mem hw hm (mem_inter.mp hd).1]

theorem apart (hk : R.Tagged S U x y j v E) (hx : x ∈ G.joints)
    (hi : i ∈ G.nb x) (hj : j ∈ G.nb x) (hne : i ≠ j) : Disjoint D E := by
  by_cases hd : D = ∅
  · simp [hd]
  by_cases he : E = ∅
  · simp [he]
  obtain ⟨a,T,ha,_,rfl⟩ := ht.target.resolve_left (fun h => hd h.1)
  obtain ⟨b,W,hb,_,rfl⟩ := hk.target.resolve_left (fun h => he h.1)
  by_cases e : T = W
  · subst W
    obtain ⟨p,q,L,M,hc,_⟩ := ht.channel.resolve_left (fun h => hd h.1)
    exact (hne (hc.unique_into hx ht.outside hi hj a b)).elim
  exact (ha.disjoint hb e).mono inter_subset_left inter_subset_left

end Tagged
end Routes

namespace CutBad
variable (h : CutBad R) (kc : G.Below) (hc : R.TwoCut S x y a b)
  (hf : (G.restrict (R.zone S)).Filled)
include h kc hc hf

theorem channel_of_block (hu : (G.restrict ((R.zone S).erase x)).Block U) (hy : y ∈ U)
    (ht : (G.restrict ((R.zone S).erase x)).Block T) (hty : y ∉ T)
    (hn : (T ∩ S).Nonempty) :
    ∃ u ∈ U ∩ S, R.Channel x u (T ∩ S) := by
  obtain ⟨p,q,c,d,hd,hx,hq⟩ := h.block_links kc hc hu hy ht hty hn
  have hp := R.arm (hd.sub hd.left) hd.first
  rw [hx] at hp
  have hk := R.arm (hd.sub hd.right) hd.second
  have hle := h.short_arm kc hc hf hp.reverse (mem_inter.mp hd.left).2
  rw [List.length_reverse] at hle
  have hqu : q ∉ U := fun e => hty ((hu.eq_of_mem ht e (mem_inter.mp hd.right).1) ▸ hy)
  have hre := h.between_short kc hc hf hu hq (mem_inter.mp hd.right).2 hqu hk.reverse
  rw [List.length_reverse] at hre
  have hs := R.head (hd.sub hd.left) hd.first
  rw [hx] at hs
  exact ⟨_,hq,.inr ⟨p,q,R.path p c,R.path q d,
    by rw [hs,R.head (hd.sub hd.right) hd.second]; exact hd,
    hp,hk,hle,hre,h.block_bad kc hc hf ht hn⟩⟩

theorem channel_at (hu : (G.restrict ((R.zone S).erase x)).Block U) (hy : y ∈ U)
    (hi : i ∈ (G.restrict (R.zone S)).nb x) :
    ∃ u D, R.Tagged S U x y i u D := by
  obtain ⟨_,ha,hz⟩ := G.restrict_mem.mp hi
  have he := (R.zone_touch hc.sub hc.left ha).mp hz
  have p := R.arm (hc.sub hc.left) ha
  by_cases hn : R.dst x i ∈ U
  · exact ⟨_,∅,.inl ⟨rfl,_,p,h.short_arm kc hc hf p he⟩,
      mem_inter.mpr ⟨hn,he⟩,.inl ⟨rfl,rfl⟩⟩
  have hm : R.dst x i ∈ (G.restrict ((R.zone S).erase x)).verts :=
    mem_inter.mpr ⟨(mem_filter.mp (hc.sub he)).1,mem_erase.mpr ⟨p.ne.symm,R.zone_in he⟩⟩
  obtain ⟨T,⟨ht,hm'⟩,_⟩ := (G.restrict ((R.zone S).erase x)).unique_block hm
  have hty : y ∉ T := fun e => hn (ht.eq_of_mem hu e hy ▸ hm')
  have hd := mem_inter.mpr ⟨hm',he⟩
  obtain ⟨u,hmu,hh⟩ := h.channel_of_block kc hc hf hu hy ht hty ⟨_,hd⟩
  exact ⟨u,T ∩ S,hh,hmu,.inr ⟨hd,T,ht,hty,rfl⟩⟩

end CutBad
end Chroma.Frame
end
