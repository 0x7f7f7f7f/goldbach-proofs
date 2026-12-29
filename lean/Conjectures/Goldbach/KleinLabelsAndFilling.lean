import Mathlib
namespace KleinAux
abbrev V4:=Fin 2→ZMod 2
private def e1:V4:=![1,0]
private def e2:V4:=![0,1]
private def e3:V4:=![1,1]
lemma va (v:V4):v+v=0:=by revert v;decide
lemma vn4 (v:V4):(4:ℕ) • v=0:=by revert v;decide
lemma vn3 (v:V4):(3:ℕ) • v=v:=by revert v;decide
lemma vce:(Finset.univ.erase (0:V4)).card=3:=by decide
lemma vcu:(Finset.univ:Finset V4).card=4:=by decide
lemma ve (v w:V4) (h0:v 0=w 0) (h1:v 1=w 1):v=w:=by
  ext i;fin_cases i <;> assumption
lemma vc (v:V4):v=0∨v=e1∨v=e2∨v=e3:=by
  have hb:∀ b:ZMod 2,b=0∨b=1:=by decide
  rcases hb (v 0) with h0 | h0 <;> rcases hb (v 1) with h1 | h1
  · exact Or.inl (ve v 0 h0 h1)
  · exact Or.inr (Or.inr (Or.inl (ve v e2 h0 h1)))
  · exact Or.inr (Or.inl (ve v e1 h0 h1))
  · exact Or.inr (Or.inr (Or.inr (ve v e3 h0 h1)))
lemma k3:∀ x1 x2 x3 w:V4,x1≠x2→x1≠x3→x2≠x3→
    w≠0→x1+x2≠w→x1+x3≠w→x2+x3≠w→False:=by
  intro x1 x2 x3 w h12 h13 h23 hw h1 h2 h3
  have hc:∀ a1 a2 a3 b:Fin 4,a1≠a2→a1≠a3→a2≠a3→
      b≠0→a1 ^^^ a2≠b→a1 ^^^ a3≠b→a2 ^^^ a3≠b→False:=by decide
  let enc:V4→Fin 4:=fun v=>if v=0 then 0 else if v=e1 then 1 else if v=e2 then 2 else 3
  have hx:∀ a b:V4,enc (a+b)=enc a ^^^ enc b:=fun a b=>by
    rcases vc a with rfl | rfl | rfl | rfl <;> rcases vc b with rfl | rfl | rfl | rfl <;>
      simp[enc,show (e1:V4)≠0 by decide,show (e2:V4)≠0 by decide,show (e3:V4)≠0 by decide,
            show (e2:V4)≠e1 by decide,show (e3:V4)≠e1 by decide,show (e3:V4)≠e2 by decide,
            show (e1:V4)+e1=0 by decide,show (e1:V4)+e2=e3 by decide,show (e1:V4)+e3=e2 by decide,
            show (e2:V4)+e1=e3 by decide,show (e2:V4)+e2=0 by decide,show (e2:V4)+e3=e1 by decide,
            show (e3:V4)+e1=e2 by decide,show (e3:V4)+e2=e1 by decide,show (e3:V4)+e3=0 by decide]
  have hi:∀ a b:V4,enc a=enc b→a=b:=fun a b h=>by
    rcases vc a with rfl | rfl | rfl | rfl <;> rcases vc b with rfl | rfl | rfl | rfl <;>
      simp[enc,show (e1:V4)≠0 by decide,show (e2:V4)≠0 by decide,show (e3:V4)≠0 by decide,
            show (e2:V4)≠e1 by decide,show (e3:V4)≠e1 by decide,show (e3:V4)≠e2 by decide] at h <;>
      first | rfl | omega
  exact hc (enc x1) (enc x2) (enc x3) (enc w)
    (fun h=>h12 (hi _ _ h)) (fun h=>h13 (hi _ _ h)) (fun h=>h23 (hi _ _ h))
    (fun h=>hw (hi _ _ h)) (fun h=>h1 (hi _ _ (by rw[hx];exact h)))
    (fun h=>h2 (hi _ _ (by rw[hx];exact h))) (fun h=>h3 (hi _ _ (by rw[hx];exact h)))
lemma k31:∀ x y z:V4,x≠0→y≠0→x≠y→z≠0→
    x+y≠z→x+z≠0→y+z≠0→False:=by
  intro x y z hx hy hxy hz h1 h2 h3
  rcases vc x with rfl | rfl | rfl | rfl <;> rcases vc y with rfl | rfl | rfl | rfl <;>
  rcases vc z with rfl | rfl | rfl | rfl <;>
  first | exact (hx rfl).elim | exact (hy rfl).elim | exact (hz rfl).elim | exact (hxy rfl).elim |
    (exfalso;apply h1;exact ve _ _ (by decide) (by decide)) |
    (exfalso;apply h2;exact ve _ _ (by decide) (by decide)) |
    (exfalso;apply h3;exact ve _ _ (by decide) (by decide))
lemma k32:∀ x y z1 z2:V4,x≠y→z1≠z2→z1≠0→z2≠0→
    x+y≠z1→x+y≠z2→y+x+(z1+z2)=0:=by
  intro x y z1 z2 hxy hz12 hz1 hz2 h1 h2
  rcases vc x with rfl | rfl | rfl | rfl <;> rcases vc y with rfl | rfl | rfl | rfl <;>
  rcases vc z1 with rfl | rfl | rfl | rfl <;> rcases vc z2 with rfl | rfl | rfl | rfl <;>
  first | exact (hxy rfl).elim | exact (hz12 rfl).elim | exact (hz1 rfl).elim | exact (hz2 rfl).elim |
    (exfalso;apply h1;exact ve _ _ (by decide) (by decide)) |
    (exfalso;apply h2;exact ve _ _ (by decide) (by decide)) |
    exact ve _ 0 (by decide) (by decide)
lemma c431 (k r e:ℕ) (hk:k≤3) (hr:r≤1) (he:e≤1) (hp:k % 2=r % 2)
    (h0:(e:ZMod 2)+(r:ZMod 2)=0) (h1:(r:ZMod 2)+((((k:ℤ) - (r:ℤ)) / 2:ℤ):ZMod 2)=0):
    (k=0∧e=0∧r=0)∨(k=3∧e=1∧r=1):=by
  interval_cases k <;> interval_cases r <;> interval_cases e <;>
    simp_all <;> first | exact absurd h0 (by decide) | exact absurd h1 (by decide) | omega
lemma c4 (k:ℕ) (hk:k≤4) (hp:k % 2=0) (h1:((((k:ℤ) / 2:ℤ):ZMod 2))=0):
    k=0∨k=4:=by
  interval_cases k <;> simp_all <;> first | exact absurd h1 (by decide) | omega
lemma cr2 (r:ℕ) (hr:r≤2) (h0:(r:ZMod 2)=0):r=0∨r=2:=by
  interval_cases r <;> simp_all <;> first | exact absurd h0 (by decide) | omega
lemma c442 (k:ℕ) (hk:k≤4) (hkpos:1≤ k) (hp:k % 2=0)
    (h1:(1:ZMod 2)+((((k:ℤ) - 2) / 2:ℤ):ZMod 2)=0):k=4:=by
  interval_cases k <;> simp_all <;> first | exact absurd h1 (by decide) | omega
lemma c3t (k r:ℕ) (hk:k≤3) (hr:r≤1) (hp:k % 2=r % 2)
    (h0:(1:ZMod 2)+(r:ZMod 2)=0) (h1:(1:ZMod 2)+((((k:ℤ) - (r:ℤ)) / 2:ℤ):ZMod 2)=0):
    k=3∧r=1:=by
  interval_cases k <;> interval_cases r <;> simp_all <;> first | exact absurd h0 (by decide) | exact absurd h1 (by decide) | omega
lemma c3f (k r:ℕ) (hk:k≤3) (hr:r≤1) (hp:k % 2=r % 2)
    (h0:(r:ZMod 2)=0) (h1:((((k:ℤ) - (r:ℤ)) / 2:ℤ):ZMod 2)=0):
    k=0∧r=0:=by
  interval_cases k <;> interval_cases r <;> simp_all <;> first | exact absurd h0 (by decide) | exact absurd h1 (by decide) | omega
open Classical Finset Prod
lemma fm {α:Type}{p:α→Prop}[DecidablePred p]{s:Finset α}{a:α}:a∈s.filter p→a∈s∧p a:=mem_filter.mp
lemma fr {α:Type}{p:α→Prop}[DecidablePred p]{s:Finset α}{a:α}:a∈s∧p a→a∈s.filter p:=mem_filter.mpr
lemma im {α:Type}{s t:Finset α}{a:α}:a∈s∩t→a∈s∧a∈t:=mem_inter.mp
lemma ir {α:Type}{s t:Finset α}{a:α}:a∈s∧a∈t→a∈s∩t:=mem_inter.mpr
lemma mp1 {α:Type}{a b:α}:a∈({b}:Finset α)→a=b:=mem_singleton.mp
lemma mr1 {α:Type}{a b:α}:a=b→a∈({b}:Finset α):=mem_singleton.mpr
lemma mdm {α:Type}{s t:Finset α}{a:α}:a∈s \ t→a∈s∧a∉t:=mem_sdiff.mp
lemma mdr {α:Type}{s t:Finset α}{a:α}:a∈s∧a∉t→a∈s \ t:=mem_sdiff.mpr
lemma mnm {α:Type}{s:Finset α}{a b:α}:a∈insert b s→a=b∨a∈s:=mem_insert.mp
lemma mnr {α:Type}{s:Finset α}{a b:α}:a=b∨a∈s→a∈insert b s:=mem_insert.mpr
lemma mum {α:Type}{s t:Finset α}{a:α}:a∈s∪t→a∈s∨a∈t:=mem_union.mp
lemma mur {α:Type}{s t:Finset α}{a:α}:a∈s∨a∈t→a∈s∪t:=mem_union.mpr
lemma cpm {α:Type}{s:Finset α}:s.Nonempty→0<s.card:=card_pos.mpr
lemma cpd {α:Type}{s:Finset α}:0<s.card→s.Nonempty:=card_pos.mp
lemma fsf {α:Type}(p:α→Prop)[DecidablePred p]{s t:Finset α}(h:s⊆t):s.filter p⊆t.filter p:=filter_subset_filter p h
lemma clc {α:Type}{s t:Finset α}(h:s⊆t):s.card≤ t.card:=card_le_card h
lemma esl {α:Type}{s t:Finset α}(h:s⊆t)(hc:t.card≤ s.card):s=t:=eq_of_subset_of_card_le h hc
lemma pf0 {α β:Type}{x y:α×β}:x=y→x.1=y.1:=congrArg Prod.fst
lemma ps0 {α β:Type}{x y:α×β}:x=y→x.2=y.2:=congrArg Prod.snd
abbrev pO {α:Type}(f:α→ℤ)(i:α):=f i<0∧(-f i) % 2=1
abbrev pE {α:Type}(f:α→ℤ)(i:α):=f i<0∧(-f i) % 2=0
abbrev pN {α:Type}(f:α→ℤ)(i:α):=f i<0
abbrev pA {α:Type}(f:α→ℤ)(i:α):=f i=1
abbrev pB {α:Type}(f:α→ℤ)(i:α):=f i=2
lemma s1 {ι α:Type} [AddCommMonoid α] (t:Finset ι) (a:ι) (v:α):
    ∑ i∈t,(if i=a then v else 0)=if a∈t then v else 0:=by simp[Finset.sum_ite_eq']
lemma s2 {ι α:Type} [AddCommMonoid α] (t:Finset ι) (a b:ι) (hab:a≠b) (v w:α):
    ∑ i∈t,(if i=a then v else if i=b then w else 0)=
      (if a∈t then v else 0)+(if b∈t then w else 0):=by
  have:∀ i:ι,(if i=a then v else if i=b then w else (0:α))=
      (if i=a then v else 0)+(if i=b then w else 0):=fun i=>by
    by_cases h1:i=a;· subst h1;simp[hab]
    by_cases h2:i=b;· subst h2;simp[hab.symm]
    simp[h1,h2]
  simp_rw[this,sum_add_distrib,s1]
lemma s3 {ι α:Type} [AddCommMonoid α] (t:Finset ι) (a b c:ι)
    (hab:a≠b) (hac:a≠c) (hbc:b≠c) (u v w:α):
    ∑ i∈t,(if i=a then u else if i=b then v else if i=c then w else 0)=
      (if a∈t then u else 0)+(if b∈t then v else 0)+(if c∈t then w else 0):=by
  have:∀ i:ι,(if i=a then u else if i=b then v else if i=c then w else (0:α))=
      (if i=a then u else 0)+(if i=b then v else 0)+(if i=c then w else 0):=fun i=>by
    by_cases h1:i=a;· subst h1;simp[hab,hac]
    by_cases h2:i=b;· subst h2;simp[hab.symm,hbc]
    by_cases h3:i=c;· subst h3;simp[hac.symm,hbc.symm]
    simp[h1,h2,h3]
  simp_rw[this,sum_add_distrib,s1]
lemma vd {ι:Type} (s:Finset ι) (q:ι→V4) (hs:4≤ s.card):
    ∃ t⊆s,t.Nonempty∧t≠s∧∑ i∈t,q i=0:=by
  by_cases h0:∃ i∈s,q i=0
  · obtain ⟨i,hi,hqi⟩:=h0
    refine ⟨{i},singleton_subset_iff.mpr hi,singleton_nonempty i,?_,by simp[hqi]⟩
    intro heq;have:s.card=1:=by rw[←heq];simp
    omega
  · push Not at h0
    by_cases hd:∃ i∈s,∃ j∈s,i≠j∧q i=q j
    · obtain ⟨i,hi,j,hj,hij,hqij⟩:=hd
      refine ⟨{i,j},fun x hx=>by simp only[mem_insert,mem_singleton] at hx;rcases hx with rfl|rfl <;> assumption,
        ⟨i,by simp⟩,?_,by rw[sum_pair hij,hqij,va]⟩
      intro heq;have:s.card=2:=by rw[←heq,card_pair hij]
      omega
    · push Not at hd
      have hc:=card_image_of_injOn (fun i hi j hj hq=>by_contra fun hij=>hd i hi j hj hij hq);have hle:(s.image q).card≤3:=
        (clc (fun v hv=>by
          obtain ⟨i,hi,rfl⟩:=mem_image.mp hv;exact mem_erase.mpr ⟨h0 i hi,mem_univ _⟩)).trans vce.le
      omega
lemma vl3 {ι:Type} (s:Finset ι) (q:ι→V4)
    (hmin:∀ t⊆s,t.Nonempty→∑ i∈t,q i=0→t=s):s.card≤3:=by
  by_contra h;push Not at h
  obtain ⟨t,hts,htne,hne,ht0⟩:=vd s q h;exact hne (hmin t hts htne ht0)
lemma ev {ι:Type} (s:Finset ι) (hs:s.card≤3):
    ∃ q:ι→V4,∑ i∈s,q i=0∧∀ t⊆s,t.Nonempty→∑ i∈t,q i=0→t=s:=by
  have hc:s.card=0∨s.card=1∨s.card=2∨s.card=3:=by omega
  rcases hc with h0|h1|h2|h3
  · have:s=∅:=card_eq_zero.mp h0;subst this
    exact ⟨fun _=>0,by simp,fun t ht hne _=>(hne.ne_empty (Finset.subset_empty.mp ht)).elim⟩
  · obtain ⟨a,rfl⟩:=card_eq_one.mp h1
    exact ⟨fun _=>0,by simp,fun t ht hne _=>esl ht (by have:=hne.card_pos;simp at this ⊢;omega)⟩
  · obtain ⟨a,b,hab,rfl⟩:=card_eq_two.mp h2
    refine ⟨fun _=>e1,by rw[sum_pair hab,va],fun t ht hne hts=>?_⟩
    have hc':t.card=1∨t.card=2:=by
      have hle:=clc ht;rw[card_pair hab] at hle;have:=hne.card_pos;omega
    rcases hc' with h1|h2
    · obtain ⟨c,rfl⟩:=card_eq_one.mp h1;simp only[sum_singleton] at hts
      exact absurd (congrFun hts 0) (by decide)
    · exact esl ht (by rw[card_pair hab,h2])
  · obtain ⟨a,b,c,hab,hac,hbc,rfl⟩:=card_eq_three.mp h3
    let q:ι→V4:=fun i=>if i=a then e1 else if i=b then e2 else if i=c then e3 else 0;refine ⟨q,by simp only[q];rw[s3 _ a b c hab hac hbc];exact ve _ 0 (by simp[e1,e2,e3];decide) (by simp[e1,e2,e3];decide),
      fun t ht hne hts=>?_⟩
    simp only[q] at hts;rw[s3 t a b c hab hac hbc] at hts;have h0:=congrFun hts 0;have h1:=congrFun hts 1;have hall:(a∈t↔b∈t)∧(a∈t↔c∈t):=by
      by_cases ha:a∈t <;> by_cases hb:b∈t <;> by_cases hc':c∈t <;> simp[ha,hb,hc',e1,e2,e3] at h0 h1 ⊢
    by_cases ha:a∈t
    · exact Subset.antisymm ht fun i hi=>by
        simp only[mem_insert,mem_singleton] at hi;rcases hi with rfl|rfl|rfl;exact ha;exact hall.1.mp ha;exact hall.2.mp ha
    · exfalso;obtain ⟨i,hi⟩:=hne;have:=ht hi;simp only[mem_insert,mem_singleton] at this
      rcases this with rfl|rfl|rfl;exact ha hi;exact ha (hall.1.mpr hi);exact ha (hall.2.mpr hi)
lemma oec {ι:Type} (u:Finset ι) (f:ι→ℤ):
    ∑ i∈u.filter (pN f),(-f i) % 2=((u.filter (pO f)).card:ℤ):=by
  have hf:u.filter (pO f)=(u.filter (pN f)).filter (fun i=>(-f i) % 2=1):=by
    ext i;simp only[mem_filter];tauto
  rw[hf,Finset.card_filter,Nat.cast_sum]
  exact sum_congr rfl fun i hi=>by have:=(fm hi).2;by_cases h:(-f i) % 2=1 <;> simp[h] <;> omega
lemma snm {ι:Type} (neg:Finset ι) (f:ι→ℤ) (hn:∀ i∈neg,f i<0):
    ∑ i∈neg,(-f i) % 2=((neg.filter fun i=>(-f i) % 2=1).card:ℤ):=by
  rw[Finset.card_filter,Nat.cast_sum]
  exact sum_congr rfl fun i hi=>by have:=hn i hi;by_cases h:(-f i) % 2=1 <;> simp[h] <;> omega
lemma sep {ι:Type} (p:Finset ι) (f:ι→ℤ)
    (hp:∀ i∈p,f i=1∨f i=2) (target:ℤ) (ht0:0≤ target) (hte:target % 2=0)
    (htle:target≤∑ i∈p,f i):
    ∃ bp⊆p,(∑ i∈bp,f i)=target∧((∀ i∈bp,f i=2)∨(∀ i∈p \ bp,f i=1)):=by
  set twos:=p.filter (pB f);set ones:=p.filter (pA f);have hd:Disjoint twos ones:=disjoint_filter.mpr fun i _ h1 h2=>by omega
  have hu:p=twos∪ones:=by
    ext i;simp only[twos,ones,mem_union,mem_filter]
    exact ⟨fun hi=>(hp i hi).elim (fun h=>Or.inr ⟨hi,h⟩) (fun h=>Or.inl ⟨hi,h⟩),fun h=>h.elim And.left And.left⟩
  have h2:∑ i∈twos,f i=2*(twos.card:ℤ):=by
    calc ∑ i∈twos,f i=∑ _i∈twos,(2:ℤ):=sum_congr rfl fun i hi=>(fm hi).2
      _=2*(twos.card:ℤ):=by simp[mul_comm]
  have h1:∑ i∈ones,f i=(ones.card:ℤ):=by
    calc ∑ i∈ones,f i=∑ _i∈ones,(1:ℤ):=sum_congr rfl fun i hi=>(fm hi).2
      _=(ones.card:ℤ):=by simp
  have htot:∑ i∈p,f i=2*(twos.card:ℤ)+(ones.card:ℤ):=by rw[hu,sum_union hd,h2,h1]
  by_cases htw:target≤2*(twos.card:ℤ)
  · obtain ⟨bp,hsub,hc⟩:=exists_subset_card_eq (by omega:(target / 2).toNat≤ twos.card)
    refine ⟨bp,hsub.trans (filter_subset _ _),?_,Or.inl fun i hi=>(fm (hsub hi)).2⟩
    calc ∑ i∈bp,f i=∑ _i∈bp,(2:ℤ):=sum_congr rfl fun i hi=>(fm (hsub hi)).2
      _=2*(bp.card:ℤ):=by simp[mul_comm]
      _=target:=by rw[hc];omega
  · obtain ⟨r,hsub,hc⟩:=exists_subset_card_eq (by omega:(target - 2*(twos.card:ℤ)).toNat≤ ones.card)
    refine ⟨twos∪r,union_subset (filter_subset _ _) (hsub.trans (filter_subset _ _)),?_,Or.inr fun i hi=>?_⟩
    · rw[sum_union (Disjoint.mono_right hsub hd),h2]
      have hr:∑ i∈r,f i=(r.card:ℤ):=by
        calc ∑ i∈r,f i=∑ _i∈r,(1:ℤ):=sum_congr rfl fun i hi=>(fm (hsub hi)).2
          _=(r.card:ℤ):=by simp
      rw[hr,hc];omega
    · have ⟨hip,hnot⟩:=mdm hi
      exact (hp i hip).resolve_right fun h=>hnot (mem_union_left _ (fr ⟨hip,h⟩))
lemma sns {ι:Type} (u:Finset ι) (f:ι→ℤ) (hne:∀ i∈u,f i≠0):
    Disjoint (u.filter (pN f)) (u.filter fun i=>0<f i)∧
    u.filter (pN f)∪u.filter (fun i=>0<f i)=u:=
  ⟨disjoint_filter.mpr fun i _ h1 h2=>by omega,
   by ext i;simp only[mem_union,mem_filter]
      exact ⟨fun h=>h.elim And.left And.left,fun hi=>by have:=hne i hi;by_cases hlt:f i<0;exact Or.inl ⟨hi,hlt⟩;exact Or.inr ⟨hi,by omega⟩⟩⟩
lemma ps {ι:Type} (u:Finset ι) (f:ι→ℤ) (hle:∀ i∈u,f i≤2):
    Disjoint (u.filter (pA f)) (u.filter (pB f))∧
    u.filter (pA f)∪u.filter (pB f)=u.filter (fun i=>0<f i):=
  ⟨disjoint_filter.mpr fun i _ h1 h2=>by omega,
   by ext i;simp only[mem_union,mem_filter]
      exact ⟨fun h=>h.elim (fun ⟨hi,h1⟩=>⟨hi,by omega⟩) (fun ⟨hi,h2⟩=>⟨hi,by omega⟩),
             fun ⟨hi,hgt⟩=>by have:=hle i hi;by_cases h1:f i=1;exact Or.inl ⟨hi,h1⟩;exact Or.inr ⟨hi,by omega⟩⟩⟩
lemma ns {ι:Type} (u:Finset ι) (f:ι→ℤ):
    Disjoint (u.filter (pO f)) (u.filter (pE f))∧
    u.filter (pO f)∪u.filter (pE f)=u.filter (pN f):=
  ⟨disjoint_filter.mpr fun i _ h1 h2=>by omega,
   by ext i;simp only[mem_union,mem_filter]
      exact ⟨fun h=>h.elim (fun ⟨hi,h1,_⟩=>⟨hi,h1⟩) (fun ⟨hi,h1,_⟩=>⟨hi,h1⟩),
             fun ⟨hi,hlt⟩=>by by_cases hm:(-f i) % 2=1;exact Or.inl ⟨hi,hlt,hm⟩;exact Or.inr ⟨hi,hlt,by omega⟩⟩⟩
lemma pbg {ι:Type} (u:Finset ι) (f:ι→ℤ)
    (hne:∀ i∈u,f i≠0) (hle:∀ i∈u,f i≤2) (hsum:∑ i∈u,f i=0):
    ∃ (k:ℕ) (B:Fin k→Finset ι),
      2*((u.filter (pN f)).card:ℤ) -
        max 0 ((∑ i∈u.filter (pN f),(-f i) % 2) - ((u.filter (pA f)).card:ℤ))≤2*(k:ℤ)∧
      (∀ j,(B j).Nonempty)∧(∀ j,B j⊆u)∧(∀ j,∑ i∈B j,f i=0)∧
      (∀ j1 j2,j1≠j2→Disjoint (B j1) (B j2))∧(univ.biUnion B=u):=by
  have hmain:∀ (neg pos:Finset ι),Disjoint neg pos→(∀ i∈neg,f i<0)→
      (∀ i∈pos,f i=1∨f i=2)→(∑ i∈neg,-f i)=(∑ i∈pos,f i)→
      ∃ (k:ℕ) (B:Fin k→Finset ι),
        2*(neg.card:ℤ) - max 0 ((∑ i∈neg,(-f i) % 2) - ((pos.filter (pA f)).card:ℤ))≤2*(k:ℤ)∧
        (∀ j,(B j).Nonempty)∧(∀ j,B j⊆neg∪pos)∧(∀ j,∑ i∈B j,f i=0)∧
        (∀ j1 j2,j1≠j2→Disjoint (B j1) (B j2))∧(univ.biUnion B=neg∪pos):=by
    intro neg pos;induction neg using Finset.strongInduction generalizing pos with
    | H neg ih=>
      intro hdisj hneg hpos hbal
      by_cases hn0:neg=∅
      · subst hn0
        have hp0:pos=∅:=by
          by_contra hpne
          have hgt:0 < ∑ j∈pos,f j:=sum_pos (fun j hj=>by rcases hpos j hj with h|h <;> omega) (nonempty_iff_ne_empty.mpr hpne)
          simp only[sum_empty] at hbal;omega
        subst hp0;exact ⟨0,fun j=>j.elim0,by simp,fun j=>j.elim0,fun j=>j.elim0,fun j=>j.elim0,fun j=>j.elim0,by simp⟩
      · set n:=neg.card;set x:=((pos.filter (pA f)).card:ℤ);set o:=∑ i∈neg,(-f i) % 2
        have ho_eq:o=((neg.filter fun i=>(-f i) % 2=1).card:ℤ):=snm neg f hneg;have hall1:∀ (neg' pos':Finset ι),(∀ i∈neg',f i<0)→(∀ i∈pos',f i=1)→
            (∑ i∈neg',-f i)=(∑ i∈pos',f i)→(∑ i∈neg',(-f i) % 2)≤((pos'.filter (pA f)).card:ℤ):=by
          intro neg' pos' hneg' hpos' hbal';have h1:∑ i∈neg',(-f i) % 2≤(neg'.card:ℤ):=
            calc ∑ i∈neg',(-f i) % 2≤∑ _i∈neg',(1:ℤ):=sum_le_sum fun i hi=>by have:=hneg' i hi;omega
              _=_:=by simp
          have h2:(neg'.card:ℤ)≤∑ i∈neg',-f i:=
            calc (neg'.card:ℤ)=∑ _i∈neg',(1:ℤ):=by simp
              _≤ _:=sum_le_sum fun i hi=>by have:=hneg' i hi;omega
          have h3:∑ i∈pos',f i=((pos'.filter (pA f)).card:ℤ):=by
            rw[filter_true_of_mem hpos']
            calc ∑ i∈pos',f i=∑ _i∈pos',(1:ℤ):=sum_congr rfl hpos'
              _=_:=by simp
          omega
        have hstep:∃ (bn bp:Finset ι),bn.Nonempty∧bn⊆neg∧bp⊆pos∧
            (∑ i∈bn,-f i)=(∑ i∈bp,f i)∧
            2*(n:ℤ) - max 0 (o - x) - 2≤
            2*((neg \ bn).card:ℤ) - max 0 ((∑ i∈neg \ bn,(-f i) % 2) - (((pos \ bp).filter (pA f)).card:ℤ)):=by
          by_cases hev:(neg.filter fun i=>(-f i) % 2=0).Nonempty
          · obtain ⟨a,ha⟩:=hev;have ⟨haneg,hm0⟩:=fm ha
            have htle:-f a≤∑ i∈pos,f i:=by
              rw[←hbal];exact Finset.single_le_sum (f:=fun i=>-f i) (fun i hi=>by have:=hneg i hi;omega) haneg
            obtain ⟨bp,hbp_sub,hbp_sum,hbp_pref⟩:=sep pos f hpos (-f a) (by have:=hneg a haneg;omega) hm0 htle
            refine ⟨{a},bp,singleton_nonempty a,singleton_subset_iff.mpr haneg,hbp_sub,by simp[hbp_sum],?_⟩
            have hnc:(neg \ {a}).card=n - 1:=by rw[card_sdiff_of_subset (singleton_subset_iff.mpr haneg),card_singleton]
            have hnp:1≤ n:=cpm ⟨a,haneg⟩;have hoc:∑ i∈neg \ {a},(-f i) % 2=o:=by
              have hs:=sum_sdiff (singleton_subset_iff.mpr haneg) (f:=fun i=>(-f i) % 2);simp only[sum_singleton,hm0,add_zero] at hs;exact hs
            rcases hbp_pref with h2|h1
            · have hxc:((pos \ bp).filter (pA f)).card=(pos.filter (pA f)).card:=by
                congr 1;ext i;simp only[mem_filter,mem_sdiff];exact ⟨fun ⟨⟨hi,_⟩,h⟩=>⟨hi,h⟩,fun ⟨hi,h⟩=>⟨⟨hi,fun hb=>by have:=h2 i hb;omega⟩,h⟩⟩
              rw[hnc,hoc,hxc];omega
            · have hbal':∑ i∈neg \ {a},-f i=∑ i∈pos \ bp,f i:=by
                have s1:=sum_sdiff (singleton_subset_iff.mpr haneg) (f:=fun i=>-f i);have s2:=sum_sdiff hbp_sub (f:=f);simp only[sum_singleton] at s1;omega
              have hle':=hall1 (neg \ {a}) (pos \ bp) (fun i hi=>hneg i (sdiff_subset hi)) h1 hbal'
              rw[hnc];omega
          · have hodd:∀ i∈neg,(-f i) % 2=1:=fun i hi=>by
              have:=hneg i hi;by_contra hm;exact hev ⟨i,fr ⟨hi,by omega⟩⟩
            have hon:o=(n:ℤ):=by rw[ho_eq,filter_true_of_mem hodd]
            by_cases hx0:(pos.filter (pA f)).Nonempty
            · obtain ⟨p1,hp1⟩:=hx0;have ⟨hp1p,hfp1⟩:=fm hp1
              obtain ⟨a,haneg⟩:=nonempty_iff_ne_empty.mpr hn0;have hm1:=hodd a haneg;have htle:-f a - 1≤∑ i∈pos.erase p1,f i:=by
                have s1:=add_sum_erase pos f hp1p;have s2:=Finset.single_le_sum (f:=fun i=>-f i) (fun i hi=>by have:=hneg i hi;omega) haneg;omega
              obtain ⟨bp0,hbp0_sub,hbp0_sum,hbp0_pref⟩:=sep (pos.erase p1) f
                (fun i hi=>hpos i (mem_of_mem_erase hi)) (-f a - 1) (by have:=hneg a haneg;omega) (by omega) htle
              have hp1n:p1∉bp0:=fun h=>notMem_erase p1 pos (hbp0_sub h);refine ⟨{a},insert p1 bp0,singleton_nonempty a,singleton_subset_iff.mpr haneg,
                insert_subset hp1p (hbp0_sub.trans (erase_subset p1 pos)),
                by rw[sum_singleton,sum_insert hp1n,hfp1,hbp0_sum];ring,?_⟩
              have hnc:(neg \ {a}).card=n - 1:=by rw[card_sdiff_of_subset (singleton_subset_iff.mpr haneg),card_singleton]
              have hnp:1≤ n:=cpm ⟨a,haneg⟩;have hoc:∑ i∈neg \ {a},(-f i) % 2=o - 1:=by
                have hs:=sum_sdiff (singleton_subset_iff.mpr haneg) (f:=fun i=>(-f i) % 2);simp only[sum_singleton,hm1] at hs;omega
              rcases hbp0_pref with h2|h1
              · have hxc:(((pos \ insert p1 bp0).filter (pA f)).card:ℤ)=x - 1:=by
                  have hsub:(pos \ insert p1 bp0).filter (pA f)=(pos.filter (pA f)).erase p1:=by
                    ext i;simp only[mem_filter,mem_sdiff,mem_insert,mem_erase]
                    exact ⟨fun ⟨⟨hi,hni⟩,hf1⟩=>⟨fun h=>hni (Or.inl h),hi,hf1⟩,
                      fun ⟨hni,hi,hf1⟩=>⟨⟨hi,fun h=>h.elim hni (fun hb=>by have:=h2 i hb;omega)⟩,hf1⟩⟩
                  rw[hsub,card_erase_of_mem hp1];have:=cpm ⟨p1,hp1⟩;omega
                rw[hnc,hoc,hxc];omega
              · have hsdiff:pos \ insert p1 bp0=(pos.erase p1) \ bp0:=by ext i;simp only[mem_sdiff,mem_insert,mem_erase];tauto
                have hbal':∑ i∈neg \ {a},-f i=∑ i∈pos \ insert p1 bp0,f i:=by
                  have s1:=sum_sdiff (singleton_subset_iff.mpr haneg) (f:=fun i=>-f i);have s2:=sum_sdiff (insert_subset hp1p (hbp0_sub.trans (erase_subset p1 pos))) (f:=f)
                  rw[sum_insert hp1n,hfp1,hbp0_sum] at s2;simp only[sum_singleton] at s1;omega
                have hle':=hall1 (neg \ {a}) (pos \ insert p1 bp0) (fun i hi=>hneg i (sdiff_subset hi)) (by rw[hsdiff];exact h1) hbal'
                rw[hnc];omega
            · have hall2:∀ i∈pos,f i=2:=fun i hi=>(hpos i hi).resolve_left fun h=>hx0 ⟨i,fr ⟨hi,h⟩⟩
              have hxe:x=0:=by show ((pos.filter (pA f)).card:ℤ)=0;simp[Finset.not_nonempty_iff_eq_empty.mp hx0]
              have hneven:(n:ℤ) % 2=0:=by
                have s1:(∑ i∈pos,f i) % 2=0:=by
                  have:∑ i∈pos,f i=2*(pos.card:ℤ):=by
                    calc ∑ i∈pos,f i=∑ _i∈pos,(2:ℤ):=sum_congr rfl hall2
                      _=_:=by simp[mul_comm]
                  omega
                have s2:(∑ i∈neg,-f i) % 2=o % 2:=by show (∑ i∈neg,-f i) % 2=(∑ i∈neg,(-f i) % 2) % 2;rw[Finset.sum_int_mod]
                omega
              have hn2:2≤ n:=by have:=cpm (nonempty_iff_ne_empty.mpr hn0);omega
              obtain ⟨a,haneg,b,hbneg,hab⟩:=Finset.one_lt_card.mp (by omega:1<neg.card)
              have hsub_ab:({a,b}:Finset ι)⊆neg:=fun i hi=>by
                simp only[mem_insert,mem_singleton] at hi;rcases hi with rfl|rfl <;> assumption
              have htle:-f a+-f b≤∑ i∈pos,f i:=by
                rw[←hbal]
                exact (sum_pair hab (f:=fun i=>-f i)).symm.trans_le
                  (Finset.sum_le_sum_of_subset_of_nonneg hsub_ab fun i hi _=>by have:=hneg i hi;omega)
              obtain ⟨bp,hbp_sub,hbp_sum,_⟩:=sep pos f hpos (-f a+-f b)
                (by have:=hneg a haneg;have:=hneg b hbneg;omega) (by have:=hodd a haneg;have:=hodd b hbneg;omega) htle
              refine ⟨{a,b},bp,⟨a,by simp⟩,hsub_ab,hbp_sub,by rw[sum_pair hab,hbp_sum],?_⟩
              have hnc:(neg \ {a,b}).card=n - 2:=by rw[card_sdiff_of_subset hsub_ab,card_pair hab]
              have hoc:∑ i∈neg \ {a,b},(-f i) % 2=o - 2:=by
                have hs:=sum_sdiff hsub_ab (f:=fun i=>(-f i) % 2)
                rw[sum_pair hab,hodd a haneg,hodd b hbneg] at hs;omega
              have hxc:(((pos \ bp).filter (pA f)).card:ℤ)=0:=by
                have:(pos \ bp).filter (pA f)=∅:=by
                  ext i;simp only[mem_filter,mem_sdiff,Finset.notMem_empty,iff_false]
                  rintro ⟨⟨hi,_⟩,h1⟩;have:=hall2 i hi;omega
                simp[this]
              rw[hnc,hoc,hxc,hxe,hon];omega
        obtain ⟨bn,bp,hbnne,hbnsub,hbpsub,hbeql,hmeas⟩:=hstep;have hd':Disjoint (neg \ bn) (pos \ bp):=Disjoint.mono sdiff_subset sdiff_subset hdisj;have hbal':∑ i∈neg \ bn,-f i=∑ i∈pos \ bp,f i:=by
          have s1:=sum_sdiff hbnsub (f:=fun i=>-f i);have s2:=sum_sdiff hbpsub (f:=f);omega
        obtain ⟨k',B',hk',hBne',hBsub',hBsum',hBdisj',hBuni'⟩:=
          ih (neg \ bn) (Finset.sdiff_ssubset hbnsub hbnne) (pos \ bp) hd'
            (fun i hi=>hneg i (sdiff_subset hi)) (fun i hi=>hpos i (sdiff_subset hi)) hbal'
        let B:Fin (k'+1)→Finset ι:=Fin.cons (bn∪bp) B';refine ⟨k'+1,B,by omega,
          Fin.cases (hbnne.mono subset_union_left) hBne',
          Fin.cases (union_subset_union hbnsub hbpsub) (fun j'=>(hBsub' j').trans (union_subset_union sdiff_subset sdiff_subset)),
          Fin.cases (by
            simp only[B,Fin.cons_zero]
            rw[sum_union (Disjoint.mono hbnsub hbpsub hdisj)]
            have:∑ i∈bn,f i=-∑ i∈bn,-f i:=by rw[sum_neg_distrib,neg_neg]
            omega) hBsum',
          fun j1 j2 hj=>by
            revert hj
            refine Fin.cases (motive:=fun j1=>j1≠j2→Disjoint (B j1) (B j2)) ?_ (fun j1'=>?_) j1
            · refine Fin.cases (motive:=fun j2=>0≠j2→Disjoint (B 0) (B j2))
                (fun h=>(h rfl).elim) (fun j2' _=>by
                  simp only[B,Fin.cons_zero,Fin.cons_succ];refine Disjoint.mono_right (hBsub' j2') ?_;exact disjoint_union_right.mpr
                    ⟨disjoint_union_left.mpr ⟨disjoint_sdiff_self_right,(Disjoint.mono sdiff_subset hbpsub hdisj).symm⟩,
                     disjoint_union_left.mpr ⟨Disjoint.mono hbnsub sdiff_subset hdisj,disjoint_sdiff_self_right⟩⟩) j2
            · refine Fin.cases (motive:=fun j2=>j1'.succ≠j2→Disjoint (B j1'.succ) (B j2))
                (fun _=>by
                  simp only[B,Fin.cons_zero,Fin.cons_succ];refine Disjoint.mono_left (hBsub' j1') ?_;exact disjoint_union_left.mpr
                    ⟨disjoint_union_right.mpr ⟨disjoint_sdiff_self_left,Disjoint.mono sdiff_subset hbpsub hdisj⟩,
                     disjoint_union_right.mpr ⟨(Disjoint.mono hbnsub sdiff_subset hdisj).symm,disjoint_sdiff_self_left⟩⟩)
                (fun j2' h=>by
                  simp only[B,Fin.cons_succ];exact hBdisj' j1' j2' fun heq=>h (congrArg Fin.succ heq)) j2,
          by ext i;simp only[mem_biUnion,mem_univ,true_and,mem_union]
             exact ⟨fun ⟨j,hj⟩=>Fin.cases (motive:=fun j=>i∈B j→i∈neg∨i∈pos)
                  (fun h=>mum (union_subset_union hbnsub hbpsub (by simpa[B] using h)))
                  (fun j' h=>mum ((union_subset_union sdiff_subset sdiff_subset) (hBsub' j' (by simpa[B] using h)))) j hj,
              fun hi=>if h1:i∈bn∪bp then ⟨0,by simpa[B] using h1⟩ else by
                have hi':i∈(neg \ bn)∪(pos \ bp):=mur (hi.elim
                  (fun h=>Or.inl (mdr ⟨h,fun hb=>h1 (mem_union_left _ hb)⟩))
                  (fun h=>Or.inr (mdr ⟨h,fun hb=>h1 (mem_union_right _ hb)⟩)))
                rw[←hBuni'] at hi';obtain ⟨j',hj'⟩:=mem_biUnion.mp hi'
                exact ⟨j'.succ,by simpa[B] using hj'⟩⟩⟩
  obtain ⟨hd,hu⟩:=sns u f hne;have hbal:∑ i∈u.filter (pN f),-f i=∑ i∈u.filter (fun i=>0<f i),f i:=by
    have:=hsum;rw[←hu,sum_union hd] at this;rw[sum_neg_distrib];omega
  have hpf:(u.filter fun i=>0<f i).filter (pA f)=u.filter (pA f):=by
    ext i;simp only[mem_filter];exact ⟨fun ⟨⟨hi,_⟩,h1⟩=>⟨hi,h1⟩,fun ⟨hi,h1⟩=>⟨⟨hi,by omega⟩,h1⟩⟩
  obtain ⟨k,B,hk,hBne,hBsub,hBsum,hBdisj,hBuni⟩:=hmain (u.filter (pN f)) (u.filter fun i=>0<f i) hd
    (fun i hi=>(fm hi).2) (fun i hi=>by have h1:=(fm hi).2;have h2:=hle i (fm hi).1;omega) hbal
  rw[hpf] at hk;rw[hu] at hBsub hBuni;exact ⟨k,B,hk,hBne,hBsub,hBsum,hBdisj,hBuni⟩
lemma bl3 {ι:Type} (s:Finset ι) (f:ι→ℤ) (q:ι→V4)
    (hmin:∀ t⊆s,t.Nonempty→∑ i∈t,(f i,q i)=0→t=s)
    {k:ℕ} (B:Fin k→Finset ι) (hBne:∀ j,(B j).Nonempty) (hBsum:∀ j,∑ i∈B j,f i=0)
    (hBdisj:∀ j1 j2,j1≠j2→Disjoint (B j1) (B j2)) (hBuni:univ.biUnion B=s):k≤3:=by
  have:=vl3 (univ:Finset (Fin k)) (fun j=>∑ i∈B j,q i) fun T _ hTne hTq=>by
    have hpd:(T:Set (Fin k)).PairwiseDisjoint B:=fun j1 _ j2 _ h=>hBdisj j1 j2 h;have hteq:T.biUnion B=s:=hmin (T.biUnion B)
      (by rw[←hBuni];intro i hi;obtain ⟨j,_,hij⟩:=mem_biUnion.mp hi;exact mem_biUnion.mpr ⟨j,mem_univ j,hij⟩)
      (by obtain ⟨j,hj⟩:=hTne;exact (hBne j).mono (Finset.subset_biUnion_of_mem B hj))
      (Prod.ext (by simp only[Prod.fst_sum,Prod.fst_zero];rw[Finset.sum_biUnion hpd];exact sum_eq_zero fun j _=>hBsum j)
                (by simp only[Prod.snd_sum,Prod.snd_zero];rw[Finset.sum_biUnion hpd];exact hTq))
    ext j;simp only[mem_univ,iff_true];by_contra hj;obtain ⟨i,hi⟩:=hBne j
    have his:i∈s:=by rw[←hBuni];exact mem_biUnion.mpr ⟨j,mem_univ j,hi⟩
    rw[←hteq] at his;obtain ⟨j',hj'T,hij'⟩:=mem_biUnion.mp his
    exact disjoint_left.mp (hBdisj j j' (fun h=>hj (h ▸ hj'T))) hi hij'
  simpa using this
lemma ens {ι:Type} (u t:Finset ι) (f:ι→ℤ) (hne:∀ i∈u,f i≠0)
    (hsum:∑ i∈u,f i=0) (htu:t⊆u) (ht0:∑ i∈t,f i=0) (hneg:u.filter (pN f)⊆t):t=u:=by
  have hs0:∑ i∈u \ t,f i=0:=by have:=sum_sdiff htu (f:=f);omega
  have hp:∀ i∈u \ t,0<f i:=fun i hi=>by
    have ⟨hiu,hit⟩:=mdm hi;have:=hne i hiu;by_contra h;exact hit (hneg (mem_filter.mpr ⟨hiu,by omega⟩))
  exact Subset.antisymm htu (Finset.sdiff_eq_empty_iff_subset.mp (by
    by_contra hn;have:=sum_pos hp (nonempty_iff_ne_empty.mpr hn);omega))
lemma eps {ι:Type} (u t:Finset ι) (f:ι→ℤ) (hne:∀ i∈u,f i≠0)
    (hsum:∑ i∈u,f i=0) (htu:t⊆u) (ht0:∑ i∈t,f i=0) (hpos:u.filter (fun i=>0<f i)⊆t):t=u:=by
  have hs0:∑ i∈u \ t,f i=0:=by have:=sum_sdiff htu (f:=f);omega
  have hn:∀ i∈u \ t,f i<0:=fun i hi=>by
    have ⟨hiu,hit⟩:=mdm hi;have:=hne i hiu;by_contra h;exact hit (hpos (mem_filter.mpr ⟨hiu,by omega⟩))
  exact Subset.antisymm htu (Finset.sdiff_eq_empty_iff_subset.mp (by
    by_contra hne'
    have hlt:0 < ∑ i∈u \ t,-f i:=sum_pos (fun i hi=>by have:=hn i hi;omega) (nonempty_iff_ne_empty.mpr hne')
    rw[sum_neg_distrib] at hlt;omega))
lemma fnn {ι:Type} (t:Finset ι) (f:ι→ℤ) (htne:t.Nonempty)
    (ht0:∑ i∈t,f i=0) (hp:∀ i∈t,0<f i):False:=by
  have:=sum_pos hp htne;omega
private def mkQ {ι:Type} (q0 q1:ι→ZMod 2):ι→V4:=fun i=>![q0 i,q1 i]
lemma mq0 {ι:Type} (t:Finset ι) (q0 q1:ι→ZMod 2):
    ∑ i∈t,mkQ q0 q1 i=0↔(∑ i∈t,q0 i)=0∧(∑ i∈t,q1 i)=0:=
  ⟨fun h=>⟨by simpa[mkQ,Finset.sum_apply] using congrFun h 0,by simpa[mkQ,Finset.sum_apply] using congrFun h 1⟩,
   fun ⟨h0,h1⟩=>ve _ 0 (by simpa[mkQ,Finset.sum_apply] using h0) (by simpa[mkQ,Finset.sum_apply] using h1)⟩
private def pq1 {ι:Type} (f:ι→ℤ) (i:ι):ZMod 2:=
  if f i<0 then (if (-f i) % 2=1 then (((-f i) - 1) / 2:ℤ) else (((-f i) / 2):ℤ))
  else if f i=2 then 1 else 0
lemma pqs {ι:Type} (u t:Finset ι) (f:ι→ℤ) (q1:ι→ZMod 2)
    (htu:t⊆u) (hf:∀ i∈u,f i≠0∧f i≤2)
    (h1:∀ i∈u,f i<0→(-f i) % 2=1→q1 i=(((-f i) - 1) / 2:ℤ))
    (h2:∀ i∈u,f i<0→(-f i) % 2=0→q1 i=(((-f i) / 2):ℤ))
    (h3:∀ i∈u,f i=2→q1 i=1) (ht0:∑ i∈t,f i=0):
    ∑ i∈t,q1 i=(∑ i∈t.filter (pA f),q1 i)+
      ((((t.filter (pO f)).card:ℤ) - ((t.filter (pA f)).card:ℤ)) / 2:ℤ):=by
  set tO:=t.filter (pO f);set tE:=t.filter (pE f);set t1:=t.filter (pA f);set t2:=t.filter (pB f);obtain ⟨hd,hu⟩:=sns t f (fun i hi=>(hf i (htu hi)).1);obtain ⟨hnd,hnu⟩:=ns t f;obtain ⟨hpd,hpu⟩:=ps t f (fun i hi=>(hf i (htu hi)).2);have hsf:(∑ i∈tO,f i)+(∑ i∈tE,f i)+(∑ i∈t1,f i)+(∑ i∈t2,f i)=0:=by
    have:=ht0;rw[←hu,sum_union hd,←hnu,sum_union hnd,←hpu,sum_union hpd] at this;linarith
  have s1:∑ i∈t1,f i=(t1.card:ℤ):=by
    calc ∑ i∈t1,f i=∑ _i∈t1,(1:ℤ):=sum_congr rfl fun i hi=>(fm hi).2
      _=_:=by simp
  have s2:∑ i∈t2,f i=2*(t2.card:ℤ):=by
    calc ∑ i∈t2,f i=∑ _i∈t2,(2:ℤ):=sum_congr rfl fun i hi=>(fm hi).2
      _=_:=by simp[mul_comm]
  have sO:∑ i∈tO,f i=-(2*∑ i∈tO,((-f i) - 1) / 2+(tO.card:ℤ)):=by
    calc ∑ i∈tO,f i=∑ i∈tO,-(2*(((-f i) - 1) / 2)+1):=
          sum_congr rfl fun i hi=>by have ⟨_,_,hm⟩:=fm hi;omega
      _=-∑ i∈tO,(2*(((-f i) - 1) / 2)+1):=by rw[sum_neg_distrib]
      _=_:=by rw[sum_add_distrib,mul_sum];simp
  have sE:∑ i∈tE,f i=-(2*∑ i∈tE,(-f i) / 2):=by
    calc ∑ i∈tE,f i=∑ i∈tE,-(2*((-f i) / 2)):=
          sum_congr rfl fun i hi=>by have ⟨_,_,hm⟩:=fm hi;omega
      _=-∑ i∈tE,2*((-f i) / 2):=by rw[sum_neg_distrib]
      _=_:=by rw[mul_sum]
  rw[s1,s2,sO,sE] at hsf
  have hint:(∑ i∈tO,((-f i) - 1) / 2)+(∑ i∈tE,(-f i) / 2)+(t2.card:ℤ)=
      2*((∑ i∈tO,((-f i) - 1) / 2)+(∑ i∈tE,(-f i) / 2))+((tO.card:ℤ) - (t1.card:ℤ)) / 2:=by omega
  have hcast:=congrArg (fun k:ℤ=>(k:ZMod 2)) hint;simp only[Int.cast_add,Int.cast_mul,Int.cast_ofNat] at hcast
  rw[show (2:ZMod 2)=0 by decide,zero_mul,zero_add] at hcast
  have hqp:∑ i∈t,q1 i=(∑ i∈tO,q1 i)+(∑ i∈tE,q1 i)+(∑ i∈t1,q1 i)+(∑ i∈t2,q1 i):=by
    conv_lhs=>rw[←hu];rw[sum_union hd,←hnu,sum_union hnd,←hpu,sum_union hpd];ring
  have qO:∑ i∈tO,q1 i=(((∑ i∈tO,((-f i) - 1) / 2):ℤ):ZMod 2):=by
    rw[Int.cast_sum];exact sum_congr rfl fun i hi=>h1 i (htu (fm hi).1) (fm hi).2.1 (fm hi).2.2
  have qE:∑ i∈tE,q1 i=(((∑ i∈tE,(-f i) / 2):ℤ):ZMod 2):=by
    rw[Int.cast_sum];exact sum_congr rfl fun i hi=>h2 i (htu (fm hi).1) (fm hi).2.1 (fm hi).2.2
  have q2:∑ i∈t2,q1 i=((t2.card:ℤ):ZMod 2):=by
    calc ∑ i∈t2,q1 i=∑ _i∈t2,(1:ZMod 2):=sum_congr rfl fun i hi=>h3 i (htu (fm hi).1) (fm hi).2
      _=_:=by simp
  rw[hqp,qO,qE,q2]
  calc _=(∑ i∈t1,q1 i)+((((∑ i∈tO,((-f i) - 1) / 2):ℤ):ZMod 2)+(((∑ i∈tE,(-f i) / 2):ℤ):ZMod 2)+((t2.card:ℤ):ZMod 2)):=by ring
    _=_:=by rw[hcast]
lemma spe {ι:Type} (t:Finset ι) (f:ι→ℤ)
    (hf:∀ i∈t,f i≠0∧f i≤2) (ht0:∑ i∈t,f i=0):
    (t.filter (pO f)).card % 2=(t.filter (pA f)).card % 2:=by
  obtain ⟨hd,hu⟩:=sns t f (fun i hi=>(hf i hi).1);obtain ⟨hpd,hpu⟩:=ps t f (fun i hi=>(hf i hi).2);have h1:∑ i∈t.filter (pN f),-f i=∑ i∈t.filter (fun i=>0<f i),f i:=by
    have:=ht0;rw[←hu,sum_union hd] at this;rw[sum_neg_distrib];omega
  have hn_mod:(∑ i∈t.filter (pN f),-f i) % 2=((t.filter (pO f)).card:ℤ) % 2:=by
    rw[Finset.sum_int_mod,oec]
  have hp_mod:(∑ i∈t.filter fun i=>0<f i,f i) % 2=((t.filter (pA f)).card:ℤ) % 2:=by
    rw[←hpu,sum_union hpd]
    have s1:∑ i∈t.filter (pA f),f i=((t.filter (pA f)).card:ℤ):=by
      calc ∑ i∈t.filter (pA f),f i=∑ _i∈t.filter (pA f),(1:ℤ):=sum_congr rfl fun i hi=>(fm hi).2
        _=_:=by simp
    have s2:∑ i∈t.filter (pB f),f i=2*((t.filter (pB f)).card:ℤ):=by
      calc ∑ i∈t.filter (pB f),f i=∑ _i∈t.filter (pB f),(2:ℤ):=sum_congr rfl fun i hi=>(fm hi).2
        _=_:=by simp[mul_comm]
    rw[s1,s2];omega
  rw[h1] at hn_mod;omega
lemma cg {ι:Type} (u:Finset ι) (f:ι→ℤ) (q:ι→V4) (a p:ι)
    (ha:a∈u) (hp:p∈u) (hap:a≠p) (hfp:f p=2)
    (hsum:∑ i∈u,(f i,q i)=0)
    (hmin:∀ t⊆u,t.Nonempty→∑ i∈t,(f i,q i)=0→t=u):
    let u':=u.erase p;let f':ι→ℤ:=fun i=>if i=a then f a+2 else f i;let q':ι→V4:=fun i=>if i=a then q a+q p else q i
    (∑ i∈u',(f' i,q' i)=0)∧(∀ t⊆u',t.Nonempty→∑ i∈t,(f' i,q' i)=0→t=u'):=by
  intro u' f' q';have hse:∀ t⊆u',∑ i∈t,(f' i,q' i)=∑ i∈(if a∈t then insert p t else t),(f i,q i):=fun t ht=>by
    by_cases hat:a∈t
    · rw[ite_eq_left hat,sum_insert (fun h=>notMem_erase p u (ht h)),
          ←add_sum_erase t (fun i=>(f' i,q' i)) hat,←add_sum_erase t (fun i=>(f i,q i)) hat]
      have hr:∑ i∈t.erase a,(f' i,q' i)=∑ i∈t.erase a,(f i,q i):=
        sum_congr rfl fun i hi=>by simp[f',q',Finset.ne_of_mem_erase hi]
      rw[hr];exact Prod.ext (by simp[f',hfp];ring) (by simp[q'];abel)
    · rw[ite_eq_right hat];exact sum_congr rfl fun i hi=>by simp[f',q',show i≠a from fun h=>hat (h ▸ hi)]
  exact ⟨by rw[hse u' (Subset.refl _),ite_eq_left (mem_erase.mpr ⟨hap,ha⟩),insert_erase hp];exact hsum,
    fun t ht htne hts=>by
      rw[hse t ht] at hts;by_cases hat:a∈t
      · rw[ite_eq_left hat] at hts
        have:=congrArg (fun s=>s.erase p) (hmin (insert p t) (insert_subset hp (ht.trans (erase_subset p u))) (insert_nonempty p t) hts)
        rwa[erase_insert (fun h=>notMem_erase p u (ht h))] at this
      · rw[ite_eq_right hat] at hts;exact absurd ((hmin t (ht.trans (erase_subset p u)) htne hts) ▸ ha) hat⟩
lemma ng5 {ι:Type} (u:Finset ι) (f:ι→ℤ) (q:ι→V4)
    (a p1:ι) (b c:Finset ι) (ha:a∈u) (hp1:p1∈u) (hb:b⊆u) (hc:c⊆u)
    (hbc:b.card=4) (hcc:c.card=3) (hfa:f a=-3) (hfp1:f p1=1)
    (hfb:∀ i∈b,f i=-1) (hfc:∀ i∈c,f i=2)
    (hmin:∀ t⊆u,t.Nonempty→∑ i∈t,(f i,q i)=0→t=u):False:=by
  have hp1b:p1∉b:=fun h=>by have:=hfb p1 h;omega
  have hp1c:p1∉c:=fun h=>by have:=hfc p1 h;omega
  have hdbc:Disjoint b c:=disjoint_left.mpr fun i h1 h2=>by have:=hfb i h1;have:=hfc i h2;omega
  have hne_bc:∀ i∈b,∀ k∈c,i≠k:=fun i hi k hk h=>disjoint_left.mp hdbc hi (h ▸ hk);have hpair_b:∀ i∈b,q i≠q p1:=fun i hi heq=>by
    have ht0:∑ x∈({i,p1}:Finset ι),(f x,q x)=0:=by
      rw[sum_pair (show i≠p1 from fun h=>hp1b (h ▸ hi))];exact Prod.ext (by simp[hfb i hi,hfp1]) (by simp[heq,va])
    have:=(hmin {i,p1} (by intro x hx;simp only[mem_insert,mem_singleton] at hx;rcases hx with rfl|rfl;exact hb hi;exact hp1) ⟨i,by simp⟩ ht0) ▸ ha
    simp only[mem_insert,mem_singleton] at this;rcases this with rfl|rfl;have:=hfb a hi;omega;omega
  have htrip:∀ i∈b,∀ j∈b,i≠j→∀ k∈c,q i+q j≠q k:=fun i hi j hj hij k hk heq=>by
    have ht0:∑ x∈({i,j,k}:Finset ι),(f x,q x)=0:=by
      rw[sum_insert (by simp[hij,hne_bc i hi k hk]),sum_pair (hne_bc j hj k hk)]
      exact Prod.ext (by simp[hfb i hi,hfb j hj,hfc k hk]) (by simp only[Prod.snd_add,Prod.snd_zero];rw[←add_assoc,heq,va])
    have:=(hmin {i,j,k} (by intro x hx;simp only[mem_insert,mem_singleton] at hx;rcases hx with rfl|rfl|rfl;exact hb hi;exact hb hj;exact hc hk) ⟨i,by simp⟩ ht0) ▸ ha
    simp only[mem_insert,mem_singleton] at this;rcases this with rfl|rfl|rfl
    · have:=hfb a hi;omega
    · have:=hfb a hj;omega
    · have:=hfc a hk;omega
  have hquad:∀ k1∈c,∀ k2∈c,k1≠k2→(∑ i∈b,q i)+q k1+q k2≠0:=fun k1 hk1 k2 hk2 hk12 heq=>by
    have ht0:∑ x∈b∪{k1,k2},(f x,q x)=0:=by
      rw[sum_union (disjoint_left.mpr fun i hi hk=>by
        simp only[mem_insert,mem_singleton] at hk;rcases hk with rfl|rfl <;> exact hne_bc i hi _ (by assumption) rfl)]
      refine Prod.ext ?_ (by simp only[Prod.snd_add,Prod.snd_zero,Prod.snd_sum,sum_pair hk12];rw[←add_assoc];exact heq)
      simp only[Prod.fst_add,Prod.fst_zero,Prod.fst_sum];have s1:∑ x∈b,f x=-4:=by
        calc ∑ x∈b,f x=∑ _x∈b,(-1:ℤ):=sum_congr rfl hfb
          _=-(b.card:ℤ):=by simp
          _=-4:=by rw[hbc];norm_num
      rw[s1,sum_pair hk12,hfc k1 hk1,hfc k2 hk2];norm_num
    have:=(hmin _ (union_subset hb (by intro x hx;simp only[mem_insert,mem_singleton] at hx;rcases hx with rfl|rfl <;> exact hc (by assumption)))
      ((cpd (by omega:0<b.card)).mono subset_union_left) ht0) ▸ ha
    rcases mum this with h1|h2
    · have:=hfb a h1;omega
    · simp only[mem_insert,mem_singleton] at h2;rcases h2 with rfl|rfl
      · have:=hfc a hk1;omega
      · have:=hfc a hk2;omega
  have h311:∀ i1∈b,∀ i2∈b,∀ i3∈b,i1≠i2→i1≠i3→i2≠i3→∀ k∈c,
      q i1+q i2+q i3+q p1+q k≠0:=fun i1 hi1 i2 hi2 i3 hi3 h12 h13 h23 k hk heq=>by
    set t:Finset ι:={i1,i2,i3,p1,k};have ht0:∑ x∈t,(f x,q x)=0:=by
      simp only[t]
      rw[sum_insert (by simp[h12,h13,show i1≠p1 from fun h=>hp1b (h ▸ hi1),hne_bc i1 hi1 k hk]),
          sum_insert (by simp[h23,show i2≠p1 from fun h=>hp1b (h ▸ hi2),hne_bc i2 hi2 k hk]),
          sum_insert (by simp[show i3≠p1 from fun h=>hp1b (h ▸ hi3),hne_bc i3 hi3 k hk]),
          sum_pair (show p1≠k from fun h=>hp1c (h ▸ hk))]
      exact Prod.ext (by simp[hfb i1 hi1,hfb i2 hi2,hfb i3 hi3,hfp1,hfc k hk]) (by simp only[Prod.snd_add,Prod.snd_zero];rw[←heq];abel)
    have:=(hmin t (by intro x hx;simp only[t,mem_insert,mem_singleton] at hx;rcases hx with rfl|rfl|rfl|rfl|rfl;exact hb hi1;exact hb hi2;exact hb hi3;exact hp1;exact hc hk) ⟨i1,by simp[t]⟩ ht0) ▸ ha
    simp only[t,mem_insert,mem_singleton] at this;rcases this with rfl|rfl|rfl|rfl|rfl
    · have:=hfb a hi1;omega
    · have:=hfb a hi2;omega
    · have:=hfb a hi3;omega
    · omega
    · have:=hfc a hk;omega
  let q':ι→V4:=fun i=>q i+q p1;have hq'0:∀ i∈b,q' i≠0:=fun i hi h=>hpair_b i hi (by
    have:=congrArg (·+q p1) h;rw[add_assoc,va,add_zero,zero_add] at this;exact this)
  have hq'2:∀ i j:ι,q' i+q' j=q i+q j:=fun i j=>by
    show (q i+q p1)+(q j+q p1)=q i+q j
    calc (q i+q p1)+(q j+q p1)=(q i+q j)+(q p1+q p1):=by abel
      _=q i+q j:=by rw[va,add_zero]
  have hq'3:∀ i j l:ι,q' i+q' j+q' l=q i+q j+q l+q p1:=fun i j l=>by
    show (q i+q p1)+(q j+q p1)+(q l+q p1)=q i+q j+q l+q p1
    calc _=(q i+q j+q l+q p1)+(q p1+q p1):=by abel
      _=_:=by rw[va,add_zero]
  have hq'4:∑ i∈b,q' i=∑ i∈b,q i:=by
    show ∑ i∈b,(q i+q p1)=∑ i∈b,q i
    rw[sum_add_distrib,sum_const,hbc,vn4,add_zero]
  have hb_dup:∃ i∈b,∃ j∈b,i≠j∧q i=q j:=by
    by_contra h;push Not at h
    have hc1:=card_image_of_injOn (fun i hi j hj hq=>by_contra fun hij=>h i hi j hj hij (by
      have:=congrArg (·+q p1) hq
      change (q i+q p1)+q p1=(q j+q p1)+q p1 at this
      rwa[add_assoc,add_assoc,va,add_zero,add_zero] at this))
    have hc2:(b.image q').card≤3:=
      (clc (fun v hv=>by obtain ⟨i,hi,rfl⟩:=mem_image.mp hv;exact mem_erase.mpr ⟨hq'0 i hi,mem_univ _⟩)).trans vce.le
    rw[hc1,hbc] at hc2;omega
  obtain ⟨d1,hd1,d2,hd2,hd12,hqd⟩:=hb_dup;have hz0:(0:V4)∉c.image q:=fun hz=>by
    obtain ⟨k,hk,hqk⟩:=mem_image.mp hz;exact htrip d1 hd1 d2 hd2 hd12 k hk (by rw[hqd,va,hqk])
  have hc_dup:(c.image q).card≤2→∃ k1∈c,∃ k2∈c,k1≠k2∧q k1=q k2:=fun hle=>by
    by_contra h;push Not at h;have:=card_image_of_injOn (fun k1 hk1 k2 hk2 hq=>by_contra fun hk=>h k1 hk1 k2 hk2 hk hq);omega
  have hb_le3:(b.image q').card≤3:=
    (clc (fun v hv=>by obtain ⟨i,hi,rfl⟩:=mem_image.mp hv;exact mem_erase.mpr ⟨hq'0 i hi,mem_univ _⟩)).trans vce.le
  have hb_pos:0<(b.image q').card:=cpm (Finset.image_nonempty.mpr (cpd (by omega:0<b.card)))
  have hcases:(b.image q').card=1∨(b.image q').card=2∨(b.image q').card=3:=by omega
  rcases hcases with h1|h2|h3
  · obtain ⟨v,hv⟩:=card_eq_one.mp h1
    have hbv:∀ i∈b,q' i=v:=fun i hi=>mp1 (hv ▸ mem_image_of_mem q' hi);obtain ⟨i1,r1,hi1r,rfl,hr1c⟩:=Finset.card_eq_succ.mp hbc;obtain ⟨i2,i3,i4,h23,h24,h34,rfl⟩:=card_eq_three.mp hr1c;have hsb:∑ i∈({i1,i2,i3,i4}:Finset ι),q i=0:=by
      rw[←hq'4];calc ∑ i∈({i1,i2,i3,i4}:Finset ι),q' i=∑ _i∈({i1,i2,i3,i4}:Finset ι),v:=sum_congr rfl hbv
        _=(4:ℕ) • v:=by rw[sum_const,hbc]
        _=0:=vn4 v
    have h12:i1≠i2:=fun h=>hi1r (by simp[h])
    have h13:i1≠i3:=fun h=>hi1r (by simp[h])
    have hc_sub:c.image q⊆univ \ {0,v}:=fun z hz=>by
      obtain ⟨k,hk,rfl⟩:=mem_image.mp hz;refine mem_sdiff.mpr ⟨mem_univ _,?_⟩;simp only[mem_insert,mem_singleton,not_or];refine ⟨fun h0=>hz0 (h0 ▸ mem_image_of_mem q hk),fun hvk=>
        h311 i1 (by simp) i2 (by simp) i3 (by simp) h12 h13 h23 k hk
          (by rw[←hq'3,hbv i1 (by simp),hbv i2 (by simp),hbv i3 (by simp),va,zero_add,hvk,va])⟩
    have hv0:(0:V4)≠v:=fun h=>hq'0 i1 (by simp) (by rw[hbv i1 (by simp),←h])
    have hc_le2:(c.image q).card≤2:=by
      calc (c.image q).card≤(univ \ ({0,v}:Finset V4)).card:=clc hc_sub
        _=4 - ({0,v}:Finset V4).card:=by rw[card_sdiff_of_subset (subset_univ _),vcu]
        _=2:=by rw[card_pair hv0]
    obtain ⟨k1,hk1,k2,hk2,hk12,hqk⟩:=hc_dup hc_le2;exact hquad k1 hk1 k2 hk2 hk12 (by rw[hsb,zero_add,hqk,va])
  · obtain ⟨v,w,hvw,hvw_eq⟩:=card_eq_two.mp h2
    obtain ⟨iv,hiv,hqiv⟩:=mem_image.mp (by rw[hvw_eq];simp:v∈b.image q')
    obtain ⟨iw,hiw,hqiw⟩:=mem_image.mp (by rw[hvw_eq];simp:w∈b.image q')
    set bv:=b.filter fun i=>q' i=v;set bw:=b.filter fun i=>q' i=w;have hdvw:Disjoint bv bw:=disjoint_filter.mpr fun i _ h1 h2=>hvw (h1.symm.trans h2);have huvw:bv∪bw=b:=by
      ext i;simp only[bv,bw,mem_union,mem_filter]
      exact ⟨fun h=>h.elim And.left And.left,fun hi=>by
        have:=mem_image_of_mem q' hi;rw[hvw_eq,mem_insert,mem_singleton] at this
        exact this.elim (fun h=>Or.inl ⟨hi,h⟩) (fun h=>Or.inr ⟨hi,h⟩)⟩
    have hcvw:bv.card+bw.card=4:=by rw[←card_union_of_disjoint hdvw,huvw,hbc]
    have hvp:0<bv.card:=cpm ⟨iv,fr ⟨hiv,hqiv⟩⟩;have hwp:0<bw.card:=cpm ⟨iw,fr ⟨hiw,hqiw⟩⟩
    by_cases h22:bv.card=2
    · have hc_sub:c.image q⊆univ \ {0,v+w}:=fun z hz=>by
        obtain ⟨k,hk,rfl⟩:=mem_image.mp hz;refine mem_sdiff.mpr ⟨mem_univ _,?_⟩;simp only[mem_insert,mem_singleton,not_or];exact ⟨fun h0=>hz0 (h0 ▸ mem_image_of_mem q hk),
          fun hvwk=>htrip iv hiv iw hiw (fun h=>hvw (by rw[←hqiv,h,hqiw])) k hk (by rw[←hq'2 iv iw,hqiv,hqiw,hvwk])⟩
      have hne0:(0:V4)≠v+w:=fun h=>hvw (by
        have:=congrArg (v+·) h;rw[←add_assoc,va,zero_add,add_zero] at this;exact this)
      have hc_le2:(c.image q).card≤2:=by
        calc (c.image q).card≤(univ \ ({0,v+w}:Finset V4)).card:=clc hc_sub
          _=4 - ({0,v+w}:Finset V4).card:=by rw[card_sdiff_of_subset (subset_univ _),vcu]
          _=2:=by rw[card_pair hne0]
      obtain ⟨k1,hk1,k2,hk2,hk12,hqk⟩:=hc_dup hc_le2
      have hsb:∑ i∈b,q i=0:=by
        rw[←hq'4,←huvw,sum_union hdvw]
        have s1:∑ i∈bv,q' i=0:=by
          calc ∑ i∈bv,q' i=∑ _i∈bv,v:=sum_congr rfl fun i hi=>(fm hi).2
            _=v+v:=by rw[sum_const,h22,two_nsmul]
            _=0:=va v
        have s2:∑ i∈bw,q' i=0:=by
          calc ∑ i∈bw,q' i=∑ _i∈bw,w:=sum_congr rfl fun i hi=>(fm hi).2
            _=w+w:=by rw[sum_const,show bw.card=2 by omega,two_nsmul]
            _=0:=va w
        rw[s1,s2,add_zero]
      exact hquad k1 hk1 k2 hk2 hk12 (by rw[hsb,zero_add,hqk,va])
    · have hk31:∀ (b3 b1:Finset ι) (u3 u1:V4),b3⊆b→b1⊆b→Disjoint b3 b1→
          b3.card=3→b1.card=1→(∀ i∈b3,q' i=u3)→(∀ i∈b1,q' i=u1)→
          u3≠0→u1≠0→u3≠u1→False:=fun b3 b1 u3 u1 hb3 hb1 hd h3c h1c hq3 hq1 hu3 hu1 hu31=>by
        obtain ⟨k,hk⟩:=cpd (by omega:0<c.card)
        obtain ⟨j1,j2,j3,h12,h13,h23,hb3_eq⟩:=card_eq_three.mp h3c;obtain ⟨j4,hb1_eq⟩:=card_eq_one.mp h1c;have hj4:∀ i∈b3,i≠j4:=fun i hi heq=>disjoint_left.mp hd hi (heq ▸ hb1_eq ▸ by simp)
        exact k31 u3 u1 (q k) hu3 hu1 hu31
          (fun h=>hz0 (h ▸ mem_image_of_mem q hk))
          (fun h=>htrip j1 (hb3 (hb3_eq ▸ by simp)) j4 (hb1 (hb1_eq ▸ by simp)) (hj4 j1 (hb3_eq ▸ by simp)) k hk
            (by rw[←hq'2 j1 j4,hq3 j1 (hb3_eq ▸ by simp),hq1 j4 (hb1_eq ▸ by simp),h]))
          (fun h=>h311 j1 (hb3 (hb3_eq ▸ by simp)) j2 (hb3 (hb3_eq ▸ by simp)) j3 (hb3 (hb3_eq ▸ by simp)) h12 h13 h23 k hk
            (by rw[←hq'3,hq3 j1 (hb3_eq ▸ by simp),hq3 j2 (hb3_eq ▸ by simp),hq3 j3 (hb3_eq ▸ by simp),va,zero_add,h]))
          (fun h=>h311 j1 (hb3 (hb3_eq ▸ by simp)) j2 (hb3 (hb3_eq ▸ by simp)) j4 (hb1 (hb1_eq ▸ by simp)) h12
            (hj4 j1 (hb3_eq ▸ by simp)) (hj4 j2 (hb3_eq ▸ by simp)) k hk
            (by rw[←hq'3,hq3 j1 (hb3_eq ▸ by simp),hq3 j2 (hb3_eq ▸ by simp),hq1 j4 (hb1_eq ▸ by simp),va,zero_add,h]))
      have:(bv.card=3∧bw.card=1)∨(bv.card=1∧bw.card=3):=by omega
      rcases this with ⟨h3',h1'⟩|⟨h1',h3'⟩
      · exact hk31 bv bw v w (filter_subset _ _) (filter_subset _ _) hdvw h3' h1'
          (fun i hi=>(fm hi).2) (fun i hi=>(fm hi).2) (hqiv ▸ hq'0 iv hiv) (hqiw ▸ hq'0 iw hiw) hvw
      · exact hk31 bw bv w v (filter_subset _ _) (filter_subset _ _) hdvw.symm h3' h1'
          (fun i hi=>(fm hi).2) (fun i hi=>(fm hi).2) (hqiw ▸ hq'0 iw hiw) (hqiv ▸ hq'0 iv hiv) hvw.symm
  · obtain ⟨u1,hu1,u2,hu2,u3,hu3,h12,h13,h23⟩:=Finset.two_lt_card.mp (by omega:2<(b.image q').card)
    obtain ⟨v1,hv1,rfl⟩:=mem_image.mp hu1;obtain ⟨v2,hv2,rfl⟩:=mem_image.mp hu2;obtain ⟨v3,hv3,rfl⟩:=mem_image.mp hu3;obtain ⟨k,hk⟩:=cpd (by omega:0<c.card)
    exact k3 (q' v1) (q' v2) (q' v3) (q k) h12 h13 h23 (fun h=>hz0 (h ▸ mem_image_of_mem q hk))
      (by rw[hq'2];exact htrip v1 hv1 v2 hv2 (fun h=>h12 (congrArg q' h)) k hk)
      (by rw[hq'2];exact htrip v1 hv1 v3 hv3 (fun h=>h13 (congrArg q' h)) k hk)
      (by rw[hq'2];exact htrip v2 hv2 v3 hv3 (fun h=>h23 (congrArg q' h)) k hk)
lemma ng6 {ι:Type} (u:Finset ι) (f:ι→ℤ) (q:ι→V4)
    (a:ι) (b c:Finset ι) (ha:a∈u) (hb:b⊆u) (hc:c⊆u) (hbc:b.card=5) (hcc:c.card=4)
    (hfa:f a=-3) (hfb:∀ i∈b,f i=-1) (hfc:∀ i∈c,f i=2)
    (hu_eq:u=insert a (b∪c)) (hsum:∑ i∈u,(f i,q i)=0)
    (hmin:∀ t⊆u,t.Nonempty→∑ i∈t,(f i,q i)=0→t=u):False:=by
  have hdbc:Disjoint b c:=disjoint_left.mpr fun i h1 h2=>by have:=hfb i h1;have:=hfc i h2;omega
  have ha_not:a∉b∪c:=fun h=>by rcases mum h with h1|h2;have:=hfb a h1;omega;have:=hfc a h2;omega
  have hne_bc:∀ i∈b,∀ k∈c,i≠k:=fun i hi k hk h=>disjoint_left.mp hdbc hi (h ▸ hk);have htrip:∀ i∈b,∀ j∈b,i≠j→∀ k∈c,q i+q j≠q k:=fun i hi j hj hij k hk heq=>by
    have ht0:∑ x∈({i,j,k}:Finset ι),(f x,q x)=0:=by
      rw[sum_insert (by simp[hij,hne_bc i hi k hk]),sum_pair (hne_bc j hj k hk)]
      exact Prod.ext (by simp[hfb i hi,hfb j hj,hfc k hk]) (by simp only[Prod.snd_add,Prod.snd_zero];rw[←add_assoc,heq,va])
    have:=(hmin {i,j,k} (by intro x hx;simp only[mem_insert,mem_singleton] at hx;rcases hx with rfl|rfl|rfl;exact hb hi;exact hb hj;exact hc hk) ⟨i,by simp⟩ ht0) ▸ ha
    simp only[mem_insert,mem_singleton] at this;rcases this with rfl|rfl|rfl
    · have:=hfb a hi;omega
    · have:=hfb a hj;omega
    · have:=hfc a hk;omega
  have hquad:∀ tb⊆b,tb.card=4→∀ tc⊆c,tc.card=2→(∑ i∈tb,q i)+(∑ k∈tc,q k)≠0:=fun tb htb htb4 tc htc htc2 heq=>by
    have ht0:∑ x∈tb∪tc,(f x,q x)=0:=by
      rw[sum_union (Disjoint.mono htb htc hdbc)]
      refine Prod.ext ?_ (by simpa only[Prod.snd_add,Prod.snd_zero,Prod.snd_sum] using heq)
      simp only[Prod.fst_add,Prod.fst_zero,Prod.fst_sum];have s1:∑ x∈tb,f x=-4:=by
        calc ∑ x∈tb,f x=∑ _x∈tb,(-1:ℤ):=sum_congr rfl fun i hi=>hfb i (htb hi)
          _=-(tb.card:ℤ):=by simp
          _=-4:=by rw[htb4];norm_num
      have s2:∑ x∈tc,f x=4:=by
        calc ∑ x∈tc,f x=∑ _x∈tc,(2:ℤ):=sum_congr rfl fun i hi=>hfc i (htc hi)
          _=2*(tc.card:ℤ):=by simp[mul_comm]
          _=4:=by rw[htc2];norm_num
      rw[s1,s2];norm_num
    have:=(hmin _ (union_subset (htb.trans hb) (htc.trans hc)) ((cpd (by omega:0<tb.card)).mono subset_union_left) ht0) ▸ ha
    rcases mum this with h1|h2;have:=hfb a (htb h1);omega;have:=hfc a (htc h2);omega
  have habcc:∀ i∈b,∀ k1∈c,∀ k2∈c,k1≠k2→q a+q i+q k1+q k2≠0:=fun i hi k1 hk1 k2 hk2 hk12 heq=>by
    set t:Finset ι:={a,i,k1,k2};have ht0:∑ x∈t,(f x,q x)=0:=by
      simp only[t]
      rw[sum_insert (by simp[show a≠i from fun h=>ha_not (mem_union_left _ (h ▸ hi)),show a≠k1 from fun h=>ha_not (mem_union_right _ (h ▸ hk1)),show a≠k2 from fun h=>ha_not (mem_union_right _ (h ▸ hk2))]),
          sum_insert (by simp[hne_bc i hi k1 hk1,hne_bc i hi k2 hk2]),sum_pair hk12]
      exact Prod.ext (by simp[hfa,hfb i hi,hfc k1 hk1,hfc k2 hk2]) (by simp only[Prod.snd_add,Prod.snd_zero];rw[←heq];abel)
    have hteq:=hmin t (by intro x hx;simp only[t,mem_insert,mem_singleton] at hx;rcases hx with rfl|rfl|rfl|rfl;exact ha;exact hb hi;exact hc hk1;exact hc hk2) ⟨a,by simp[t]⟩ ht0
    have huc:u.card=10:=by rw[hu_eq,card_insert_of_notMem ha_not,card_union_of_disjoint hdbc,hbc,hcc]
    have htc:t.card≤4:=by
      simp only[t];calc ({a,i,k1,k2}:Finset ι).card≤({i,k1,k2}:Finset ι).card+1:=card_insert_le _ _
        _≤({k1,k2}:Finset ι).card+1+1:=by gcongr;exact card_insert_le _ _
        _≤2+1+1:=by gcongr;exact (card_pair hk12).le
    rw[hteq,huc] at htc;omega
  have hb_dup:∃ i∈b,∃ j∈b,i≠j∧q i=q j:=by
    by_contra h;push Not at h
    have:=card_image_of_injOn (fun i hi j hj hq=>by_contra fun hij=>h i hi j hj hij hq)
    have:(b.image q).card≤4:=(clc (subset_univ _)).trans vcu.le;omega
  obtain ⟨d1,hd1,d2,hd2,hd12,hqd⟩:=hb_dup;have hz0:(0:V4)∉c.image q:=fun hz=>by obtain ⟨k,hk,hqk⟩:=mem_image.mp hz;exact htrip d1 hd1 d2 hd2 hd12 k hk (by rw[hqd,va,hqk])
  have hb_le2:(b.image q).card≤2:=by
    by_contra hgt;push Not at hgt
    obtain ⟨u1,hu1,u2,hu2,u3,hu3,h12,h13,h23⟩:=Finset.two_lt_card.mp (by omega:2<(b.image q).card)
    obtain ⟨v1,hv1,rfl⟩:=mem_image.mp hu1;obtain ⟨v2,hv2,rfl⟩:=mem_image.mp hu2;obtain ⟨v3,hv3,rfl⟩:=mem_image.mp hu3;obtain ⟨k,hk⟩:=cpd (by omega:0<c.card)
    exact k3 (q v1) (q v2) (q v3) (q k) h12 h13 h23 (fun h=>hz0 (h ▸ mem_image_of_mem q hk))
      (htrip v1 hv1 v2 hv2 (fun h=>h12 (congrArg q h)) k hk) (htrip v1 hv1 v3 hv3 (fun h=>h13 (congrArg q h)) k hk)
      (htrip v2 hv2 v3 hv3 (fun h=>h23 (congrArg q h)) k hk)
  have hsum_q:q a+(∑ i∈b,q i)+(∑ k∈c,q k)=0:=by
    have hs:∑ i∈u,q i=0:=by simpa[Prod.snd_sum] using ps0 hsum
    rw[hu_eq,sum_insert ha_not,sum_union hdbc] at hs;rw[add_assoc];exact hs
  have hb_eq2:(b.image q).card=2:=by
    by_contra hne2
    have h1:(b.image q).card=1:=by
      have hp:0<(b.image q).card:=cpm ((cpd (by omega:0<b.card)).image q)
      omega
    obtain ⟨tb,htb,htb4⟩:=exists_subset_card_eq (by omega:4≤ b.card)
    obtain ⟨v,hv⟩:=card_eq_one.mp h1;have htb_sum:∑ i∈tb,q i=0:=by
      calc ∑ i∈tb,q i=∑ _i∈tb,v:=sum_congr rfl fun i hi=>mp1 (hv ▸ mem_image_of_mem q (htb hi))
        _=(4:ℕ) • v:=by rw[sum_const,htb4]
        _=0:=vn4 v
    have hc_dup:∃ k1∈c,∃ k2∈c,k1≠k2∧q k1=q k2:=by
      by_contra h;push Not at h
      have:=card_image_of_injOn (fun k1 hk1 k2 hk2 hq=>by_contra fun hk=>h k1 hk1 k2 hk2 hk hq)
      have hsub:c.image q⊆univ.erase (0:V4):=fun x hx=>mem_erase.mpr ⟨fun h0=>hz0 (h0 ▸ hx),mem_univ _⟩
      have:=(clc hsub).trans vce.le;omega
    obtain ⟨k1,hk1,k2,hk2,hk12,hqk⟩:=hc_dup;exact hquad tb htb htb4 {k1,k2} (fun x hx=>by simp only[mem_insert,mem_singleton] at hx;rcases hx with rfl|rfl <;> assumption)
      (card_pair hk12) (by rw[htb_sum,zero_add,sum_pair hk12,hqk,va])
  obtain ⟨v,w,hvw,hvw_eq⟩:=card_eq_two.mp hb_eq2;obtain ⟨iv,hiv,hqiv⟩:=mem_image.mp (by rw[hvw_eq];simp:v∈b.image q)
  obtain ⟨iw,hiw,hqiw⟩:=mem_image.mp (by rw[hvw_eq];simp:w∈b.image q)
  have hc_le2:(c.image q).card≤2:=by
    have hsub:c.image q⊆univ \ {0,v+w}:=fun z hz=>by
      obtain ⟨k,hk,rfl⟩:=mem_image.mp hz;refine mem_sdiff.mpr ⟨mem_univ _,?_⟩;simp only[mem_insert,mem_singleton,not_or];exact ⟨fun h0=>hz0 (h0 ▸ mem_image_of_mem q hk),
        fun hvwk=>htrip iv hiv iw hiw (fun h=>hvw (by rw[←hqiv,h,hqiw])) k hk (by rw[hqiv,hqiw,hvwk])⟩
    have hne0:(0:V4)≠v+w:=fun h=>hvw (by have:=congrArg (v+·) h;rw[←add_assoc,va,zero_add,add_zero] at this;exact this)
    calc (c.image q).card≤(univ \ ({0,v+w}:Finset V4)).card:=clc hsub
      _=4 - ({0,v+w}:Finset V4).card:=by rw[card_sdiff_of_subset (subset_univ _),vcu]
      _=2:=by rw[card_pair hne0]
  have hc_dup:∃ k1∈c,∃ k2∈c,k1≠k2∧q k1=q k2:=by
    by_contra h;push Not at h;have:=card_image_of_injOn (fun k1 hk1 k2 hk2 hq=>by_contra fun hk=>h k1 hk1 k2 hk2 hk hq);omega
  obtain ⟨k1,hk1,k2,hk2,hk12,hqk⟩:=hc_dup;set bv:=b.filter fun i=>q i=v;set bw:=b.filter fun i=>q i=w;have hdvw:Disjoint bv bw:=disjoint_filter.mpr fun i _ h1 h2=>hvw (h1.symm.trans h2);have huvw:bv∪bw=b:=by
    ext i;simp only[bv,bw,mem_union,mem_filter]
    exact ⟨fun h=>h.elim And.left And.left,fun hi=>by
      have:=mem_image_of_mem q hi;rw[hvw_eq,mem_insert,mem_singleton] at this
      exact this.elim (fun h=>Or.inl ⟨hi,h⟩) (fun h=>Or.inr ⟨hi,h⟩)⟩
  have hcvw:bv.card+bw.card=5:=by rw[←card_union_of_disjoint hdvw,huvw,hbc]
  have hvp:0<bv.card:=cpm ⟨iv,fr ⟨hiv,hqiv⟩⟩;have hwp:0<bw.card:=cpm ⟨iw,fr ⟨hiw,hqiw⟩⟩
  by_cases h41:bv.card=4∨bw.card=4
  · rcases h41 with hv4|hw4
    · exact hquad bv (filter_subset _ _) hv4 {k1,k2} (fun x hx=>by simp only[mem_insert,mem_singleton] at hx;rcases hx with rfl|rfl <;> assumption)
        (card_pair hk12) (by
          have:∑ i∈bv,q i=0:=by
            calc ∑ i∈bv,q i=∑ _i∈bv,v:=sum_congr rfl fun i hi=>(fm hi).2
              _=(4:ℕ) • v:=by rw[sum_const,hv4]
              _=0:=vn4 v
          rw[this,zero_add,sum_pair hk12,hqk,va])
    · exact hquad bw (filter_subset _ _) hw4 {k1,k2} (fun x hx=>by simp only[mem_insert,mem_singleton] at hx;rcases hx with rfl|rfl <;> assumption)
        (card_pair hk12) (by
          have:∑ i∈bw,q i=0:=by
            calc ∑ i∈bw,q i=∑ _i∈bw,w:=sum_congr rfl fun i hi=>(fm hi).2
              _=(4:ℕ) • w:=by rw[sum_const,hw4]
              _=0:=vn4 w
          rw[this,zero_add,sum_pair hk12,hqk,va])
  · have hk32:∀ (b3 b2:Finset ι) (u3 u2:V4),b3⊆b→b2⊆b→Disjoint b3 b2→b3∪b2=b→
        b3.card=3→b2.card=2→(∀ i∈b3,q i=u3)→(∀ i∈b2,q i=u2)→u3≠u2→False:=fun b3 b2 u3 u2 hb3 hb2 hd hu b3c b2c hq3 hq2 hu32=>by
      have hs3:∑ i∈b3,q i=u3:=by
        calc ∑ i∈b3,q i=∑ _i∈b3,u3:=sum_congr rfl hq3
          _=(3:ℕ) • u3:=by rw[sum_const,b3c]
          _=u3:=vn3 u3
      have hs2:∑ i∈b2,q i=0:=by
        calc ∑ i∈b2,q i=∑ _i∈b2,u2:=sum_congr rfl hq2
          _=u2+u2:=by rw[sum_const,b2c,two_nsmul]
          _=0:=va u2
      by_cases hc1:(c.image q).card=1
      · obtain ⟨d,hd_eq⟩:=card_eq_one.mp hc1
        have hsc:∑ k∈c,q k=0:=by
          calc ∑ k∈c,q k=∑ _k∈c,d:=sum_congr rfl fun k hk=>mp1 (hd_eq ▸ mem_image_of_mem q hk)
            _=(4:ℕ) • d:=by rw[sum_const,hcc]
            _=0:=vn4 d
        rw[←hu,sum_union hd,hs3,hs2,add_zero,hsc,add_zero] at hsum_q
        obtain ⟨i,hi⟩:=cpd (by omega:0<b3.card)
        exact habcc i (hb3 hi) k1 hk1 k2 hk2 hk12 (by rw[hq3 i hi,hqk,add_assoc (q a+u3),va,add_zero,hsum_q])
      · have hc2:(c.image q).card=2:=by
          have hp:0<(c.image q).card:=cpm ((cpd (by omega:0<c.card)).image q)
          omega
        obtain ⟨r1,r2,hr12,hreq⟩:=card_eq_two.mp hc2;obtain ⟨j1,hj1,hqj1⟩:=mem_image.mp (by rw[hreq];simp:r1∈c.image q)
        obtain ⟨j2,hj2,hqj2⟩:=mem_image.mp (by rw[hreq];simp:r2∈c.image q)
        obtain ⟨i0,hi0⟩:=cpd (by omega:0<b2.card)
        obtain ⟨a1,ha1⟩:=cpd (by omega:0<b3.card)
        have hnej:j1≠j2:=fun h=>hr12 (by rw[←hqj1,h,hqj2])
        exact hquad (insert i0 b3) (insert_subset (hb2 hi0) hb3)
          (by rw[card_insert_of_notMem (fun h=>disjoint_left.mp hd h hi0),b3c])
          {j1,j2} (fun x hx=>by simp only[mem_insert,mem_singleton] at hx;rcases hx with rfl|rfl <;> assumption)
          (card_pair hnej) (by
            rw[sum_insert (fun h=>disjoint_left.mp hd h hi0),hq2 i0 hi0,hs3,sum_pair hnej]
            exact k32 u3 u2 (q j1) (q j2) hu32 (by rw[hqj1,hqj2];exact hr12)
              (fun h=>hz0 (h ▸ mem_image_of_mem q hj1)) (fun h=>hz0 (h ▸ mem_image_of_mem q hj2))
              (fun h=>htrip a1 (hb3 ha1) i0 (hb2 hi0) (fun heq=>disjoint_left.mp hd ha1 (heq ▸ hi0)) j1 hj1 (by rw[hq3 a1 ha1,hq2 i0 hi0,h]))
              (fun h=>htrip a1 (hb3 ha1) i0 (hb2 hi0) (fun heq=>disjoint_left.mp hd ha1 (heq ▸ hi0)) j2 hj2 (by rw[hq3 a1 ha1,hq2 i0 hi0,h])))
    have h32:(bv.card=3∧bw.card=2)∨(bv.card=2∧bw.card=3):=by omega
    rcases h32 with ⟨hv3,hw2⟩|⟨hv2,hw3⟩
    · exact hk32 bv bw v w (filter_subset _ _) (filter_subset _ _) hdvw huvw hv3 hw2 (fun i hi=>(fm hi).2) (fun i hi=>(fm hi).2) hvw
    · exact hk32 bw bv w v (filter_subset _ _) (filter_subset _ _) hdvw.symm (by rw[union_comm];exact huvw) hw3 hv2 (fun i hi=>(fm hi).2) (fun i hi=>(fm hi).2) hvw.symm
lemma ng56 {ι:Type} (u:Finset ι) (f:ι→ℤ) (q:ι→V4)
    (hne:∀ i∈u,f i≠0) (hle:∀ i∈u,f i≤2) (hsum:∑ i∈u,(f i,q i)=0)
    (hmin:∀ t⊆u,t.Nonempty→∑ i∈t,(f i,q i)=0→t=u)
    (n0 x0:ℕ) (hc:(n0=5∧x0=1)∨(n0=6∧x0=0))
    (hn:(u.filter (pN f)).card=n0) (hm:4≤(u.filter fun i=>0<f i).card)
    (hx:(u.filter (pA f)).card=x0) (ho:(u.filter (pO f)).card=n0):False:=by
  have hm':∀ (y:ℕ) (u:Finset ι) (f:ι→ℤ) (q:ι→V4),
      (∀ i∈u,f i≠0)→(∀ i∈u,f i≤2)→(∑ i∈u,(f i,q i)=0)→
      (∀ t⊆u,t.Nonempty→∑ i∈t,(f i,q i)=0→t=u)→
      (u.filter (pN f)).card=n0→(u.filter (pA f)).card=x0→
      (u.filter (pB f)).card=y→(u.filter (pO f)).card=n0→4 - x0≤ y→False:=by
    intro y;induction y with
    | zero=>intro _ _ _ _ _ _ _ _ _ _ _ h;rcases hc with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega
    | succ y' ih=>
      intro u f q hne hle hsum hmin hn hx hy ho hy_ge;have hodd:∀ i∈u,f i<0→(-f i) % 2=1:=fun i hi hlt=>by
        have heq:u.filter (pO f)=u.filter (pN f):=
          esl (fun j hj=>fr ⟨(fm hj).1,(fm hj).2.1⟩) (by omega)
        exact (fm (heq.symm ▸ fr ⟨hi,hlt⟩)).2.2
      have hbal:∑ i∈u.filter (pN f),(-f i)=(x0:ℤ)+2*(y'+1:ℤ):=by
        have hf0:∑ i∈u,f i=0:=by simpa[Prod.fst_sum] using pf0 hsum
        obtain ⟨hd,hu⟩:=sns u f hne;obtain ⟨hpd,hpu⟩:=ps u f hle;have s1:∑ i∈u.filter (pA f),f i=(x0:ℤ):=by
          calc ∑ i∈u.filter (pA f),f i=∑ _i∈u.filter (pA f),(1:ℤ):=sum_congr rfl fun i hi=>(fm hi).2
            _=_:=by simp[hx]
        have s2:∑ i∈u.filter (pB f),f i=2*(y'+1:ℤ):=by
          calc ∑ i∈u.filter (pB f),f i=∑ _i∈u.filter (pB f),(2:ℤ):=sum_congr rfl fun i hi=>(fm hi).2
            _=2*(u.filter (pB f)).card:=by simp[mul_comm]
            _=_:=by rw[hy];push_cast;ring
        rw[←hu,sum_union hd,←hpu,sum_union hpd,s1,s2] at hf0;rw[sum_neg_distrib];omega
      have hge3:∃ a∈u.filter (pN f),f a≤-3:=by
        by_contra h;push Not at h
        have:∑ i∈u.filter (pN f),-f i≤(n0:ℤ):=
          calc ∑ i∈u.filter (pN f),-f i≤∑ _i∈u.filter (pN f),(1:ℤ):=
                sum_le_sum fun i hi=>by have:=h i hi;have:=hodd i (fm hi).1 (fm hi).2;omega
            _=_:=by simp[hn]
        rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
      obtain ⟨a,ha_neg,hfa3⟩:=hge3;have ha:a∈u:=(fm ha_neg).1
      by_cases hy_b:y'+1=4 - x0
      · have hbb:∑ i∈u.filter (pN f),(-f i)=(n0:ℤ)+2:=by rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
        have ha3:f a=-3:=by
          have hs:=sum_sdiff (singleton_subset_iff.mpr ha_neg) (f:=fun i=>-f i);have hge:((n0 - 1:ℕ):ℤ)≤∑ i∈(u.filter (pN f)) \ {a},-f i:=
            calc ((n0 - 1:ℕ):ℤ)=∑ _i∈(u.filter (pN f)) \ {a},(1:ℤ):=by
                  simp[card_sdiff_of_subset (singleton_subset_iff.mpr ha_neg),hn]
              _≤ _:=sum_le_sum fun i hi=>by have:=(fm (sdiff_subset hi)).2;omega
          simp only[sum_singleton] at hs;rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
        have hb1:∀ i∈(u.filter (pN f)).erase a,f i=-1:=fun i hi=>by
          have hrest:∑ j∈(u.filter (pN f)).erase a,-f j=((n0 - 1:ℕ):ℤ):=by
            have:=add_sum_erase (u.filter (pN f)) (fun j=>-f j) ha_neg;rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
          by_contra hne1
          have hlt:=(fm (mem_of_mem_erase hi)).2;have hmo:=hodd i (fm (mem_of_mem_erase hi)).1 hlt;have hgr:((n0 - 2:ℕ):ℤ)≤∑ j∈((u.filter (pN f)).erase a).erase i,-f j:=
            calc ((n0 - 2:ℕ):ℤ)=∑ _j∈((u.filter (pN f)).erase a).erase i,(1:ℤ):=by
                  simp[card_erase_of_mem hi,card_erase_of_mem ha_neg,hn];rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
              _≤ _:=sum_le_sum fun j hj=>by have:=(fm (mem_of_mem_erase (mem_of_mem_erase hj))).2;omega
          have:=add_sum_erase ((u.filter (pN f)).erase a) (fun j=>-f j) hi
          rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
        rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · obtain ⟨p1,hp1⟩:=card_eq_one.mp hx;have hp1m:p1∈u.filter (pA f):=hp1 ▸ mem_singleton_self p1
          exact ng5 u f q a p1 ((u.filter (pN f)).erase a) (u.filter (pB f)) ha (fm hp1m).1
            ((erase_subset _ _).trans (filter_subset _ _)) (filter_subset _ _)
            (by rw[card_erase_of_mem ha_neg,hn]) (by omega) ha3 (fm hp1m).2 hb1 (fun i hi=>(fm hi).2) hmin
        · have hno1:∀ i∈u,f i≠1:=fun i hi h=>by
            have:0<(u.filter (pA f)).card:=cpm ⟨i,fr ⟨hi,h⟩⟩
            omega
          have hueq:u=insert a ((u.filter (pN f)).erase a∪u.filter (pB f)):=by
            ext i;simp only[mem_insert,mem_union,mem_erase,mem_filter]
            exact ⟨fun hi=>if hia:i=a then Or.inl hia else if hlt:f i<0 then Or.inr (Or.inl ⟨hia,hi,hlt⟩)
                else Or.inr (Or.inr ⟨hi,by have:=hne i hi;have:=hle i hi;have:=hno1 i hi;omega⟩),
              fun h=>by rcases h with rfl|⟨_,hi,_⟩|⟨hi,_⟩ <;> assumption⟩
          exact ng6 u f q a ((u.filter (pN f)).erase a) (u.filter (pB f)) ha
            ((erase_subset _ _).trans (filter_subset _ _)) (filter_subset _ _)
            (by rw[card_erase_of_mem ha_neg,hn]) (by omega) ha3 hb1 (fun i hi=>(fm hi).2) hueq hsum hmin
      · obtain ⟨p,hp⟩:=cpd (by omega:0<(u.filter (pB f)).card)
        have ⟨hpu,hfp⟩:=fm hp;have hap:a≠p:=fun h=>by rw[h,hfp] at hfa3;omega
        obtain ⟨hsum',hmin'⟩:=cg u f q a p ha hpu hap hfp hsum hmin;set u':=u.erase p;set f':ι→ℤ:=fun i=>if i=a then f a+2 else f i;set q':ι→V4:=fun i=>if i=a then q a+q p else q i;have hfn:u'.filter (fun i=>f' i<0)=u.filter (pN f):=by
          ext i;simp only[u',f',mem_filter,mem_erase]
          by_cases h:i=a
          · rw[h];simp only[hap,ne_eq,not_false_eq_true,↓reduceIte,true_and]
            exact ⟨fun _=>⟨ha,(fm ha_neg).2⟩,fun _=>⟨ha,show f a+2<0 by omega⟩⟩
          simp only[h,↓reduceIte];exact ⟨fun ⟨⟨_,hi⟩,hlt⟩=>⟨hi,hlt⟩,fun ⟨hi,hlt⟩=>⟨⟨fun heq=>by rw[heq] at hlt;exact absurd hlt (by dsimp[pN];have:f p=2:=hfp;omega),hi⟩,hlt⟩⟩
        have hf1:u'.filter (fun i=>f' i=1)=u.filter (pA f):=by
          ext i;simp only[u',f',mem_filter,mem_erase]
          by_cases h:i=a
          · rw[h];simp only[hap,ne_eq,not_false_eq_true,↓reduceIte,true_and]
            exact ⟨fun h1=>by omega,fun ⟨_,h1⟩=>by omega⟩
          simp only[h,↓reduceIte];exact ⟨fun ⟨⟨_,hi⟩,h1⟩=>⟨hi,h1⟩,fun ⟨hi,h1⟩=>⟨⟨fun heq=>by rw[heq] at h1;exact absurd h1 (by dsimp[pA];have:f p=2:=hfp;omega),hi⟩,h1⟩⟩
        have hf2:u'.filter (fun i=>f' i=2)=(u.filter (pB f)).erase p:=by
          ext i;simp only[u',f',mem_filter,mem_erase]
          by_cases h:i=a
          · rw[h];simp only[hap,ne_eq,not_false_eq_true,↓reduceIte,true_and]
            exact ⟨fun ⟨_,h2⟩=>by omega,fun ⟨_,h2⟩=>by omega⟩
          simp only[h,↓reduceIte];exact ⟨fun ⟨⟨h1,h2⟩,h3⟩=>⟨h1,h2,h3⟩,fun ⟨h1,h2,h3⟩=>⟨⟨h1,h2⟩,h3⟩⟩
        have hfo:u'.filter (fun i=>f' i<0∧(-f' i) % 2=1)=u.filter (pO f):=by
          ext i;simp only[u',f',mem_filter,mem_erase]
          by_cases h:i=a
          · rw[h];simp only[hap,ne_eq,not_false_eq_true,↓reduceIte,true_and]
            have hmo:=hodd a ha (fm ha_neg).2;exact ⟨fun _=>⟨ha,(fm ha_neg).2,hmo⟩,fun _=>⟨ha,show f a+2<0 by omega,by omega⟩⟩
          simp only[h,↓reduceIte];exact ⟨fun ⟨⟨_,hi⟩,h1⟩=>⟨hi,h1⟩,fun ⟨hi,h1⟩=>⟨⟨fun heq=>by rw[heq] at h1;exact absurd h1 (by dsimp[pO];have:f p=2:=hfp;omega),hi⟩,h1⟩⟩
        exact ih u' f' q'
          (fun i hi=>by simp only[f'];by_cases h:i=a <;> simp[h];omega;exact hne i (mem_of_mem_erase hi))
          (fun i hi=>by simp only[f'];by_cases h:i=a <;> simp[h];omega;exact hle i (mem_of_mem_erase hi))
          hsum' hmin' (by rw[hfn,hn]) (by rw[hf1,hx]) (by rw[hf2,card_erase_of_mem hp,hy];rfl) (by rw[hfo,ho]) (by omega)
  obtain ⟨hpd,hpu⟩:=ps u f hle;have hy_ge:4 - x0≤(u.filter (pB f)).card:=by rw[←hpu,card_union_of_disjoint hpd] at hm;omega
  exact hm' (u.filter (pB f)).card u f q hne hle hsum hmin hn hx rfl ho hy_ge
lemma cb {ι:Type} (s:Finset ι) (f:ι→ℤ) (q:ι→V4)
    (r U V T z:ℤ) (hr:3≤ r) (hU:0≤ U) (hV:0≤ V) (hT:0≤ T)
    (h1:U*(3*r)+V*3+T*(3*r)≤ z+1)
    (h2:U*((5*r - 4+3*(r % 2)) / 2)+V*5+T*(5*r - 4+3*(r % 2))≤ z+1)
    (h3:U*3+V*6+T*6≤ z+1)
    (hb:∀ i∈s,f i≠0∧-r≤ f i∧f i≤2) (hsum:∑ i∈s,(f i,q i)=0)
    (hchar:(s.filter (pN f)).card≤3∨(s.filter fun i=>0<f i).card≤3∨
             ((s.filter (pN f)).card=4∧((s.filter (pA f)).card:ℤ)+2≤∑ i∈s.filter (pN f),(-f i) % 2)∨
             ((s.filter (pN f)).card=5∧((s.filter (pA f)).card:ℤ)=0∧∑ i∈s.filter (pN f),(-f i) % 2=4)):
    (∑ i∈s,if 0<f i then U+T*f i else V)≤ z+1:=by
  set neg:=s.filter (pN f);set pos:=s.filter fun i=>0<f i;set one:=s.filter (pA f);set two:=s.filter (pB f);set S:ℤ:=∑ i∈pos,f i;obtain ⟨hd,hu⟩:=sns s f (fun i hi=>(hb i hi).1);obtain ⟨hpd,hpu⟩:=ps s f (fun i hi=>(hb i hi).2.2);have hcost:(∑ i∈s,if 0<f i then U+T*f i else V)=U*(pos.card:ℤ)+V*(neg.card:ℤ)+T*S:=by
    rw[←hu,sum_union hd]
    have hnc:∑ i∈neg,(if 0<f i then U+T*f i else V)=V*(neg.card:ℤ):=by
      calc ∑ i∈neg,(if 0<f i then U+T*f i else V)=∑ _i∈neg,V:=sum_congr rfl fun i hi=>ite_eq_right (show ¬ 0<f i by have:=(fm hi).2;omega)
        _=_:=by simp[mul_comm]
    have hpc:∑ i∈pos,(if 0<f i then U+T*f i else V)=U*(pos.card:ℤ)+T*S:=by
      calc ∑ i∈pos,(if 0<f i then U+T*f i else V)=∑ i∈pos,(U+T*f i):=sum_congr rfl fun i hi=>ite_eq_left (fm hi).2
        _=_:=by rw[sum_add_distrib,←mul_sum];simp[S,mul_comm]
    rw[hnc,hpc];ring
  have hbal:∑ i∈neg,(-f i)=S:=by
    have hf0:∑ i∈s,f i=0:=by simpa[Prod.fst_sum] using pf0 hsum
    rw[←hu,sum_union hd] at hf0
    show ∑ i∈neg,(-f i)=∑ i∈pos,f i
    rw[sum_neg_distrib];change ∑ i∈neg,f i+∑ i∈pos,f i=0 at hf0;omega
  have hSeq:S=(one.card:ℤ)+2*(two.card:ℤ):=by
    change ∑ i∈pos,f i=_;have hpu':one∪two=pos:=hpu
    rw[←hpu',sum_union hpd]
    have s1:∑ i∈one,f i=(one.card:ℤ):=by
      calc ∑ i∈one,f i=∑ _i∈one,(1:ℤ):=sum_congr rfl fun i hi=>(fm hi).2
        _=_:=by simp
    have s2:∑ i∈two,f i=2*(two.card:ℤ):=by
      calc ∑ i∈two,f i=∑ _i∈two,(2:ℤ):=sum_congr rfl fun i hi=>(fm hi).2
        _=_:=by simp[mul_comm]
    rw[s1,s2]
  have hmeq:(pos.card:ℤ)=(one.card:ℤ)+(two.card:ℤ):=by
    have hpu':one∪two=pos:=hpu
    rw[←hpu',card_union_of_disjoint hpd];push_cast;ring
  have hSnr:S≤(neg.card:ℤ)*r:=by
    rw[←hbal]
    calc ∑ i∈neg,(-f i)≤∑ _i∈neg,r:=sum_le_sum fun i hi=>by have:=(hb i (fm hi).1).2.1;omega
      _=_:=by simp
  have hSoe:S≤(∑ i∈neg,(-f i) % 2)*(r - 1+r % 2)+((neg.card:ℤ) - ∑ i∈neg,(-f i) % 2)*(r - r % 2):=by
    rw[←hbal]
    have hpt:∀ i∈neg,-f i≤((-f i) % 2)*(r - 1+r % 2)+(1 - (-f i) % 2)*(r - r % 2):=fun i hi=>by
      have hge:=(hb i (fm hi).1).2.1;have hlt:=(fm hi).2;have hrm:r % 2=0∨r % 2=1:=by omega
      have hfm:(-f i) % 2=0∨(-f i) % 2=1:=by omega
      rcases hrm with hrm|hrm <;> rcases hfm with hfm|hfm <;> simp[hrm,hfm] <;> omega
    calc ∑ i∈neg,(-f i)≤∑ i∈neg,(((-f i) % 2)*(r - 1+r % 2)+(1 - (-f i) % 2)*(r - r % 2)):=sum_le_sum hpt
      _=_:=by rw[sum_add_distrib,←sum_mul,←sum_mul,sum_sub_distrib];simp
  rw[hcost];set W:=5*r - 4+3*(r % 2);have hrm:r % 2=0∨r % 2=1:=by omega
  rcases hchar with hn3|hm3|⟨hn4,hox⟩|⟨hn5,hx0,ho4⟩
  · have:(pos.card:ℤ)≤3*r:=by nlinarith only[hSeq,hmeq,hSnr,hn3,hr]
    have:S≤3*r:=by nlinarith only[hSnr,hn3,hr]
    nlinarith only[h1,hU,hV,hT,hn3,this,‹(pos.card:ℤ)≤3*r›]
  · have hSl:S≤6:=by nlinarith only[hSeq,hmeq,hm3]
    have hnl:(neg.card:ℤ)≤6:=by
      have:(neg.card:ℤ)≤ S:=by
        rw[←hbal]
        calc (neg.card:ℤ)=∑ _i∈neg,(1:ℤ):=by simp
          _≤ _:=sum_le_sum fun i hi=>by have:=(fm hi).2;omega
      omega
    nlinarith only[h3,hU,hV,hT,hnl,hm3,hSl]
  · have hol:∑ i∈neg,(-f i) % 2≤4:=by
      have:∑ i∈neg,(-f i) % 2≤(neg.card:ℤ):=by
        calc ∑ i∈neg,(-f i) % 2≤∑ _i∈neg,(1:ℤ):=sum_le_sum fun i hi=>by have:=(fm hi).2;omega
          _=_:=by simp
      omega
    have hWe:W=2*(W / 2):=by omega
    have hSl:S≤ W:=by rcases hrm with hrm|hrm <;> nlinarith only[hSoe,hn4,hol,hox,hr,hrm]
    have hml:(pos.card:ℤ)≤ W / 2:=by
      have hW_ge:S+(one.card:ℤ)≤ W:=by
        rcases hrm with hrm|hrm
        · nlinarith only[hSoe,hn4,hol,hox,hr,hrm]
        · nlinarith only[hSoe,hn4,hol,hox,hr,hrm]
      linarith [hSeq,hmeq,hWe,hW_ge]
    nlinarith only[h2,hU,hV,hT,hn4,hml,hSl]
  · have hWe:W=2*(W / 2):=by omega
    have hSl:S≤ W:=by rcases hrm with hrm|hrm <;> nlinarith only[hSoe,hn5,ho4,hr,hrm]
    have hml:(pos.card:ℤ)≤ W / 2:=by
      rcases hrm with hrm|hrm <;> nlinarith only[hSeq,hmeq,hSl,hWe,hx0,hr,hrm]
    nlinarith only[h2,hU,hV,hT,hn5,hml,hSl]
lemma cfl (k m : ℕ) (hm : m ≤ k) : (univ.filter fun i : Fin k => i.val < m).card = m := by
  refine Finset.card_eq_of_bijective (fun j hj=>⟨j,by omega⟩) ?_ ?_ ?_
  · intro i hi;exact ⟨i.val,(fm hi).2,Fin.ext rfl⟩
  · intro j hj;exact fr ⟨mem_univ _,hj⟩
  · intro j1 j2 _ _ h;exact congrArg Fin.val h
lemma ffm {ι:Type} (s:Finset ι) (p:ι→ℤ × V4) (g:ι→ℤ) (z:ℤ) (hz:0≤ z)
    (hmb:∀ t⊆s,t.Nonempty→(∑ i∈t,p i)=0→
      (∀ t'⊆t,t'.Nonempty→(∑ i∈t',p i)=0→t'=t)→(∑ i∈t,g i)≤ z+1)
    (hsum:∑ i∈s,p i=0) (x:ℤ) (hx0:0≤ x) (hxle:x≤(∑ i∈s,g i)+z):
    ∃ t⊆s,(∑ i∈t,p i)=0∧(∑ i∈t,g i)≤ x∧x≤(∑ i∈t,g i)+z:=by
  induction s using Finset.strongInduction generalizing x with
  | H s ih=>
    by_cases hxz:x≤ z;· exact ⟨∅,empty_subset _,by simp,by simp[hx0],by simp[hxz]⟩
    by_cases hxs:∑ i∈s,g i≤ x;· exact ⟨s,Subset.refl _,hsum,hxs,hxle⟩
    have hsne:s.Nonempty:=by by_contra h;simp only[Finset.not_nonempty_iff_eq_empty.mp h,sum_empty] at hxs;omega
    set C:=s.powerset.filter fun b=>b.Nonempty∧(∑ i∈b,p i)=0;obtain ⟨b,hbC,hbmin⟩:=Finset.exists_min_image C Finset.card ⟨s,fr ⟨Finset.mem_powerset.mpr (Subset.refl _),hsne,hsum⟩⟩;have ⟨hbp,hbne,hbsum⟩:=fm hbC;have hbs:b⊆s:=Finset.mem_powerset.mp hbp;have hbg:=hmb b hbs hbne hbsum fun t' ht'b ht'ne ht's=>
      esl ht'b (hbmin t' (fr ⟨Finset.mem_powerset.mpr (ht'b.trans hbs),ht'ne,ht's⟩))
    by_cases hbx:x < ∑ i∈b,g i
    · exact ⟨∅,empty_subset _,by simp,by simp[hx0],by simp;omega⟩
    · have hsbsum:∑ i∈s \ b,p i=0:=by have:=sum_sdiff hbs (f:=p);rw[hbsum,hsum,add_zero] at this;exact this
      have hsbg:∑ i∈s \ b,g i=(∑ i∈s,g i) - (∑ i∈b,g i):=by have:=sum_sdiff hbs (f:=g);omega
      obtain ⟨t,htsb,htsum,htg1,htg2⟩:=ih (s \ b) (Finset.sdiff_ssubset hbs hbne)
        (fun t ht=>hmb t (ht.trans sdiff_subset)) hsbsum (x - ∑ i∈b,g i) (by omega) (by omega)
      have hd:Disjoint b t:=Disjoint.mono_right htsb disjoint_sdiff_self_right;exact ⟨b∪t,union_subset hbs (htsb.trans sdiff_subset),by rw[sum_union hd,hbsum,htsum,add_zero],
        by rw[sum_union hd];omega,by rw[sum_union hd];omega⟩
lemma nc {k:ℕ} (f:Fin k→ℤ) (r U V T z:ℤ) (hz:0≤ z)
    (hb:∀ i:Fin k,f i≠0∧-r≤ f i∧f i≤2) (hsum:∑ i:Fin k,f i=0)
    (hg:∃ q:Fin k→V4,(∑ i:Fin k,(f i,q i))=0∧
      ∀ t⊆(univ:Finset (Fin k)),t.Nonempty→(∑ i∈t,(f i,q i))=0→t=univ)
    (hf:∀ (ι:Type) (s:Finset ι) (p:ι→ℤ × V4) (g:ι→ℤ),
      (∀ i∈s,let v:=p i;v.1≠0∧-r≤ v.1∧v.1≤2∧g i≤ if 0<v.1 then U+T*v.1 else V)→
      (∑ i∈s,p i)=0→∀ x:ℤ,0≤ x→x≤(∑ i∈s,g i)+z→
      ∃ t⊆s,(∑ i∈t,p i)=0∧(∑ i∈t,g i)≤ x∧x≤(∑ i∈t,g i)+z):
    (∑ i:Fin k,if 0<f i then U+T*f i else V)≤ z+1:=by
  obtain ⟨q,hqsum,hqmin⟩:=hg;by_contra hgt;push Not at hgt;obtain ⟨t,_,htsum,htg1,htg2⟩:=hf (Fin k) univ (fun i=>(f i,q i))
    (fun i=>if 0<f i then U+T*f i else V) (fun i _=>⟨(hb i).1,(hb i).2.1,(hb i).2.2,le_rfl⟩)
    hqsum (z+1) (by omega) (by omega)
  have htne:t.Nonempty:=by by_contra h;simp only[Finset.not_nonempty_iff_eq_empty.mp h,sum_empty] at htg2;omega
  rw[hqmin t (subset_univ _) htne htsum] at htg1;omega
/-- Helper:in a minimal-parity proof with `q0` supported on `c1,c2`,handle `mkQ q0 (pq1 f)`. -/
lemma pq0 {ι:Type} (u t:Finset ι) (f:ι→ℤ) (htu:t⊆u)
    (hf:∀ i∈u,f i≠0∧f i≤2) (ht0:∑ i∈t,f i=0)
    (hx0:(u.filter (pA f)).card=0):
    ∑ i∈t,pq1 f i=((((t.filter (pO f)).card:ℤ) / 2:ℤ):ZMod 2):=by
  rw[pqs u t f (pq1 f) htu hf (fun _ _ h1 h2=>by simp[pq1,h1,h2])
    (fun _ _ h1 h2=>by simp[pq1,h1,h2]) (fun _ _ h2=>by simp[pq1,h2]) ht0]
  have ht1:(t.filter (pA f)).card=0:=
    Nat.eq_zero_of_le_zero ((clc (fsf _ htu)).trans hx0.le)
  simp[card_eq_zero.mp ht1]
lemma oae {ι:Type} (u:Finset ι) (f:ι→ℤ) (n:ℕ)
    (hn:(u.filter (pN f)).card=n) (ho:(u.filter (pO f)).card=n):
    u.filter (pO f)=u.filter (pN f):=
  esl (fun j hj=>fr ⟨(fm hj).1,(fm hj).2.1⟩) (by omega)
lemma p1b {ι:Type} (s:Finset ι) (f:ι→ℤ) (hs:s.Nonempty)
    (hne:∀ i∈s,f i≠0) (hle:∀ i∈s,f i≤2) (hsum:∑ i∈s,f i=0):
    (∃ q:ι→V4,(∑ i∈s,(f i,q i))=0∧∀ t⊆s,t.Nonempty→(∑ i∈t,(f i,q i))=0→t=s)↔
    let n:=(s.filter (pN f)).card;let m:=(s.filter fun i=>0<f i).card;let x:=((s.filter (pA f)).card:ℤ);let o:=∑ i∈s.filter (pN f),(-f i) % 2
    n≤3∨m≤3∨(n=4∧x+2≤ o)∨(n=5∧x=0∧o=4):=by
  set n:=(s.filter (pN f)).card;set m:=(s.filter fun i=>0<f i).card;set x:=((s.filter (pA f)).card:ℤ);set o:=∑ i∈s.filter (pN f),(-f i) % 2;have ho_eq:o=((s.filter (pO f)).card:ℤ):=oec s f;have hox:o % 2=x % 2:=by have:=spe s f (fun i hi=>⟨hne i hi,hle i hi⟩) hsum;omega
  have hon:o≤(n:ℤ):=by
    rw[ho_eq];exact_mod_cast clc (fun i hi=>by
      have ⟨h1,h2,_⟩:=fm hi;exact fr ⟨h1,h2⟩)
  have hx0':0≤ x:=Int.natCast_nonneg _
  constructor
  · rintro ⟨q,hqsum,hqmin⟩
    obtain ⟨k,B,hk,hBne,hBsub,hBsum,hBdisj,hBuni⟩:=pbg s f hne hle hsum;have hk3:=bl3 s f q hqmin B hBne hBsum hBdisj hBuni
    by_cases hn3:n≤3;· exact Or.inl hn3
    by_cases hm3:m≤3;· exact Or.inr (Or.inl hm3)
    by_cases hn4:n=4;· exact Or.inr (Or.inr (Or.inl ⟨hn4,by omega⟩))
    by_cases hn5:n=5
    · rcases (by omega:(x=0∧o=4)∨(x=1∧o=5)) with ⟨hxa,hoa⟩|⟨hxa,hoa⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hn5,hxa,hoa⟩))
      · exact (ng56 s f q hne hle hqsum hqmin 5 1 (Or.inl ⟨rfl,rfl⟩) hn5 (by omega) (by omega) (by omega)).elim
    · exact (ng56 s f q hne hle hqsum hqmin 6 0 (Or.inr ⟨rfl,rfl⟩) (by omega) (by omega) (by omega) (by omega)).elim
  · intro hc;rcases hc with hn3|hm3|⟨hn4,hoxl⟩|⟨hn5,hxa,hoa⟩
    · obtain ⟨q0,hq0s,hq0m⟩:=ev (s.filter (pN f)) hn3
      exact ⟨fun i=>if f i<0 then q0 i else 0,Prod.ext (by simpa[Prod.fst_sum] using hsum) (by simp only[Prod.snd_sum];rw[←sum_filter];exact hq0s),
        fun t hts htne ht0=>by
          have htf:∑ i∈t,f i=0:=by simpa[Prod.fst_sum] using pf0 ht0
          have htq:∑ i∈t.filter (pN f),q0 i=0:=by have:=ps0 ht0;simp only[Prod.snd_sum] at this;rwa[←sum_filter] at this
          have hne':(t.filter (pN f)).Nonempty:=by by_contra h;exact fnn t f htne htf fun i hi=>by have:=hne i (hts hi);have:¬ f i<0:=fun hlt=>h ⟨i,fr ⟨hi,hlt⟩⟩;omega
          exact ens s t f hne hsum hts htf (by rw[←hq0m _ (fsf _ hts) hne' htq];exact filter_subset _ _)⟩
    · obtain ⟨q0,hq0s,hq0m⟩:=ev (s.filter fun i=>0<f i) hm3
      exact ⟨fun i=>if 0<f i then q0 i else 0,Prod.ext (by simpa[Prod.fst_sum] using hsum) (by simp only[Prod.snd_sum];rw[←sum_filter];exact hq0s),
        fun t hts htne ht0=>by
          have htf:∑ i∈t,f i=0:=by simpa[Prod.fst_sum] using pf0 ht0
          have htq:∑ i∈t.filter (fun i=>0<f i),q0 i=0:=by have:=ps0 ht0;simp only[Prod.snd_sum] at this;rwa[←sum_filter] at this
          have hne':(t.filter fun i=>0<f i).Nonempty:=by
            by_contra h
            have hlt:0 < ∑ i∈t,-f i:=sum_pos (fun i hi=>by have:=hne i (hts hi);have:¬ 0<f i:=fun hgt=>h ⟨i,fr ⟨hi,hgt⟩⟩;omega) htne
            rw[sum_neg_distrib] at hlt;omega
          exact eps s t f hne hsum hts htf (by rw[←hq0m _ (fsf _ hts) hne' htq];exact filter_subset _ _)⟩
    · rcases (by omega:(o=2∧x=0)∨(o=3∧x=1)∨(o=4∧x=0)∨(o=4∧x=2)) with ⟨ho2,hx0⟩|⟨ho3,hx1⟩|⟨ho4,hx0⟩|⟨ho4,hx2⟩
      · set sO:=s.filter (pO f);set sE:=s.filter (pE f)
        obtain ⟨hd,hu⟩:=ns s f;obtain ⟨a,b,hab,hOq⟩:=card_eq_two.mp (by omega:sO.card=2)
        obtain ⟨c,d,hcd,hEq⟩:=card_eq_two.mp (by
          have:=card_union_of_disjoint hd
          rw[hu] at this;change n=sO.card+sE.card at this;omega:sE.card=2)
        have ha:a∈sO:=hOq ▸ by simp
        have hb:b∈sO:=hOq ▸ by simp
        have hc:c∈sE:=hEq ▸ by simp
        have hd':d∈sE:=hEq ▸ by simp
        have hac:a≠c:=fun h=>by have:=(fm ha).2.2;have:=(fm (h ▸ hc)).2.2;omega
        have had:a≠d:=fun h=>by have:=(fm ha).2.2;have:=(fm (h ▸ hd')).2.2;omega
        let q:ι→V4:=fun i=>if i=a then e1 else if i=c then e2 else if i=d then e3 else 0;refine ⟨q, Prod.ext (by simpa[Prod.fst_sum] using hsum) (by
            simp only[Prod.snd_sum,q];rw[s3 s a c d hac had hcd,ite_eq_left (fm ha).1,ite_eq_left (fm hc).1,ite_eq_left (fm hd').1];exact ve _ 0 (by decide) (by decide)),
          fun t hts htne ht0=>?_⟩
        have htf:∑ i∈t,f i=0:=by simpa[Prod.fst_sum] using pf0 ht0
        have htq:(if a∈t then e1 else 0)+(if c∈t then e2 else 0)+(if d∈t then e3 else 0)=0:=by
          have:=ps0 ht0;simp only[Prod.snd_sum,Prod.snd_zero,q] at this;rwa[s3 t a c d hac had hcd] at this
        have hs:(a∈t↔c∈t)∧(a∈t↔d∈t):=by
          have h0:=congrFun htq 0;have h1:=congrFun htq 1
          by_cases ha':a∈t <;> by_cases hc':c∈t <;> by_cases hd'':d∈t <;> simp[ha',hc',hd'',e1,e2,e3] at h0 h1 ⊢
        have hpar:(t.filter (pO f)).card % 2=0:=by
          have:=spe t f (fun i hi=>⟨hne i (hts hi),hle i (hts hi)⟩) htf
          have:=Nat.eq_zero_of_le_zero ((clc (fsf (pA f) hts)).trans (by omega));omega
        have hab_iff:a∈t↔b∈t:=by
          have hsub:t.filter (pO f)⊆{a,b}:=by rw[←hOq];exact fsf _ hts
          by_contra h
          have:(t.filter (pO f)).card=1:=by
            by_cases ha':a∈t
            · have hb':b∉t:=fun hb''=>h ⟨fun _=>hb'',fun _=>ha'⟩
              have heq:t.filter (pO f)={a}:=by
                ext i;simp only[mem_singleton]
                exact ⟨fun hi=>(mnm (hsub hi)).resolve_right fun h'=>by rw[mem_singleton] at h';exact hb' (h' ▸ (fm hi).1),
                  fun h'=>h' ▸ fr ⟨ha',(fm ha).2⟩⟩
              rw[heq,card_singleton]
            · have hb':b∈t:=by_contra fun hb''=>h ⟨fun h'=>absurd h' ha',fun h'=>absurd h' hb''⟩
              have heq:t.filter (pO f)={b}:=by
                ext i;simp only[mem_singleton]
                exact ⟨fun hi=>mp1 ((mnm (hsub hi)).resolve_left fun h'=>ha' (h' ▸ (fm hi).1)),
                  fun h'=>h' ▸ fr ⟨hb',(fm hb).2⟩⟩
              rw[heq,card_singleton]
          omega
        by_cases ha':a∈t
        · exact ens s t f hne hsum hts htf fun i hi=>by
            have ⟨his,hlt⟩:=fm hi
            by_cases hm:(-f i) % 2=1
            · have:=(hOq ▸ fr ⟨his,hlt,hm⟩:i∈({a,b}:Finset ι));simp only[mem_insert,mem_singleton] at this;rcases this with rfl|rfl;exact ha';exact hab_iff.mp ha'
            · have:=(hEq ▸ fr ⟨his,hlt,by omega⟩:i∈({c,d}:Finset ι));simp only[mem_insert,mem_singleton] at this;rcases this with rfl|rfl;exact hs.1.mp ha';exact hs.2.mp ha'
        · exact (fnn t f htne htf fun i hi=>by
            have:=hne i (hts hi);by_contra hlt
            by_cases hm:(-f i) % 2=1
            · have:=(hOq ▸ fr ⟨hts hi,by omega,hm⟩:i∈({a,b}:Finset ι));simp only[mem_insert,mem_singleton] at this;rcases this with rfl|rfl;exact ha' hi;exact ha' (hab_iff.mpr hi)
            · have:=(hEq ▸ fr ⟨hts hi,by omega,by omega⟩:i∈({c,d}:Finset ι));simp only[mem_insert,mem_singleton] at this;rcases this with rfl|rfl;exact ha' (hs.1.mpr hi);exact ha' (hs.2.mpr hi)).elim
      · let q0:ι→ZMod 2:=fun i=>if (f i<0∧(-f i) % 2=0)∨f i=1 then 1 else 0
        let q1:ι→ZMod 2:=fun i=>if f i=1 then 1 else pq1 f i;have hq0s:∀ t⊆s,∑ i∈t,q0 i=((t.filter (pE f)).card:ZMod 2)+((t.filter (pA f)).card:ZMod 2):=fun t _=>by
          have hd:Disjoint (t.filter (pE f)) (t.filter (pA f)):=disjoint_filter.mpr fun i _ h1 h2=>by omega
          calc ∑ i∈t,q0 i=∑ i∈(t.filter (pE f))∪(t.filter (pA f)),(1:ZMod 2):=by
                rw[←sum_filter];refine sum_congr ?_ (fun _ _=>rfl);ext i;simp only[mem_filter,mem_union]
                by_cases h:(f i<0∧(-f i) % 2=0)∨f i=1 <;> simp[h,pE,pA] <;> tauto
            _=_:=by rw[sum_union hd];simp
        have hq1s:∀ t⊆s,∑ i∈t,f i=0→∑ i∈t,q1 i=((t.filter (pA f)).card:ZMod 2)+((((t.filter (pO f)).card:ℤ) - (t.filter (pA f)).card) / 2:ℤ):=fun t hts htf=>by
          rw[pqs s t f q1 hts (fun i hi=>⟨hne i hi,hle i hi⟩)
            (fun i _ h1 h2=>by simp only[q1,pq1,show f i≠1 by omega,h1,h2,↓reduceIte])
            (fun i _ h1 h2=>by simp only[q1,pq1,show f i≠1 by omega,h1,h2,show (0:ℤ)≠1 by decide,↓reduceIte])
            (fun i _ h2=>by simp only[q1,pq1,h2,show (2:ℤ)≠1 by decide,show ¬ (2:ℤ)<0 by decide,↓reduceIte]) htf]
          congr 1
          calc ∑ i∈t.filter (pA f),q1 i=∑ _i∈t.filter (pA f),(1:ZMod 2):=
                sum_congr rfl fun i hi=>by simp[q1,(fm hi).2]
            _=_:=by simp
        obtain ⟨hd,hu⟩:=ns s f;have hce:(s.filter (pE f)).card=1:=by
          have:=card_union_of_disjoint hd
          rw[hu] at this;change n=_+_ at this;omega
        refine ⟨mkQ q0 q1, Prod.ext (by simpa[Prod.fst_sum] using hsum) (by
            simpa[Prod.snd_sum] using (mq0 s q0 q1).mpr
              ⟨by rw[hq0s s (Subset.refl _),hce,show (s.filter (pA f)).card=1 by omega];decide,
               by rw[hq1s s (Subset.refl _) hsum,show (s.filter (pA f)).card=1 by omega,show (s.filter (pO f)).card=3 by omega];decide⟩),
          fun t hts htne ht0=>?_⟩
        have htf:∑ i∈t,f i=0:=by simpa[Prod.fst_sum] using pf0 ht0
        have ⟨ht0_0,ht0_1⟩:=(mq0 t q0 q1).mp (by simpa[Prod.snd_sum] using ps0 ht0)
        rw[hq0s t hts] at ht0_0;rw[hq1s t hts htf] at ht0_1
        rcases c431 _ _ _ ((clc (fsf _ hts)).trans (by omega))
            ((clc (fsf _ hts)).trans (by omega))
            ((clc (fsf _ hts)).trans (by omega))
            (spe t f (fun i hi=>⟨hne i (hts hi),hle i (hts hi)⟩) htf) ht0_0 ht0_1 with ⟨hk0,he0,_⟩|⟨hk3,he1,_⟩
        · exact (fnn t f htne htf fun i hi=>by
            have:=hne i (hts hi);by_contra hlt
            by_cases hm:(-f i) % 2=1
            · have:0<(t.filter (pO f)).card:=cpm ⟨i,fr ⟨hi,by omega,hm⟩⟩;omega
            · have:0<(t.filter (pE f)).card:=cpm ⟨i,fr ⟨hi,by omega,by omega⟩⟩;omega).elim
        · have h1:=esl (fsf (pO f) hts) (by omega)
          have h2:=esl (fsf (pE f) hts) (by omega)
          exact ens s t f hne hsum hts htf fun i hi=>by
            have ⟨his,hlt⟩:=fm hi
            by_cases hm:(-f i) % 2=1
            · have:i∈s.filter (pO f):=fr ⟨his,hlt,hm⟩
              exact (fm (h1.symm ▸ this)).1
            · have:i∈s.filter (pE f):=fr ⟨his,hlt,by omega⟩
              exact (fm (h2.symm ▸ this)).1
      · have hoa:=oae s f 4 hn4 (by omega)
        refine ⟨mkQ (fun _=>0) (pq1 f), Prod.ext (by simpa[Prod.fst_sum] using hsum) (by
            simpa[Prod.snd_sum] using (mq0 s _ _).mpr ⟨by simp,by rw[pq0 s s f (Subset.refl _) (fun i hi=>⟨hne i hi,hle i hi⟩) hsum (by omega),show (s.filter (pO f)).card=4 by omega];decide⟩),
          fun t hts htne ht0=>?_⟩
        have htf:∑ i∈t,f i=0:=by simpa[Prod.fst_sum] using pf0 ht0
        have ht0_1:=((mq0 t _ _).mp (by simpa[Prod.snd_sum] using ps0 ht0)).2
        rw[pq0 s t f hts (fun i hi=>⟨hne i hi,hle i hi⟩) htf (by omega)] at ht0_1
        have hpar:=spe t f (fun i hi=>⟨hne i (hts hi),hle i (hts hi)⟩) htf;have ht1:=Nat.eq_zero_of_le_zero ((clc (fsf (pA f) hts)).trans (by omega))
        rcases c4 _ ((clc (fsf _ hts)).trans (by omega)) (by omega) ht0_1 with hk0|hk4
        · exact (fnn t f htne htf fun i hi=>by
            have:=hne i (hts hi);by_contra hlt
            have hm:=(fm (hoa.symm ▸ fr ⟨hts hi,by omega⟩)).2.2
            have:0<(t.filter (pO f)).card:=
              cpm ⟨i,fr ⟨hi,by omega,hm⟩⟩
            omega).elim
        · have h1:=esl (fsf (pO f) hts) (by omega)
          exact ens s t f hne hsum hts htf (by rw[←hoa,←h1];exact filter_subset _ _)
      · obtain ⟨p1,_,_,hp_eq⟩:=card_eq_two.mp (show (s.filter (pA f)).card=2 by omega)
        have hp1:p1∈s.filter (pA f):=hp_eq ▸ by simp
        let q0:ι→ZMod 2:=fun i=>if f i=1 then 1 else 0;let q1:ι→ZMod 2:=fun i=>if i=p1 then 1 else pq1 f i;have hq0s:∀ t⊆s,∑ i∈t,q0 i=((t.filter (pA f)).card:ZMod 2):=fun t _=>by rw[←sum_filter];simp[q0]
        have hq1s:∀ t⊆s,∑ i∈t,f i=0→∑ i∈t,q1 i=(if p1∈t then 1 else 0)+((((t.filter (pO f)).card:ℤ) - (t.filter (pA f)).card) / 2:ℤ):=fun t hts htf=>by
          have hfp1:=(fm hp1).2
          rw[pqs s t f q1 hts (fun i hi=>⟨hne i hi,hle i hi⟩)
            (fun i _ h1 h2=>by simp only[q1,pq1,show i≠p1 from fun h=>by rw[h,hfp1] at h1;omega,h1,h2,↓reduceIte])
            (fun i _ h1 h2=>by simp only[q1,pq1,show i≠p1 from fun h=>by rw[h,hfp1] at h1;omega,h1,h2,show (0:ℤ)≠1 by decide,↓reduceIte])
            (fun i _ h2=>by simp only[q1,pq1,show i≠p1 from fun h=>by rw[h,hfp1] at h2;omega,h2,show ¬ (2:ℤ)<0 by decide,↓reduceIte]) htf]
          congr 1;by_cases h:p1∈t
          · rw[←add_sum_erase _ _ (fr ⟨h,hfp1⟩)]
            have hz:∑ i∈(t.filter (pA f)).erase p1,q1 i=0:=
              sum_eq_zero fun i hi=>by
                simp only[q1,pq1,Finset.ne_of_mem_erase hi,(fm (mem_of_mem_erase hi)).2,
                  show ¬ (1:ℤ)<0 by decide,show (1:ℤ)≠2 by decide,↓reduceIte]
            rw[hz,add_zero];simp only[q1,h,↓reduceIte]
          · simp only[h,↓reduceIte]
            exact sum_eq_zero fun i hi=>by
              simp only[q1,pq1,show i≠p1 from fun heq=>h (heq ▸ (fm hi).1),
                (fm hi).2,show ¬ (1:ℤ)<0 by decide,show (1:ℤ)≠2 by decide,↓reduceIte]
        have hoa:=oae s f 4 hn4 (by omega)
        refine ⟨mkQ q0 q1, Prod.ext (by simpa[Prod.fst_sum] using hsum) (by
            simpa[Prod.snd_sum] using (mq0 s q0 q1).mpr ⟨by rw[hq0s s (Subset.refl _),show (s.filter (pA f)).card=2 by omega];decide,
              by rw[hq1s s (Subset.refl _) hsum,ite_eq_left (fm hp1).1,show (s.filter (pO f)).card=4 by omega,show (s.filter (pA f)).card=2 by omega];decide⟩),
          fun t hts htne ht0=>?_⟩
        have htf:∑ i∈t,f i=0:=by simpa[Prod.fst_sum] using pf0 ht0
        have ⟨ht0_0,ht0_1⟩:=(mq0 t q0 q1).mp (by simpa[Prod.snd_sum] using ps0 ht0)
        rw[hq0s t hts] at ht0_0;rw[hq1s t hts htf] at ht0_1
        have hr_le:=(clc (fsf (pA f) hts)).trans (by omega:(s.filter (pA f)).card≤2)
        have hk_le:=(clc (fsf (pO f) hts)).trans (by omega:(s.filter (pO f)).card≤4)
        have hpar:=spe t f (fun i hi=>⟨hne i (hts hi),hle i (hts hi)⟩) htf;have hr02:(t.filter (pA f)).card=0∨(t.filter (pA f)).card=2:=cr2 _ hr_le ht0_0
        rcases hr02 with hr0|hr2
        · have hp1n:p1∉t:=fun h=>by
            have:0<(t.filter (pA f)).card:=cpm ⟨p1,fr ⟨h,(fm hp1).2⟩⟩
            omega
          rw[ite_eq_right hp1n,zero_add,hr0] at ht0_1
          rcases c4 _ hk_le (by omega) (by simpa using ht0_1) with hk0|hk4
          · exact (fnn t f htne htf fun i hi=>by
              have:=hne i (hts hi);by_contra hlt
              have hm:=(fm (hoa.symm ▸ fr ⟨hts hi,by omega⟩)).2.2
              have:0<(t.filter (pO f)).card:=
                cpm ⟨i,fr ⟨hi,by omega,hm⟩⟩
              omega).elim
          · have h1:=esl (fsf (pO f) hts) (by omega)
            exact absurd ((ens s t f hne hsum hts htf (by rw[←hoa,←h1];exact filter_subset _ _)) ▸ (fm hp1).1) hp1n
        · have hp1i:p1∈t:=(fm ((esl (fsf (pA f) hts) (by omega)).symm ▸ hp1)).1
          rw[ite_eq_left hp1i,hr2] at ht0_1
          have hkpos:1≤(t.filter (pO f)).card:=by
            by_contra h0
            exact fnn t f htne htf fun i hi=>by
              have:=hne i (hts hi);by_contra hlt
              have hm:=(fm (hoa.symm ▸ fr ⟨hts hi,by omega⟩)).2.2
              have:0<(t.filter (pO f)).card:=
                cpm ⟨i,fr ⟨hi,by omega,hm⟩⟩
              omega
          have hk4:=c442 _ hk_le hkpos (by omega) ht0_1
          have h1:=esl (fsf (pO f) hts) (by omega)
          exact ens s t f hne hsum hts htf (by rw[←hoa,←h1];exact filter_subset _ _)
    · obtain ⟨hd,hu⟩:=ns s f
      have hcO:(s.filter (pO f)).card=4:=by omega
      have hcE:(s.filter (pE f)).card=1:=by
        have:=card_union_of_disjoint hd
        rw[hu] at this;change n=_+_ at this;omega
      obtain ⟨a,ha⟩:=cpd (by omega:0<(s.filter (pO f)).card)
      obtain ⟨e,heq⟩:=card_eq_one.mp hcE;have he:e∈s.filter (pE f):=heq ▸ by simp
      have hae:a≠e:=fun h=>by have:=(fm ha).2.2;have:=(fm (h ▸ he)).2.2;omega
      let q0:ι→ZMod 2:=fun i=>if i=a then 1 else if i=e then 1 else 0;refine ⟨mkQ q0 (pq1 f), Prod.ext (by simpa[Prod.fst_sum] using hsum) (by
          simpa[Prod.snd_sum] using (mq0 s _ _).mpr
            ⟨by simp only[q0];rw[s2 s a e hae 1 1,ite_eq_left (fm ha).1,ite_eq_left (fm he).1];decide,
             by rw[pq0 s s f (Subset.refl _) (fun i hi=>⟨hne i hi,hle i hi⟩) hsum (by omega),hcO];decide⟩),
        fun t hts htne ht0=>?_⟩
      have htf:∑ i∈t,f i=0:=by simpa[Prod.fst_sum] using pf0 ht0
      have ⟨ht0_0,ht0_1⟩:=(mq0 t q0 (pq1 f)).mp (by simpa[Prod.snd_sum] using ps0 ht0)
      simp only[q0] at ht0_0;rw[s2 t a e hae 1 1] at ht0_0
      rw[pq0 s t f hts (fun i hi=>⟨hne i hi,hle i hi⟩) htf (by omega)] at ht0_1
      have hpar:=spe t f (fun i hi=>⟨hne i (hts hi),hle i (hts hi)⟩) htf;have ht1:=Nat.eq_zero_of_le_zero ((clc (fsf (pA f) hts)).trans (by omega))
      rcases c4 _ ((clc (fsf _ hts)).trans (by omega)) (by omega) ht0_1 with hk0|hk4
      · exact (fnn t f htne htf fun i hi=>by
          have:=hne i (hts hi);by_contra hlt
          by_cases hm:(-f i) % 2=1
          · have:(t.filter (pO f)).Nonempty:=⟨i,fr ⟨hi,by omega,hm⟩⟩
            have:=cpm this;omega
          · have ha_n:a∉t:=fun h=>by
              have:(t.filter (pO f)).Nonempty:=⟨a,fr ⟨h,(fm ha).2⟩⟩
              have:=cpm this;omega
            have he_n:e∉t:=fun h=>by simp[ha_n,h] at ht0_0
            have:=(heq ▸ fr ⟨hts hi,by omega,by omega⟩:i∈({e}:Finset ι));exact he_n (mp1 this ▸ hi)).elim
      · have h1:=esl (fsf (pO f) hts) (by omega)
        have ha_i:a∈t:=(fm (h1.symm ▸ ha)).1;have he_i:e∈t:=by by_contra h;simp[ha_i,h] at ht0_0
        exact ens s t f hne hsum hts htf fun i hi=>by
          have ⟨his,hlt⟩:=fm hi
          by_cases hm:(-f i) % 2=1
          · exact (fm (h1.symm ▸ (fr ⟨his,hlt,hm⟩:i∈s.filter (pO f)))).1
          · have:=(heq ▸ (fr ⟨his,hlt,by omega⟩:i∈s.filter (pE f)):i∈({e}:Finset ι));exact mp1 this ▸ he_i
lemma p1c {ι:Type} (s u:Finset ι) (f:ι→ℤ)
    (hsu:u⊆s) (hfz:∀ i∈s,i∉u→f i=0)
    (hne:∀ i∈u,f i≠0) (hle:∀ i∈u,f i≤2)
    (hsum:∑ i∈u,f i=0) (hu_ne:u.Nonempty) (hs_ne:(s \ u).Nonempty):
    (∃ q:ι→V4,(∑ i∈s,(f i,q i))=0∧∀ t⊆s,t.Nonempty→(∑ i∈t,(f i,q i))=0→t=s)↔
    2*((u.filter (pN f)).card:ℤ) -
      max 0 ((∑ i∈u.filter (pN f),(-f i) % 2) - ((u.filter (pA f)).card:ℤ))+
      2*((s \ u).card:ℤ)≤6:=by
  set n:=(u.filter (pN f)).card;set x:=((u.filter (pA f)).card:ℤ);set o:=∑ i∈u.filter (pN f),(-f i) % 2;have ho_eq:o=((u.filter (pO f)).card:ℤ):=oec u f;have hox:o % 2=x % 2:=by have:=spe u f (fun i hi=>⟨hne i hi,hle i hi⟩) hsum;omega
  have hon:o≤(n:ℤ):=by
    rw[ho_eq];exact_mod_cast clc (fun i hi=>by
      have ⟨h1,h2,_⟩:=fm hi;exact fr ⟨h1,h2⟩)
  have hx0':0≤ x:=Int.natCast_nonneg _;have hn_pos:1≤ n:=by
    by_contra h;exact fnn u f hu_ne hsum fun i hi=>by
      have:=hne i hi;by_contra hlt
      have:0<n:=cpm ⟨i,fr ⟨hi,by omega⟩⟩;omega
  have hsum_s:∑ i∈s,f i=0:=by
    rw[←sum_sdiff hsu (f:=f),sum_eq_zero (fun i hi=>hfz i (sdiff_subset hi) (mdm hi).2),zero_add,hsum]
  constructor
  · rintro ⟨q,_,hqmin⟩
    obtain ⟨k,B,hk,hBne,hBsub,hBsum,hBdisj,hBuni⟩:=pbg u f hne hle hsum;let e:=(s \ u).equivFin.symm;let B':Fin (k+(s \ u).card)→Finset ι:=Fin.addCases B (fun j=>{(e j).val});have hk':=bl3 s f q hqmin B'
      (fun j=>Fin.addCases (motive:=fun j=>(B' j).Nonempty) (fun a=>by simpa[B'] using hBne a)
        (fun b=>by simpa[B'] using singleton_nonempty _) j)
      (fun j=>Fin.addCases (motive:=fun j=>∑ i∈B' j,f i=0) (fun a=>by simpa[B'] using hBsum a)
        (fun b=>by simp[B',hfz _ (sdiff_subset (e b).property) (mdm (e b).property).2]) j)
      (fun j1 j2 hj=>by
        revert hj
        refine Fin.addCases (motive:=fun j1=>j1≠j2→Disjoint (B' j1) (B' j2)) (fun a=>?_) (fun a=>?_) j1
        · refine Fin.addCases (motive:=fun j2=>Fin.castAdd _ a≠j2→Disjoint (B' (Fin.castAdd _ a)) (B' j2))
            (fun b hne=>by simpa[B'] using hBdisj a b (fun h=>hne (by rw[h])))
            (fun b _=>by simpa[B'] using disjoint_singleton_right.mpr fun hm=>(mdm (e b).property).2 (hBsub a hm)) j2
        · refine Fin.addCases (motive:=fun j2=>Fin.natAdd k a≠j2→Disjoint (B' (Fin.natAdd k a)) (B' j2))
            (fun b _=>by simpa[B'] using disjoint_singleton_left.mpr fun hm=>(mdm (e a).property).2 (hBsub b hm))
            (fun b hne=>by
              simp only[B',Fin.addCases_right];exact Finset.disjoint_singleton.mpr fun heq=>hne (congrArg (Fin.natAdd k) (e.injective (Subtype.ext heq)))) j2)
      (by
        ext i;simp only[mem_biUnion,mem_univ,true_and]
        exact ⟨fun ⟨j,hj⟩=>Fin.addCases (motive:=fun j=>i∈B' j→i∈s)
            (fun a ha=>hsu (hBsub a (by simpa[B'] using ha)))
            (fun b hb=>sdiff_subset (by
              have hmem:i=(e b).val:=by simpa[B'] using hb
              rw[hmem];exact (e b).property)) j hj,
          fun hi=>if hiu:i∈u then by
              rw[←hBuni] at hiu;obtain ⟨a,ha⟩:=mem_biUnion.mp hiu
              exact ⟨Fin.castAdd _ a,by simpa[B'] using ha⟩
            else ⟨Fin.natAdd k ((s \ u).equivFin ⟨i,mdr ⟨hi,hiu⟩⟩),by
              simp[B',e,Equiv.symm_apply_apply]⟩⟩)
    omega
  · intro hb
    have hsp:1≤(s \ u).card:=cpm hs_ne;have hnp_ext:(∀ t⊆u,∑ i∈t,f i=0→t=∅∨t=u)→
        ∃ q:ι→V4,(∑ i∈s,(f i,q i))=0∧∀ t⊆s,t.Nonempty→(∑ i∈t,(f i,q i))=0→t=s:=fun hnp=>by
      rcases (by omega:(s \ u).card=1∨(s \ u).card=2) with hs1|hs2
      · obtain ⟨z,hz_eq⟩:=card_eq_one.mp hs1
        have hzn:z∉u:=(mdm (hz_eq ▸ mem_singleton_self z)).2;have hzs:z∈s:=sdiff_subset (hz_eq ▸ mem_singleton_self z);obtain ⟨a,ha⟩:=hu_ne;have haz:a≠z:=fun h=>hzn (h ▸ ha);let q:ι→V4:=fun i=>if i=a then e1 else if i=z then e1 else 0;refine ⟨q, Prod.ext (by simpa[Prod.fst_sum] using hsum_s) (by
            simp only[Prod.snd_sum,Prod.snd_zero,q];rw[s2 s a z haz e1 e1,ite_eq_left (hsu ha),ite_eq_left hzs,va]),
          fun t hts htne ht0=>?_⟩
        have htf:∑ i∈t∩u,f i=0:=by
          have:=pf0 ht0;simp only[Prod.fst_sum,Prod.fst_zero] at this
          rwa[←sum_subset (inter_subset_left:t∩u⊆t) (fun i hi hni=>hfz i (hts hi) fun h=>hni (ir ⟨hi,h⟩))] at this
        have htq:(if a∈t then e1 else 0)+(if z∈t then e1 else 0)=0:=by
          have:=ps0 ht0;simp only[Prod.snd_sum,Prod.snd_zero,q] at this;rwa[s2 t a z haz e1 e1] at this
        have hiff:a∈t↔z∈t:=by have h0:=congrFun htq 0;by_cases ha':a∈t <;> by_cases hz':z∈t <;> simp[ha',hz',e1] at h0 ⊢
        rcases hnp (t∩u) inter_subset_right htf with hemp|heq
        · exfalso;have han:a∉t:=fun h=>by have:a∈t∩u:=ir ⟨h,ha⟩;rw[hemp] at this;simp at this
          obtain ⟨i,hi⟩:=htne;by_cases hiu:i∈u
          · have:i∈t∩u:=ir ⟨hi,hiu⟩;rw[hemp] at this;simp at this
          · have:=mdr ⟨hts hi,hiu⟩;rw[hz_eq,mem_singleton] at this;exact han (hiff.mpr (this ▸ hi))
        · have hz':z∈t:=hiff.mp (im (heq.symm ▸ ha)).1
          exact Subset.antisymm hts fun i hi=>if hiu:i∈u then (im (heq.symm ▸ hiu)).1
            else by have:=mdr ⟨hi,hiu⟩;rw[hz_eq,mem_singleton] at this;exact this ▸ hz'
      · obtain ⟨z1,z2,hz12,hz_eq⟩:=card_eq_two.mp hs2
        have hz1n:z1∉u:=(mdm (hz_eq ▸ by simp:z1∈s \ u)).2
        have hz2n:z2∉u:=(mdm (hz_eq ▸ by simp:z2∈s \ u)).2
        have hz1s:z1∈s:=sdiff_subset (hz_eq ▸ by simp:z1∈s \ u)
        have hz2s:z2∈s:=sdiff_subset (hz_eq ▸ by simp:z2∈s \ u)
        obtain ⟨a,ha⟩:=hu_ne;have haz1:a≠z1:=fun h=>hz1n (h ▸ ha);have haz2:a≠z2:=fun h=>hz2n (h ▸ ha);let q:ι→V4:=fun i=>if i=a then e1 else if i=z1 then e2 else if i=z2 then e3 else 0;refine ⟨q, Prod.ext (by simpa[Prod.fst_sum] using hsum_s) (by
            simp only[Prod.snd_sum,q];rw[s3 s a z1 z2 haz1 haz2 hz12,ite_eq_left (hsu ha),ite_eq_left hz1s,ite_eq_left hz2s];exact ve _ 0 (by decide) (by decide)),
          fun t hts htne ht0=>?_⟩
        have htf:∑ i∈t∩u,f i=0:=by
          have:=pf0 ht0;simp only[Prod.fst_sum,Prod.fst_zero] at this
          rwa[←sum_subset (inter_subset_left:t∩u⊆t) (fun i hi hni=>hfz i (hts hi) fun h=>hni (ir ⟨hi,h⟩))] at this
        have htq:(if a∈t then e1 else 0)+(if z1∈t then e2 else 0)+(if z2∈t then e3 else 0)=0:=by
          have:=ps0 ht0;simp only[Prod.snd_sum,Prod.snd_zero,q] at this;rwa[s3 t a z1 z2 haz1 haz2 hz12] at this
        have hall:(a∈t↔z1∈t)∧(a∈t↔z2∈t):=by
          have h0:=congrFun htq 0;have h1:=congrFun htq 1
          by_cases ha':a∈t <;> by_cases h1':z1∈t <;> by_cases h2':z2∈t <;> simp[ha',h1',h2',e1,e2,e3] at h0 h1 ⊢
        rcases hnp (t∩u) inter_subset_right htf with hemp|heq
        · exfalso;have han:a∉t:=fun h=>by have:a∈t∩u:=ir ⟨h,ha⟩;rw[hemp] at this;simp at this
          obtain ⟨i,hi⟩:=htne;by_cases hiu:i∈u
          · have:i∈t∩u:=ir ⟨hi,hiu⟩;rw[hemp] at this;simp at this
          · have:=mdr ⟨hts hi,hiu⟩;rw[hz_eq,mem_insert,mem_singleton] at this
            rcases this with rfl|rfl;exact han (hall.1.mpr hi);exact han (hall.2.mpr hi)
        · have ha':a∈t:=(im (heq.symm ▸ ha)).1
          exact Subset.antisymm hts fun i hi=>if hiu:i∈u then (im (heq.symm ▸ hiu)).1
            else by have:=mdr ⟨hi,hiu⟩;rw[hz_eq,mem_insert,mem_singleton] at this
                    rcases this with rfl|rfl;exact hall.1.mp ha';exact hall.2.mp ha'
    by_cases hn1:n=1
    · exact hnp_ext fun t htu htf=>by
        by_cases hemp:t=∅;· exact Or.inl hemp
        obtain ⟨a,ha_eq⟩:=card_eq_one.mp hn1;have hat:a∈t:=by
          by_contra hn';exact fnn t f (nonempty_iff_ne_empty.mpr hemp) htf fun i hi=>by
            have:=hne i (htu hi);by_contra hlt
            have:=(ha_eq ▸ fr ⟨htu hi,by omega⟩:i∈({a}:Finset ι));exact hn' (mp1 this ▸ hi)
        exact Or.inr (ens u t f hne hsum htu htf (by rw[ha_eq];exact singleton_subset_iff.mpr hat))
    by_cases h220:n=2∧o=2∧x=0
    · obtain ⟨hn2,ho2,hx0⟩:=h220
      exact hnp_ext fun t htu htf=>by
        by_cases hemp:t=∅;· exact Or.inl hemp
        have hpar:=spe t f (fun i hi=>⟨hne i (htu hi),hle i (htu hi)⟩) htf;have ht1:=Nat.eq_zero_of_le_zero ((clc (fsf (pA f) htu)).trans (by omega))
        have hoa:=oae u f 2 hn2 (by omega)
        have hk_le:=(clc (fsf (pO f) htu)).trans (by omega:(u.filter (pO f)).card≤2)
        have hk2:(t.filter (pO f)).card=2:=by
          by_contra h
          exact fnn t f (nonempty_iff_ne_empty.mpr hemp) htf fun i hi=>by
            have:=hne i (htu hi);by_contra hlt
            have hm:=(fm (hoa.symm ▸ fr ⟨htu hi,by omega⟩)).2.2
            have:0<(t.filter (pO f)).card:=
              cpm ⟨i,fr ⟨hi,by omega,hm⟩⟩
            omega
        have h1:=esl (fsf (pO f) htu) (by omega)
        exact Or.inr (ens u t f hne hsum htu htf (by rw[←hoa,←h1];exact filter_subset _ _))
    have hs1:(s \ u).card=1:=by omega
    obtain ⟨z,hz_eq⟩:=card_eq_one.mp hs1;have hzn:z∉u:=(mdm (hz_eq ▸ mem_singleton_self z)).2;have hzs:z∈s:=sdiff_subset (hz_eq ▸ mem_singleton_self z);rcases (by omega:(n=2∧o≤ x)∨(n=3∧o=2∧x=0)∨(n=3∧o=3∧x=1)∨(n=4∧o=4∧x=0)) with
      ⟨hn2,_⟩|⟨hn3,ho2,hx0⟩|⟨hn3,ho3,hx1⟩|⟨hn4,ho4,hx0⟩
    · obtain ⟨a,b,hab,hab_eq⟩:=card_eq_two.mp hn2
      have ha:a∈u.filter (pN f):=hab_eq ▸ by simp
      have hb_m:b∈u.filter (pN f):=hab_eq ▸ by simp
      have haz:a≠z:=fun h=>hzn (h ▸ (fm ha).1);have hbz:b≠z:=fun h=>hzn (h ▸ (fm hb_m).1);let q:ι→V4:=fun i=>if i=a then e2 else if i=b then e3 else if i=z then e1 else 0;refine ⟨q, Prod.ext (by simpa[Prod.fst_sum] using hsum_s) (by
          simp only[Prod.snd_sum,Prod.snd_zero,q];rw[s3 s a b z hab haz hbz,ite_eq_left (hsu (fm ha).1),ite_eq_left (hsu (fm hb_m).1),ite_eq_left hzs];exact ve _ 0 (by decide) (by decide)),
        fun t hts htne ht0=>?_⟩
      have htf:∑ i∈t∩u,f i=0:=by
        have:=pf0 ht0;simp only[Prod.fst_sum,Prod.fst_zero] at this
        rwa[←sum_subset (inter_subset_left:t∩u⊆t) (fun i hi hni=>hfz i (hts hi) fun h=>hni (ir ⟨hi,h⟩))] at this
      have htq:(if a∈t then e2 else 0)+(if b∈t then e3 else 0)+(if z∈t then e1 else 0)=0:=by
        have:=ps0 ht0;simp only[Prod.snd_sum,Prod.snd_zero,q] at this;rwa[s3 t a b z hab haz hbz] at this
      have hall:(a∈t↔b∈t)∧(a∈t↔z∈t):=by
        have h0:=congrFun htq 0;have h1:=congrFun htq 1
        by_cases ha':a∈t <;> by_cases hb':b∈t <;> by_cases hz':z∈t <;> simp[ha',hb',hz',e1,e2,e3] at h0 h1 ⊢
      by_cases ha':a∈t
      · have heq:=ens u (t∩u) f hne hsum inter_subset_right htf (by
          rw[hab_eq];intro i hi;simp only[mem_insert,mem_singleton] at hi
          rcases hi with rfl|rfl;exact ir ⟨ha',(fm ha).1⟩;exact ir ⟨hall.1.mp ha',(fm hb_m).1⟩)
        exact Subset.antisymm hts fun i hi=>if hiu:i∈u then (im (heq.symm ▸ hiu)).1
          else by have:=mdr ⟨hi,hiu⟩;rw[hz_eq,mem_singleton] at this;exact this ▸ hall.2.mp ha'
      · exact (fnn t f htne (by simpa[Prod.fst_sum] using pf0 ht0) fun i hi=>by
          have hiu:i∈u:=by_contra fun hni=>by have:=mdr ⟨hts hi,hni⟩;rw[hz_eq,mem_singleton] at this;exact ha' (hall.2.mpr (this ▸ hi))
          have:=hne i hiu;by_contra hlt
          have:=(hab_eq ▸ mem_filter.mpr ⟨hiu,by omega⟩:i∈({a,b}:Finset ι));simp only[mem_insert,mem_singleton] at this
          rcases this with rfl|rfl;exact ha' hi;exact ha' (hall.1.mpr hi)).elim
    · obtain ⟨hd,hu⟩:=ns u f
      have hcO:(u.filter (pO f)).card=2:=by omega
      have hcE:(u.filter (pE f)).card=1:=by
        have:=card_union_of_disjoint hd
        rw[hu] at this;change n=_+_ at this;omega
      obtain ⟨a,b,hab,hOq⟩:=card_eq_two.mp hcO;obtain ⟨c,hcq⟩:=card_eq_one.mp hcE;have ha:a∈u.filter (pO f):=hOq ▸ by simp
      have hb:b∈u.filter (pO f):=hOq ▸ by simp
      have hc:c∈u.filter (pE f):=hcq ▸ by simp
      have hac:a≠c:=fun h=>by have:=(fm ha).2.2;have:=(fm (h ▸ hc)).2.2;omega
      have haz:a≠z:=fun h=>hzn (h ▸ (fm ha).1);have hcz:c≠z:=fun h=>hzn (h ▸ (fm hc).1);let q:ι→V4:=fun i=>if i=a then e2 else if i=c then e3 else if i=z then e1 else 0;refine ⟨q, Prod.ext (by simpa[Prod.fst_sum] using hsum_s) (by
          simp only[Prod.snd_sum,q];rw[s3 s a c z hac haz hcz,ite_eq_left (hsu (fm ha).1),ite_eq_left (hsu (fm hc).1),ite_eq_left hzs];exact ve _ 0 (by decide) (by decide)),
        fun t hts htne ht0=>?_⟩
      have htf:∑ i∈t∩u,f i=0:=by
        have:=pf0 ht0;simp only[Prod.fst_sum,Prod.fst_zero] at this
        rwa[←sum_subset (inter_subset_left:t∩u⊆t) (fun i hi hni=>hfz i (hts hi) fun h=>hni (ir ⟨hi,h⟩))] at this
      have htq:(if a∈t then e2 else 0)+(if c∈t then e3 else 0)+(if z∈t then e1 else 0)=0:=by
        have:=ps0 ht0;simp only[Prod.snd_sum,Prod.snd_zero,q] at this;rwa[s3 t a c z hac haz hcz] at this
      have hall:(a∈t↔c∈t)∧(a∈t↔z∈t):=by
        have h0:=congrFun htq 0;have h1:=congrFun htq 1
        by_cases ha':a∈t <;> by_cases hc':c∈t <;> by_cases hz':z∈t <;> simp[ha',hc',hz',e1,e2,e3] at h0 h1 ⊢
      have hpar:=spe (t∩u) f (fun i hi=>⟨hne i (im hi).2,hle i (im hi).2⟩) htf;have ht1:=Nat.eq_zero_of_le_zero ((clc (fsf (pA f) (inter_subset_right:t∩u⊆u))).trans (by omega))
      have hab_iff:a∈t↔b∈t:=by
        have hsub:(t∩u).filter (pO f)⊆{a,b}:=by rw[←hOq];exact fsf _ inter_subset_right
        by_contra h
        have:((t∩u).filter (pO f)).card=1:=by
          by_cases ha':a∈t
          · have hb':b∉t:=fun hb''=>h ⟨fun _=>hb'',fun _=>ha'⟩
            have heq:(t∩u).filter (pO f)={a}:=by
              ext i;simp only[mem_singleton]
              exact ⟨fun hi=>(mnm (hsub hi)).resolve_right fun h'=>by rw[mem_singleton] at h';exact hb' (h' ▸ (im (fm hi).1).1),
                fun h'=>h' ▸ fr ⟨ir ⟨ha',(fm ha).1⟩,(fm ha).2⟩⟩
            rw[heq];simp
          · have hb':b∈t:=by_contra fun hb''=>h ⟨fun h'=>absurd h' ha',fun h'=>absurd h' hb''⟩
            have heq:(t∩u).filter (pO f)={b}:=by
              ext i;simp only[mem_singleton]
              exact ⟨fun hi=>mp1 ((mnm (hsub hi)).resolve_left fun h'=>ha' (h' ▸ (im (fm hi).1).1)),
                fun h'=>h' ▸ fr ⟨ir ⟨hb',(fm hb).1⟩,(fm hb).2⟩⟩
            rw[heq];simp
        omega
      by_cases ha':a∈t
      · have heq:=ens u (t∩u) f hne hsum inter_subset_right htf fun i hi=>by
          have ⟨hiu,hlt⟩:=fm hi
          by_cases hm:(-f i) % 2=1
          · have:=(hOq ▸ fr ⟨hiu,hlt,hm⟩:i∈({a,b}:Finset ι));simp only[mem_insert,mem_singleton] at this
            rcases this with rfl|rfl;exact ir ⟨ha',hiu⟩;exact ir ⟨hab_iff.mp ha',hiu⟩
          · have:=(hcq ▸ fr ⟨hiu,hlt,by omega⟩:i∈({c}:Finset ι));exact ir ⟨mp1 this ▸ hall.1.mp ha',hiu⟩
        exact Subset.antisymm hts fun i hi=>if hiu:i∈u then (im (heq.symm ▸ hiu)).1
          else by have:=mdr ⟨hi,hiu⟩;rw[hz_eq,mem_singleton] at this;exact this ▸ hall.2.mp ha'
      · exact (fnn t f htne (by simpa[Prod.fst_sum] using pf0 ht0) fun i hi=>by
          have hiu:i∈u:=by_contra fun hni=>by have:=mdr ⟨hts hi,hni⟩;rw[hz_eq,mem_singleton] at this;exact ha' (hall.2.mpr (this ▸ hi))
          have:=hne i hiu;by_contra hlt
          by_cases hm:(-f i) % 2=1
          · have:=(hOq ▸ fr ⟨hiu,by omega,hm⟩:i∈({a,b}:Finset ι));simp only[mem_insert,mem_singleton] at this
            rcases this with rfl|rfl;exact ha' hi;exact ha' (hab_iff.mpr hi)
          · have:=(hcq ▸ fr ⟨hiu,by omega,by omega⟩:i∈({c}:Finset ι));exact ha' (hall.1.mpr (mp1 this ▸ hi))).elim
    · let q0:ι→ZMod 2:=fun i=>if i=z∨f i=1 then 1 else 0
      let q1:ι→ZMod 2:=fun i=>if i=z then 1 else pq1 f i;have hpart:∀ t⊆s,t=(if z∈t then {z} else ∅)∪(t∩u)∧Disjoint (if z∈t then {z} else ∅) (t∩u):=fun t hts=>
        ⟨by ext i;simp only[mem_union,mem_inter]
            exact ⟨fun hi=>if hiu:i∈u then Or.inr ⟨hi,hiu⟩ else by have:=mdr ⟨hts hi,hiu⟩;rw[hz_eq,mem_singleton] at this;subst this;exact Or.inl (by simp[hi]),
              fun h=>h.elim (fun hz=>by split_ifs at hz with hzt;simpa[mp1 hz] using hzt;simp at hz) And.left⟩,
         by split_ifs;exact disjoint_singleton_left.mpr fun h=>hzn (im h).2;exact disjoint_empty_left _⟩
      have hq0s:∀ t⊆s,∑ i∈t,q0 i=(if z∈t then 1 else 0)+(((t∩u).filter (pA f)).card:ZMod 2):=fun t hts=>by
        obtain ⟨hp,hd⟩:=hpart t hts;conv_lhs=>rw[hp]
        rw[sum_union hd]
        congr 1
        · split_ifs with h
          · rw[sum_singleton];simp[q0]
          · simp
        · calc ∑ i∈t∩u,q0 i=∑ i∈t∩u,(if f i=1 then (1:ZMod 2) else 0):=
              sum_congr rfl fun i hi=>by simp[q0,show i≠z from fun h=>hzn (h ▸ (im hi).2)]
            _=(((t∩u).filter (pA f)).card:ZMod 2):=by
              rw[sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_one]
      have hq1s:∀ t⊆s,∑ i∈t∩u,f i=0→∑ i∈t,q1 i=(if z∈t then 1 else 0)+
          (((((t∩u).filter (pO f)).card:ℤ) - ((t∩u).filter (pA f)).card) / 2:ℤ):=fun t hts htf=>by
        obtain ⟨hp,hd⟩:=hpart t hts;conv_lhs=>rw[hp]
        rw[sum_union hd]
        congr 1
        · split_ifs with h
          · rw[sum_singleton];simp[q1]
          · simp
        · rw[pqs u (t∩u) f q1 inter_subset_right (fun i hi=>⟨hne i hi,hle i hi⟩)
            (fun i hi h1 h2=>by simp only[q1,pq1,show i≠z from fun h=>hzn (h ▸ hi),h1,h2,↓reduceIte])
            (fun i hi h1 h2=>by simp only[q1,pq1,show i≠z from fun h=>hzn (h ▸ hi),h1,h2,↓reduceIte];simp)
            (fun i hi h2=>by simp only[q1,pq1,show i≠z from fun h=>hzn (h ▸ hi),h2,↓reduceIte];norm_num) htf]
          rw[sum_eq_zero fun i hi=>by
            have hne_z:i≠z:=fun h=>hzn (h ▸ (im (fm hi).1).2);simp only[q1,pq1,hne_z,(fm hi).2,↓reduceIte];norm_num,zero_add]
      have hoa:=oae u f 3 hn3 (by omega)
      refine ⟨mkQ q0 q1, Prod.ext (by simpa[Prod.fst_sum] using hsum_s) (by
          simpa[Prod.snd_sum] using (mq0 s q0 q1).mpr
            ⟨by rw[hq0s s (Subset.refl _),ite_eq_left hzs,inter_eq_right.mpr hsu,show (u.filter (pA f)).card=1 by omega];decide,
             by rw[hq1s s (Subset.refl _) (by rw[inter_eq_right.mpr hsu];exact hsum),ite_eq_left hzs,inter_eq_right.mpr hsu,
                   show (u.filter (pO f)).card=3 by omega,show (u.filter (pA f)).card=1 by omega];decide⟩),
        fun t hts htne ht0=>?_⟩
      have htf:∑ i∈t∩u,f i=0:=by
        have:=pf0 ht0;simp only[Prod.fst_sum,Prod.fst_zero] at this
        rwa[←sum_subset (inter_subset_left:t∩u⊆t) (fun i hi hni=>hfz i (hts hi) fun h=>hni (ir ⟨hi,h⟩))] at this
      have ⟨ht0_0,ht0_1⟩:=(mq0 t q0 q1).mp (by simpa[Prod.snd_sum] using ps0 ht0)
      rw[hq0s t hts] at ht0_0;rw[hq1s t hts htf] at ht0_1
      have hpar:=spe (t∩u) f (fun i hi=>⟨hne i (im hi).2,hle i (im hi).2⟩) htf;have hk_le:=(clc (fsf (pO f) (inter_subset_right:t∩u⊆u))).trans (by omega:(u.filter (pO f)).card≤3)
      have hr_le:=(clc (fsf (pA f) (inter_subset_right:t∩u⊆u))).trans (by omega:(u.filter (pA f)).card≤1)
      by_cases hz':z∈t
      · rw[ite_eq_left hz'] at ht0_0 ht0_1
        have ⟨hk3,_⟩:=c3t _ _ hk_le hr_le hpar ht0_0 ht0_1;have h1:=esl (fsf (pO f) (inter_subset_right:t∩u⊆u)) (by omega)
        have heq:=ens u (t∩u) f hne hsum inter_subset_right htf (by rw[←hoa,←h1];exact filter_subset _ _)
        exact Subset.antisymm hts fun i hi=>if hiu:i∈u then (im (heq.symm ▸ hiu)).1
          else by have:=mdr ⟨hi,hiu⟩;rw[hz_eq,mem_singleton] at this;exact this ▸ hz'
      · rw[ite_eq_right hz',zero_add] at ht0_0 ht0_1
        have ⟨hk0,_⟩:=c3f _ _ hk_le hr_le hpar ht0_0 ht0_1;exact (fnn t f htne (by simpa[Prod.fst_sum] using pf0 ht0) fun i hi=>by
          have hiu:i∈u:=by_contra fun hni=>by have:=mdr ⟨hts hi,hni⟩;rw[hz_eq,mem_singleton] at this;exact hz' (this ▸ hi)
          have:=hne i hiu;by_contra hlt
          have hm:=(fm (hoa.symm ▸ (mem_filter.mpr ⟨hiu,by omega⟩:i∈u.filter (pN f)))).2.2
          have hne':((t∩u).filter (pO f)).Nonempty:=⟨i,fr ⟨ir ⟨hi,hiu⟩,by omega,hm⟩⟩
          have:=cpm hne';omega).elim
    · obtain ⟨a,ha⟩:=cpd (by omega:0<(u.filter (pN f)).card)
      have hau:a∈u:=(fm ha).1;have haz:a≠z:=fun h=>hzn (h ▸ hau);have hoa:=oae u f 4 hn4 (by omega)
      let q0:ι→ZMod 2:=fun i=>if i=a then 1 else if i=z then 1 else 0;have hq1e:∀ t⊆s,∑ i∈t∩u,f i=0→∑ i∈t,pq1 f i=∑ i∈t∩u,pq1 f i:=fun t hts _=>
        (sum_subset (inter_subset_left:t∩u⊆t) fun i hi hni=>by
          have:i=z:=by have:=mdr ⟨hts hi,fun hiu=>hni (ir ⟨hi,hiu⟩)⟩;rwa[hz_eq,mem_singleton] at this
          simp[pq1,this,hfz z hzs hzn]).symm
      refine ⟨mkQ q0 (pq1 f), Prod.ext (by simpa[Prod.fst_sum] using hsum_s) (by
          simpa[Prod.snd_sum] using (mq0 s _ _).mpr
            ⟨by simp only[q0];rw[s2 s a z haz 1 1,ite_eq_left (hsu hau),ite_eq_left hzs];decide,
             by rw[hq1e s (Subset.refl _) (by rw[inter_eq_right.mpr hsu];exact hsum),inter_eq_right.mpr hsu,
                   pq0 u u f (Subset.refl _) (fun i hi=>⟨hne i hi,hle i hi⟩) hsum (by omega),
                   show (u.filter (pO f)).card=4 by omega];decide⟩),
        fun t hts htne ht0=>?_⟩
      have htf:∑ i∈t∩u,f i=0:=by
        have:=pf0 ht0;simp only[Prod.fst_sum,Prod.fst_zero] at this
        rwa[←sum_subset (inter_subset_left:t∩u⊆t) (fun i hi hni=>hfz i (hts hi) fun h=>hni (ir ⟨hi,h⟩))] at this
      have ⟨ht0_0,ht0_1⟩:=(mq0 t q0 (pq1 f)).mp (by simpa[Prod.snd_sum] using ps0 ht0)
      simp only[q0] at ht0_0;rw[s2 t a z haz 1 1] at ht0_0
      rw[hq1e t hts htf,pq0 u (t∩u) f inter_subset_right (fun i hi=>⟨hne i hi,hle i hi⟩) htf (by omega)] at ht0_1
      have hpar:=spe (t∩u) f (fun i hi=>⟨hne i (im hi).2,hle i (im hi).2⟩) htf;have ht1:=Nat.eq_zero_of_le_zero ((clc (fsf (pA f) (inter_subset_right:t∩u⊆u))).trans (by omega))
      rcases c4 _ ((clc (fsf (pO f) inter_subset_right)).trans (by omega)) (by omega) ht0_1 with hk0|hk4
      · exact (fnn t f htne (by simpa[Prod.fst_sum] using pf0 ht0) fun i hi=>by
          have ha_n:a∉t:=fun h=>by
            have hm:=(fm (hoa.symm ▸ ha)).2.2;have hne':((t∩u).filter (pO f)).Nonempty:=⟨a,fr ⟨ir ⟨h,hau⟩,(fm ha).2,hm⟩⟩
            have:=cpm hne';omega
          have hz_n:z∉t:=fun h=>by simp[ha_n,h] at ht0_0
          have hiu:i∈u:=by_contra fun hni=>by have:=mdr ⟨hts hi,hni⟩;rw[hz_eq,mem_singleton] at this;exact hz_n (this ▸ hi)
          have:=hne i hiu;by_contra hlt
          have hm:=(fm (hoa.symm ▸ (mem_filter.mpr ⟨hiu,by omega⟩:i∈u.filter (pN f)))).2.2
          have hne':((t∩u).filter (pO f)).Nonempty:=⟨i,fr ⟨ir ⟨hi,hiu⟩,by omega,hm⟩⟩
          have:=cpm hne';omega).elim
      · have h1:=esl (fsf (pO f) (inter_subset_right:t∩u⊆u)) (by omega)
        have ha_i:a∈t:=(im (fm (h1.symm ▸ (hoa.symm ▸ ha))).1).1;have hz_i:z∈t:=by by_contra h;simp[ha_i,h] at ht0_0
        have heq:=ens u (t∩u) f hne hsum inter_subset_right htf (by rw[←hoa,←h1];exact filter_subset _ _)
        exact Subset.antisymm hts fun i hi=>if hiu:i∈u then (im (heq.symm ▸ hiu)).1
          else by have:=mdr ⟨hi,hiu⟩;rw[hz_eq,mem_singleton] at this;exact this ▸ hz_i
end KleinAux
open Finset KleinAux
theorem Conjectures.Goldbach.KleinLabelsAndFilling : (by
  classical
  exact (∀ (ι : Type) (s u : Finset ι) (f : ι → ℤ), s.Nonempty → u ⊆ s →
      (∀ i ∈ s, i ∉ u → f i = 0) → (∀ i ∈ u, f i ≠ 0) → (∀ i ∈ u, f i ≤ 2) →
      (∑ i ∈ u, f i) = 0 →
      let good := ∃ q : ι → Fin 2 → ZMod 2,
        (∑ i ∈ s, (f i, q i)) = 0 ∧ ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, (f i, q i)) = 0 → t = s
      let n := (u.filter fun i => f i < 0).card
      let m := (u.filter fun i => 0 < f i).card
      let x := ((u.filter fun i => f i = 1).card:ℤ)
      let o := ∑ i ∈ u.filter (fun i => f i < 0), (-f i) % 2
      (u = ∅ → (good ↔ s.card ≤ 3)) ∧
      (u = s → (good ↔ n ≤ 3 ∨ m ≤ 3 ∨ (n = 4 ∧ x+2 ≤ o) ∨ (n = 5 ∧ x = 0 ∧ o = 4))) ∧
      (u.Nonempty → (s \ u).Nonempty → (good ↔ 2*(n:ℤ)-max 0 (o-x)+2*((s \ u).card:ℤ) ≤ 6))) ∧
    (∀ r U V T z : ℤ, 3 ≤ r → 0 ≤ z → 0 ≤ U → 0 ≤ V → 0 ≤ T →
      let W := 5*r-4+3*(r % 2)
      (∀ (ι : Type) (s : Finset ι) (p : ι → ℤ × (Fin 2 → ZMod 2)) (g : ι → ℤ),
      (∀ i ∈ s, let v := p i;
                v.1 ≠ 0 ∧ -r ≤ v.1 ∧ v.1 ≤ 2 ∧ g i ≤ if 0 < v.1 then U+T*v.1 else V) → (∑ i ∈ s, p i) = 0 →
      ∀ x : ℤ, 0 ≤ x → x ≤ (∑ i ∈ s, g i)+z →
      ∃ t ⊆ s, (∑ i ∈ t, p i) = 0 ∧ (∑ i ∈ t, g i) ≤ x ∧ x ≤ (∑ i ∈ t, g i)+z) ↔
      U*(3*r)+V*3+T*(3*r) ≤ z+1 ∧ U*(W/2)+V*5+T*W ≤ z+1 ∧ U*3+V*6+T*6 ≤ z+1)) := by
  classical
  refine ⟨fun ι s u f hs hsu hfz hne hle hsum=>⟨fun hu=>?_,fun hu=>?_,KleinAux.p1c s u f hsu hfz hne hle hsum⟩,
    fun r U V T z hr hz hU hV hT=>?_⟩
  · subst hu;exact ⟨fun ⟨q,_,hmin⟩=>KleinAux.vl3 s q fun t hts htne ht0=>
        hmin t hts htne (Prod.ext (by simp only[Prod.fst_sum,Prod.fst_zero];exact sum_eq_zero fun i hi=>hfz i (hts hi) (by simp)) (by simpa[Prod.snd_sum] using ht0)),
      fun hcard=>let ⟨q,hs',hm'⟩:=KleinAux.ev s hcard
        ⟨q,Prod.ext (by simp only[Prod.fst_sum,Prod.fst_zero];exact sum_eq_zero fun i hi=>hfz i hi (by simp)) (by simpa[Prod.snd_sum] using hs'),
          fun t hts htne ht0=>hm' t hts htne (by simpa[Prod.snd_sum] using ps0 ht0)⟩⟩
  · subst hu;exact KleinAux.p1b u f hs hne hle hsum
  · set W:=5*r - 4+3*(r % 2)
    constructor
    · intro hf;refine ⟨?_,?_,?_⟩
      · let k:=3+(3*r).toNat;let f:Fin k→ℤ:=fun i=>if i.val<3 then -r else 1
        have h1:=KleinAux.cfl k 3 (by omega)
        have h2:(univ.filter fun i:Fin k=>¬ i.val<3).card=(3*r).toNat:=by
          have:=card_filter_add_card_filter_not (s:=(univ:Finset (Fin k))) (fun i:Fin k=>i.val<3)
          simp only[Finset.card_univ,Fintype.card_fin,h1] at this;omega
        have hsf:∑ i:Fin k,f i=0:=by
          rw[←sum_filter_add_sum_filter_not univ (fun i:Fin k=>i.val<3),
              sum_congr rfl (g:=fun _=>-r) (fun i hi=>ite_eq_left (fm hi).2),
              sum_congr rfl (g:=fun _=>(1:ℤ)) (fun i hi=>ite_eq_right (fm hi).2)]
          rw[sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,h1,h2]
          have:((3*r).toNat:ℤ)=3*r:=Int.toNat_of_nonneg (by omega)
          rw[this];push_cast;ring
        have hg:=(KleinAux.p1b univ f ⟨⟨0,by omega⟩,mem_univ _⟩
          (fun i _=>by simp only[f];split_ifs <;> omega) (fun i _=>by simp only[f];split_ifs <;> omega) hsf).mpr
          (Or.inl (by
            have:(univ.filter fun i:Fin k=>f i<0)=univ.filter fun i:Fin k=>i.val<3:=by
              ext i;simp only[mem_filter,mem_univ,true_and,f];split_ifs <;> omega
            rw[this,h1]))
        have hc:=KleinAux.nc f r U V T z hz (fun i=>by simp only[f];split_ifs <;> omega) hsf hg hf
        have hce:(∑ i:Fin k,if 0<f i then U+T*f i else V)=U*(3*r)+V*3+T*(3*r):=by
          rw[←sum_filter_add_sum_filter_not univ (fun i:Fin k=>i.val<3)]
          have s1:∑ i∈univ.filter (fun i:Fin k=>i.val<3),(if 0<f i then U+T*f i else V)=V*3:=by
            calc _=∑ _i∈univ.filter (fun i:Fin k=>i.val<3),V:=
                  sum_congr rfl fun i hi=>by
                    have hf1:f i=-r:=ite_eq_left (fm hi).2
                    rw[hf1,ite_eq_right (by omega:¬ 0 < -r)]
              _=V*3:=by rw[sum_const,h1,nsmul_eq_mul];push_cast;ring
          have s2:∑ i∈univ.filter (fun i:Fin k=>¬ i.val<3),(if 0<f i then U+T*f i else V)=(U+T)*(3*r):=by
            calc _=∑ _i∈univ.filter (fun i:Fin k=>¬ i.val<3),(U+T):=
                  sum_congr rfl fun i hi=>by
                    have hf1:f i=1:=ite_eq_right (fm hi).2
                    rw[hf1,ite_eq_left (by omega:0<(1:ℤ)),mul_one]
              _=(U+T)*(3*r):=by
                  rw[sum_const,h2,nsmul_eq_mul,Int.toNat_of_nonneg (by omega)];ring
          rw[s1,s2];ring
        omega
      · let ao:=r - 1+r % 2;let ae:=r - r % 2;let m:=(W / 2).toNat;let k:=5+m
        let f:Fin k→ℤ:=fun i=>if i.val<4 then -ao else if i.val=4 then -ae else 2;have hc4:=KleinAux.cfl k 4 (by omega);have hc5:=KleinAux.cfl k 5 (by omega)
        have hcm:(univ.filter fun i:Fin k=>¬ i.val<5).card=m:=by
          have:=card_filter_add_card_filter_not (s:=(univ:Finset (Fin k))) (fun i:Fin k=>i.val<5)
          simp only[Finset.card_univ,Fintype.card_fin,hc5] at this;omega
        have hc4e:(univ.filter fun i:Fin k=>i.val=4)={⟨4,by omega⟩}:=by ext i;simp only[mem_filter,mem_univ,true_and,mem_singleton,Fin.ext_iff]
        have hsf:∑ i:Fin k,f i=0:=by
          rw[←sum_filter_add_sum_filter_not univ (fun i:Fin k=>i.val<5)]
          have h5:∑ i∈univ.filter (fun i:Fin k=>i.val<5),f i=-W:=by
            rw[←sum_filter_add_sum_filter_not _ (fun i:Fin k=>i.val<4)]
            have f1:((univ.filter fun i:Fin k=>i.val<5).filter fun i=>i.val<4)=univ.filter fun i:Fin k=>i.val<4:=by ext i;simp only[mem_filter,mem_univ,true_and];omega
            have f2:((univ.filter fun i:Fin k=>i.val<5).filter fun i=>¬ i.val<4)=univ.filter fun i:Fin k=>i.val=4:=by ext i;simp only[mem_filter,mem_univ,true_and];omega
            rw[f1,f2,hc4e,sum_singleton,sum_congr rfl fun i hi=>ite_eq_left (fm hi).2];simp[f,hc4,ao,ae,W];omega
          have hrest:∑ i∈univ.filter (fun i:Fin k=>¬ i.val<5),f i=W:=by
            calc _=∑ _i∈univ.filter (fun i:Fin k=>¬ i.val<5),(2:ℤ):=
                  sum_congr rfl fun i hi=>by
                    have h:=(fm hi).2;simp[f,show ¬ i.val<4 by omega,show i.val≠4 by omega]
              _=W:=by rw[sum_const,hcm,nsmul_eq_mul,Int.toNat_of_nonneg (by omega)];omega
          rw[h5,hrest];ring
        have hn5:(univ.filter fun i:Fin k=>f i<0).card=5:=by
          have:(univ.filter fun i:Fin k=>f i<0)=univ.filter fun i:Fin k=>i.val<5:=by ext i;simp only[mem_filter,mem_univ,true_and,f];split_ifs <;> omega
          rw[this,hc5]
        have hx0:((univ.filter fun i:Fin k=>f i=1).card:ℤ)=0:=by
          have:(univ.filter fun i:Fin k=>f i=1)=∅:=by ext i;simp only[mem_filter,mem_univ,true_and,Finset.notMem_empty,iff_false,f];split_ifs <;> omega
          simp[this]
        have ho4:∑ i∈univ.filter (fun i:Fin k=>f i<0),(-f i) % 2=4:=by
          rw[KleinAux.oec]
          have:(univ.filter fun i:Fin k=>f i<0∧(-f i) % 2=1)=univ.filter fun i:Fin k=>i.val<4:=by ext i;simp only[mem_filter,mem_univ,true_and,f];split_ifs <;> omega
          rw[this,hc4];rfl
        have hg:=(KleinAux.p1b univ f ⟨⟨0,by omega⟩,mem_univ _⟩
          (fun i _=>by simp only[f];split_ifs <;> omega) (fun i _=>by simp only[f];split_ifs <;> omega) hsf).mpr (Or.inr (Or.inr (Or.inr ⟨hn5,hx0,ho4⟩)))
        have hc:=KleinAux.nc f r U V T z hz (fun i=>by simp only[f];split_ifs <;> omega) hsf hg hf
        have hce:(∑ i:Fin k,if 0<f i then U+T*f i else V)=U*(W / 2)+V*5+T*W:=by
          rw[←sum_filter_add_sum_filter_not univ (fun i:Fin k=>i.val<5)]
          have s1:∑ i∈univ.filter (fun i:Fin k=>i.val<5),(if 0<f i then U+T*f i else V)=V*5:=by
            calc _=∑ _i∈univ.filter (fun i:Fin k=>i.val<5),V:=
                  sum_congr rfl fun i hi=>by
                    have h:=(fm hi).2;exact ite_eq_right (by simp only[f];split_ifs <;> omega:¬ 0<f i)
              _=V*5:=by rw[sum_const,hc5,nsmul_eq_mul];push_cast;ring
          have s2:∑ i∈univ.filter (fun i:Fin k=>¬ i.val<5),(if 0<f i then U+T*f i else V)=(U+T*2)*(W / 2):=by
            calc _=∑ _i∈univ.filter (fun i:Fin k=>¬ i.val<5),(U+T*2):=
                  sum_congr rfl fun i hi=>by
                    have h:=(fm hi).2;have hf2:f i=2:=by simp[f,show ¬ i.val<4 by omega,show i.val≠4 by omega]
                    rw[hf2,ite_eq_left (by omega:0<(2:ℤ))]
              _=(U+T*2)*(W / 2):=by
                  rw[sum_const,hcm,nsmul_eq_mul,Int.toNat_of_nonneg (by omega)];ring
          have hWe:W=2*(W / 2):=by omega
          rw[s1,s2];rw[show T*W=T*(2*(W / 2)) from congrArg (T*·) hWe];ring
        omega
      · let f:Fin 9→ℤ:=fun i=>if i.val<6 then -1 else 2
        have hg:=(KleinAux.p1b univ f ⟨0,mem_univ _⟩ (fun i _=>by revert i;decide) (fun i _=>by revert i;decide) (by decide)).mpr (Or.inr (Or.inl (by decide)))
        have hc:=KleinAux.nc f r U V T z hz (fun i=>by simp only[f];split_ifs <;> omega) (by decide) hg hf
        have hce:(∑ i:Fin 9,if 0<f i then U+T*f i else V)=U*3+V*6+T*6:=by
          rw[Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one];simp[f];ring
        omega
    · rintro ⟨h1,h2,h3⟩ ι s p g hb hs x hx0 hxl
      refine KleinAux.ffm s p g z hz (fun t hts htne htsum htmin=>?_) hs x hx0 hxl;have htf:∑ i∈t,(p i).1=0:=by simpa[Prod.fst_sum] using pf0 htsum
      have hch:=(KleinAux.p1b t (fun i=>(p i).1) htne (fun i hi=>(hb i (hts hi)).1) (fun i hi=>(hb i (hts hi)).2.2.1) htf).mp ⟨fun i=>(p i).2,htsum,htmin⟩;exact (sum_le_sum fun i hi=>(hb i (hts hi)).2.2.2).trans
        (KleinAux.cb t (fun i=>(p i).1) (fun i=>(p i).2) r U V T z hr hU hV hT h1 h2 h3
          (fun i hi=>⟨(hb i (hts hi)).1,(hb i (hts hi)).2.1,(hb i (hts hi)).2.2.1⟩) htsum hch)
