import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D011
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Flow
variable {F:Flow}
namespace Request
def mass (r:Request F):ℝ:= ∑v∈r.places,F.weight v*r.depth v
theorem mass_nonneg [Laws F] (r:Request F):0≤r.mass:=
 Finset.sum_nonneg (fun v h↦mul_nonneg (Laws.weight_nonneg v) (r.ok v h))
def nil (F:Flow):Request F:=⟨∅,0,by simp⟩
@[simp] theorem mass_nil:(nil F).mass=0:=by simp [nil,mass]
end Request
namespace Deck
variable {A B:Type} [AddCommGroup A] [AddCommGroup B]
def charge (r:Request F) (x:Deck F A) (f:A →+B):ℝ:=
 ∑v∈r.places,F.weight v*
  (r.depth v*(x.map f).ent-
   (x.retime (fun _↦0)).rank (some v) (.exact (r.depth v) f))
@[simp] theorem charge_nil (x:Deck F A) (f:A →+B):
 charge (.nil _) x f=0:=by simp [charge,Request.nil]
structure Kernel (x:Deck F A) (f:A →+B) (k:Deck F A):Prop where
 le:k≤x
 zero:(k.map f).ent=0
 size:x.ent≤k.ent+(x.map f).ent
def gap (m:ℕ) (x y:Deck F A):ℝ:=
 2*(x+m•y).ent-x.ent-y.ent
section
variable [Laws F] (x y z:Deck F A) (f:A →+B) (m:ℕ)
theorem charge_mk (r:Request F) (c:F.Ctx) (s) (g:c.Ω→A):
  charge r (mk c s g) f=r.rebate c (f∘g):=by
 simp only [charge,Request.rebate,map_mk,ent_mk,retime_mk,rank_mk,Test.exact_pull]
 rfl
theorem charge_nonneg (r:Request F):0≤charge r x f:=by
 obtain ⟨c,s,g,rfl⟩:=x.exists_mk
 rw [charge_mk]
 exact Finset.sum_nonneg (fun v h↦mul_nonneg (Laws.weight_nonneg v)
  (sub_nonneg.mpr (Laws.aligned _ _ _ (r.ok v h) _)))
@[simp] theorem charge_block (r:Request F) (I:Type) [Fintype I]:
  charge r (x.block I) (rows f I)= Fintype.card I*charge r x f:=by
 rw [charge,charge,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro v _
 rw [map_rows,ent_block,retime_block,rank_block_exact]
 ring
theorem Kernel.block {x k:Deck F A} {f:A →+B} (h:Kernel x f k)
  (I:Type) [Fintype I]:
  Kernel (x.block I) (rows f I) (k.block I) where
 le:=block_mono I h.le
 zero:=by rw [map_rows,ent_block,h.zero,mul_zero]
 size:=by
  rw [ent_block,ent_block,map_rows,ent_block, ←mul_add]
  exact mul_le_mul_of_nonneg_left h.size (by positivity)
theorem zero_entropy_add {x y:Deck F A} (hx:x.ent=0) (hy:y.ent=0):
  (x+y).ent=0:=
 le_antisymm ((ent_add_le ..).trans (by rw [hx,hy,add_zero])) (ent_nonneg _)
theorem zero_entropy_nsmul {x:Deck F A} (hx:x.ent=0):
  (m•x).ent=0:=
 le_antisymm ((ent_nsmul_le ..).trans (by rw [hx,mul_zero])) (ent_nonneg _)
theorem ent_kernel {k:Deck F A} (zero:(k.map f).ent=0):
  k.ent+(x.map f).ent≤(k+x).ent:=by
 simpa [zero] using ent_change k x f
theorem Kernel.estimate {x k:Deck F A} {f:A →+B} (h:Kernel x f k):
  k.ent+(x.map f).ent≤x.ent+x.defect:=by
 rw [defect,add_sub_cancel]
 exact (ent_kernel _ _ h.zero).trans (ent_mono (add_le_add_left h.le _))
@[simp] theorem gap_zero:gap m x 0=x.ent:=by
 simp [gap];ring
theorem gap_mono {m n:ℕ} (l:m≤n):gap m x y≤ gap n x y:=by
 have h:(x+m•y).ent≤(x+n•y).ent:=
  ent_mono (add_le_add_right (nsmul_le_nsmul_left y.nonneg l) x)
 unfold gap;linarith
theorem gap_nonneg {m:ℕ} (pos:0< m):0≤ gap m x y:=by
 refine le_trans ?_ (gap_mono x y (show 1≤ m from pos))
 rw [gap,one_smul]
 linarith [x.ent_le_add y,x.ent_le_add' y]
omit [Laws F] in
theorem gap_le_of_dom {y z:Deck F A} (h:y≤z) (e:z.ent≤y.ent):
  gap m x y≤ gap m x z:=
 sub_le_sub (sub_le_sub_right (mul_le_mul_of_nonneg_left
  (ent_mono (add_le_add_right (nsmul_le_nsmul_right h m) x))
  (by norm_num)) _) e
@[simp] theorem gap_prod (x' y' :Deck F B):
  gap m (x.prod x') (y.prod y')= gap m x y+gap m x' y' :=by
 simp only [gap,nsmul_prod, ←add_prod,ent_prod]
 ring
@[simp] theorem gap_block (I:Type) [Fintype I]:
  gap m (x.block I) (y.block I)= Fintype.card I*gap m x y:=by
 rw [gap,gap, ←block_nsmul, ←block_add,ent_block,ent_block,ent_block]
 ring
theorem gap_map_inj (inj:Function.Injective f):
  gap m (x.map f) (y.map f)= gap m x y:=by
 rw [gap,gap, ←nsmul_map, ←add_map,ent_map_eq _ inj,ent_map_eq _ inj,
  ent_map_eq _ inj]
theorem gap_change:
  gap m z y≤ gap m x y+gap 1 z x.flip:=by
 have h:=ruzsa x.flip z (m•y)
 rw [ent_flip,add_comm x.flip,flip_flip] at h
 rw [gap,gap,gap,one_smul,ent_flip]
 linarith
theorem charge_change {x:Deck F A} (hx:x.Full) {m:ℕ} (hm:0< m)
  (r:Request F):
  charge r x f≤charge r y f+r.mass*gap m x y:=by
 refine le_trans ?_ (add_le_add_right
  (mul_le_mul_of_nonneg_left (gap_mono x y (show 1≤ m from hm)) r.mass_nonneg) _)
 rw [charge,charge,Request.mass,Finset.sum_mul, ←Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro v hv
 have h:=dpi' (some v) (hx.reset 0) (y.startsGE_reset 0)
  (Test.additive_exact (r.depth v) f) (r.ok v hv) (by simp)
 rw [←retime_add,ent_retime,ent_retime] at h
 have g:=mul_le_mul_of_nonneg_left (ent_change y x f) (r.ok v hv)
 rw [add_comm y x] at g
 rw [mul_assoc (F.weight v), ←mul_add]
 refine mul_le_mul_of_nonneg_left ?_ (Laws.weight_nonneg v)
 rw [gap,one_smul]
 linarith only [h,g]
theorem gap_grade {x y k l:Deck F A} {f:A →+B}
  (hx:x.Full) (hk:Kernel x f k) (hl:Kernel y f l):
  gap m k l+gap m (x.map f) (y.map f)≤
   gap (m+m) x y+2*x.defect:=by
 have low:(k+m•l).ent+(x.map f+m•y.map f).ent≤
   ((k+m•l)+(x+m•y)).ent:=by
  rw [←nsmul_map, ←add_map]
  apply ent_kernel
  rw [add_map,nsmul_map]
  exact zero_entropy_add hk.zero (zero_entropy_nsmul m hl.zero)
 have dom:k+m•l≤x+m•y:=
  (add_le_add) hk.le (nsmul_le_nsmul_right hl.le m)
 have high:((x+m•y)+(x+m•y)).ent≤
   (x+(m+m)•y).ent+x.defect:=by
  have p:=hx.ent_dpi x ((m+m)•y) (.id A)
  rw [map_id,add_comm ((m+m)•y)] at p
  exact (by
   rw [add_add_add_comm, ←add_smul,add_right_comm]
   exact p)
 have h:=low.trans ((ent_mono (add_le_add_left dom _)).trans high)
 unfold gap
 linarith only [h,hk.size,hl.size]
end
end Deck
namespace Grade
variable {A B:Type}
private theorem deck_family {I:Type} [Fintype I] [AddCommGroup B]
  (d:F.Desk) (f:F.Sym d→B):
  Deck.mk (.ofFamily (fun _:I↦d)) 0 (fun w i↦f (w i))=
    (Deck.mk (.single d) 0 f).block I:=by
 rw [Deck.block,Deck.pi_mk]
 let e:I≃(Σ _:I,Unit):=
  ⟨fun i↦⟨i,()⟩,Sigma.fst,fun _↦rfl,fun _↦rfl⟩
 exact Deck.reindex _ _ e (.refl _) (fun _↦rfl) (fun _ _↦rfl)
  (fun _↦rfl) (fun _↦rfl)
variable [AddCommGroup A] [AddCommGroup B] [Laws F]
variable (p:Packet F A) (f:A →+B) {r:Request F} {ε:ℝ}
variable (g:Grade p.desk (f∘p.signal) r ε)
def kDeck:Deck F A:=g.k.deck.push p.signal
omit [Laws F] in
theorem k_budget:(kDeck p f g).Budget (F.ht g.k.desk):=
 g.k.budget.push _
theorem k_kernel:Deck.Kernel p.deck f (kDeck p f g) where
 le:=by
  intro _ _ j z
  obtain ⟨c,s,h,rfl⟩:=z.exists_mk
  rw [kDeck,Packet.deck,Packet.deck,Deck.push_mk,Deck.map_mk,Deck.map_mk,
   Deck.add_mk,Deck.add_mk,Deck.ent_mk,Deck.ent_mk]
  exact g.k_dom.2 c (fun a b↦j (p.signal a)+h b)
 zero:=by
  rw [kDeck,Packet.deck,Deck.push_mk,Deck.map_mk,Deck.ent_mk]
  exact g.k_trivial
 size:=by
  rw [kDeck,Deck.ent_push_eq _ p.inj,g.k.ent_deck,p.ent_deck,g.k_entropy,
   Packet.deck,Deck.map_mk,Deck.ent_mk,sub_add_cancel]
theorem y_le:g.y.deck≤(p.deck.map f).block g.I:=by
 rw [Packet.deck,Packet.deck,Deck.map_mk, ←deck_family]
 exact Deck.mk_le g.y_dom _ _
theorem y_ent:g.y.deck.ent=((p.deck.map f).block g.I).ent:=by
 rw [g.y.ent_deck,g.y_entropy,Deck.ent_block,Packet.deck,Deck.map_mk,Deck.ent_mk]
end Grade
namespace Deck
theorem exists_kernel [Good F] {A B:Type} [AddCommGroup A] [AddCommGroup B]
  (x:Deck F A) (f:A →+B):
  ∃k,Kernel x f k:=by
 obtain ⟨p,le,eq, -⟩:=x.pack
 obtain ⟨g⟩:=Good.grade p.desk (f∘p.signal) (.nil F) _ zero_lt_one
 have hk:=g.k_kernel p f
 exact ⟨g.kDeck p f,hk.le.trans le,hk.zero,
  eq.ge.trans (hk.size.trans (add_le_add_right (ent_mono (map_mono f le)) _))⟩
end Deck
end OAI.NumberTheory.RankCircuits.Flow
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Flow.Deck
variable {F:Flow}
inductive Quote (m:ℕ):{A:Type}→ [AddCommGroup A]→Deck F A→ℝ→ℝ→Prop
 | basic {A} [AddCommGroup A] {x y:Deck F A} {h d:ℝ}
  (budget:y.Budget h) (gap_le:gap m x y≤d):
  Quote m x h d
 | divide {A} [AddCommGroup A] {x:Deck F A} {h d:ℝ}
  (I:Type) [Fintype I] [Nonempty I]
  (many:Quote m (x.block I) (Fintype.card I*h) (Fintype.card I*d)):
  Quote m x h d
variable {A B:Type} [AddCommGroup A] [AddCommGroup B]
def b (m:ℕ) (S:ℝ) (x:Deck F A):ℝ:=
 sInf {v | ∃h d,Quote m x h d∧v=h+S*d}
section
variable [Laws F] {m:ℕ} {x:Deck F A} {h d:ℝ}
private theorem card_pos (I:Type) [Fintype I] [Nonempty I]:
 0<(Fintype.card I:ℝ):=by exact_mod_cast Fintype.card_pos
theorem Quote.nonneg (hm:0< m) (q:Quote m x h d):0≤h∧0≤d:=by
 induction q with
 | basic p l=>exact ⟨p.nonneg,(gap_nonneg _ _ hm).trans l⟩
 | divide I _ ih=>
  exact ⟨nonneg_of_mul_nonneg_right ih.1 (card_pos I),
   nonneg_of_mul_nonneg_right ih.2 (card_pos I)⟩
theorem Quote.map (q:Quote m x h d) (f:A →+B) (inj:Function.Injective f):
  Quote m (x.map f) h d:=by
 induction q generalizing B with
 | basic p l=>exact .basic (p.map f) ((gap_map_inj _ _ _ _ inj).le.trans l)
 | divide I _ ih=>
  apply Quote.divide I
  rw [←map_rows]
  exact ih _ (rows_injective inj I)
theorem Quote.block (q:Quote m x h d) (I:Type) [Fintype I]:
  Quote m (x.block I) (Fintype.card I*h) (Fintype.card I*d):=by
 induction q with
 | basic p l=>
  exact .basic (p.block I) (by rw [gap_block];gcongr)
 | @divide _ _ z _ _ J _ _ _ ih=>
  obtain ⟨f,inj,e⟩:=block_transpose I z J
  have r:=ih.map f inj
  apply Quote.divide J
  rw [←e]
  simpa only [mul_left_comm] using r
private theorem Quote.basic_prod {y:Deck F B} {h' d'} (q:Quote m y h' d')
  {w:Deck F A} (p:w.Budget h) (l:gap m x w≤d):
  Quote m (x.prod y) (h+h') (d+d'):=by
 induction q generalizing A h d with
 | basic b g=>
  exact .basic (p.prod b) (by rw [gap_prod];exact add_le_add l g)
 | @divide _ _ z _ _ I _ _ _ ih=>
  obtain ⟨f,inj,e⟩:=block_prod_map I x z
  apply Quote.divide I
  rw [←e,mul_add,mul_add]
  exact (ih (p.block I) (by rw [gap_block];gcongr)).map f inj
theorem Quote.prod (p:Quote m x h d) {y:Deck F B} {h' d'} (q:Quote m y h' d'):
  Quote m (x.prod y) (h+h') (d+d'):=by
 induction p generalizing B h' d' with
 | basic b g=>exact q.basic_prod b g
 | @divide _ _ z _ _ I _ _ _ ih=>
  obtain ⟨f,inj,e⟩:=block_prod_map I z y
  apply Quote.divide I
  rw [←e,mul_add,mul_add]
  exact (ih (q.block I)).map f inj
theorem Quote.change (q:Quote m x h d) (z:Deck F A):
  Quote m z h (d+gap 1 z x.flip):=by
 induction q with
 | basic b g=>exact .basic b ((gap_change ..).trans (add_le_add_left g _))
 | divide I _ ih=>
  apply Quote.divide I
  rw [mul_add, ←gap_block,block_flip]
  exact ih _
omit [Laws F] in
theorem le_b {S c:ℝ} (hc: ∀h d,Quote m x h d→c≤h+S*d):
   c≤b m S x:=by
 refine le_csInf ?_ ?_
 · exact ⟨_,0,_, .basic budget_zero le_rfl,rfl⟩
 · rintro _ ⟨h',d',q,rfl⟩
   exact hc h' d' q
variable {S:ℝ}
theorem Quote.bound (q:Quote m x h d) (hm:0< m) (hs:0≤ S):
  b m S x≤h+S*d:=by
 refine csInf_le ⟨0, ?_⟩ ⟨h,d,q,rfl⟩
 rintro _ ⟨_,_,p,rfl⟩
 exact add_nonneg (p.nonneg hm).1 (mul_nonneg hs (p.nonneg hm).2)
theorem b_nonneg (hm:0< m) (hs:0≤ S) (x:Deck F A):0≤b m S x:=
 le_b fun _ _ p↦add_nonneg (p.nonneg hm).1 (mul_nonneg hs (p.nonneg hm).2)
theorem b_le_budget (hm:0< m) (hs:0≤ S) (x:Deck F A)
  {y:Deck F A} (p:y.Budget h):
  b m S x≤h+S*gap m x y:=
 (Quote.basic p le_rfl).bound hm hs
theorem b_le (hm:0< m) (hs:0≤ S) (x:Deck F A):b m S x≤ S*x.ent:=by
 simpa using b_le_budget hm hs x budget_zero
theorem b_map_le (hm:0< m) (hs:0≤ S) (x:Deck F A)
  {f:A →+B} (inj:Function.Injective f):
  b m S (x.map f)≤b m S x:=
 le_b fun _ _ p↦(p.map f inj).bound hm hs
theorem b_mono (hm:0< m) (hs:0≤ S) {T} (l:S≤T) (x:Deck F A):
  b m S x≤b m T x:=
 le_b fun _ _ p↦(p.bound hm hs).trans (by gcongr;exact (p.nonneg hm).2)
theorem b_concave (hm:0< m) (hs:0≤ S) {T a a'} (ht:0≤T)
  (ha:0≤a) (ha' :0≤a') (e:a+a'=1) (x:Deck F A):
  a*b m S x+a'*b m T x≤b m (a*S+a'*T) x:=by
 refine le_b fun h d q↦ ?_
 calc
  _≤a*(h+S*d)+a'*(h+T*d):=by
   gcongr
   · exact q.bound hm hs
   · exact q.bound hm ht
  _=_:=by rw [show a'=1-a by linarith];ring
theorem b_change (hm:0< m) (hs:0≤ S) (x z:Deck F A):
  b m S z≤b m S x+S*gap 1 z x.flip:=by
 rw [←sub_le_iff_le_add]
 exact le_b fun _ _ p↦by linarith only [(p.change z).bound hm hs]
theorem b_prod_le (hm:0< m) (hs:0≤ S) (x:Deck F A) (y:Deck F B):
  b m S (x.prod y)≤b m S x+b m S y:=by
 rw [←sub_le_iff_le_add]
 refine le_b fun _ _ p↦ ?_
 rw [sub_le_comm]
 exact le_b fun _ _ q↦by linarith only [(p.prod q).bound hm hs]
theorem b_block (hm:0< m) (hs:0≤ S) (x:Deck F A)
   (I:Type) [Fintype I] [Nonempty I]:
   b m S (x.block I)= Fintype.card I*b m S x:=by
 have pos:=card_pos I
 apply le_antisymm
 · rw [←div_le_iff₀' pos]
   refine le_b fun _ _ p↦ ?_
   rw [div_le_iff₀' pos]
   exact ((p.block I).bound hm hs).trans (by ring_nf;exact le_rfl)
 · refine le_b fun h d q↦ ?_
   have p:Quote m x (h/Fintype.card I) (d/Fintype.card I):=
    .divide I (by simpa [mul_div_cancel₀ _ pos.ne'] using q)
   rw [←le_div_iff₀' pos,add_div,mul_div_assoc]
   exact p.bound hm hs
end
section
variable [Good F] {m:ℕ} {S:ℝ}
private theorem image_bound (hm:0< m) (hs:0≤ S) (z:Deck F B)
  (p:Packet F A) (f:A →+B) {r:Request F} {ε}
  (g:Grade p.desk (f∘p.signal) r ε):
  b m S z≤
   F.ht g.y.desk/Fintype.card g.I+S*gap m z (p.deck.map f):=by
 have gb:gap m (z.block g.I) g.y.deck≤ Fintype.card g.I*gap m z (p.deck.map f):=by
  rw [←gap_block]
  exact gap_le_of_dom _ _ (g.y_le p f) (g.y_ent p f).ge
 have pos:=card_pos g.I
 apply le_of_mul_le_mul_left _ pos
 rw [←b_block hm hs,mul_add,mul_div_cancel₀ _ pos.ne',mul_left_comm _ S]
 exact (b_le_budget hm hs _ g.y.budget).trans
  (add_le_add_right (mul_le_mul_of_nonneg_left gb hs) _)
private theorem packet_bound (hm:0< m) (hs:0≤ S)
  (r:Request F) (f:A →+B) (x:Deck F A)
  (hx:x.Full) {k} (hk:Kernel x f k) (p:Packet F A):
  b m S k+b m S (x.map f)+charge r x f-2*S*x.defect≤
   F.ht p.desk+(S+r.mass)*gap (m+m) x p.deck:=by
 apply le_of_forall_pos_le_add
 intro ε pos
 obtain ⟨g⟩:=Good.grade p.desk (f∘p.signal) r ε pos
 have im:=image_bound hm hs (x.map f) p f g
 have ker:=b_le_budget hm hs k (g.k_budget p f)
 have grade:=mul_le_mul_of_nonneg_left
  (gap_grade m hx hk (g.k_kernel p f)) hs
 have cost:=charge_change p.deck f hx (add_pos hm hm) r
 rw [show charge r p.deck f=r.rebate (.single p.desk) (f∘p.signal) from
  charge_mk ..] at cost
 linarith only [im,ker,grade,cost,g.budget]
theorem b_grade (hm:0< m) (hs:0≤ S)
  (r:Request F) (f:A →+B) (x:Deck F A) (hx:x.Full)
  {k} (hk:Kernel x f k):
  b m S k+b m S (x.map f)+charge r x f≤
    b (m+m) (S+r.mass) x+2*S*x.defect:=by
 rw [←sub_le_iff_le_add]
 apply le_b
 intro h d q
 induction q generalizing B with
 | basic budget l=>
  obtain ⟨p,lo,eq, -,hp⟩:=budget.pack
  exact (packet_bound hm hs r f _ hx hk p).trans
    (add_le_add hp (mul_le_mul_of_nonneg_left
     ((gap_le_of_dom _ _ lo eq.ge).trans l) (add_nonneg hs r.mass_nonneg)))
 | divide I _ ih=>
  have ind:=ih (rows f I) (hx.block I) (hk.block I)
  rw [map_rows,b_block hm hs,b_block hm hs,charge_block,defect_block] at ind
  apply le_of_mul_le_mul_left _ (card_pos I)
  linarith only [ind]
end
end OAI.NumberTheory.RankCircuits.Flow.Deck
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField
variable {S:Scene} {ι:Type} [Fintype ι]
variable {α:Type} {p:Nat.Primes}
def HazeAt (a:Chart S ι) (K:Sector ι) (w:World S p α) (x:α→ℤ):Prop:=
 ∀(U:Set (Space ι)),IsCell U→HBd U→
  (∀q∈closure U,mom ι q∉K.cone)→
   w.proj (frame a) U (fun y=>x y)=0
def Haze (a:Chart S ι) (K:Sector ι) {F:Type} [Field F] [NumberField F]
  {P:Setup F S} (d:Desk P α) (x:α→ℤ):Prop:=
 ∀v,HazeAt a K (d.world v) x
end OAI.NumberTheory.EllipticRank.ANG
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Sheet
variable {S:Scene} {K:Type} [Field K] [NumberField K] {B:Config.Costs S K}
variable {p:Nat.Primes} {v:FinEmb K p}
structure Bank (A:Arena B v):Prop where
 earn
  {C:Frame S} {F:Fleet} {I G:Type} [Fintype I]
  {J:Stencil C F G} {L:Desk C I G} (good:J.Good) (fit:J.Fits L)
  {α:Type} [Finite α] [Nonempty α] {c:Config S K α} {ts} (g:Valid c ts)
  {f:I→α→Cp p} (held: ∀i,c.Holds (S.core 0) (f i))
  (unit: ∀i k, ‖f i k‖ ≤1):
  A.cost c (ts+Full L f)+J.credit≤A.cost c (ts+Ask J L f)+L.cap
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Set Filter Topology
variable {S:Scene} {p:Nat.Primes} {α:Type}
namespace Hoist
def Long (N:Word S (Cp p) α→ℝ) (t:ℝ):=
 ∀(F:Frame S) (U) (u:IsCell U), ∀a:ℝ,a<0→(∀q∈U,q.fst≤a)→
 ∀f,(∀i, ‖f i‖ ≤1)→
  N ((Word.leaf f).cut F U u)≤Real.exp (t*a)
lemma easy {ι:Type} {l:Filter ι} [l.NeBot] {t:ι→ℝ}
  {N:ι→Word S (Cp p) α→ℝ} {w:World S p α}
  (up:Tendsto t l atTop)
  (lim:Tendsto N l (𝓝 w.N))
  (long: ∀ᶠ i in l,Long (N i) (t i)):
  w.Forward:=by
 rintro F U u ⟨a,ha,low⟩ f
 refine (w.proj_eq_zero_iff F u f).mpr (fun j=> ?_)
 have pos:=Model.scale_pos p j
 have neg:=mul_neg_of_pos_of_neg pos ha
 refine le_antisymm (le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp lim _)
  (Real.tendsto_exp_atBot.comp (up.atTop_mul_const_of_neg neg)) ?_) (norm_nonneg _)
 refine long.mono (fun i h=>h F _ _ _ neg ?_ _ (fun _=>W.norm_ghost_le ..))
 rintro _ ⟨q,hq,rfl⟩
 exact mul_le_mul_of_nonneg_left (low q hq).le pos.le
variable {K β:Type} [Field K] [NumberField K] [Finite β] [Nonempty β]
variable {H:Config.Costs S K} {v:FinEmb K p}
lemma long_wall (R:Arena H v)
   {c:Config S K β} {ts} (ok:Valid c ts)
   {z:β→α} (held:c.Holds (S.core 0) z)
   {t} (pos:0≤ t) (wall:c.Holds (S.core (-t)) z):
   Long (R.N c ts 0∘Word.map z) t:=by
 intro F U u a _ low f unit
 rw [←neg_neg (t*a)]
 refine R.wall ok 0 F (-t•F.H) _ (held.comp f) ?_ (fun _=>unit _) u _ ?_
 · simp [Frame.site,Frame.H,-neg_smul]
   exact wall.comp f
 · intro q hq
   rw [real_inner_smul_left,F.inner_H,neg_mul,neg_le_neg_iff]
   exact mul_le_mul_of_nonneg_left (low q hq) pos
end Hoist
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Wind Set
variable {ι:Type} [Fintype ι] {A:Problem ι}
open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise
variable {S:Scene} {a:Chart S ι} {T:Tint}
namespace Laser
def ray (i:T.Bin) (w:ℝ) (χ:Face ι) (p:Space ι):=
 2*T.c i*χ (mom ι p)-(T.c i)^2*w
def score {γ:Type} (i:T.Bin) (w:ℝ) (χ:Face ι) (X:Spot ι γ)
  (p:Space ι):Tone:=
 (ray i w χ p,X.s (u i p),X.t (u i p))
lemma score_cont {γ:Type} {X:Spot ι γ} (i:T.Bin) (w:ℝ) (χ:Face ι) (h:X.Good):
  Continuous (score i w χ X):=by
 exact (show Continuous (ray i w χ) by unfold ray;fun_prop).prodMk
  ((h.cs.comp (continuous_u i)).prodMk (h.ct.comp (continuous_u i)))
variable {i j k:T.Bin} {p q:Space ι} {χ:Face ι}
lemma ray_add (i:T.Bin) (χ:Face ι) (p q):
  ray i T.w χ p+ray i 1 χ q=ray i (T.w+1) χ (p+q):=by
 simp [ray]
 ring
lemma ray_select (g:T.Good) {w:ℝ} (hw:0<w)
  (hx: |χ (u i p)-w| ≤w*T.h/2) (ne:i≠k):
  ray k w χ p<ray i w χ p:=by
 let x:=χ (mom ι p)/w
 have repr (j:T.Bin):ray j w χ p= tangent (T.c j) x*w:=by
  unfold ray tangent x
  field_simp
 rw [repr,repr]
 refine mul_lt_mul_of_pos_right (tangent_lt ?_) hw
 refine lt_of_le_of_lt ?_ (g.gap ne)
 have e: |χ (u i p)/w-1| ≤T.h/2:=by
  rw [div_sub_one hw.ne',abs_div,abs_of_pos hw]
  exact (div_le_iff₀ hw).mpr (hx.trans_eq (by ring))
 have xt:x-T.c i=T.c i*(χ (u i p)/w-1):=by
  unfold x
  conv_lhs=>rw [←c_u i p,map_smul,smul_eq_mul]
  ring
 rw [xt,abs_mul,abs_of_pos (T.c_pos i)]
 calc
  _≤2*(T.c i*(T.h/2)):=by have:=T.c_pos i;gcongr
  _≤_:=by linarith only [mul_nonneg (mul_nonneg (T.c_pos i).le g.q_pos.le) g.h_pos.le]
variable {G:Grouping A} {X:Spot ι G.X} {Y:Spot ι G.Y}
variable {Z:Spot ι G.Z} {a₁ a₂:ℝ}
lemma trace (g:T.Good)
  (gx:Facet.GoodX G T χ a₁ X) (gy:Facet.GoodY G T χ a₂ Y)
  (gz:Facet.GoodZ G T Z)
  (hx:u i p∈X.D) (hy:u j q∈Y.D) (hz:u k (p+q)∈Z.D)
  (h:ray i T.w χ p+ray j 1 χ q≤ray k (T.w+1) χ (p+q)):
  i=k∧j=k:=by
 rw [←ray_add] at h
 have y (ne:j≠k):=ray_select g zero_lt_one
  (by simpa using gy.aim _ hy: |χ (u j q)-1| ≤1*T.h/2) ne
 have y' :ray k 1 χ q≤ray j 1 χ q:=by
  by_cases e:j=k
  · exact le_of_eq (by rw [e])
  · exact (y e).le
 have x:i=k:=by
  rcases g.w_nonneg.eq_or_lt with w | w
  · exact g.rigid (gx.rig w.symm _ hx) (gy.shell _ hy) (gz.rig w.symm _ hz)
     (by rw [fst_u,fst_u,fst_u];rfl) w.symm
  · by_contra ne
    exact h.not_gt (add_lt_add_of_lt_of_le (ray_select g w (gx.aim w _ hx) ne) y')
 refine ⟨x,?_⟩
 rw [x,add_le_add_iff_left] at h
 by_contra ne
 exact h.not_gt (y ne)
end Laser
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Set
variable {S:Scene} {F:Frame S}
variable {K α:Type} [Field K] [NumberField K] {p:Nat.Primes} {v:FinEmb K p}
variable {H:Config.Costs S K}
variable [Finite α] [Nonempty α]
def Accepts (R:Arena H v) (c:Config S K α) (ts)
  {M:Model.{1} S (Cp p)} (x:M.Symbol α):=
 ∀(w:Word S (Cp p) α),w.All (c.Holds (S.core 0))→
  ‖x.eval w‖ =R.N c ts 0 w
lemma receiver (R:Arena H v) {c:Config S K α} {ts:Multiset (ATest S (Cp p) α)} (hc:Valid c ts):
  ∃M, ∃x:Model.Symbol M α,Accepts R c ts x:=by
 let s (a b:α):= ∀r∈c.records,r.site= S.core 0→ r.eqv.r a b
 let t:Setoid α:=⟨s,fun _ r _ _=>r.eqv.refl' _,
  fun h r m e=>r.eqv.symm' (h r m e),
  fun h k r m e=>r.eqv.trans' (h r m e) (k r m e)⟩
 let f (a:α):=(Quotient.mk t a).out
 have held:c.Holds (S.core 0) f:=
  fun _ _ h=>congrArg Quotient.out (Quotient.sound (s:=t) h)
 obtain ⟨M,x,e⟩:=R.model hc held
 refine ⟨M,x,fun w h=> ?_⟩
 rw [e,Function.comp_apply]
 congr 1
 induction w with
 | leaf z=>
  simp only [Word.map,Word.leaf.injEq]
  exact funext fun a=>h (Quotient.exact (Quotient.out_eq (Quotient.mk t a)))
 | add _ _ i j=>simp [Word.map,i h.1,j h.2]
 | mul _ _ i j=>simp [Word.map,i h.1,j h.2]
 | cut _ _ _ _ i=>simp [Word.map,i h]
variable {M:Model.{1} S (Cp p)} {x:M.Symbol α} {d:ℝ}
lemma High.project {y:M.A} (h:High d y) {U:Set F.M} (u:IsCell U):
 High d (M.act.e F U y):=(M.contraction F u y).trans h
omit [Finite α] [Nonempty α] in
lemma High.value (x:M.Symbol α) {z:α→Cp p} (h: ∀i,High d (z i)):
 High d (x.val z):=x.bound _ (Real.exp_pos _).le h
variable {R:Arena H v} {c:Config S K α} {ts:Multiset (ATest S (Cp p) α)}
lemma Accepts.cut (h:Accepts R c ts x) {w} (hw:Word.All (c.Holds (S.core 0)) w)
  {U:Set F.M} (u:IsCell U):
  (R.N c ts 0 (w.cut F U u)≤Real.exp (-d))↔High d (M.act.e F U (x.eval w)):=by
 rw [←h (w.cut F U u) hw];rfl
open scoped RealInnerProductSpace
lemma Accepts.wall (h:Accepts R c ts x) (hc:Valid c ts)
  {z:α→Cp p} (unit: ∀i, ‖z i‖ ≤1)
  (held:c.Holds (S.core 0) z) (a:F.M) (held' :c.Holds (F.site a) z)
  {U:Set F.M} (u:IsCell U) (b: ∀t∈U,d≤ ⟪a,t⟫):
  High d (M.act.e F U (x.val z)):=
 (h.cut (w:= .leaf z) held u).mp (R.wall hc 0 F a z held (by simpa) unit u d b)
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace
variable {S:Scene} {C:Frame S} {U V W:Set C.M}
variable {F:Fleet} {G I:Type} [Fintype I]
variable {J:Stencil C F G} {L:Desk C I G}
structure Lens (J:Stencil C F G) where
 x:(s:F.Slot)→Glass (J.D s)
 z:(j:F.Entry)→Glass (J.Z j)
namespace Lens
variable (N:Lens J)
abbrev Fine:=(s:F.Slot)×(N.x s).I
abbrev Zoom:=(j:F.Entry)×(N.z j).I
abbrev span (f:N.Fine):=(N.x f.1).cell f.2
abbrev pan (z:N.Zoom):=(N.z z.1).cell z.2
def Hits (z:N.Zoom) (s t:N.Fine):=
 ¬Disjoint (N.span s+N.span t) (N.pan z)
structure Route (L:Desk C I G) where
 index:N.Fine→I
 tag (s):J.tag s.1=L.tag (index s)
 room (s):N.span s⊆L.U (index s)
structure Focus (d δ:ℝ) where
 a:N.Fine→ℝ
 b:N.Zoom→ℝ
 lo (s):d≤a s
 equal: ∀z s t,N.Hits z s t→Fleet.kept z.1 s.1 t.1→
  |a s+a t-b z| ≤ δ
 high: ∀z s t,N.Hits z s t→J.has z.1 s.1 t.1→ ¬Fleet.kept z.1 s.1 t.1→
  b z+d- δ≤a s+a t
omit [Fintype I] in
lemma refine_score (good:J.Good) (fit:J.Fits L) {δ:ℝ} (dp:0< δ):
   ∃N:Lens J,Nonempty (N.Route L)∧Nonempty (N.Focus L.d δ):=by
 obtain ⟨S⟩:=good.scores
 let a s p:=L.d*S.a s p
 let b j p:=L.d*S.b j p
 choose x small cover using fun s=>Glass.focus (J.slot s) (good.compact_slot s)
   (s:=a s) (continuousOn_const.mul (S.cont_slot s)) (show 0< δ/3 by positivity)
   (fun i:{i:I // J.tag s=L.tag i}=>(L.win i.1).cell.isOpen) (fun p hp=>
    mem_iUnion.mpr (let ⟨i,h,e⟩:=fit.cover s p hp;⟨⟨i,h⟩,e⟩))
 choose z fine _ using fun j=>Glass.focus (J.out j) (good.compact_out j)
   (s:=b j) (continuousOn_const.mul (S.cont_out j)) (show 0< δ/3 by positivity)
   (fun _:Unit=>isOpen_univ) (fun _ _=>mem_iUnion.mpr ⟨(),trivial⟩)
 let N:Lens J:=⟨x,z⟩
 choose idx room using cover
 refine ⟨N,⟨⟨fun s=>(idx s.1 s.2).1,fun s=>(idx s.1 s.2).2,fun s=>room s.1 s.2⟩⟩,?_⟩
 let m (s:N.Fine):=a s.1 ((x s.1).pt s.2)
 let n (j:N.Zoom):=b j.1 ((z j.1).pt j.2)
 obtain ⟨B,hB⟩:=(finite_range m).bddBelow
 have hit (j:N.Zoom) (s t:N.Fine) (h:N.Hits j s t):
    ∃p∈J.D s.1, ∃r∈J.D t.1,p+r∈J.Z j.1∧
     |a s.1 p-m s| ≤ δ/3∧ |a t.1 r-m t| ≤ δ/3∧
     |b j.1 (p+r)-n j| ≤ δ/3:=by
   obtain ⟨_,⟨_,hp,_,hr,rfl⟩,hz⟩:=not_disjoint_iff.mp h
   exact ⟨_,(x s.1).sub s.2 hp,_,(x t.1).sub t.2 hr,
    (z j.1).sub j.2 hz,small _ _ _ hp,small _ _ _ hr,fine _ _ _ hz⟩
 refine ⟨⟨fun s=>m s+(L.d-B),fun j=>n j+2*(L.d-B),
   fun s=>by linarith only [show B≤ m s from hB ⟨s,rfl⟩],?_,?_⟩⟩
 · intro j s t h kept
   obtain ⟨p,hp,r,hr,-,ea,eb,ec⟩:=hit j s t h
   have:a s.1 p+a t.1 r=b j.1 (p+r):=by
    unfold a b
    rw [←mul_add,S.agree _ _ _ kept _ hp _ hr]
   rw [abs_le];constructor<;>linarith only [this,(abs_le.mp ea).1,(abs_le.mp ea).2,(abs_le.mp eb).1,(abs_le.mp eb).2,(abs_le.mp ec).1,(abs_le.mp ec).2]
 · intro j s t h has off
   obtain ⟨p,hp,r,hr,hz,ea,eb,ec⟩:=hit j s t h
   have:b j.1 (p+r)+L.d≤a s.1 p+a t.1 r:=by
    simpa [a,b,mul_add] using mul_le_mul_of_nonneg_left
     (S.gap _ _ _ has off _ hp _ hr hz) fit.pos.le
   linarith only [this,(abs_le.mp ea).1,(abs_le.mp ea).2,(abs_le.mp eb).1,(abs_le.mp eb).2,(abs_le.mp ec).1,(abs_le.mp ec).2]
end Lens
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise
variable {S:Scene} {F:Frame S} {U V W G H:Set F.M}
variable {K A:Type*} [CommRing K] [CommRing A] [Algebra K A]
variable (p:Action S K A)
variable (u:IsCell U) (v:IsCell V) (w:IsCell W)
variable {a:ℝ} (ha:0<a) (high:W⊆ F.above a)
variable (ux:U⊆ F.above (-(a/4))) (vy:V⊆ F.above (-(a/4)))
include u v w ha high ux vy
lemma local_left (g:IsCell G) (hit: ∀r∈U, ∀s∈V,r+s∈W→ r∈ G)
  (x y:A):
  (p.e F) W ((p.e F) U x*(p.e F) V y)=(p.e F) W ((p.e F) (G∩U) x*(p.e F) V y):=by
 induction g with
 | univ=>rw [univ_inter]
 | empty=>
  rw [empty_inter,p.empty,zero_mul,map_zero]
  refine mul_miss_above p u v w (disjoint_left.mpr ?_) ha high ux vy
   (p.idempotent F u x) (p.idempotent F v y)
  rintro _ ⟨r,hr,s,hs,rfl⟩ hrs
  exact hit r hr s hs hrs
 | @cut G g z b hz ok ih=>
  have k:IsCut (G∩U) z b:=⟨g.inter u,hz,fun h=>ok h.1⟩
  rw [ih (fun r hr s hs h=>(hit r hr s hs h).1),←p.cut F k,add_mul,map_add,
   inter_right_comm G (half z b) U,add_eq_left]
  refine mul_miss_above p k.flip.left v w (disjoint_left.mpr ?_) ha high
   (fun _ h=>ux h.1.2) vy (p.idempotent F k.flip.left x) (p.idempotent F v y)
  rintro _ ⟨r,⟨⟨_,hr⟩,opp⟩,s,hs,rfl⟩ hrs
  rw [mem_half,inner_neg_left,neg_lt_neg_iff] at opp
  exact lt_asymm opp (hit r hr s hs hrs).2
lemma local_pair (g:IsCell G) (h:IsCell H)
  (hit: ∀r∈U, ∀s∈V,r+s∈W→ r∈ G∧s∈H)
  (x y:A):
  (p.e F) W ((p.e F) U x*(p.e F) V y)=(p.e F) W ((p.e F) (G∩U) x*(p.e F) (H∩V) y):=by
 rw [local_left p u v w ha high ux vy g (fun r hr s hs k=>(hit r hr s hs k).1),
  mul_comm,local_left p v (g.inter u) w ha high vy (inter_subset_right.trans ux) h
   (fun s hs r hr k=>(hit r hr.2 s hs (add_comm s r ▸ k)).2),mul_comm]
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Wind
open MeasureTheory Set ProbabilityTheory OAI.NumberTheory.RankCircuits.Momentum
open scoped ENNReal
variable {ι:Type} [Fintype ι]
private theorem vertical:
   ∫⁻ r in Ioi (1:ℝ),ENNReal.ofReal ((r^2)⁻¹)=1:=by
 have e:(fun r:ℝ=>(r^2)⁻¹)= fun r=>r^(-2:ℝ):=by
   ext x
   rw [show (-2:ℝ)=((-2:ℤ):ℝ) by norm_num,Real.rpow_intCast]
   rw [zpow_neg,zpow_ofNat]
 rw [←ofReal_integral_eq_lintegral_ofReal _ (.of_forall fun _=>by positivity),
   e,integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
 · norm_num
 · rw [e]
   exact integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
theorem tail_one {g:Slope ι→ℝ≥0∞} (hg:Measurable g):
  ∫⁻ p,(if 1< mom ι p none then g (slope (mom ι p)) else 0) ∂Λ (Space ι)=
   ∫⁻ x,g x ∂angular ι:=by
 have t:=lambda_mul (f:=(Ioi 1).indicator fun _=>1) (measurable_const.indicator measurableSet_Ioi)
  (fun r hr=>indicator_of_notMem (show r∉ Ioi 1 from not_lt.mpr (hr.trans zero_le_one)) _)
  hg
 have e:(∫⁻ r:ℝ,if 1<r then ENNReal.ofReal (r^2)⁻¹ else 0)=1:=by
  simpa [←lintegral_indicator measurableSet_Ioi,indicator] using vertical
 simp [indicator,e] at t
 refine (lintegral_congr fun p=> ?_).trans t
 by_cases hp:1< p.fst<;> simp [hp]
instance:IsProbabilityMeasure (angular ι) where
 measure_univ:=by
  let v:=dual ι (coord none)
  have u: ‖v‖ =1:=by
   rw [←sq_eq_sq₀ (norm_nonneg _) zero_le_one,WithLp.prod_norm_sq_eq_of_L2]
   simp [v,OAI.NumberTheory.RankCircuits.Scene.up]
  have h: ∀p,inner ℝ v p= mom ι p none:=
   fun p=>dual_inner _ p
  have e:=Λ_halfspace v zero_lt_one
  simp_rw [h,u,div_one,ENNReal.ofReal_one] at e
  rw [←lintegral_indicator_one (measurableSet_lt measurable_const (by fun_prop))] at e
  have t:=tail_one (ι:=ι) (g:=fun _=>1) measurable_const
  simp only [lintegral_const,one_mul] at t
  rw [←t]
  refine (lintegral_congr fun p=> ?_).trans e
  by_cases hp:1< p.fst<;> simp [indicator,hp]
theorem tilt {g:Slope ι→ℝ≥0∞} (hg:Measurable g):
   ∫⁻ x,g x ∂angular ι=
     ∫⁻ p,ENNReal.ofReal (rootTau*p.fst)*g (slope (mom ι p))
      ∂stdGaussian (Space ι):=by
 rw [←tail_one hg,lambda_blend
   (f:=fun p=>if 1< p none then g (slope p) else 0)
   (.ite (measurableSet_lt measurable_const (by fun_prop)) (hg.comp measurable_slope) measurable_const)
   (by simp)]
 refine lintegral_congr fun p=> ?_
 rw [←lintegral_indicator measurableSet_Ioi]
 trans ∫⁻ r:ℝ,(Ioo 0 (rootTau*p.fst)).indicator (fun _=>g (slope (mom ι p))) r
 · refine lintegral_congr fun r=> ?_
   by_cases hr:0<r
   · have hs:0<rootTau/r:=div_pos rootTau_pos hr
     simp [indicator,hr,slope_smul _ hs.ne',div_mul_eq_mul_div,lt_div_iff₀ hr]
   · simp [indicator,hr]
 · rw [lintegral_indicator measurableSet_Ioo,setLIntegral_const,
     Real.volume_Ioo,sub_zero,mul_comm]
end OAI.NumberTheory.EllipticRank.Wind
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Real DeskTheory
namespace Band
variable (b:Band) (K:Type) [Field K] [NumberField K]
def edge:=
 (b.a⁻¹*log b.a⁻¹-b.b⁻¹*log b.b⁻¹-b.mu*log b.mu)/2
def feeG (w:ℝ):=
 b.mu*(w+(1-eulerMascheroniConstant)/2)+b.edge
def target:=
 b.mu*((rdLog K-log (2*π)-eulerMascheroniConstant)/2+wt K*b.ell)+b.edge
lemma feeG_eq (w:ℝ):
  b.feeG w=b.target K+wt K*b.mu*(HR.vol K w-b.ell):=by
 unfold feeG target HR.vol HR.gaussianVol wt
 have:=deg_cast_pos K
 field_simp
 ring
end Band
namespace DeskTheory
namespace Coupon
def Forecast {M U:Type} (b:Band) (w g:ℝ) (center:M→ℂ) (d:ℝ)
  (cue:M→U):Prop:=
 ∃c:U→ℂ, ∀m,
  ‖center m-c (cue m)‖ ≤exp (w-g)∧
  ‖c (cue m)‖ ≤exp (w+d*b.a-3*g)
variable {K F:Type} [Field K] [Field F] {I L:Type}
abbrev Symbols (s:I→Finset (L→𝓞 K)) (M:Type):=
 M× ∀i, ↥(s i)
variable {s:I→Finset (L→𝓞 K)} {M:Type}
def reading (z:I→L→M→𝓞 K) (i:I) (l:L) (x:Symbols s M):𝓞 K:=
 z i l x.1+(x.2 i).val l
def ticket (ι:K →+* F) (d:ℝ) {U:Arch K→Type}
  (q: ∀σ,M→U σ):Ticket F (Symbols s M):=
 fun σ↦Flow.Test.exact d (fun x↦q (σ.comp ι) x.1)
variable [NumberField K] [NumberField F] {S:Scene} {P:Setup F S}
variable [Fintype I] [Fintype L]
structure DeskOK (ι:K →+* F) (b:I→Band) (w:I→ℝ) (g:I→Arch K→ℝ)
  (z:I→L→M→𝓞 K) (x:Desk P (Symbols s M)):Prop where
 tag (i l):x.Tag (b i) (fun a↦RingOfIntegers.mapRingHom ι (reading z i l a))
 e:x.e=log (Nat.card M)+
  ∑i,(log (s i).card-Fintype.card L*(b i).ell)
 liquid (d:ℝ) (hd:0<d) {U:Arch K→Type} (q: ∀σ,M→U σ)
   (h: ∀i l σ,Forecast (b i) (w i) (g i σ)
    (fun m↦σ (z i l m)) d (q σ)):
  x.liquid (ticket ι d q)≤
   wt K*d*(∑σ,Config.rangeLog (q σ))+
   Fintype.card L* ∑i,((b i).feeG (w i)+
    100/(b i).a*(wt K* ∑σ,exp (-g i σ)))
end Coupon
class Gaussian {F:Type} [Field F] [NumberField F] {S:Scene} (P:Setup F S):Prop where
 coupon {K:Type} [Field K] [NumberField K] (ι:K →+* F):
  ∃B:ℝ,0≤B∧
  ∀{I L:Type} [Fintype I] [Fintype L]
   (b:I→Band) (w:I→ℝ) (g:I→Arch K→ℝ),
   (∀i,(b i).b≤2*(b i).a)→
   (∀i σ,10≤ g i σ)→
   (∀i σ,g i (star σ)= g i σ)→
   (∀i σ,HR.spanN (g i σ)∣ Fintype.card L)→
   (∀i σ,B+g i σ≤w i)→
   ∃s:I→Finset (L→𝓞 K),
    (∀i,HR.Alphabet (w i) (g i) (s i))∧
    ∀{M:Type} [Nonempty M] [Finite M] (z:I→L→M→𝓞 K),
     ∃x:Desk P (Coupon.Symbols s M),Coupon.DeskOK ι b w g z x
end DeskTheory
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open ProbabilityTheory MeasureTheory Filter Topology Spectrum
open scoped RealInnerProductSpace Classical
namespace Aperture
open Gaussian
variable {S:Scene} (F:Frame S) (N:Finset F.M)
def tips (t u b:ℝ):Finset F.M:=
 insert (b•F.H) <| insert 0 <|
  N.image (fun n=>t•n)∪N.image (fun n=>t•n+u•F.H)
lemma nonempty (t u b):(tips F N t u b).Nonempty:=
 Finset.insert_nonempty ..
def rise (q:F.M):=max 0 q.fst
private lemma max_heights (y h:ℝ) (hh:0≤h) (q:F.M) (z:ℝ):
  y+h*rise F q≤z↔y≤z∧y+h*q.fst≤z:=by
 rw [rise,mul_max_of_nonneg _ _ hh,add_max,mul_zero,add_zero,max_le_iff]
private lemma tips_le (t u b:ℝ) (hu:0≤u) (hb:0≤b) (q:F.M) (z):
  support (tips F N t u b) q≤z↔
   b*rise F q≤z∧ ∀n∈N,t*⟪n,q⟫ +u*rise F q≤z:=by
 rw [support_le (nonempty ..)]
 rw [←zero_add (b*rise F q),max_heights _ _ b hb]
 simp only [tips,Finset.forall_mem_insert,Finset.forall_mem_union,
  Finset.forall_mem_image,inner_add_left,real_inner_smul_left,Frame.inner_H,
  inner_zero_left,zero_add,max_heights _ _ u hu,forall_and,and_assoc]
 exact and_left_comm
private def diff (t u b:ℝ) (q:F.M):=
 support (tips F N t u b) q-t*support (insert 0 N) q
private lemma supp_bounds (q:F.M):
   0≤ support (insert 0 N) q∧ ∀n∈N, ⟪n,q⟫ ≤ support (insert 0 N) q:=
 ⟨(inner_zero_left q).symm.le.trans (le_support (Finset.mem_insert_self ..) q),
  fun _ h=>le_support (Finset.mem_insert_of_mem h) q⟩
private lemma bound {t u b:ℝ} (ht:0≤ t) (hu:0≤u) (hb:0≤b) (q:F.M):
   ‖diff F N t u b q‖ ≤ max b u*rise F q:=by
 have rp:0≤rise F q:=le_max_left ..
 have nn:0≤diff F N t u b q:=by
   have e:=(tips_le F N t u b hu hb q _).mp le_rfl
   obtain ⟨n,r,h⟩:=attains (Finset.insert_nonempty 0 N) q
   rw [diff,sub_nonneg,h]
   rcases Finset.mem_insert.mp r with rfl|hn
   · rw [inner_zero_left,mul_zero];exact (mul_nonneg hb rp).trans e.1
   · exact (le_add_of_nonneg_right (mul_nonneg hu rp)).trans (e.2 n hn)
 obtain ⟨p,m⟩:=supp_bounds F N q
 rw [Real.norm_of_nonneg nn,diff,sub_le_iff_le_add',tips_le _ _ _ _ _ hu hb]
 constructor
 · exact (mul_le_mul_of_nonneg_right (le_max_left ..) rp).trans
     (le_add_of_nonneg_left (mul_nonneg ht p))
 · exact fun _ r=>add_le_add (mul_le_mul_of_nonneg_left (m _ r) ht)
     (mul_le_mul_of_nonneg_right (le_max_right ..) rp)
private lemma shadow {u b:ℝ} (hu:0≤u) (hb:0≤b) (q:F.M)
  (back: ∀n∈N, ⟪n,q⟫ <0):
  ∀ᶠ t in atTop,diff F N t u b q=b*rise F q:=by
 have zero:support (insert 0 N) q=0:=by
  refine le_antisymm ?_ (supp_bounds F N q).1
  rw [support_le (Finset.insert_nonempty ..),Finset.forall_mem_insert]
  exact ⟨(inner_zero_left q).le,fun n r=>(back n r).le⟩
 have ev: ∀ᶠ t in atTop, ∀n∈(N:Set F.M),
   t*⟪n,q⟫ +u*rise F q≤b*rise F q:=by
  refine (eventually_all_finite N.finite_toSet).mpr fun n r=> ?_
  filter_upwards [eventually_ge_atTop ((u*rise F q-b*rise F q)/(-⟪n,q⟫))] with t ht
  linarith only [(div_le_iff₀ (neg_pos.mpr (back n r))).mp ht]
 filter_upwards [ev] with t e
 rw [diff,zero,mul_zero,sub_zero]
 exact le_antisymm ((tips_le _ _ _ _ _ hu hb ..).mpr ⟨le_rfl,e⟩)
  ((tips_le F N t u b hu hb q _).mp le_rfl).1
private lemma lit {u b:ℝ} (hu:0≤u) (hb:0≤b) (q:F.M)
   (pos:0< support (insert 0 N) q):
   ∀ᶠ t in atTop,diff F N t u b q=u*rise F q:=by
 filter_upwards [eventually_ge_atTop 0,
   eventually_ge_atTop ((b*rise F q-u*rise F q)/support (insert 0 N) q)] with t ht e
 rw [diff,sub_eq_iff_eq_add']
 apply le_antisymm
 · rw [tips_le _ _ _ _ _ hu hb]
   exact ⟨sub_le_iff_le_add.mp ((div_le_iff₀ pos).mp e),
     fun _ r=>add_le_add (mul_le_mul_of_nonneg_left ((supp_bounds F N q).2 _ r) ht) le_rfl⟩
 · obtain ⟨n,r,z⟩:=attains (Finset.insert_nonempty 0 N) q
   rcases Finset.mem_insert.mp r with rfl|r
   · rw [z,inner_zero_left] at pos
     exact (lt_irrefl _ pos).elim
   rw [z]
   exact ((tips_le F N t u b hu hb q _).mp le_rfl).2 n r
def screen (q:F.M):ℝ:=
 (chamber F N).indicator (fun q=>q.fst) q
private lemma diff_lim (n0:0∉N) {u b:ℝ} (hu:0≤u) (hb:0≤b):
   ∀ᵐ q ∂stdGaussian F.M,Tendsto (fun t=>diff F N t u b q)
    atTop (𝓝 (u*(rise F q-screen F N q)+b*screen F N q)):=by
 have ae: ∀ᵐ q ∂stdGaussian F.M, ∀n∈(N:Set F.M), ⟪n,q⟫ ≠0:=
   (eventually_all_finite N.finite_toSet).mpr fun n r=>
    projection_ae (by rintro rfl;exact n0 r)
 filter_upwards [ae] with q nz
 refine tendsto_const_nhds.congr' ?_
 by_cases back: ∀n∈N, ⟪n,q⟫ <0
 · have eq:screen F N q=rise F q:=by
    rcases le_or_gt q.fst 0 with h|h
    · rw [screen,Set.indicator_of_notMem (show q∉chamber F N from
       fun e=>h.not_gt e.1),rise,max_eq_left h]
    · rw [screen,Set.indicator_of_mem (show q∈chamber F N from ⟨h,back⟩),
       rise,max_eq_right h.le]
   filter_upwards [shadow F N hu hb q back] with t e
   rw [e,eq,sub_self,mul_zero,zero_add]
 · have eq:screen F N q=0:=
    Set.indicator_of_notMem (show q∉chamber F N from fun e=>back e.2) _
   push Not at back
   obtain ⟨n,r,p⟩:=back
   have pos:=(p.lt_of_ne (nz n r).symm).trans_le ((supp_bounds F N q).2 n r)
   filter_upwards [lit F N hu hb q pos] with t e
   rw [e,eq,sub_zero,mul_zero,add_zero]
lemma measurableSet_chamber:MeasurableSet (chamber F N):=by
 have fst:Continuous (fun q:F.M=>q.fst):=by
  simp_rw [←F.inner_H]
  fun_prop
 have e:chamber F N={q:F.M | 0<q.fst}∩
   ⋂ n:N,{q:F.M | ⟪(n:F.M),q⟫ <0}:=by
  ext
  simp [chamber]
 rw [e]
 exact (measurableSet_lt measurable_const fst.measurable).inter
  (.iInter (fun n=>measurableSet_lt (by fun_prop) measurable_const))
def litWeight:ℝ:=
 Real.sqrt (2*Real.pi)* ∫q,rise F q-screen F N q ∂stdGaussian F.M
theorem tips_limit (n0:0∉N) {u b:ℝ} (hu:0≤u) (hb:0≤b):
   Tendsto (fun t=>gwidth (tips F N t u b)-t*gwidth (insert 0 N)) atTop
    (𝓝 (u*litWeight F N+b*chamberWeight F N)):=by
 let μ:=stdGaussian F.M
 have fst:Integrable (fun q:F.M=>q.fst) μ:=by
   simp_rw [←F.inner_H]
   exact integ _
 have r:Integrable (rise F) μ:=(integrable_const _).sup fst
 have s:Integrable (screen F N) μ:=fst.indicator (measurableSet_chamber F N)
 let k:=Real.sqrt (2*Real.pi)
 have eq (t):gwidth (tips F N t u b)-t*gwidth (insert 0 N)=
    k* ∫q,diff F N t u b q ∂μ:=by
   unfold diff k μ
   rw [width_eq,width_eq,integral_sub (integrable _) ((integrable _).const_mul t),
    integral_const_mul]
   ring
 have hz:u*litWeight F N+b*chamberWeight F N=
    k* ∫q,u*(rise F q-screen F N q)+b*screen F N q ∂μ:=by
   rw [integral_add ((r.sub' s).const_mul u) (s.const_mul b),integral_const_mul,
    integral_const_mul]
   have si:(∫q,screen F N q ∂μ)= ∫q in chamber F N,q.fst ∂μ:=
    integral_indicator (measurableSet_chamber F N)
   rw [si]
   unfold litWeight chamberWeight k μ
   ring
 rw [hz]
 simp_rw [eq]
 refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
   (r.const_mul (max b u)) (diff_lim F N n0 hu hb))
 · exact Eventually.of_forall fun t=>((integrable (tips F N t u b)).sub
    ((integrable (insert 0 N)).const_mul t)).aestronglyMeasurable
 · filter_upwards [eventually_ge_atTop 0] with t ht
   exact Eventually.of_forall (bound F N ht hu hb)
lemma tips_zero (t b):
  tips F N t 0 b= insert (b•F.H) (insert 0 (N.image (fun n=>t•n))):=by
 simp only [tips,zero_smul,add_zero,Finset.union_idempotent]
def rays (t:ℝ):=insert 0 (N.image (fun n=>t•n))
lemma margin (n0:0∉N):
  Tendsto (fun t=>gwidth (insert F.H (rays F N t))-gwidth (rays F N t))
   atTop (𝓝 (chamberWeight F N)):=by
 have lim:=(tips_limit F N n0 le_rfl zero_le_one).sub
  (tips_limit F N n0 le_rfl le_rfl)
 simpa only [rays,tips_zero,one_smul,zero_smul,Finset.insert_idem,sub_sub_sub_cancel_right,
  zero_mul,zero_add,one_mul,sub_zero] using lim
end Aperture
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
def flux (P:Flavor K→ℝ) (s:Finset (FinPlace K)):=
 wt K*((∑σ,(P (.arch σ)-P .cold))+ ∑v∈ s,(P (.fin v)-P .cold))
lemma weight_nonneg:0≤wt K:=by unfold wt;positivity
lemma flux_add (P Q:Flavor K→ℝ) (s:Finset (FinPlace K)):
  flux (P+Q) s= flux P s+flux Q s:=by
 simp only [flux,Pi.add_apply,add_sub_add_comm,Finset.sum_add_distrib]
 ring
lemma flux_sub_const (P:Flavor K→ℝ) (b:ℝ) (s:Finset (FinPlace K)):
 flux (fun v=>P v-b) s= flux P s:=by simp [flux]
lemma tendsto_flux {I:Type*} {l:Filter I} {P:I→Flavor K→ℝ} {Q:Flavor K→ℝ}
  (h: ∀v,Tendsto (fun i=>P i v) l (𝓝 (Q v))) (s:Finset (FinPlace K)):
  Tendsto (fun i=>flux (P i) s) l (𝓝 (flux Q s)):=by
 unfold flux
 exact tendsto_const_nhds.mul
  ((tendsto_finsetSum _ fun _ _=>(h _).sub (h _)).add
   (tendsto_finsetSum _ fun _ _=>(h _).sub (h _)))
namespace Reel
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x:Reel C Ω α} {y:Reel C Ω' β}
variable {T U:Config S K α}
def profile (x:Reel C Ω α) (T:Config S K α) (v:Flavor K):=x.price v T
def pot (x:Reel C Ω α) (T:Config S K α):=
 ⨅ s,flux (x.profile T) s
def budget (x:Reel C Ω α):=
 ⨅ T:{T:Config S K α // T.Good},x.pot T
lemma le_pot {a:ℝ} (h: ∀s,a≤ flux (x.profile T) s):a≤x.pot T:=
 le_ciInf h
lemma le_budget {a:ℝ} (h: ∀T:Config S K α,T.Good→a≤x.pot T):a≤x.budget:=by
 have:Nonempty {T:Config S K α // T.Good}:=⟨⟨0,good_zero⟩⟩
 exact le_ciInf fun T=>h T.1 T.2
lemma pot_congr {U:Config S K β}
  (h: ∀v,x.price v T=y.price v U):x.pot T=y.pot U:=by
 have:x.profile T=y.profile U:=funext h
 unfold pot;rw [this]
namespace Roll
variable (hx:x.Roll)
include hx
lemma flux_nonneg (hT:T.Good) (s):0≤ flux (x.profile T) s:=by
 apply mul_nonneg weight_nonneg
 rw [←neg_le_iff_add_nonneg, ←Finset.sum_neg_distrib]
 simpa only [profile,neg_sub] using hx.pf hT s
lemma flux_bdd (hT:T.Good):BddBelow (Set.range (flux (x.profile T))):=
 ⟨0,by rintro _ ⟨s,rfl⟩;exact hx.flux_nonneg hT s⟩
lemma pot_le (hT:T.Good) (s):x.pot T≤ flux (x.profile T) s:=ciInf_le (hx.flux_bdd hT) s
lemma tendsto_pot (hT:T.Good):Tendsto (flux (x.profile T)) atTop (𝓝 (x.pot T)):=by
 refine tendsto_atTop_ciInf ?_ (hx.flux_bdd hT)
 intro s t st
 apply mul_le_mul_of_nonneg_left _ weight_nonneg
 refine add_le_add le_rfl ?_
 rw [←neg_le_neg_iff, ←Finset.sum_neg_distrib, ←Finset.sum_neg_distrib]
 exact Finset.sum_le_sum_of_subset_of_nonneg st
  fun v _ _=>neg_nonneg.mpr (sub_nonpos.mpr (hx.fin_le v hT))
lemma pot_nonneg (hT:T.Good):0≤x.pot T:=le_pot (hx.flux_nonneg hT)
lemma budget_nonneg:0≤x.budget:=le_budget (fun _=>hx.pot_nonneg)
lemma budget_le (hT:T.Good):x.budget≤x.pot T:=by
 unfold budget
 refine ciInf_le (f:=fun t:{t:Config S K α // t.Good}=>x.pot t) ?_ ⟨T,hT⟩
 exact ⟨0,by rintro _ ⟨⟨_,h⟩,rfl⟩;exact hx.pot_nonneg h⟩
lemma pot_prod (hy:y.Roll):(x.prod y).pot 0=x.pot 0+y.pot 0:=by
 have h:(x.prod y).profile 0=x.profile 0+y.profile 0:=funext (hx.base_prod hy)
 have a:=(hx.prod hy).tendsto_pot good_zero
 rw [h] at a
 refine tendsto_nhds_unique a ?_
 rw [show flux (x.profile 0+y.profile 0)= flux (x.profile 0)+flux (y.profile 0)
  from funext (flux_add _ _)]
 exact (hx.tendsto_pot good_zero).add (hy.tendsto_pot good_zero)
end Roll
lemma Iso.budget_le {e E} (i:x.Iso y e E) (hy:y.Roll):x.budget≤y.budget:=by
 refine le_budget fun T hT=> ?_
 exact ((i.roll hy).budget_le ((good_pull e).mpr hT)).trans
  (pot_congr (fun v=>i.price hy v hT)).le
lemma Iso.budget {e E} (i:x.Iso y e E) (hy:y.Roll):x.budget=y.budget:=
 le_antisymm (i.budget_le hy) (i.symm.budget_le (i.roll hy))
lemma Iso.pot {e E} (i:x.Iso y e E) (hy:y.Roll):x.pot 0=y.pot 0:=
 pot_congr (fun v=>by simpa using i.price hy v good_zero)
lemma flux_mono {P Q:Flavor K→ℝ}
  (h: ∀v,P v-P .cold≤Q v-Q .cold) (s):flux P s≤ flux Q s:=
 mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun _ _=>h _)
  (Finset.sum_le_sum fun _ _=>h _)) weight_nonneg
lemma Roll.pot_mono (hx:x.Roll) (hT:T.Good) {U:Config S K β}
  (h: ∀v,x.price v T-x.price .cold T≤y.price v U-y.price .cold U):
  x.pot T≤y.pot U:=
 le_pot (fun s=>(hx.pot_le hT s).trans (flux_mono h s))
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
namespace Flow.Ctx.Dom
variable {F:Flow} {A B:Type} {c d e:Ctx F}
 {f:c.Ω→A} {g:d.Ω→A} {h:e.Ω→A}
lemma refl (c:Ctx F) (f:c.Ω→A):c.Dom f c f:=
 ⟨subset_rfl,fun _ _ _=>le_rfl⟩
lemma trans (h₁:c.Dom f d g) (h₂:d.Dom g e h):c.Dom f e h:=
 ⟨h₁.1.trans h₂.1,fun z _ a=>(h₁.2 z a).trans (h₂.2 z a)⟩
lemma comp (h:c.Dom f d g) (a:A→B):
  c.Dom (a∘f) d (a∘g):=by
 refine ⟨?_,fun z _ b=>h.2 z (b∘a)⟩
 simpa only [Set.range_comp] using Set.image_mono (f:=a) h.1
lemma le_ent [Laws F] (h:c.Dom f d g):c.ent f≤d.ent g:=by
 rw [←c.ent_prod_fst c, ←d.ent_prod_fst c]
 exact h.2 c (fun x _=>x)
end Flow.Ctx.Dom
namespace DeskTheory
open Spectrum Filter
open Flow (Ctx Ports Test Read Request)
open scoped NumberField RealInnerProductSpace Topology
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {α β γ A B:Type}
lemma wt_pos (K:Type) [Field K] [NumberField K]:0<wt K:=by
 rw [wt]
 exact inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
namespace Desk
section
variable [Flow.Laws P.flow] (x:Desk P α)
lemma ht_nonneg:0≤x.ht:=Flow.Laws.ht_nonneg x.bundle
lemma H_nonneg (f:α→A):0≤x.H f:=x.ctx.ent_nonneg f
lemma e_nonneg:0≤x.e:=x.H_nonneg id
lemma H_le_e (f:α→A):x.H f≤x.e:=x.ctx.ent_comp_le f id
lemma H_inj {f:α→A} (h:Function.Injective f):x.H f=x.e:=
 x.ctx.ent_comp_eq h id
lemma H_le (f:α→A):x.H f≤Config.rangeLog f:=Flow.Laws.size x.ctx f
lemma e_le:x.e≤Real.log (Nat.card α):=by
 simpa [Config.rangeLog] using x.H_le id
end
section
variable [Grading P] (x:Desk P α)
lemma liquid_mono:Monotone x.liquid:=
 fun _ _ h=>Grading.liquid x (fun w=>(h w).trans Test.fst_le)
lemma ht_le (t:Ticket K α):x.ht≤x.liquid t:=
 x.liquid_mono (show 0≤ t from fun _=>Test.nonneg)
lemma liquid_nonneg (t):0≤x.liquid t:=
 x.ht_nonneg.trans (x.ht_le t)
end
variable {x:Desk P α} {y:Desk P β} {z:Desk P γ}
 {f:α→A} {g:β→A} {h:γ→A} {F:Frame S} {n:F.M}
lemma Carries.refl (x:Desk P α) (f:α→A):x.Carries f x f:=
 fun _=> .refl _ _
lemma Carries.trans (h₁:x.Carries f y g) (h₂:y.Carries g z h):x.Carries f z h:=
 fun _=>(h₁ _).trans (h₂ _)
lemma Carries.comp (h:x.Carries f y g) (a:A→B):x.Carries (a∘f) y (a∘g):=
 fun _=>(h _).comp a
lemma Vanish.carry (h:x.Vanish f) (hc:x.Carries f y g):y.Vanish g:=
 fun v F U i j a=>(hc v).zero F U i j.hBd a (h v F U i j a)
lemma Wall.carry (h:x.Wall F n f) (hc:x.Carries f y g):y.Wall F n g:=
 fun v U i j k a=>(hc v).zero F U i j a (h v U i j k a)
lemma Confinement.carry (h:x.Confinement F n f) (hc:x.Carries f y g):
  y.Confinement F n g:=
 fun v U i j k a=>(hc v).zero F U i j.hBd a (h v U i j k a)
lemma Vanish.comp (h:x.Vanish f) (a:A→B):x.Vanish (a∘f):=
 fun v F U i j b=>h v F U i j (b∘a)
lemma Wall.comp (h:x.Wall F n f) (a:A→B):x.Wall F n (a∘f):=
 fun v U i j k b=>h v U i j k (b∘a)
lemma Confinement.comp (h:x.Confinement F n f) (a:A→B):
  x.Confinement F n (a∘f):=
 fun v U i j k b=>h v U i j k (b∘a)
lemma forward (x:Desk P α) [Probing P] (v):(x.world v).Forward:=
 (Probing.single x v).forward
abbrev packet (x:Desk P α):Flow.Packet P.flow α where
 desk:=x.bundle
 signal:=id
 inj:=Function.injective_id
end Desk
namespace Merge
variable {c:Ctx P.flow} {x:Desk P c.Ω}
lemma ht (h:Merge c x):x.ht≤c.height:=by
 simpa only [Pi.zero_apply,Test.zero_pull,Finset.sum_const_zero]
  using! h.liquid (fun _=>0)
lemma joint_H (h:Merge c x) (z:Ctx P.flow) (f:c.Ω×z.Ω→A):
  (x.ctx.prod z).ent f=(c.prod z).ent f:=by
 rw [Ctx.ent,Ctx.ent,x.ctx.zero_prod,c.zero_prod]
 exact h.joint z none 0 _ _
lemma dom (h:Merge c x) (f:c.Ω→A):x.ctx.Dom f c f:=
 ⟨subset_rfl,fun z _ _=>(h.joint_H z _).le⟩
lemma dom' (h:Merge c x) (f:c.Ω→A):c.Dom f x.ctx f:=
 ⟨subset_rfl,fun z _ _=>(h.joint_H z _).ge⟩
end Merge
namespace Kernel
variable [Grading P] {x k:Desk P α} {f:α→A} {r:ℝ}
lemma liquid (h:Kernel x f k r) (t:Ticket K α) (a:Request P.flow):
  k.liquid t+r+a.rebate x.ctx f≤x.liquid t:=by
 have L:=h.budget t (fun _=>0) (fun _=>le_rfl) a
 simp only [zero_mul,Finset.sum_const_zero,mul_zero,add_zero] at L
 refine L.trans (Grading.liquid x (fun w=>add_le_add le_rfl ?_))
 exact Test.exact_le.mpr (fun _ _ H=>congrArg f (show id _=_ from H.eq le_rfl))
lemma ht (h:Kernel x f k r) (a:Request P.flow):
 k.ht+r+a.rebate x.ctx f≤x.ht:=h.liquid 0 a
lemma liquid' (h:Kernel x f k r) (t:Ticket K α):
  k.liquid t+r≤x.liquid t:=by
 simpa [Request.rebate] using h.liquid t ⟨∅,0,by simp⟩
lemma ht' (h:Kernel x f k r):k.ht+r≤x.ht:=h.liquid' 0
end Kernel
namespace Block
variable {x:Desk P α} {f:α→A} {r ε:ℝ}
abbrev packet (b:Block x f r ε):Flow.Packet P.flow (b.I→A) where
 desk:=b.y.bundle
 signal a i:=(a i).val
 inj:=fun _ _ h=>funext fun i=>Subtype.ext (congrFun h i)
lemma ht_div (b:Block x f r ε):
  b.y.ht/(Fintype.card b.I:ℝ)≤r+ ε:=
 (div_le_iff₀' (by positivity)).mpr b.ht
def grade [Grading P] (b:Block x f r ε) {k:Desk P α}
  (h:Kernel x f k r) (a:Request P.flow):Flow.Grade x.bundle f a ε where
 I:=b.I
 k:=k.packet
 y:=b.packet
 k_dom:=h.dom
 k_entropy:=h.e
 k_trivial:=h.trivial
 y_dom:=b.dom.comp (fun z i=>(z i).val)
 y_entropy:=b.e
 budget:=by
  change k.ht+b.y.ht/_+a.rebate x.ctx f≤x.ht+ ε
  linarith only [b.ht_div,h.ht a]
end Block
instance [Grading P]:Flow.Good P.flow where
 fresh A _ _:=by
  obtain ⟨x,hx,h⟩:=Grading.fresh (P:=P) A
  exact ⟨x.packet,Function.surjective_id,h,hx⟩
 pack c _ f:=by
  obtain ⟨x,hx⟩:=Grading.merge c
  obtain ⟨y,hy⟩:=Grading.image x f
  exact ⟨⟨y.bundle,Subtype.val,Subtype.val_injective⟩,
   hy.dom.trans (hx.dom f),hy.e.trans (hx.H f),hy.ht.trans hx.ht⟩
 grade d _ f a ε hε:=by
  obtain ⟨k,r,h,block⟩:=Grading.reveal d.2 f
  obtain ⟨b⟩:=block ε hε
  exact ⟨b.grade h a⟩
abbrev relabelCtx (x:Desk P α) (e:β≃ α):Ctx P.flow:=
 { x.ctx with Ω:=β,symbols:=e.trans x.ctx.symbols }
namespace Desk
variable [Grading P] (x:Desk P α) (e:β≃ α)
def relabel:Desk P β:=
 (Grading.merge (relabelCtx x e)).choose
lemma relabel_merge:Merge (relabelCtx x e) (x.relabel e):=
 (Grading.merge _).choose_spec
lemma carry_relabel:x.Carries id (x.relabel e) e:=
 (x.relabel_merge e).carry ()
lemma liquid_relabel (t:Ticket K α):
  (x.relabel e).liquid (fun w=>(t w).pull e)≤x.liquid t:=by
 simpa only [Fintype.sum_unique] using! (x.relabel_merge e).liquid (fun _=>t)
lemma ht_relabel:(x.relabel e).ht≤x.ht:=x.liquid_relabel e 0
lemma H_relabel (f:α→A):(x.relabel e).H (f∘e)=x.H f:=
 ((x.relabel_merge e).H _).trans
  (Flow.Laws.reindex (relabelCtx x e) x.ctx (Equiv.refl _) e
   (fun _=>rfl) (fun _ _=>rfl) none 0 (.exact 1 f))
lemma e_relabel:(x.relabel e).e=x.e:=
 ((x.relabel e).H_inj e.injective).symm.trans (x.H_relabel e id)
lemma relabel_joint (z:Ctx P.flow) (f:α→z.Ω→A):
  ((x.relabel e).ctx.prod z).ent (fun p=>f (e p.1) p.2)=
   (x.ctx.prod z).ent (fun p=>f p.1 p.2):=by
 refine ((x.relabel_merge e).joint_H z _).trans ?_
 exact Flow.Laws.reindex ((relabelCtx x e).prod z) (x.ctx.prod z)
  (Equiv.refl _) (e.prodCongr (.refl _)) (fun _=>rfl)
  (by rintro (_|_) _<;>rfl) none 0 (.exact 1 (fun p=>f p.1 p.2))
lemma relabel_dom:(x.relabel e).Dom e x id:=
 ⟨by simp,fun z _ f=>(x.relabel_joint e z f).le⟩
lemma dom_relabel:x.Dom id (x.relabel e) e:=
 ⟨by simp,fun z _ f=>(x.relabel_joint e z f).ge⟩
end Desk
end DeskTheory
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory
open Spectrum Filter
open Flow (Ctx Ports Test Read Request)
open scoped NumberField RealInnerProductSpace Topology
variable {K:Type} [Field K] [NumberField K] {S:Scene}
structure Entry (K:Type) [Field K] [NumberField K] where
 color:K≃ₐ[ℚ] K
 band:Band
 order:ℕ
variable {P:Setup K S} {α I J:Type}
def Desk.Tagged (x:Desk P α) (e:Entry K) (f:α→𝓞 K):Prop:=
 ∀(v:FinPlace K) (F:Frame S) (j:Band),j.Inside e.band→
  (x.world v).Tag F (F.slab j) (v.2.comp e.color.toAlgHom.toRingHom) e.order f
def Desk.SubTagged {L:Type} [Field L] [NumberField L]
  (x:Desk P α) (ι:L →+* K) (e:Entry L) (f:α→𝓞 L):Prop:=
 ∀(v:FinPlace K) (F:Frame S) (j:Band),j.Inside e.band→
  (x.world v).Tag F (F.slab j) ((v.2.comp ι).comp e.color.toAlgHom.toRingHom) e.order f
def Separate (e:I→Entry K):Prop:=
 Pairwise fun i j=>(e i).color=(e j).color→
  Disjoint (e i).band.region (e j).band.region
variable [Fintype I]
def breadth (e:I→Entry K):ℝ:=
 wt K* ∑i,((e i).order:ℝ)
def ell (e:I→Entry K):ℝ:=
 wt K* ∑i,(e i).order*(e i).band.ell
def mu (e:I→Entry K):ℝ:=
 wt K* ∑i,(e i).order*(e i).band.mu
class Harvest (P:Setup K S):Prop where
 high {I J α:Type} [Fintype I] [Fintype J] (x:Desk P α)
  (e:I→Entry K) (sep:Separate e) (f:α→J→𝓞 K)
  (tag: ∀i j,x.Tagged (e i) fun a=>f a j):
  mu e*x.H f≤x.ht
 highSub {L:Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {I J α:Type} [Fintype I] [Fintype J] (x:Desk P α)
  (ι:L →+* K) (e:I→Entry L) (sep:Separate e) (f:α→J→𝓞 L)
  (tag: ∀i j,x.SubTagged ι (e i) fun a=>f a j):
  mu e*x.H f≤x.ht
 low {I J α:Type} [Fintype I] [Fintype J] (x:Desk P α)
  (e:I→Entry K) (sep:Separate e) (f:α→J→𝓞 K)
  (tag: ∀i j,x.Tagged (e i) fun a=>f a j)
  (B:ℝ) (hB:0≤B) (hf: ∀j,Width (fun a=>f a j) B):
  wt K*x.H f≤ Fintype.card J*
    (max 0 (B-ell e)+100*Real.log (4+B+breadth e+ell e))
end OAI.NumberTheory.RankCircuits.DeskTheory
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {I:Type} [Fintype I] {Ω α:I→Type}
variable {x y z: ∀i,Reel C (Ω i) (α i)}
abbrev proj {I:Type} {α:I→Type} (i:I) (x: ∀i,α i):=x i
namespace Reel
def pi (x: ∀i,Reel C (Ω i) (α i)):Reel C (∀i,Ω i) (∀i,α i) where
 shot s:= ∑i,Shot.pull (proj i) ((x i).shot s)
 port u i:=(x i).port (u i)
lemma pi_shot (s):(pi x).shot s= ∑i,Shot.pull (proj i) ((x i).shot s):=rfl
@[simp] lemma pi_port (u i):(pi x).port u i=(x i).port (u i):=rfl
lemma pi_empty [IsEmpty I] (e:(∀i,α i)≃Unit) (E:(∀i,Ω i)≃Unit):
   (pi x).Iso (unit C) e E:=
 ⟨by simp [pi_shot],funext (fun _=>rfl)⟩
lemma pi_split [DecidableEq I] (i:I):
  (pi x).Iso ((x i).prod (pi (fun j:{j // j≠i}=>x j)))
   (Equiv.piSplitAt i α) (Equiv.piSplitAt i Ω) where
 shot s:=by
  rw [pi_shot,Fintype.sum_eq_add_sum_subtype_ne _ i]
  simp only [prod_shot,Shot.prod,pi_shot,map_add,map_sum,Shot.pull_pull]
  rfl
 port:=rfl
variable [∀i,Finite (Ω i)] [∀i,Nonempty (Ω i)]
lemma pi_fold {M:Type*} [AddCommMonoid M]
  (P: ∀{X A:Type} [Finite X] [Nonempty X],Reel C X A→M→Prop)
  (base:P (unit C) 0)
  (step: ∀{X Y A B:Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {u:Reel C X A} {v:Reel C Y B} {a b},P u a→P v b→P (u.prod v) (a+b))
  (congr: ∀{X Y A B:Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {u:Reel C X A} {v:Reel C Y B} {e E a},u.Iso v e E→P v a→P u a)
  (a:I→M) (hx: ∀i,P (x i) (a i)):
  P (pi x) (∑i,a i):=by
 classical
 induction h:Fintype.card I using Nat.strong_induction_on generalizing I with
 | _ n ih=>
  rcases isEmpty_or_nonempty I with hem|hne
  · let e (A:I→Type):(∀i,A i)≃Unit:=
      ⟨fun _=>(),fun _ i=>isEmptyElim i,fun _=>funext (fun i=>isEmptyElim i),fun _=>rfl⟩
    rw [Fintype.sum_empty]
    exact congr (pi_empty (e _) (e _)) base
  obtain ⟨i⟩:=hne
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
  exact congr (pi_split i)
    (step (hx i) (ih _ (h ▸ Fintype.card_subtype_lt (not_not.mpr (rfl:i= i))) _ (fun j=>hx j) rfl))
lemma pi_of
  (P: ∀{X A:Type} [Finite X] [Nonempty X],Reel C X A→Prop)
  (base:P (unit C))
  (step: ∀{X Y A B:Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
   {u:Reel C X A} {v:Reel C Y B},P u→P v→P (u.prod v))
  (congr: ∀{X Y A B:Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
   {u:Reel C X A} {v:Reel C Y B} {e E},u.Iso v e E→P v→P u)
  (hx: ∀i,P (x i)):P (pi x):=
 pi_fold (fun u (_:ℕ)=>P u) base (fun h k=>step h k)
  (fun i h=>congr i h) (fun _=>0) hx
lemma Pulse.pi (hx: ∀i,(x i).Pulse):(pi x).Pulse:=
 pi_of Pulse stock_unit.toPulse Pulse.prod Iso.pulse hx
lemma Roll.pi (hx: ∀i,(x i).Roll):(pi x).Roll:=
 pi_of Roll stock_unit.roll Roll.prod Iso.roll hx
lemma Ported.pi (hx: ∀i,(x i).Ported):(pi x).Ported:=
 pi_of (fun x=>x.Ported) stock_unit.ported (fun h k=>h.prod k)
  (fun i h=>i.ported h) hx
lemma unit_bill (v:Flavor K):(0:Shot C Unit).bill v=0:=by
 have a:=Shot.prod_bill (x:=(0:Shot C Unit)) (y:=(0:Shot C Unit)) v valid_zero valid_zero
 have b:=Shot.pull_bill (x:=(0:Shot C Unit)) v valid_zero (Equiv.prodPUnit Unit)
 simp only [Shot.prod,map_zero,add_zero] at a b
 rw [b] at a
 exact add_left_cancel (a.symm.trans (add_zero _).symm)
lemma unit_price (v:Flavor K):(unit C).price v 0=0:=by
 refine tendsto_nhds_unique (stock_unit.roll.tendsto_base v) ?_
 simp [unit_bill]
lemma pi_bill (s) (v:Flavor K) (hx: ∀i,((x i).shot s).cfg.Valid):
   ((pi x).shot s).bill v= ∑i,((x i).shot s).bill v:=by
 refine (pi_fold (x:=x)
   (fun u a=>(u.shot s).cfg.Valid∧(u.shot s).bill v=a)
   ⟨valid_zero,unit_bill v⟩ ?_ ?_ _ (fun i=>⟨hx i,rfl⟩)).2
 · intro _ _ _ _ _ _ _ _ _ _ _ _ h k
   exact ⟨h.1.prod k.1,(Shot.prod_bill v h.1 k.1).trans (congrArg₂ _ h.2 k.2)⟩
 · intro _ _ _ _ _ _ _ _ _ _ _ E _ i h
   rw [i.shot]
   exact ⟨h.1.pull E.injective,(Shot.pull_bill v h.1 E).trans h.2⟩
end Reel
namespace Shot
variable {X:Type} {w:I→Shot C X} {s:Finset I}
omit [Fintype I] in
lemma cfg_sum:(∑i∈ s,w i).cfg= ∑i∈ s,(w i).cfg:=
 map_sum (⟨⟨cfg,rfl⟩,fun _ _=>rfl⟩:Shot C X →+Config S K X) _ _
omit [Fintype I] in
lemma q_sum:(∑i∈ s,w i).q= ∑i∈ s,(w i).q:=
 map_sum (⟨⟨q,rfl⟩,fun _ _=>rfl⟩:Shot C X →+ ℝ) _ _
omit [Fintype I] in
lemma Adv.sum {x y z:I→Shot C X} (h: ∀i∈ s,Adv (x i) (y i) (z i)):
  Adv (∑i∈ s,x i) (∑i∈ s,y i) (∑i∈ s,z i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using (Adv.zero (C:=C) (Ω:=X))
 | insert i s ni ih=>
  rw [Finset.sum_insert ni,Finset.sum_insert ni,Finset.sum_insert ni]
  exact (h i (by simp)).add (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))
end Shot
namespace Reel
lemma pi_cfg (s):((pi x).shot s).cfg= ∑i,pull (proj i) ((x i).shot s).cfg:=
 Shot.cfg_sum
lemma pi_q (s):((pi x).shot s).q= ∑i,((x i).shot s).q:=
 Shot.q_sum
lemma pi_trial (T: ∀i,Config S K (α i)) (s):
   (pi x).trial (∑i,pull (proj i) (T i)) s=
    ∑i,Shot.pull (proj i) ((x i).trial (T i) s):=by
 apply Shot.ext
 · simp only [trial_cfg,pi_cfg,map_sum,Shot.cfg_sum,Shot.cfg_pull,map_add,pull_pull,
    Finset.sum_add_distrib]
   rfl
 · rw [trial_q,pi_q,Shot.q_sum]
   rfl
lemma pi_port_congr (h: ∀i,(x i).port=(y i).port):(pi x).port=(pi y).port:=
 funext fun _=>funext fun i=>congrFun (h i) _
lemma Joined.pi (h: ∀i,Joined (x i) (y i) (z i)):Joined (pi x) (pi y) (pi z) where
 left:=pi_port_congr (fun i=>(h i).left)
 right:=pi_port_congr (fun i=>(h i).right)
 adv hs ht:=Shot.Adv.sum (fun i _=>((h i).adv hs ht).pull _)
lemma Scaled.pi {r} (h: ∀i,Scaled (x i) (y i) r):Scaled (pi x) (pi y) r where
 port:=pi_port_congr (fun i=>(h i).port)
 eq hs:=by
  rw [pi_shot,pi_shot,map_sum]
  exact Finset.sum_congr rfl fun i _=>by rw [(h i).eq hs,Shot.pull_scale]
variable [∀i,Finite (Ω i)] [∀i,Nonempty (Ω i)]
lemma Reaches.pi (h: ∀i,(x i).Reaches (y i)):(pi x).Reaches (pi y):=by
 choose d pulse port join using h
 exact ⟨_,Pulse.pi pulse,Ported.pi port,Joined.pi join⟩
lemma price_pi (hx: ∀i,(x i).Roll) (v:Flavor K) {T: ∀i,Config S K (α i)}
  (hT: ∀i,(T i).Good):
  (pi x).price v (∑i,pull (proj i) (T i))= ∑i,(x i).price v (T i):=by
 refine tendsto_nhds_unique ((Roll.pi hx).tendsto v (by simp [hT])) ?_
 refine (tendsto_finsetSum _ (fun i _=>(hx i).tendsto v (hT i))).congr' ?_
 filter_upwards [Clock.eventually_ge 0] with s hs
 rw [pi_trial]
 exact (pi_bill (x:=fun i=>⟨(x i).trial (T i),(x i).port⟩) s v
  (fun i=>(hx i).trial_valid (hT i) hs)).symm
lemma base_pi (hx: ∀i,(x i).Roll) (v:Flavor K):
  (pi x).price v 0= ∑i,(x i).price v 0:=by
 simpa using price_pi hx v (fun _=>good_zero)
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
namespace Reel
def rebase (x:Reel C Ω α) (f:α→β) (d:Clock→ℝ):Reel C Ω β where
 shot s:=Shot.shift (d s) (x.shot s)
 port:=f∘x.port
variable {x y z:Reel C Ω α} {f:α→β} {d:Clock→ℝ} {s:Clock}
@[simp] lemma rebase_shot:
 (x.rebase f d).shot s= Shot.shift (d s) (x.shot s):=rfl
@[simp] lemma rebase_port:(x.rebase f d).port= f∘x.port:=rfl
lemma Joined.rebase (j:Joined x y z) (f:α→β) {d e g:Clock→ℝ}
   (h: ∀s t,g (s+t)=d s+e t):
   Joined (x.rebase f d) (y.rebase f e) (z.rebase f g):=
 ⟨by simp [j.left],by simp [j.right],fun hs ht=>by
   simp only [rebase_shot,h];exact (j.adv hs ht).shift ..⟩
lemma Scaled.rebase {r:ℝ} (j:Scaled x y r) (f:α→β) {d e:Clock→ℝ}
   (h: ∀s,e (r•s)=r*d s):
   Scaled (x.rebase f d) (y.rebase f e) r:=
 ⟨by simp [j.port],fun hs=>by rw [rebase_shot,rebase_shot,h,j.eq hs,Shot.scale_shift]⟩
def placeAt (x:Reel C Ω α) (t:ℝ):Reel C Ω α:=x.rebase id (fun _=>t)
variable {a b:ℝ}
@[simp] lemma placeAt_shot:(x.placeAt a).shot s= Shot.shift a (x.shot s):=rfl
@[simp] lemma placeAt_port:(x.placeAt a).port=x.port:=rfl
@[simp] lemma placeAt_zero:x.placeAt 0=x:=
 Reel.ext (funext fun _=>Shot.shift_zero) rfl
lemma placeAt_placeAt:(x.placeAt a).placeAt b=x.placeAt (a+b):=
 Reel.ext (funext fun _=>Shot.shift_shift) rfl
lemma placeAt_prod {y:Reel C Ω' β}:
  (x.prod y).placeAt a=(x.placeAt a).prod (y.placeAt a):=
 Reel.ext (funext fun _=>Shot.shift_prod) rfl
lemma Joined.placeAt (j:Joined x y z) (a b:ℝ):
  Joined (x.placeAt a) (y.placeAt b) (z.placeAt (a+b)):=
 j.rebase id fun _ _=>rfl
lemma Scaled.placeAt {r:ℝ} (j:Scaled x y r) (a:ℝ):
  Scaled (x.placeAt a) (y.placeAt (r*a)) r:=
 j.rebase id fun _=>rfl
lemma Iso.placeAt {y:Reel C Ω' β} {e E} (h:x.Iso y e E) (a:ℝ):
   (x.placeAt a).Iso (y.placeAt a) e E:=
 ⟨fun _=>by rw [placeAt_shot,placeAt_shot,h.shot,Shot.pull_shift],h.port⟩
lemma placeAt_trial {T:Config S K α}:
   (x.placeAt a).trial (shift a T) s= Shot.shift a (x.trial T s):=by
 apply Shot.ext
 · simp [pull_shift]
 · rfl
variable [Finite Ω] [Nonempty Ω]
lemma Pulse.rebase (hx:x.Pulse) (f:α→β) (hd:Light d):
  (x.rebase f d).Pulse where
 light:=hd.combine hx.light (fun t u=>Shot.shift t u)
 valid hs:=(valid_shift _).mpr (hx.valid hs)
 capture a:=by
  refine (hx.capture a).congr' ?_
  filter_upwards [eventually_ge a] with s hs
  exact (Shot.shift_bill _ (hx.valid (sub_nonneg.mpr hs)) _).symm
lemma Stock.rebase (hx:x.Stock) (hf:Function.Surjective f)
   (hd:Light d) (hp:(x.rebase f d).Ported)
   (ha: ∀s t,d (s+t)=d s+d t)
   (hh: ∀(r:ℝ) s,d (r•s)=r*d s):
   (x.rebase f d).Stock:=
 ⟨hx.toPulse.rebase _ hd,hf.comp hx.onto,hp,hx.joined.rebase _ ha,
   fun r hr _ hs=>((hx.hom.scaled hr).rebase f (hh r)).eq hs⟩
lemma Roll.rebase_base (hx:x.Roll) (hy:(x.rebase f d).Roll) (v:Flavor K):
  (x.rebase f d).price v 0=x.price v 0:=by
 apply tendsto_nhds_unique (hy.tendsto_base v)
 refine (hx.tendsto_base v).congr' ?_
 exact (eventually_ge 0).mono fun _ hs=>(Shot.shift_bill _ (hx.valid hs) _).symm
lemma Pulse.placeAt (hx:x.Pulse) (a:ℝ):(x.placeAt a).Pulse:=
 hx.rebase _ (.const _)
lemma Reaches.placeAt (h:x.Reaches z) (a:ℝ):
  (x.placeAt a).Reaches (z.placeAt a):=by
 obtain ⟨y,hp,ho,j⟩:=h
 exact ⟨y,hp,ho,by simpa using j.placeAt a 0⟩
lemma Roll.placeAt (hx:x.Roll) (a:ℝ):(x.placeAt a).Roll:=
 ⟨hx.toPulse.placeAt _,hx.reaches.placeAt _⟩
lemma Roll.placeAt_price (hx:x.Roll) (a:ℝ) (v:Flavor K)
  {T:Config S K α} (hT:T.Good):
  (x.placeAt a).price v (shift a T)=x.price v T:=by
 apply tendsto_nhds_unique ((hx.placeAt a).tendsto v ((good_shift _).mpr hT))
 refine (hx.tendsto v hT).congr' ?_
 filter_upwards [eventually_ge 0] with s hs
 rw [placeAt_trial,Shot.shift_bill _ (hx.trial_valid hT hs)]
lemma Roll.placeAt_base (hx:x.Roll) (a:ℝ) (v:Flavor K):
  (x.placeAt a).price v 0=x.price v 0:=by
 simpa using hx.placeAt_price a v good_zero
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
open Real
variable {p:Nat.Primes}
def ell (p:Nat.Primes):=log p.val
def rho (p:Nat.Primes) (j:ℤ):=(p.val:ℝ)^j
lemma prime_gt (p:Nat.Primes):1<(p.val:ℝ):=by exact_mod_cast p.prop.one_lt
lemma prime_pos (p:Nat.Primes):0<(p.val:ℝ):=zero_lt_one.trans (prime_gt p)
lemma rho_pos (p:Nat.Primes) (j):0<rho p j:=zpow_pos (prime_pos p) _
lemma rho_add (p:Nat.Primes) (i j):rho p (i+j)=rho p i*rho p j:=
 zpow_add₀ (prime_pos p).ne' ..
lemma rho_one (p:Nat.Primes):rho p 1= p.val:=zpow_one _
lemma rho_strict (p:Nat.Primes):StrictMono (rho p):=
 zpow_right_strictMono₀ (prime_gt p)
lemma rho_high (p:Nat.Primes) (b:ℝ): ∃j,b≤rho p j:=by
 obtain ⟨n,h⟩:=pow_unbounded_of_one_lt b (prime_gt p)
 exact ⟨n,by simpa [rho] using h.le⟩
lemma ell_pos (p:Nat.Primes):0<ell p:=log_pos (prime_gt p)
def Slim (p:Nat.Primes) (I:Band):=I.b≤ p.val*I.a
lemma slim_two (p:Nat.Primes) {I:Band} (h:I.b≤2*I.a):Slim p I:=
 h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast p.prop.two_le) I.pos.le)
structure Mesh (p:Nat.Primes) where
 N:ℕ
 pos:0<N
namespace Mesh
variable (g:Mesh p)
abbrev Tile:=Fin g.N
def δ:=ell p/g.N
def step:=exp g.δ
def err:=g.step-1
lemma npos:0<(g.N:ℝ):=by exact_mod_cast g.pos
lemma δ_pos:0< g.δ:=div_pos (ell_pos _) g.npos
lemma δ_all:g.δ*g.N=ell p:=div_mul_cancel₀ _ g.npos.ne'
lemma log_step:log g.step= g.δ:=log_exp _
lemma step_pos:0< g.step:=exp_pos _
lemma δ_err:g.δ≤ g.err:=le_sub_iff_add_le.mpr (add_one_le_exp _)
lemma err_pos:0< g.err:=g.δ_pos.trans_le g.δ_err
lemma fine (p:Nat.Primes) {e:ℝ} (he:0<e): ∃g:Mesh p,g.err≤e:=by
 have h:0<log (e+1):=log_pos (by linarith)
 obtain ⟨n,hn⟩:=exists_nat_gt (ell p/log (e+1))
 have pn:=(div_pos (ell_pos p) h).trans hn
 refine ⟨⟨n,by exact_mod_cast pn⟩,sub_le_iff_le_add.mpr ?_⟩
 exact (le_log_iff_exp_le (by linarith)).mp ((div_le_iff₀ pn).mpr
  (by rw [mul_comm];exact ((div_lt_iff₀ h).mp hn).le))
def pt (z:ℤ):=exp (z*g.δ)
lemma pt_pos (z):0< g.pt z:=exp_pos _
lemma pt_strict:StrictMono g.pt:=
 fun _ _ h=>exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by exact_mod_cast h) g.δ_pos)
lemma pt_zero:g.pt 0=1:=by simp [pt]
lemma pt_next (z):g.pt (z+1)= g.step*g.pt z:=by
 simp [pt,step,add_mul,exp_add,mul_comm]
lemma log_pt (z):log (g.pt z)=z*g.δ:=log_exp _
lemma pt_wrap (z j):g.pt (z+g.N*j)=rho p j*g.pt z:=by
 refine log_injOn_pos (g.pt_pos _) (mul_pos (rho_pos ..) (g.pt_pos _)) ?_
 change log (g.pt (z+g.N*j))=log (rho p j*g.pt z)
 rw [log_mul (rho_pos ..).ne' (g.pt_pos _).ne',g.log_pt,g.log_pt,rho,log_zpow,
  ←ell, ←g.δ_all]
 push_cast
 ring
lemma pt_N:g.pt g.N= p.val:=by simpa [g.pt_zero,rho_one] using g.pt_wrap 0 1
def atom (z:ℤ):Band:=
 ⟨g.pt z,g.pt (z+1),g.pt_pos _,g.pt_strict (by omega)⟩
lemma atom_wrap (z j):
   g.atom (z+g.N*j)=(g.atom z).scale (rho p j):=by
 apply Band.ext
 · rw [Band.a_scale _ (rho_pos ..)]
   exact g.pt_wrap ..
 · rw [Band.b_scale _ (rho_pos ..)]
   simp only [atom];rw [add_right_comm,g.pt_wrap]
lemma atom_ell (z):(g.atom z).ell= g.δ:=by
 rw [Band.ell_eq];simp [atom,g.log_pt,add_mul]
def code (i:g.Tile) (j:ℤ):ℤ:=i.val+g.N*j
lemma decode (z:ℤ): ∃i j,g.code i j=z:=by
 have hn:0<(g.N:ℤ):=by exact_mod_cast g.pos
 have lo:=Int.emod_nonneg z hn.ne'
 have hi:=Int.emod_lt_of_pos z hn
 exact ⟨⟨(z % g.N).toNat,by omega⟩,z/g.N,
  by simpa [code,Int.toNat_of_nonneg lo] using Int.emod_add_mul_ediv z (g.N:ℤ)⟩
lemma code_mod (i:g.Tile) (j):g.code i j % g.N= i.val:=by
 rw [code,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by positivity) (by omega)]
def cell (i:g.Tile):=g.atom i.val
lemma cell_a (i):1≤(g.cell i).a:=g.pt_zero ▸ g.pt_strict.monotone (by positivity)
lemma cell_b (i):(g.cell i).b≤ p.val:=by
 rw [←g.pt_N];exact g.pt_strict.monotone (by omega)
lemma cell_step (i):(g.cell i).b= g.step*(g.cell i).a:=g.pt_next _
def layer (i:g.Tile) (j:ℤ):=(g.cell i).scale (rho p j)
lemma atom_code (i j):g.atom (g.code i j)= g.layer i j:=g.atom_wrap ..
end Mesh
end OAI.NumberTheory.RankCircuits.WPrism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
variable {F:Type} [Field F] [NumberField F] {G:Setup F S}
 {C:Ctx G.flow} {v:FinEmb F p}
abbrev port (S:Scene) (p:Nat.Primes):Flow.Ports:=⟨WLabel S,fun _=>Ainf p⟩
abbrev Sheet (S:Scene) (p:Nat.Primes):=Test (port S p)
abbrev rate (C:Ctx G.flow) (v:FinEmb F p) (t:Sheet S p C.Ω):=
 C.Q (some ⟨p,v⟩) 0 t
def Pays (C:Ctx G.flow) (v:FinEmb F p) (t u:Sheet S p C.Ω) (r:ℝ):Prop:=
 ∀z,rate C v (t+z+u)≤rate C v (t+z)+r
namespace Pays
variable [Flow.Laws G.flow] {t u a b:Sheet S p C.Ω} {r s:ℝ}
omit [Flow.Laws G.flow] in
lemma relax (h:Pays C v t u r) (le:r≤ s):Pays C v t u s:=
 fun z=>(h z).trans (by gcongr)
private lemma mono (le:t≤u):rate C v t≤rate C v u:=C.Q_mono _ _ le
lemma free (le:u≤ t):Pays C v t u 0:=by
 intro z
 rw [add_zero]
 exact mono (Test.add_le.mpr ⟨le_rfl,le.trans Test.fst_le⟩)
lemma smaller (h:Pays C v t u r) (le:a≤u):Pays C v t a r:=
 fun z=>(mono (by gcongr)).trans (h z)
lemma enlarge (h:Pays C v t u r) (le:t≤a):Pays C v a u r:=by
 intro z
 refine (mono ?_).trans ((h (a+z)).trans ?_)
 · exact add_le_add Test.snd_le le_rfl
 · exact add_le_add (mono (Test.add_le.mpr ⟨le.trans Test.fst_le,le_rfl⟩)) le_rfl
omit [Flow.Laws G.flow] in
lemma add (h:Pays C v t a r) (k:Pays C v t b s):Pays C v t (a+b) (r+s):=by
 intro z
 rw [←add_assoc,add_assoc t z a]
 refine (k (z+a)).trans ?_
 rw [←add_assoc, ←add_assoc]
 exact add_le_add (h _) le_rfl
lemma step (h:Pays C v t a r) (k:Pays C v (t+a) b s):Pays C v t b (r+s):=by
 intro z
 refine (mono ?_).trans ((k z).trans ?_)
 · exact add_le_add (add_le_add Test.fst_le le_rfl) le_rfl
 · rw [add_right_comm t a z, ←add_assoc]
   exact add_le_add (h _) le_rfl
lemma chain (h:Pays C v t a r) (k:Pays C v a b s):Pays C v t b (r+s):=
 h.step (k.enlarge Test.snd_le)
lemma then_free (h:Pays C v t a r) (k:Pays C v a b 0):Pays C v t b r:=by
 rw [←add_zero r];exact h.chain k
lemma after_free (h:Pays C v t a 0) (k:Pays C v a b s):Pays C v t b s:=by
 rw [←zero_add s];exact h.chain k
lemma sum {ι:Type*} {f:ι→Sheet S p C.Ω} {g:ι→ℝ}
  (h: ∀i,Pays C v t (f i) (g i)) (s:Finset ι):
  Pays C v t (∑i∈ s,f i) (∑i∈ s,g i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp only [Finset.sum_empty];exact free Test.nonneg
 | insert _ _ hi ih=>rw [Finset.sum_insert hi,Finset.sum_insert hi];exact (h _).add ih
lemma gratis {ι:Type*} {f:ι→Sheet S p C.Ω}
 (h: ∀i,Pays C v t (f i) 0) (s:Finset ι):
 Pays C v t (∑i∈ s,f i) 0:=by simpa using sum h s
end Pays
abbrev Attest (C:Ctx G.flow) (v:FinEmb F p) (t:Sheet S p C.Ω) (w:World S p C.Ω):=
 Sound C ⟨p,v⟩ 0 t 0 w
lemma attest [Probing G] (C:Ctx G.flow) (v:FinEmb F p) (t): ∃w,Attest C v t w:=
 Probing.sound C ⟨p,v⟩ 0 t 0 fun _=>le_rfl
structure Checks (C:Ctx G.flow) (v:FinEmb F p)
  (u:Sheet S p C.Ω) (R:World S p C.Ω→Prop):Prop where
 forces {t w}:Attest C v t w→(∀r∈u,r∈ t)→R w
 free {t w}:Attest C v t w→R w→Pays C v t u 0
namespace Checks
variable {a b:Sheet S p C.Ω} {R T:World S p C.Ω→Prop}
lemma iff (h:Checks C v a R) (e: ∀w,R w↔T w):Checks C v a T:=
 (funext (fun w=>propext (e w))) ▸ h
lemma forces_self (h:Checks C v a R) {w} (att:Attest C v a w):R w:=
 h.forces att fun _=>id
lemma implies [Probing G] (h:Checks C v a R) (k:Checks C v b T)
  (l: ∀w,R w→T w):Pays C v a b 0:=by
 obtain ⟨w,att⟩:=attest C v a
 exact k.free att (l w (h.forces_self att))
lemma add (h:Checks C v a R) (k:Checks C v b T):
  Checks C v (a+b) (fun w=>R w∧T w) where
 forces att sub:=
  ⟨h.forces att (fun r m=>sub r (Test.mem_add.mpr (.inl m))),
   k.forces att (fun r m=>sub r (Test.mem_add.mpr (.inr m)))⟩
 free att p:=(add_zero (0:ℝ)) ▸ (h.free att p.1).add (k.free att p.2)
lemma sum [Flow.Laws G.flow] {ι:Type*} [Fintype ι]
  {f:ι→Sheet S p C.Ω} {r:ι→World S p C.Ω→Prop}
  (h: ∀i,Checks C v (f i) (r i)):
  Checks C v (∑i,f i) (fun w=> ∀i,r i w) where
 forces att sub i:=
  (h i).forces att (fun a m=>sub a (Test.mem_sum.mpr ⟨i,Finset.mem_univ _,m⟩))
 free att k:=Pays.gratis (fun i=>(h i).free att (k i)) _
lemma probe {l:WLabel S} {d} {f:C.Ω→Ainf p}:
  Checks C v (.probe d l f) (fun w=>w.Hit l 0 d f) where
 forces att sub:=by
  simpa only [sub_zero] using att.probe (sub _ (Test.mem_probe.mpr rfl))
 free att k z:=by
  simpa only [Nat.sub_self,Nat.cast_zero,zero_mul] using!
   att.add_probe z d l f 0 0 l.k le_rfl (by simp) (by rw [sub_zero];exact k)
    (by simpa only [neg_zero,sub_zero])
end Checks
end OAI.NumberTheory.RankCircuits.WPrism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Spectrum DeskTheory Module Real
open scoped NumberField
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K]
 {S:Scene} {P:Setup F S}
def PowerTag (ι:K →+* F) (b:Band) (m:ℕ)
  {α:Type} (d:Desk P α) (f:α→𝓞 K):Prop:=
 ∀(v:FinPlace F) (G:Frame S) (j:Band),j.Inside b→
  (d.world v).Tag G (G.slab j) (v.2.comp ι) m f
structure Batch (P:Setup F S) (K:Type) [Field K] where
 α:Type
 desk:Desk P α
 I:Type
 [lanes:Fintype I]
 [lanes_ne:Nonempty I]
 signal:α→I→𝓞 K
 inj:Function.Injective signal
namespace Batch
instance cabLaunchInst0107x1:(fun {t:Sort _} (_:t)=>t) (@lanes):= @lanes
instance cabLaunchInst0107x2:(fun {t:Sort _} (_:t)=>t) (@lanes_ne):= @lanes_ne
variable (x:Batch P K)
def N:ℝ:=Fintype.card x.I
omit [NumberField K] in
lemma N_pos:0<x.N:=by unfold N;positivity
def h:ℝ:=x.desk.ht/x.N
def e:ℝ:=x.desk.e/x.N
def Tagged (ι:K →+* F) (b:Band) (m:ℕ):Prop:=
 ∀i,PowerTag ι b m x.desk fun a=>x.signal a i
def Cube (w:ℝ):Prop:=
 ∀a i (σ:Arch K), |har σ (x.signal a i)| ≤exp w/2
def excess (b:Band) (m:ℕ):ℝ:=
 x.h-((m:ℝ)*b.mu/finrank ℚ K)*x.e
end Batch
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
namespace Line
def turn (l:Line):Bool→Line
 | false=>l
 | true=> -l
@[simp] lemma turn_false (l):turn l false=l:=rfl
@[simp] lemma turn_true (l):turn l true= -l:=rfl
@[simp] lemma axis_turn (l k):(turn l k).axis=l.axis:=by cases k<;>rfl
def other (l:Line):Line:=
 ⟨l.axis,l.fst+1,l.fst+2,(by
   have: ∀r:Fin 3,r+1≠r+2:=by decide
   exact this _)⟩
def away (l:Line):=l.other.turn
lemma away_ne (l:Line) (k):l.fst≠(l.away k).fst:=by
 have: ∀r:Fin 3,r≠r+1∧r≠r+2:=by decide
 cases k
 · exact (this l.fst).1
 · exact (this l.fst).2
def meet (l:Line) (k:Bool):Line:=
 ⟨l.axis,l.fst,(l.away k).fst,l.away_ne k⟩
@[simp] lemma axis_other (l):(other l).axis=l.axis:=rfl
@[simp] lemma axis_away (l k):(away l k).axis=l.axis:=by simp [away]
@[simp] lemma axis_meet (l k):(meet l k).axis=l.axis:=rfl
lemma fork_meet (l:Line) (k):l.Fork (l.meet k):=⟨rfl,rfl⟩
lemma fork_away (l k):(away l k).Fork (-meet l k):=⟨axis_away l k,rfl⟩
end Line
namespace Stage
variable {K:Type} [Field K] {R:Stage K} {x y:R.A} {i:R.I}
 {a b c r s t:ℝ} {l m:Line} {P:R.Port}
def Slope (R:Stage K) (l:Line) (a:ℝ) (x:R.A):=
 ∀p:R.Point,R.Mark l (a*p.r) (p.e x)
def Rooted (R:Stage K) (x:R.A):=
 ∀i,R.At i 0→ ∀l,R.Mark l 0 (R.slice i x)
lemma Slope.slice (h:R.Slope l a x) (hx:R.Rooted x)
   (hi:R.At i r) (hr:0≤r):R.Mark l (a*r) (R.slice i x):=by
 rcases hr.eq_or_lt with e|e
 · subst r;rw [mul_zero];exact hx i hi l
 · exact h ⟨i,r,e,hi⟩
namespace Slope
lemma lower (h:R.Slope l b x) (e:a≤b):R.Slope l a x:=
 fun p=>(h p).lower (mul_le_mul_of_nonneg_right e p.pos.le)
lemma fork (h:R.Slope l a x) (e:l.Fork m):R.Slope m a x:=
 fun p=>(h p).fork e
lemma zero:R.Slope l a 0:=by
 intro p;rw [map_zero];exact Port.zero _
lemma add (h:R.Slope l a x) (g:R.Slope l a y):R.Slope l a (x+y):=by
 intro p;rw [map_add];exact (h p).add (g p)
lemma sub (h:R.Slope l a x) (g:R.Slope l a y):R.Slope l a (x-y):=by
 intro p;rw [map_sub];exact (h p).sub (g p)
lemma high_eq (h:R.Slope l a x) (e:t<a) (p:R.Point):
  R.high l t (p.e x)= p.e x:=
 (p.loc x).high_eq (h p) (mul_lt_mul_of_pos_right e p.pos)
lemma high_zero (h:R.Slope (-l) a x) (e: -a< t) (p:R.Point):
  R.high l t (p.e x)=0:=
 (p.loc x).high_zero (h p) (by rw [←neg_mul];exact mul_lt_mul_of_pos_right e p.pos)
end Slope
def box (R:Stage K) (l:Line) (a b:ℝ):=
 (R.high l a-R.high l b:R.A→ₗ[K] R.A)
lemma blade_box (hl:l.axis= spindle) (a b):R.Blade (R.box l a b):=
 (Blade.high hl a).minus (Blade.high hl b)
lemma lin_box (l a b):R.Lin (R.box l a b):=
 (Lin.high l a).minus (Lin.high l b)
lemma box_def:R.box l a b x=R.high l a x-R.high l b x:=rfl
lemma box_flip (R:Stage K) (l a b x):
  R.box l a b x=R.box (-l) (-b) (-a) x:=by
 rw [box_def,box_def,sub_eq_sub_iff_add_eq_add]
 rw [R.high_split,add_comm,R.high_split]
lemma Port.ok.box (h:P x) (hs:P.Safe l) (a b):P (R.box l a b x):=
 (h.high hs a).sub (h.high hs b)
lemma Rate.box (h:R.Rate r x) (l a b):R.Rate r (R.box l a b x):=
 ⟨h.ge.box (ge_all l) _ _,h.le.box (le_all l) _ _⟩
lemma Rate.box_lo (h:R.Rate r x) (hr:0≤r) (e:a≤b) (l):
  R.Mark l (a*r) (R.box l a b x):=
 (h.mark_high l a).sub ((h.mark_high l b).lower (mul_le_mul_of_nonneg_right e hr))
lemma Rate.box_hi (h:R.Rate r x) (hr:0≤r) (e:a≤b) (l):
  R.Mark (-l) (-b*r) (R.box l a b x):=by
 rw [box_flip]
 exact h.box_lo hr (neg_le_neg e) _
def Matches (R:Stage K) (f:R.A→R.A) (x y:R.A):=
 ∀p:R.Point,p.e y= f (p.e x)
namespace Matches
variable {f g:R.A→R.A} {z:R.A}
lemma trans (h:R.Matches f x y) (g' :R.Matches g y z):
  R.Matches (fun x=>g (f x)) x z:=
 fun p=>(g' p).trans (congrArg _ (h p))
lemma slope (h:R.Matches (R.high l a) x y):R.Slope l a y:=
 fun p=>(h p).symm ▸ (p.loc x).mark_high _ _
lemma low (h:R.Matches (R.box l a b) x y) (e:a≤b):R.Slope l a y:=
 fun p=>(h p).symm ▸ (p.loc x).box_lo p.pos.le e l
lemma upper (h:R.Matches (R.box l a b) x y) (e:a≤b):R.Slope (-l) (-b) y:=
 fun p=>(h p).symm ▸ (p.loc x).box_hi p.pos.le e l
lemma diff (h:R.Matches (R.high l a) x y) (h' :R.Matches (R.high l b) x z):
  R.Matches (R.box l a b) x (y-z):=by
 intro p;rw [map_sub,h p,h' p,box_def]
end Matches
lemma Slope.all (h:R.Slope l a x) (e:t<a):
  R.Matches (R.high l t) x x:=
 fun p=>(h.high_eq e p).symm
lemma Slope.none (h:R.Slope (-l) a x) (e: -a< t):
  R.Matches (R.high l t) x 0:=by
 intro p;rw [map_zero,h.high_zero e p]
lemma matches_split (hx:R.Slope l a x) (hy:R.Slope (-l) b y)
  (h:t<a) (h' : -b< t):R.Matches (R.high l t) (x+y) x:=by
 intro p;rw [map_add,map_add,hx.high_eq h,hy.high_zero h',add_zero]
end Stage
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene} {L:Type} [NormedField L]
universe u
namespace Bundle
variable {I:Type 1} (M:I→Model.{u} S L) (l:Filter I)
lemma norm_scalar (N:Model S L) (r:L): ‖algebraMap L N.A r‖ ≤ ‖r‖ :=by
 simpa [Algebra.smul_def] using (norm_smul_le r (1:N.A)).trans
  (mul_le_of_le_one_right (norm_nonneg _) N.unit)
def yard:Yard L (∀i,(M i).A) where
 High z a:= ∀ᶠ i in l, ‖z i‖ ≤exp (-a)
 scalar r _ h:=Eventually.of_forall fun _=>(norm_scalar _ r).trans h
 weaken h g:=h.mono fun _ hi=>hi.trans (Real.exp_le_exp.mpr (neg_le_neg g))
 sub {z w} _ h g:=by
  filter_upwards [h,g] with i hi gi
  rw [Pi.sub_apply,sub_eq_add_neg]
  exact (IsUltrametricDist.isNonarchimedean_norm ..).trans (max_le hi (by simpa using gi))
 mul h g:=by
  filter_upwards [h,g] with i hi gi
  rw [Pi.mul_apply,neg_add,Real.exp_add]
  exact (norm_mul_le ..).trans (by gcongr)
 root n hn _ h:=by
  filter_upwards [h] with i hi
  rw [Pi.pow_apply,(M i).power _ n hn,←mul_neg,Real.exp_nat_mul] at hi
  exact le_of_pow_le_pow_left₀ hn.ne' (by positivity) hi
abbrev A:=(yard M l).Part
variable {M l}
def component (i:I):A M l→ₐ[L] (M i).A:=
 (Pi.evalAlgHom _ _ i).comp (yard M l).out
lemma component_ext {x y:A M l} (h: ∀i,component i x=component i y):x=y:=
 (yard M l).inj_out (funext h)
variable (M l)
def cut (F:Frame S) (U:Set F.M):A M l→ₗ[L] A M l:=
 if h:IsCell U then
  { toFun:=fun x=>⟨fun i=>(M i).act.e F U (component i x),by
     obtain ⟨a,ha⟩:=(yard M l).bound x
     exact ⟨a,Eventually.mono ha fun i hi=>((M i).contraction F h _).trans hi⟩⟩
    map_add' :=by
     intro x y
     apply component_ext;intro i
     change (M i).act.e F U (component i (x+y))=
      (M i).act.e F U (component i x)+(M i).act.e F U (component i y)
     rw [map_add,map_add]
    map_smul' :=by
     intro r x
     apply component_ext;intro i
     change (M i).act.e F U (component i (r•x))=
      r•(M i).act.e F U (component i x)
     rw [map_smul,map_smul] }
 else 0
lemma component_cut {F:Frame S} {U:Set F.M} (h:IsCell U) (x) (i):
  component i (cut M l F U x)=(M i).act.e F U (component i x):=by
 rw [cut,dite_eq_left h];rfl
variable {M l} in
lemma fixed {F:Frame S} {U:Set F.M} (h:IsCell U)
  {x} (hx:cut M l F U x=x) (i):(M i).act.e F U (component i x)=component i x:=by
 rw [←component_cut M l h,hx]
def action:Action S L (A M l) where
 e:=cut M l
 univ _ _:=component_ext fun i=>by rw [component_cut M l .univ,(M i).act.univ]
 empty _ _:=component_ext fun i=>by rw [component_cut M l .empty,(M i).act.empty,map_zero]
 cut F _ _ _ h _:=component_ext fun i=>by
  rw [map_add,component_cut M l h.left,component_cut M l h.flip.left,
   component_cut M l h.cell,(M i).act.cut F h]
 inter F _ _ h g _:=component_ext fun i=>by
  rw [component_cut M l h,component_cut M l g,component_cut M l (h.inter g),(M i).act.inter F h g]
 one F _ h g:=component_ext fun i=>by rw [component_cut M l h,map_one,(M i).act.one F h g]
 one_zero F _ h g:=component_ext fun i=>by
  rw [component_cut M l h,map_one,map_zero,(M i).act.one_zero F h g]
 mul F _ _ _ h g j k _ _ hx hy:=component_ext fun i=>by
  rw [component_cut M l j,map_mul,(M i).act.mul F h g j k (fixed h hx i) (fixed g hy i)]
 cross h _ hx:=component_ext fun i=>by
  rw [component_cut M l h.symm.cell,(M i).act.cross h (fixed h.cell hx i)]
variable {M l}
lemma norm_upper {x:A M l} {a}
  (h: ∀ᶠ i in l, ‖component i x‖ ≤exp (-a)): ‖x‖ ≤exp (-a):=
 (yard M l).norm_le h
lemma norm_lower {x:A M l} {a}
  (h: ‖x‖ <exp (-a)): ∀ᶠ i in l, ‖component i x‖ ≤exp (-a):=
 (yard M l).of_lt h
variable (M l) in
def room:Room S L (A M l) where
 act:=action M l
 contraction F U h x:=by
  change ‖cut M l F U x‖ ≤ ‖x‖
  refine exp_test (norm_nonneg _) fun a ha=>norm_upper ?_
  filter_upwards [norm_lower ha] with i hi
  rw [component_cut M l h]
  exact ((M i).contraction F h _).trans hi
 unit:=(yard M l).unit
 power:=(yard M l).power
 ultra:=(yard M l).ultra
end Bundle
variable {α:Type} [Finite α]
lemma leaf_bound (f:α→L): ∃c,0≤c∧ ∀a, ‖f a‖ ≤c:=by
 obtain ⟨c,h⟩:=(finite_range fun a=> ‖f a‖).bddAbove
 exact ⟨max 0 c,le_max_left ..,fun a=>le_max_of_le_right (h ⟨a,rfl⟩)⟩
namespace Bundle
variable {I:Type 1} {M:I→Model.{u} S L} (l:Filter I) (x: ∀i,(M i).Symbol α)
def symbol:(α→L)→ₐ[L] A M l:=
 (AlgHom.pi (fun i=>(x i).val)).codRestrict (yard M l).bounded fun f=>by
  obtain ⟨c,hc,h⟩:=leaf_bound f
  obtain ⟨a,ha⟩:=exp_bound c
  exact ⟨a,Eventually.of_forall fun i=>((x i).bound f hc h).trans ha⟩
lemma component_eval (w) (i):
  component i ((room M l).eval (symbol l x) w)=(x i).eval w:=by
 induction w with
 | leaf=>rfl
 | add v w hv hw=>rw [Room.eval,map_add,hv,hw,Model.Symbol.eval]
 | mul v w hv hw=>rw [Room.eval,map_mul,hv,hw,Model.Symbol.eval]
 | cut F U h w hw=>
  rw [Room.eval,Model.Symbol.eval,←hw]
  exact component_cut M l h _ i
lemma realistic:Realizable.{max 1 u} (fun w=> ‖(room M l).eval (symbol l x) w‖):=by
 refine Room.realizes _ _ fun f c hc hf=>exp_test hc fun a ha=>norm_upper ?_
 exact Eventually.of_forall fun i=>((x i).bound f hc hf).trans ha.le
end Bundle
omit [Finite α] in
lemma real_nn {N:Word S L α→ℝ} (h:Realizable.{u} N) (w):0≤N w:=by
 obtain ⟨M,x,h⟩:=h
 rw [←h];exact norm_nonneg _
open Bundle in
lemma realize_filter {I:Type 1} {N:I→Word S L α→ℝ}
   (h: ∀i,Realizable.{u} (N i)) (l:Filter I):
   ∃n,Realizable.{max 1 u} n∧ ∀w c,
    (n w≤c↔0≤c∧ ∀d>c, ∀ᶠ i in l,N i w≤d):=by
 choose M x hx using h
 refine ⟨_,realistic l x,fun w c=>⟨fun hc=> ?_,fun ⟨hc,hd⟩=> ?_⟩⟩
 · have hc0:=(norm_nonneg _).trans hc
   refine ⟨hc0,fun d hd=> ?_⟩
   obtain ⟨a,rfl⟩:=exp_surj (hc0.trans_lt hd)
   simpa only [component_eval,hx] using norm_lower (hc.trans_lt hd)
 · exact exp_test hc fun a ha=>norm_upper (by simpa only [component_eval,hx] using hd _ ha)
lemma realize_sup {I:Type 1} {N:I→Word S L α→ℝ}
  (h: ∀i,Realizable.{u} (N i)):
  ∃n,Realizable.{max 1 u} n∧(∀i w,N i w≤n w)∧
   ∀w c,0≤c→(∀i,N i w≤c)→n w≤c:=by
 obtain ⟨n,r,hn⟩:=realize_filter h ⊤
 simp only [eventually_top] at hn
 refine ⟨n,r,fun i w=> ?_,fun w c hc g=>(hn w c).mpr ⟨hc,fun d hd i=>(g i).trans hd.le⟩⟩
 by_contra! h
 obtain ⟨d,hd,h'⟩:=exists_between h
 exact h'.not_ge (((hn w _).mp le_rfl).2 d hd i)
lemma realize_lift {N:Word S L α→ℝ} (h:Realizable.{0} N):Realizable.{1} N:=by
 obtain ⟨n,r,a,b⟩:=realize_sup (fun _:PUnit=>h)
 have:n=N:=funext fun w=>le_antisymm (b w _ (real_nn h w) fun _=>le_rfl) (a ⟨⟩ w)
 exact this ▸ r
theorem compact (S:Scene) (L:Type) [NormedField L]:ModelCompact S L:=by
 intro α inst
 let I:={N:Word S L α→ℝ | Realizable.{1} N}
 refine isCompact_iff_compactSpace.mpr ⟨isCompact_iff_ultrafilter_le_nhds'.mpr ?_⟩
 intro (f:Ultrafilter I) _
 obtain ⟨n,r,h⟩:=realize_filter (show ∀i:I,Realizable.{1} i.val from fun i=>i.2) f
 refine ⟨⟨n,r⟩,trivial,tendsto_id'.mp (tendsto_subtype_rng.mpr ?_)⟩
 apply tendsto_pi_nhds.mpr
 intro w
 refine tendsto_order.2 ⟨fun c hc=> ?_,fun c hc=> ?_⟩
 · rcases f.mem_or_compl_mem {i | c< i.val w} with hi|hi
   · exact hi
   have hi: ∀ᶠ i in (f:Filter I),i.val w≤c:=by simpa [Set.compl_ofPred] using! hi
   obtain ⟨i,hi'⟩:=hi.exists
   exact (hc.not_ge ((h w c).mpr ⟨(real_nn i.2 w).trans hi',
     fun d hd=>hi.mono fun _ h=>h.trans hd.le⟩)).elim
 · obtain ⟨d,hd,hd'⟩:=exists_between hc
   exact (((h w _).mp le_rfl).2 d hd).mono fun _ h=>h.trans_lt hd'
end OAI.NumberTheory.RankCircuits.Virtual
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spectrum.World
open W Set Filter Topology
open scoped Pointwise
variable {S:Scene} {p:Nat.Primes} {α:Type}
 {w w' :World S p α} {F:Frame S} {U:Set F.M}
 {f:α→Ainf p} {n:ℕ} {e:ℝ}
private def con (r:Cp p):Word S (Cp p) α:= .leaf fun _=>r
private lemma eval_con (w:World S p α) (r):
  w.x.eval (con r)=algebraMap (Cp p) w.M.A r:=
 w.x.val.commutes r
private lemma pow_word (v:Word S (Cp p) α) (k:ℕ):
  ∃z, ∀w:World S p α,w.x.eval z=w.x.eval v^k:=by
 induction k with
 | zero=>exact ⟨con 1,fun w=>by rw [eval_con,map_one,pow_zero]⟩
 | succ k ih=>
  obtain ⟨z,h⟩:=ih
  exact ⟨.mul z v,fun w=>by rw [Model.Symbol.eval,h,pow_succ]⟩
private abbrev QuotientOf (F:Frame S) (U:Set F.M) (f:α→Ainf p) (n:ℕ)
  (w:World S p α) (y:W p w.M.A):=
 w.proj F U f= scalar w.M.A (xi p)^n*y
private lemma tail_word (F:Frame S) {U} (hu:IsCell U) (f:α→Ainf p)
  (n i:ℕ) (j:ℤ) (hj:j<0):
  ∃v, ∀w y,QuotientOf F U f n w y→
   w.x.eval v= ghost j (D^[i] y):=by
 induction i generalizing j with
 | zero=>
  refine ⟨.mul (con (ghost j (xi p)^n)⁻¹)
   (.cut F _ (hu.smul (Model.scale_pos p j)) (.leaf (fun a=>ghost j (f a)))), ?_⟩
  intro w y hy
  rw [Model.Symbol.eval,eval_con,Model.Symbol.eval,Model.Symbol.eval,
   ←w.x.ghost_wval,←w.M.ghost_e F hu]
  change _*ghost j (w.proj F U f)=_
  rw [hy,map_mul,map_pow,ghost_scalar,←map_pow (algebraMap _ _),←mul_assoc,←map_mul,
   inv_mul_cancel₀ (pow_ne_zero n (xi_ghost_ne hj.ne)),map_one,one_mul]
  rfl
 | succ i ih=>
  obtain ⟨v,hv⟩:=ih j hj
  obtain ⟨u,hu⟩:=ih (j+ -1) (by omega)
  obtain ⟨z,hz⟩:=pow_word u p.val
  refine ⟨.mul (con (p.val:Cp p)⁻¹) (.add v (.mul (con (-1)) z)), ?_⟩
  intro w y hy
  simp only [Model.Symbol.eval,eval_con,hz,hv _ _ hy,hu _ _ hy,Function.iterate_succ_apply']
  rw [ghost_eq _ (D _),seq_D,ghost_eq,ghost_eq]
  simp [delta,shift,Algebra.smul_def,sub_eq_add_neg]
private lemma telescope (F:Frame S) {U} (hu:IsCell U) (f:α→Ainf p)
  (n m i:ℕ):
  ∃v, ∀w y,QuotientOf F U f n w y→
   ‖ghost 0 (D^[i] y)-w.x.eval v‖ ≤((p.val:ℝ)⁻¹)^m:=by
 induction m generalizing i with
 | zero=>
  refine ⟨con 0,fun w y hy=> ?_⟩
  rw [eval_con,map_zero,sub_zero,pow_zero]
  exact norm_ghost_le ..
 | succ m ih=>
  obtain ⟨u,hu'⟩:=tail_word F hu f n i (-1) (by decide)
  obtain ⟨z,hz⟩:=pow_word u p.val
  obtain ⟨v,hv⟩:=ih (i+1)
  refine ⟨.add z (.mul (con p.val) v), ?_⟩
  intro w y hy
  have h:=congrArg (ghost 0) (D_spec (D^[i] y))
  rw [map_mul,map_natCast,map_sub,map_pow,ghost_phi,zero_add] at h
  rw [Model.Symbol.eval,Model.Symbol.eval,eval_con,map_natCast,hz,hu' _ _ hy,
   ←sub_sub, ←h, ←mul_sub,norm_p_mul, ←Function.iterate_succ_apply' D,pow_succ']
  exact mul_le_mul_of_nonneg_left (hv _ _ hy) (by positivity)
private lemma quotient_support (hu:IsCell U) {y} (hy:QuotientOf F U f n w y):
  w.M.act.e F U (ghost 0 y)= ghost 0 y:=by
 have h:w.M.wact.e F U y=y:=by
  apply ((xi_regular (p:=p)).pow n).left
  beta_reduce
  rw [←hy,←map_pow,←w.M.algebraMap_apply,←Algebra.smul_def,←map_smul,
   Algebra.smul_def,w.M.algebraMap_apply,map_pow,←hy]
  exact w.M.wact.idempotent F hu _
 simpa only [w.M.ghost_e F hu,zpow_zero,one_smul] using congrArg (ghost 0) h
private lemma step (F:Frame S) {U} (hu:IsCell U) (f:α→Ainf p) (n:ℕ):
   ∃v:ℕ→Word S (Cp p) α, ∀(w:World S p α) (C:ℝ),1≤C→
    (w.Xi (n+1) F U f↔w.Xi n F U f∧
     ∀m:ℕ,w.N ((v m).cut F U hu)≤C*((p.val:ℝ)⁻¹)^m):=by
 choose v hv using fun m=>telescope F hu f n m 0
 refine ⟨v,fun w C hC=> ?_⟩
 have approx (m:ℕ) (y) (hy:QuotientOf F U f n w y):
    ‖ghost 0 y-w.x.eval ((v m).cut F U hu)‖ ≤C*((p.val:ℝ)⁻¹)^m:=by
   rw [←quotient_support hu hy,Model.Symbol.eval,←map_sub]
   exact ((w.M.contraction F hu _).trans (hv m w y hy)).trans (le_mul_of_one_le_left
    (by positivity) hC)
 rw [Xi,pow_succ]
 constructor
 · rintro ⟨z,hz⟩
   rw [mul_assoc] at hz
   refine ⟨⟨_,hz⟩,fun m=> ?_⟩
   simpa [xi_ghost_zero,N] using approx m _ hz
 · rintro ⟨⟨y,hy⟩,h⟩
   rw [hy]
   apply mul_dvd_mul_left
   rw [xi_dvd,←norm_le_zero_iff]
   have t:=(inv_pow_tendsto p).const_mul C
   rw [mul_zero] at t
   apply ge_of_tendsto' t
   intro m
   simpa using (IsUltrametricDist.norm_add_le_max ..).trans (max_le (approx m y hy) (h m))
lemma Shift.bound (hs:w.Shift w' e) (hu:IsCell U) (hb:HBd U):
   ∃C≥1, ∀v:Word S (Cp p) α,
    w'.N (v.cut F U hu)≤C*w.N (v.cut F U hu):=by
 obtain ⟨a,b,h⟩:=hb
 let c:=max 0 (max (e*a) (e*b))
 refine ⟨Real.exp c,Real.one_le_exp_iff.mpr (le_max_left ..),hs F U hu ⟨a,b,h⟩ c ?_⟩
 intro q hq
 apply le_max_of_le_right
 rcases le_total e 0 with g|g
 · exact le_max_of_le_left (mul_le_mul_of_nonpos_left (h hq).1.le g)
 · exact le_max_of_le_right (mul_le_mul_of_nonneg_left (h hq).2.le g)
lemma Shift.carry (hs:w.Shift w' e):w.Carries id w' id where
 zero F U hu hb f:=by
  rw [proj_eq_zero_iff w F hu,proj_eq_zero_iff w' F hu]
  intro h j
  have t:=Model.scale_pos p j
  obtain ⟨C,hC,g⟩:=hs.bound (hu.smul t) (hb.smul t)
  exact le_antisymm ((g _).trans (by rw [h j,mul_zero])) (norm_nonneg _)
 xi n F U hu hb f:=by
  induction n with
  | zero=>simp [Xi]
  | succ n ih=>
   obtain ⟨v,h⟩:=step F hu (f∘id) n
   obtain ⟨C,hC,g⟩:=hs.bound hu hb
   rw [h w 1 le_rfl,h w' C hC]
   rintro ⟨hx,hv⟩
   exact ⟨ih hx,fun m=>(g _).trans (mul_le_mul_of_nonneg_left
    (by simpa using hv m) (zero_le_one.trans hC))⟩
lemma xi_closure (hu:IsCell U) {s:Set (World S p α)} (hc:w.N∈closure (N '' s))
  (hs: ∀u∈ s,u.Xi n F U f):
  w.Xi n F U f:=by
 induction n with
 | zero=>simp [Xi]
 | succ n ih=>
  obtain ⟨v,h⟩:=step F hu f n
  simp only [fun w=>h w 1 le_rfl] at hs ⊢
  refine ⟨ih (fun u hu=>(hs u hu).1),fun m=> ?_⟩
  refine closure_minimal ?_ (isClosed_le (continuous_apply _) continuous_const) hc
  rintro _ ⟨u,hu,rfl⟩
  exact (hs u hu).2 m
lemma carries_closure {β X:Type} {x:α→X} {y:β→X} {w' :World S p β}
  (hc:w'.N∈closure (N '' {u | w.Carries x u y})):
  w.Carries x w' y where
 zero F U hu hb l h:=by
  rw [proj_eq_zero_iff w' F hu]
  intro j
  refine closure_minimal ?_ (isClosed_eq (continuous_apply _) continuous_const) hc
  rintro _ ⟨u,(g:w.Carries _ _ _),rfl⟩
  exact (proj_eq_zero_iff u F hu _).mp (g.zero F U hu hb l h) j
 xi n F U hu hb l h:=
  xi_closure hu hc fun _ (g:w.Carries _ _ _)=>g.xi n F U hu hb l h
end OAI.NumberTheory.RankCircuits.Spectrum.World
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spectrum
open W Set
open scoped Pointwise
variable {S:Scene} {p:Nat.Primes} {F:Frame S} {a d:ℝ}
lemma Action.shell_glue {K A:Type*} [CommRing K] [CommRing A] [Algebra K A]
  (act:Action S K A) (ha:0<a) {t:ℝ} (ht:1< t)
  {U:Set F.M} (hu:IsCell U) (hb:PosBand U) (x:A)
  (P:A→Prop) (add: ∀x y,P x→P y→P (x+y))
  (shell: ∀(V:Set F.M),IsCell V→V⊆U→ ∀j:ℤ,
    V⊆ strip (t^j*a) (t^(j+1)*a)→P (act.e F V x)):
  P (act.e F U x):=by
 obtain ⟨l,r,hl,h⟩:=hb
 have t0:0< t:=one_pos.trans ht
 obtain ⟨i,hi,_⟩:=exists_mem_Ico_zpow (div_pos hl ha) ht
 obtain ⟨k,_,hk⟩:=exists_mem_Ico_zpow (div_pos (show 0< max 1 r from
  lt_of_lt_of_le one_pos (le_max_left 1 r)) ha) ht
 suffices g: ∀j:ℤ,i≤j→ ∀V:Set F.M,IsCell V→V⊆U→
    V⊆ F.below (t^(j+1)*a)→P (act.e F V x) by
  apply g (max i k) (le_max_left i k) U hu Subset.rfl
  intro q hq
  have hk' :t^(k+1)*a≤ t^(max i k+1)*a:=
    mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ ht.le (by omega)) ha.le
  exact (((h hq).2.trans_le (le_max_right 1 r)).trans
    ((div_lt_iff₀ ha).mp hk)).trans_le hk'
 intro j hj
 induction j,hj using Int.leInduction with
 | base=>
  intro V hv sub high
  exact shell V hv sub i fun q hq=>
    ⟨((le_div_iff₀ ha).mp hi).trans_lt (h (sub hq)).1,high hq⟩
 | succ j hj ih=>
  intro V hv sub high
  have e:t^(j+1)*a≠0:=by positivity
  rw [←act.hcut F hv e]
  apply add
  · exact ih _ (hv.inter (F.below_cell e)) (inter_subset_left.trans sub) inter_subset_right
  · exact shell _ (hv.inter (F.above_cell e)) (inter_subset_left.trans sub) (j+1)
      fun _ hq=>⟨hq.2,high hq.1⟩
namespace World
variable {α:Type} {w:World S p α} {f:α→Ainf p} {k:ℕ}
lemma Forward.wval (h:w.Forward) (F:Frame S) (f):
  w.M.wact.Forward F (w.x.wval f):=by
 intro a ha
 have e:w.M.wact.e F (F.below a) (w.x.wval f)=0:=
  h F _ (F.below_cell ha.ne) ⟨a,ha,fun _ g=>g⟩ f
 simpa only [e,zero_add] using w.M.wact.hsplit F ha.ne (w.x.wval f)
lemma Hit.slope {ha:0<a} (h:w.Hit (.shell p F a ha k) 0 d f)
   (hw:w.Forward) (hd:0≤d) (hf: ∀i j,phi j (f i)= f i):
   w.M.Slope F k d 0 (w.x.wval f):=by
 let l:=WLabel.shell p F a ha k
 have s:=(Model.clears_slope l.cell l.pos).mp h
 refine ⟨hw.wval F f,?_⟩
 intro U hu hb b ht
 rcases le_or_gt b 0 with hb'|hb'
 · exact deep_nonpos hb'
 have hp:PosBand U:=by
   obtain ⟨_,r,g⟩:=hb
   refine ⟨b/(d+1),r,by positivity,fun q hq=>⟨(div_lt_iff₀ (by positivity)).mpr ?_,(g hq).2⟩⟩
   have:0<q.fst:=pos_of_mul_pos_left (by linarith [ht q hq]) hd
   linarith [ht q hq]
 apply w.M.wact.shell_glue ha (q_gt p) hu hp _ (Deep k b) (fun _ _=>Deep.add)
 intro V hv sub j sh
 have t:=Model.scale_pos p j
 have sv:V⊆((p.val:ℝ)^j)•l.U:=by
   intro q hq
   obtain ⟨r,rfl⟩: ∃r,((p.val:ℝ)^j)•r=q:=
    ⟨_,smul_inv_smul₀ t.ne' _⟩
   obtain ⟨g,g'⟩:=sh hq
   rw [zpow_add_one₀ (q_pos p).ne',mul_assoc] at g'
   exact smul_mem_smul_set ⟨(mul_lt_mul_iff_right₀ t).mp g,(mul_lt_mul_iff_right₀ t).mp g'⟩
 rw [←w.M.wact.e_subset F hv (l.cell.smul t) sv]
 have s' :=s.phi j
 rw [mul_zero,w.M.phi_e l.F l.cell,w.x.phi_wval,show (fun i=>phi j (f i))= f from
   funext (fun i=>hf i j)] at s'
 exact s'.deep V hv (hb.mono sub) b (fun q h=>ht q (sub h))
end World
end OAI.NumberTheory.RankCircuits.Spectrum
namespace OAI.NumberTheory.RankCircuits.W
open Real Filter Topology
variable {p:Nat.Primes} {A:Type*} [NormedCommRing A] [WBase A]
 [NormedAlgebra (Cp p) A] {x:W p A} {h:ℝ}
lemma Deep.norm_le {k:ℕ} (hx:Deep k h x):
  ‖ghost 0 x‖ ≤ max (exp (-h)) (((p.val:ℝ)⁻¹)^k):=by
 induction k generalizing x with
 | zero=>rw [pow_zero];exact le_max_of_le_right (norm_ghost_le ..)
 | succ k ih=>
  obtain ⟨y,hy⟩:=head_dvd x
  have h1:=(deep_succ.mp hx).1
  have ht:Deep (k+1) h (head x):=by
    rw [deep_succ,show D (head x)=0 from head_teich x,High,(head_teich x).head]
    exact ⟨h1,deep_zero⟩
  have hd:Deep k h y:=by
    rw [←deep_p_mul,←hy]
    exact hx.sub ht
  nth_rw 1 [sub_eq_iff_eq_add'.mp hy]
  rw [map_add,map_mul,map_natCast]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (le_max_of_le_left h1) ?_)
  rw [norm_p_mul,pow_succ']
  rcases le_max_iff.mp (ih hd) with g|g
  · exact le_max_of_le_left ((mul_le_of_le_one_left (norm_nonneg _)
     (inv_lt_one_of_one_lt₀ (q_gt p)).le).trans g)
  · exact le_max_of_le_right (by gcongr)
lemma norm_le_of_deep (hx: ∀k,Deep k h x):
  ‖ghost 0 x‖ ≤exp (-h):=by
 obtain ⟨k,hk⟩:=((inv_pow_tendsto p).eventually (ge_mem_nhds (exp_pos (-h)))).exists
 exact (hx k).norm_le.trans (max_le le_rfl hk)
end OAI.NumberTheory.RankCircuits.W
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField
open scoped TensorProduct Pointwise
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
namespace Spectrum
variable {S:Scene} {α:Type}
namespace Model
variable (M:Model S (Cp p)) (F:Frame S)
lemma oe_eq (U:Set F.M):
  M.oe (K:=K) F U=Over.lmap (M.wact.e F U).toAddMonoidHom:=
 AddMonoidHom.ext fun _=>
  Over.ext (RingOfIntegers.basis K) fun _=>by simp [coord_oe]
@[simp] lemma oe_tmul (U:Set F.M) (x:W p M.A) (y:𝓞 K):
 M.oe F U (x⊗ₜ y)=M.wact.e F U x⊗ₜ y:=by simp [M.oe_eq]
lemma oe_inter {U V:Set F.M} (hU:IsCell U) (hV:IsCell V) (x:Over K (W p M.A)):
  M.oe F U (M.oe F V x)=M.oe F (U∩V) x:=
 Over.ext (RingOfIntegers.basis K) fun _=>by
  simp only [coord_oe,M.wact.inter F hU hV]
lemma oe_scalar_mul (U:Set F.M) (c:Over K (Ainf p)) (x:Over K (W p M.A)):
  M.oe F U (Over.map (W.scalar M.A) c*x)=
   Over.map (W.scalar M.A) c*M.oe F U x:=by
 induction c using OAI_S2Pin.TensorProduct.inductionWithZero with
 | zero=>simp
 | add _ _ h g=>simp [add_mul,h,g]
 | tmul a b=>
  induction x using OAI_S2Pin.TensorProduct.inductionWithZero with
  | zero=>simp
  | add _ _ h g=>simp only [map_add,mul_add,h,g]
  | tmul d e=>
   rw [Over.map_tmul,Algebra.TensorProduct.tmul_mul_tmul,
    M.oe_tmul,M.oe_tmul,Algebra.TensorProduct.tmul_mul_tmul]
   have eq:=(M.wact.e F U).map_smul a d
   simp only [Algebra.smul_def,M.algebraMap_apply] at eq
   rw [eq]
lemma oe_ofR_mul (U:Set F.M) (c:𝓞 K) (x:Over K (W p M.A)):
  M.oe F U (Over.ofR _ c*x)=Over.ofR _ c*M.oe F U x:=by
 simpa using M.oe_scalar_mul F U (Over.ofR _ c) x
end Model
end Spectrum
namespace WPrism
variable {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
variable {A:Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]
lemma overMap_eq (x:P.T):
  P.overMap A x=Over.map (W.scalar A) (Over.map P.map x):=by
 rw [Over.map_map]
 rfl
variable [IsGalois ℚ K]
lemma mem_branch_self (j:Shift J) (n:ℕ) (x:Over K (W p A)):
  x∈W.branch v j.val^n↔P.overMap A (P.β (j,1))^n∣x:=
 P.mem_branch_pow (j,1) n x
lemma mem_branch_self_test (j:Shift J) (n:ℕ) (c:P.T)
   (hc:Over.ofL K (P.Xi j)^n=P.β (j,1)^n*c) (x:Over K (W p A)):
   x∈W.branch v j.val^n↔
    Over.ofL K (P.wmap A (P.Xi j))^n∣P.overMap A c*x:=by
 rw [P.mem_branch_self]
 have e:Over.ofL K (P.wmap A (P.Xi j))^n=
    P.overMap A c*P.overMap A (P.β (j,1))^n:=by
   rw [mul_comm, ←map_pow (P.overMap A), ←map_mul, ←hc,map_pow,overMap,Over.map_ofL]
 have hr:=(Over.regular_ofL K (P.Xi_regular (A:=A) j)).pow n
 rw [e] at hr ⊢
 constructor
 · exact mul_dvd_mul_left _
 · rintro ⟨z,hz⟩
   exact ⟨z,hr.of_mul_left.left (by simpa [mul_assoc] using hz)⟩
end WPrism
namespace Spectrum
variable {S:Scene} {α γ:Type}
namespace World
variable (w:World S p α)
lemma overVal_const (c:Over K (Ainf p)):
  w.overVal (fun _=>c)=Over.map (W.scalar w.M.A) c:=
 Over.ext (RingOfIntegers.basis K) fun i=>by
  rw [coord_overVal,Over.coord_map, ←w.M.algebraMap_apply]
  exact w.x.wval.commutes _
lemma signal_eq (f:α→𝓞 K):
  w.signal f=w.overVal (fun a=>Over.ofR _ (f a)):=
 Over.ext (RingOfIntegers.basis K) fun _=>by simp [coord_signal,coord_overVal]
lemma signal_const (c:𝓞 K):
  w.signal (fun _=>c)=Over.ofR _ c:=by
 rw [signal_eq,overVal_const,Over.map_ofR]
lemma signal_map (f:α→γ) (g:γ→𝓞 K):
  (w.map f).signal g=w.signal (g∘f):=
 Over.ext (RingOfIntegers.basis K) fun _=>by
  rw [coord_signal]
  refine Eq.trans ?_ (w.coord_signal _ _ _).symm
  exact w.x.wval_map ..
lemma tag_map (f:α→γ) (g:γ→𝓞 K) (v:FinEmb K p) (F:Frame S) (U) (n):
 (w.map f).Tag F U v n g↔w.Tag F U v n (g∘f):=by rw [Tag,signal_map];rfl
variable {w} {v:FinEmb K p} {F:Frame S} {U:Set F.M}
variable [IsGalois ℚ K]
private abbrev j0:WPrism.Shift 0:=⟨0,le_rfl⟩
private lemma tag_test (P:WPrism v 0) (n:ℕ) (c:P.T)
  (hc:Over.ofL K (P.Xi j0)^n=P.β (j0,1)^n*c)
  (f:α→𝓞 K):
  w.Tag F U v n f↔ ∀i,w.Xi n F U
   (fun a=>Over.coord (RingOfIntegers.basis K) i
    (Over.map P.map c*Over.ofR _ (f a))):=by
 have h:=P.mem_branch_self_test j0 n c hc (w.M.oe F U (w.signal f))
 rw [P.overMap_eq, ←w.M.oe_scalar_mul, ←w.overVal_const,
  w.signal_eq, ←map_mul, ←map_pow,Over.ofL_dvd (RingOfIntegers.basis K)] at h
 have hd (x:W p w.M.A):
   P.wmap w.M.A (P.Xi j0)^n∣x↔W.scalar w.M.A (W.xi p)^n∣x:=by
  have hs (z:W p w.M.A):P.wmap _ (P.Xi j0)∣z↔W.scalar _ (W.xi p)∣z:=by
   rw [P.Xi_dvd,W.xi_dvd]
  exact ⟨dvd_trans (pow_dvd_pow_of_dvd ((hs _).mp dvd_rfl) _),
   dvd_trans (pow_dvd_pow_of_dvd ((hs _).mpr dvd_rfl) _)⟩
 simp only [hd,Model.coord_oe,coord_overVal] at h
 rw [Tag,w.signal_eq]
 exact h
variable [PrismAPI]
lemma Carries.tag {w' :World S p γ} {n} {f:α→𝓞 K} {g:γ→𝓞 K}
  (h:w.Carries f w' g) (hu:IsCell U) (hb:HBd U):
  w.Tag F U v n f→w'.Tag F U v n g:=by
 obtain ⟨P,_⟩:=PrismAPI.fine v 0 1 one_pos
 have hd:P.β (j0,1)∣Over.ofL K (P.Xi j0):=by
  rw [←P.prod_beta]
  exact Finset.dvd_prod_of_mem (fun σ=>P.β (j0,σ)) (Finset.mem_univ _)
 obtain ⟨c,hc⟩:=pow_dvd_pow_of_dvd hd n
 rw [tag_test P n c hc,tag_test P n c hc]
 intro hf i
 exact h.xi n F U hu hb
  (fun y=>Over.coord (RingOfIntegers.basis K) i
   (Over.map P.map c*Over.ofR _ y)) (hf i)
theorem tagRules:TagRules S p:=⟨fun h=>h.tag⟩
lemma Tag.subcell {n} {f:α→𝓞 K} (hf:w.Tag F U v n f)
  {V} (hU:IsCell U) (hV:IsCell V) (h:V⊆U):
  w.Tag F V v n f:=by
 obtain ⟨P,_⟩:=PrismAPI.fine v 0 1 one_pos
 obtain ⟨z,hz⟩:=(P.mem_branch_self j0 n _).mp hf
 apply (P.mem_branch_self j0 n _).mpr
 rw [←Set.inter_eq_self_of_subset_left h, ←w.M.oe_inter F hV hU,hz,
  ←map_pow,P.overMap_eq,w.M.oe_scalar_mul]
 exact dvd_mul_right _ _
lemma tag_mul_cancel {c:𝓞 K} (hc:c≠0) (n) (f:α→𝓞 K):
   w.Tag F U v n (fun a=>c*f a)↔w.Tag F U v n f:=by
 obtain ⟨P,_⟩:=PrismAPI.fine v 0 1 one_pos
 simp only [Tag]
 have h (x:Over K (W p w.M.A)):=P.mem_branch_self j0 n x
 dsimp only [j0] at h
 rw [show (fun a=>c*f a)=(fun _=>c)*f from rfl,map_mul,signal_const,
   w.M.oe_ofR_mul,h,h]
 constructor
 · intro hx
   apply P.beta_cancel _ (Over.ofR _ c)
   · rw [P.eval_ofR]
     exact (map_ne_zero _).mpr ((map_ne_zero _).mpr (fun e=>hc (Subtype.ext e)))
   · simpa [WPrism.overMap] using hx
 · exact fun hx=>dvd_mul_of_dvd_right hx _
end World
end Spectrum
namespace W
variable {A:Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]
def overPhi (i:ℤ):Over K (W p A) →+* Over K (W p A):=
 Over.map (phi i).toRingHom
omit [NumberField K] in
lemma overPhi_neg (i) (x:Over K (W p A)):
  overPhi (-i) (overPhi i x)=x:=by
 induction x using OAI_S2Pin.TensorProduct.inductionWithZero with
 | tmul a b=>simp [overPhi,phi_phi]
 | _=>simp_all
omit [NumberField K] in
lemma overPhi_eval (v:FinEmb K p) (i j) (x:Over K (W p A)):
  branchEval v j (overPhi i x)=branchEval v (j+i) x:=by
 induction x using OAI_S2Pin.TensorProduct.inductionWithZero with
 | tmul a b=>simp [overPhi]
 | _=>simp_all
omit [NumberField K] in
private lemma overPhi_branch_imp {v:FinEmb K p} {j n} {x:Over K (W p A)} (i)
  (h:x∈branch v (j+i)^n):
  overPhi i x∈branch v j^n:=by
 have e:Ideal.map (overPhi i) (branch (A:=A) v (j+i))≤branch v j:=by
  rw [Ideal.map_le_iff_le_comap]
  intro y hy
  rwa [Ideal.mem_comap,mem_branch,overPhi_eval, ←mem_branch]
 exact (pow_le_pow_left' e n) (by rw [←Ideal.map_pow];exact Ideal.mem_map_of_mem _ h)
omit [NumberField K] in
lemma overPhi_branch (v:FinEmb K p) (i j n) (x:Over K (W p A)):
  overPhi i x∈branch v j^n↔x∈branch v (j+i)^n:=by
 refine ⟨fun h=> ?_,overPhi_branch_imp _⟩
 rw [←overPhi_neg i x]
 exact overPhi_branch_imp _ (by simpa)
end W
namespace Spectrum
variable {S:Scene} {α:Type} (M:Model S (Cp p)) (w:World S p α)
lemma Model.oe_phi (F:Frame S) {U} (h:IsCell U) (i:ℤ) (x:Over K (W p M.A)):
  W.overPhi i (M.oe F U x)=M.oe F (((p.val:ℝ)^i)•U) (W.overPhi i x):=by
 induction x using OAI_S2Pin.TensorProduct.inductionWithZero with
 | tmul a b=>simp [W.overPhi,M.phi_e F h]
 | _=>simp_all
@[simp] lemma World.overPhi_signal (f:α→𝓞 K) (i):
  W.overPhi i (w.signal f)=w.signal f:=
 Over.ext (RingOfIntegers.basis K) fun _=>by
  simp [W.overPhi,coord_signal,Model.Symbol.phi_wval]
lemma World.tag_iff_shift (F:Frame S) {U} (h:IsCell U) (v:FinEmb K p)
  (n:ℕ) (i:ℤ) (f:α→𝓞 K):
  w.Tag F (((p.val:ℝ)^i)•U) v n f↔
   w.M.oe F U (w.signal f)∈W.branch v i^n:=by
 simpa only [w.M.oe_phi F h,overPhi_signal,Tag,zero_add] using
  W.overPhi_branch v i 0 n (w.M.oe F U (w.signal f))
end Spectrum
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Analytic
open DeskTheory Sharp Real NumberField Module Filter
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] {S:Scene}
structure Caps (P:Setup F S) (ι:K →+* F) (m:ℕ) (T:ℝ):Prop where
 cube (x:Batch P K) (b:Band) (ratio:b.b≤2*b.a)
   (tag:x.Tagged ι b m) (w:ℝ) (hw:x.Cube w):
  x.e≤ finrank ℚ K*(w+T*exp (-w)-rdLog K/2)-m*b.ell
 rms (x:Batch P K) (b:Band) (ratio:b.b≤2*b.a)
   (tag:x.Tagged ι b m) (w:Arch K→ℝ)
   (hw: ∀a σ,RMS (fun i↦har σ (x.signal a i)) (exp (w σ))):
  x.e≤(∑σ,(w σ+T*exp (-w σ)+HR.gaussianVol-rdLog K/2))-m*b.ell
def Coarse (P:Setup F S) (ι:K →+* F):Prop:=
 ∃C:ℝ, ∀ᶠ t:ℝ in atTop, ∀m:ℕ,(∃k:ℕ,m=2^k)→
  exp (0.4*t)≤ m→(m:ℝ)≤2*exp (t/2)→
  ∀ᶠ w:ℝ in atTop,
   ∃b:Band, ∃x:Batch P K,
    |b.a-exp t| ≤exp (-2*t)∧
    |b.b-1.5*exp t| ≤exp (-2*t)∧
    x.Cube w∧x.Tagged ι b m∧
    finrank ℚ K*(w-rdLog K/2)-m*b.ell-exp (-t)≤x.e∧
    x.excess b m≤C*m^2*exp (-t)*t
def Calibrated (P:Setup F S) (ι:K →+* F):Prop:=
 ∀(m:ℕ) (δ B ε:ℝ),0< m→0< δ→0< ε→
  ∀ᶠ w:ℝ in atTop,
   ∀(b:Band),δ≤b.a→b.a≤B→b.b≤2*b.a→δ≤b.b-b.a→
   ∀(x:Batch P K),x.Cube w→x.Tagged ι b m→
    m^2*b.target K- ε*(1+ |x.e-finrank ℚ K*w|)≤x.excess b m
class Destruction (P:Setup F S):Prop where
 caps {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
  (ι:K →+* F) (m:ℕ): ∃T:ℝ,0≤T∧Caps P ι m T
 eliminate {K:Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  (ι:K →+* F):
  Coarse P ι→Calibrated P ι∧PNT.Effective
end OAI.NumberTheory.RankCircuits.Analytic
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module Real DeskTheory Sharp
def Band.overlapMu (A B:Band) (r:ℝ):ℝ:=
 max 0 ((max (r*A.a) B.a)⁻¹-(min (r*A.b) B.b)⁻¹)
namespace Analytic
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] {S:Scene}
namespace Local
def mod (q:ℕ) (x:𝓞 K) (i:Free.ChooseBasisIndex ℤ (𝓞 K)):ZMod q:=
 (RingOfIntegers.basis K).repr x i
def AddBound {α:Type} {P:Setup F S} (x:Desk P α)
  (v:FinPlace F) (k:ℕ) (s:ℝ) (f:α→𝓞 K) (b:ℝ):Prop:=
 ∀t,x.ctx.Q (some v) 0 (t+Flow.Test.exact s (mod (v.1.val^k)∘f))≤
  x.ctx.Q (some v) 0 t+b
end Local
structure RebatesAt (P:Setup F S) (K:Type) [Field K] [NumberField K]
  (p:Nat.Primes) (v:FinEmb F p):Prop where
 tag {α:Type} (x:Desk P α) (A:Band) (hA:A.b≤2*A.a)
   (m:ℕ) (ι:K →+* F) (f:α→𝓞 K) (tag:PowerTag ι A m x f)
   (s:ℝ) (h:0< s) (hs:s*A.b<log p.val):
  Local.AddBound x ⟨p,v⟩ m s f
   (s*(finrank ℚ K*m*log p.val-m*A.ell))
 multi {I α:Type} [Fintype I] (x:Desk P α)
   (A:I→Band) (B:Band)
   (hA: ∀i,(A i).b≤2*(A i).a)
   (hB:B.b≤2*B.a)
   (sep:Pairwise (fun i j↦(A i).b<(A j).a∨(A j).b<(A i).a))
   (lt: ∀i,(A i).b<B.a)
   (m:I→ℕ) (n:ℕ)
   (ι:I→K →+* F) (κ:K →+* F)
   (f g:α→𝓞 K)
   (hf: ∀i,PowerTag (ι i) (A i) (m i) x f)
   (hg:PowerTag κ B n x g)
   (k:ℕ) (hk:k=n+ ∑i,m i)
   (s:ℝ) (h:0< s) (hs:k*log p.val< s*B.a)
   (J:I→Finset ℕ) (pos: ∀i, ∀j∈J i,0<j)
   (hit: ∀i, ∀j∈J i, ∀a:𝓞 K,
    ‖v (κ a)-v (ι i a)^(p.val^j)‖ <1):
  Local.AddBound x ⟨p,v⟩ k s (f-g)
   (s*(finrank ℚ K*k*log p.val)-
    n*log p.val* ∑i,(m i:ℝ)* ∑j∈J i,(A i).overlapMu B ((p.val:ℝ)^j))
class Rebates (P:Setup F S):Prop where
 rebate (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
  (p:Nat.Primes) (hp: ¬(p.val:ℤ)∣discr K)
  (v:FinEmb F p):RebatesAt P K p v
end Analytic
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Desk
open Spectrum
open scoped NumberField
variable {S:Scene} {K α β:Type} [Field K] [NumberField K] {P:Setup K S}
 {x:Desk P α} {y:Desk P β} [WAPI]
section
variable [IsGalois ℚ K] {f:α→𝓞 K} {g:β→𝓞 K}
lemma Tag.carry {b:Band} (h:x.Tag b f) (hc:x.Carries f y g):y.Tag b g:=
 fun v F j hj=>World.TagRules.carries_tag (hc v) (F.slab_cell j)
  ⟨j.a,j.b,subset_rfl⟩ (h v F j hj)
lemma Tagged.carry {e:Entry K} (h:x.Tagged e f) (hc:x.Carries f y g):y.Tagged e g:=
 fun v F j hj=>World.TagRules.carries_tag (hc v) (F.slab_cell j)
  ⟨j.a,j.b,subset_rfl⟩ (h v F j hj)
end
lemma SubTagged.carry {L:Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {ι:L →+* K} {e:Entry L} {f:α→𝓞 L} {g:β→𝓞 L}
  (h:x.SubTagged ι e f) (hc:x.Carries f y g):y.SubTagged ι e g:=
 fun v F j hj=>World.TagRules.carries_tag (hc v) (F.slab_cell j)
  ⟨j.a,j.b,subset_rfl⟩ (h v F j hj)
end OAI.NumberTheory.RankCircuits.DeskTheory.Desk
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Spectrum Set
open scoped Pointwise
lemma mem_of_sep {K α:Type*} [Field K] [Finite α] (M:Subalgebra K (α→K))
  (f:α→K) (sep: ∀a b,f a≠f b→ ∃g∈M,g a≠g b):
  f∈M:=by
 classical
 have build (s:Finset α): ∃g∈M, ∀a∈ s,g a= f a:=by
  induction s using Finset.induction_on with
  | empty=>exact ⟨0,M.zero_mem,by simp⟩
  | @insert a s _ ih=>
   obtain ⟨g,hg,hg'⟩:=ih
   by_cases eq:g a= f a
   · exact ⟨g,hg,(Finset.forall_mem_insert ..).mpr ⟨eq,hg'⟩⟩
   have localize (b:s): ∃u∈M,u a=1∧u b=0:=by
     obtain ⟨t,ht,ne⟩: ∃t∈M,t a≠t b:=by
       by_cases ef:f a= f b
       · exact ⟨g,hg,by rwa [hg' _ b.property, ←ef]⟩
       exact sep a b ef
     refine ⟨(t a-t b)⁻¹•(t-algebraMap K _ (t b)),
       M.smul_mem (M.sub_mem ht (M.algebraMap_mem _)) _, ?_, ?_⟩
     · exact inv_mul_cancel₀ (sub_ne_zero.mpr ne)
     · change _*(t b-t b)=0
       rw [sub_self,mul_zero]
   choose u hu ua uz using localize
   refine ⟨g+(f a-g a)• ∏b,u b,
     M.add_mem hg (M.smul_mem (M.prod_mem (fun b _=>hu b)) _),
     (Finset.forall_mem_insert ..).mpr ⟨?_, ?_⟩⟩
   · simp [ua]
   · intro b hb
     have h:(∏c,u c) b=0:=by
       rw [Finset.prod_apply]
       exact Finset.prod_eq_zero (Finset.mem_univ (⟨b,hb⟩:s)) (uz _)
     rw [Pi.add_apply,Pi.smul_apply,h,smul_zero,add_zero,hg' _ hb]
 let:=Fintype.ofFinite α
 obtain ⟨g,hg,hg'⟩:=build Finset.univ
 rwa [←funext (fun a=>hg' a (Finset.mem_univ _))]
namespace DC
variable {S:Scene}
def Negative {E:Type} (U:Set (FloorSpace E)):Prop:=
 ∃a,a<0∧ ∀q∈U,q.fst<a
lemma negative_smul {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U:Set (FloorSpace E)} (h:Negative U) {r:ℝ} (hr:0<r):Negative (r•U):=by
 obtain ⟨a,ha,h⟩:=h
 exact ⟨_,mul_neg_of_pos_of_neg hr ha,
  by rintro _ ⟨_,hq,rfl⟩;exact mul_lt_mul_of_pos_left (h _ hq) hr⟩
lemma pos_smul {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U:Set (FloorSpace E)} (h:PosBand U) {r:ℝ} (hr:0<r):PosBand (r•U):=by
 obtain ⟨a,b,ha,h⟩:=h
 exact ⟨_,r*b,mul_pos hr ha,
  by
    rintro _ ⟨_,hq,rfl⟩
    exact ⟨mul_lt_mul_of_pos_left (h hq).1 hr,mul_lt_mul_of_pos_left (h hq).2 hr⟩⟩
variable (F:Frame S)
def left (a:ℝ):=half F.H a
def right (a:ℝ):=half (-F.H) (-a)
lemma mem_left (a:ℝ) (q:F.M):q∈left F a↔q.fst<a:=by
 rw [left,mem_half,F.inner_H]
lemma mem_right (a:ℝ) (q:F.M):q∈right F a↔a<q.fst:=by
 rw [right,mem_half,inner_neg_left,F.inner_H,neg_lt_neg_iff]
lemma left_cell {a:ℝ} (ha:a≠0):IsCell (left F a):=isCell_half _ ha
lemma right_cell {a:ℝ} (ha:a≠0):IsCell (right F a):=
 isCell_half _ (neg_ne_zero.mpr ha)
variable {K A:Type*} [CommRing K] [CommRing A] [Algebra K A] (e:Action S K A)
lemma split {a:ℝ} (ha:a≠0) (x):
  e.e F (left F a) x+e.e F (right F a) x=x:=by
 have c:IsCut univ F.H a:=⟨.univ,F.H_ne_zero,fun _=>ha⟩
 simpa only [left,right,univ_inter,e.univ] using e.cut F c x
def Up (x:A):Prop:= ∀U,IsCell U→Negative U→e.e F U x=0
lemma stays {x:A} (hx:Up F e x) {a:ℝ} (ha:a<0):
  e.e F (right F a) x=x:=by
 have h:=split F e ha.ne x
 rwa [hx _ (left_cell F ha.ne) ⟨_,ha,fun _=>(mem_left F a _).mp⟩,zero_add] at h
lemma far_mul {x y:A} {U} (c:IsCell U) {a b d:ℝ}
   (ha:a≠0) (hb:b≠0) (hd:d≠0)
   (hu: ∀q∈U,q.fst<d) (hs:d≤a+b)
   (hx:e.e F (right F a) x=x) (hy:e.e F (right F b) y=y):
   e.e F U (x*y)=0:=by
 refine e.disjoint_range F c (right_cell F hd) (disjoint_left.mpr ?_)
   (e.mul F (right_cell F ha) (right_cell F hb) (right_cell F hd) ?_ hx hy)
 · exact fun _ hq h=>(hu _ hq).not_gt ((mem_right F d _).mp h)
 · rintro _ ⟨_,hq,_,hr,rfl⟩
   rw [mem_right] at hq hr ⊢
   exact hs.trans_lt (add_lt_add hq hr)
def ups:Subalgebra K A:={
 carrier:={x | Up F e x}
,add_mem' hx hy U c h:=by rw [map_add,hx U c h,hy U c h,add_zero]
 mul_mem' hx hy U c:=by
  rintro ⟨d,hd,h⟩
  have a:=div_neg_of_neg_of_pos hd (show (0:ℝ)<2 from zero_lt_two)
  exact far_mul F e c a.ne a.ne hd.ne h (by rw [add_halves])
   (stays F e hx a) (stays F e hy a)
 algebraMap_mem' k U c:=by
  rintro ⟨d,hd,h⟩
  have h0:0∉U:=fun hg=>hd.not_gt (h _ hg)
  rw [Algebra.algebraMap_eq_smul_one,map_smul,e.one_zero F c h0,smul_zero] }
def Static (x:A):Prop:=
 Up F e x∧ ∀U,IsCell U→PosBand U→e.e F U x=0
lemma tail {x:A} (hx:Static F e x) {a b:ℝ} (ha:0<a) (hb:0<b):
  e.e F (right F b) (e.e F (right F a) x)=e.e F (right F a) x:=by
 have h:=split F e hb.ne' (e.e F (right F a) x)
 have c:=(left_cell F hb.ne').inter (right_cell F ha.ne')
 have p:PosBand (left F b∩right F a):=
  ⟨a,b,ha,fun _ ⟨h,g⟩=>⟨(mem_right F _ _).mp g,(mem_left F _ _).mp h⟩⟩
 rwa [e.inter F (left_cell F hb.ne') (right_cell F ha.ne'),hx.2 _ c p,zero_add] at h
lemma comm {U V} (c:IsCell U) (d:IsCell V) (x:A):
  e.e F U (e.e F V x)=e.e F V (e.e F U x):=by
 rw [e.inter F c d,e.inter F d c,inter_comm]
lemma static_mul {x y:A} (hx:Static F e x) (hy:Static F e y):
   Static F e (x*y):=by
 refine ⟨(ups F e).mul_mem hx.1 hy.1, ?_⟩
 rintro U c ⟨a,b,ha,h⟩
 let d:=max b 1
 have hd:0<d:=lt_max_of_lt_right zero_lt_one
 have hu: ∀q∈U,q.fst<d:=fun q hq=>(h hq).2.trans_le (le_max_left ..)
 have hp:=add_pos hd zero_lt_one
 have hn:(-1:ℝ)<0:=neg_one_lt_zero
 have ht:=half_pos ha
 rw [←split F e ht.ne' x,add_mul,map_add]
 rw [far_mul F e c hp.ne' hn.ne hd.ne' hu (by linarith)
   (tail F e hx ht hp) (stays F e hy.1 hn),add_zero]
 rw [←split F e ht.ne' y,mul_add,map_add]
 have l:=left_cell F ht.ne'
 have hstay:=comm F e (right_cell F hn.ne) l x
 rw [stays F e hx.1 hn] at hstay
 rw [far_mul F e c hn.ne hp.ne' hd.ne' hu (by linarith)
   hstay (tail F e hy ht hp),add_zero]
 refine e.disjoint_range F c (left_cell F ha.ne') (disjoint_left.mpr ?_)
   (e.mul F l l (left_cell F ha.ne') ?_ (e.idempotent F l x) (e.idempotent F l y))
 · exact fun _ hq hh=>(h hq).1.not_gt ((mem_left F ..).mp hh)
 · rintro _ ⟨q,hq,r,hr,rfl⟩
   rw [mem_left] at hq hr ⊢
   exact (add_lt_add hq hr).trans_le (add_halves a).le
def statics:Subalgebra K A:={
 carrier:={x | Static F e x}
,add_mem' hx hy:=⟨(ups F e).add_mem hx.1 hy.1,fun U c h=>by
  rw [map_add,hx.2 U c h,hy.2 U c h,add_zero]⟩
 mul_mem' :=static_mul F e
 algebraMap_mem' k:=⟨(ups F e).algebraMap_mem k,by
  rintro U c ⟨a,b,ha,h⟩
  have h0:0∉U:=fun hg=>ha.not_gt (h hg).1
  rw [Algebra.algebraMap_eq_smul_one,map_smul,e.one_zero F c h0,smul_zero]⟩ }
end DC
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
namespace OAI.NumberTheory.RankCircuits.Spectrum.World
open Set DeskTheory.Proof
open scoped Pointwise
variable {S:Scene} {p:Nat.Primes} {α β:Type} (w:World S p α)
lemma proj_ghost_dc (F:Frame S) {U} (c:IsCell U) (f) (j:ℤ):
  W.ghost j (w.proj F U f)=
  w.M.act.e F (((p.val:ℝ)^j)•U) (w.x.val (fun a=>W.ghost j (f a))):=
 (w.M.ghost_e F c _ j).trans (congrArg _ (w.x.ghost_wval f j))
lemma vanishA_int (F:Frame S) {U} (c:IsCell U) (f:α→ℤ)
  (h:w.proj F U (fun a=>(f a:Ainf p))=0):
  w.M.act.e F U (w.x.val (fun a=>(f a:Cp p)))=0:=by
 have hh:=congrArg (W.ghost 0) h
 rwa [w.proj_ghost_dc F c,zpow_zero,one_smul,map_zero,
  show (fun a=>W.ghost 0 (f a:Ainf p))=(fun a=>(f a:Cp p)) from
   funext fun _=>map_intCast ..] at hh
lemma forward_of_sep [Finite α]
  (sep: ∀(F:Frame S) (a b:α),a≠b→
   ∃g:α→Cp p,DC.Up F w.M.act (w.x.val g)∧g a≠g b):
  w.Forward:=by
 intro F U c h f
 refine W.ext fun j=> ?_
 rw [w.proj_ghost_dc F c,map_zero]
 have r:=Model.scale_pos p j
 have hg:=mem_of_sep ((DC.ups F w.M.act).comap w.x.val)
  (fun a=>W.ghost j (f a))
  (fun a b hn=>sep F a b (by rintro rfl;exact hn rfl))
 exact hg _ (c.smul r) (DC.negative_smul h r)
def Vanish (f:α→β):Prop:=
 ∀(F:Frame S) (U:Set F.M),IsCell U→PosBand U→
  ∀g:β→Ainf p,w.proj F U (g∘f)=0
lemma vanish_of_static_sep [Finite α] {f:α→β}
  (sep: ∀(F:Frame S) (a b:α),f a≠f b→
   ∃g:α→Cp p,DC.Static F w.M.act (w.x.val g)∧g a≠g b):
  w.Vanish f:=by
 intro F U c h g
 refine W.ext fun j=> ?_
 rw [w.proj_ghost_dc F c,map_zero]
 have r:=Model.scale_pos p j
 have hg:=mem_of_sep ((DC.statics F w.M.act).comap w.x.val)
  (fun a=>W.ghost j (g (f a)))
  (fun a b hn=>sep F a b (fun eq=>hn (congrArg (fun x=>W.ghost j (g x)) eq)))
 exact hg.2 _ (c.smul r) (DC.pos_smul h r)
variable {w}
lemma Forward.up_dc [Finite α] (hw:w.Forward) (F:Frame S) (g:α→Cp p):
  DC.Up F w.M.act (w.x.val g):=by
 classical
 exact mem_of_sep ((DC.ups F w.M.act).comap w.x.val) g fun a b hab=>
  let t (x:α):ℤ:=if g x= g a then 1 else 0
  ⟨fun x=>(t x:Cp p),
    fun U c h=>w.vanishA_int F c t (hw F U c h _),by simp [t,hab.symm]⟩
lemma Vanish.comp {γ:Type} {f:α→β}
  (h:w.Vanish f) (g:β→γ):w.Vanish (g∘f):=
 fun F U c p l=>h F U c p (l∘g)
lemma Vanish.carry {γ:Type} {w' :World S p γ} {f:α→β} {g:γ→β}
  (h:w.Vanish f) (hc:w.Carries f w' g):w'.Vanish g:=
 fun F U c p l=>hc.zero F U c p.hBd l (h F U c p l)
lemma vanish_of_sep [Finite α] (hw:w.Forward) {f:α→β}
  (sep: ∀(F:Frame S) (a b:α),f a≠f b→ ∃g:α→ℤ,g a≠g b∧
    ∀U,IsCell U→PosBand U→w.proj F U (fun i=>(g i:Ainf p))=0):
  w.Vanish f:=by
 apply vanish_of_static_sep
 intro F a b hab
 obtain ⟨g,ne,h⟩:=sep F a b hab
 exact ⟨fun i=>(g i:Cp p),
  ⟨hw.up_dc F _,fun U c p=>w.vanishA_int F c g (h U c p)⟩,
  fun e=>ne (Int.cast_injective e)⟩
theorem vanish_int_iff [Finite α] (hw:w.Forward) (f:α→ℤ):
   w.Vanish f↔ ∀F U,IsCell U→PosBand U→
    w.proj F U (fun a=>(f a:Ainf p))=0:=
 ⟨fun h F U c p=>h F U c p Int.cast,
   fun h=>vanish_of_sep hw (fun F _ _ ne=>⟨_,ne,h F⟩)⟩
lemma vanish_proj_of_slabs (F:Frame S) {g:α→Ainf p}
  (h: ∀b,w.proj F (F.slab b) g=0)
  (G:Frame S) {U} (c:IsCell U) (hp:PosBand U):
  w.proj G U g=0:=by
 obtain ⟨a,b,ha,hb⟩:=hp
 let k:Band:=⟨a,max b (a+1),ha,lt_max_of_lt_right (by linarith)⟩
 have sub:U⊆ G.slab k:=fun _ hx=>⟨(hb hx).1,(hb hx).2.trans_le (le_max_left ..)⟩
 have h0:w.M.wact.e G (G.slab k) (w.x.wval g)=0:=
  (w.M.wact.cross_eq (G.slab_tandem F k) _).trans (h k)
 have:=congrArg (w.M.wact.e G U) h0
 rw [w.M.wact.inter G c (G.slab_cell k),inter_eq_left.mpr sub,map_zero] at this
 exact this
lemma Vanish.separate {f:α→β} (h:w.Vanish f)
  (F:Frame S) {a b} (ne:f a≠f b):
  ∃g:α→ℤ,g a≠g b∧
   ∀U,IsCell U→PosBand U→w.proj F U (fun i=>(g i:Ainf p))=0:=by
 classical
 let t (x:β):ℤ:=if x= f b then 1 else 0
 exact ⟨t∘f,by simp [t,ne],fun U c hp=>h F U c hp (fun x=>(t x:Ainf p))⟩
lemma Vanish.prod [Finite α] {γ:Type} {f:α→β} {g:α→γ}
  (hf:w.Vanish f) (hg:w.Vanish g) (hw:w.Forward):
  w.Vanish (fun a=>(f a,g a)):=
 vanish_of_sep hw fun F a b ne=>by
  by_cases h:f a= f b
  · exact hg.separate F (fun h'=>ne (Prod.ext h h'))
  · exact hf.separate F h
lemma vanish_pi [Finite α] {I:Type} {X:I→Type} (hw:w.Forward) {f:α→ ∀i,X i}
  (h: ∀i,w.Vanish (fun a=>f a i)):w.Vanish f:=
 vanish_of_sep hw fun F _ _ ne=>by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp ne
  exact (h i).separate F hi
lemma vanish_const [Finite α] (b:β):w.Vanish (fun _=>b):=
 vanish_of_static_sep w fun _ _ _ ne=>(ne rfl).elim
private lemma deepZero (k:ℕ) (h:ℝ):
  W.Deep k h (0:W p w.M.A):=by
 have e:W.D (0:W p w.M.A)=0:=by
  apply W.seq_inj
  rw [W.seq_D,map_zero,W.delta_zero]
 intro m _ j _
 rw [Function.iterate_fixed e,map_zero,norm_zero]
 exact (Real.exp_pos _).le
lemma Vanish.quiet {f:α→β} (h:w.Vanish f):w.Quiet f:=by
 intro l k F U c p
 exact ⟨1,zero_lt_one,by rw [h F U c p l];exact deepZero (w:=w) k 1⟩
end OAI.NumberTheory.RankCircuits.Spectrum.World
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Desk
open Spectrum
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {α A B:Type} {x:Desk P α}
lemma Vanish.world {f:α→A} (h:x.Vanish f) (v:FinPlace K):
 (x.world v).Vanish f:=h v
lemma vanish_const (x:Desk P α) (a:A):x.Vanish (fun _=>a):=
 have:=x.finite
 fun _=>World.vanish_const _
variable [Probing P]
lemma vanish_int_iff (x:Desk P α) (f:α→ℤ):
  x.Vanish f↔ ∀v F U,IsCell U→PosBand U→
   (x.world v).proj F U (fun a=>(f a:Ainf v.1))=0:=
 have:=x.finite
 forall_congr' fun v=>World.vanish_int_iff (x.forward v) f
lemma Vanish.prod {f:α→A} {g:α→B}
  (hf:x.Vanish f) (hg:x.Vanish g):
  x.Vanish (fun a=>(f a,g a)):=
 have:=x.finite
 fun v=>(hf.world v).prod (hg.world v) (x.forward v)
lemma vanish_pi {I:Type} {X:I→Type} {f:α→ ∀i,X i}
  (h: ∀i,x.Vanish (fun a=>f a i)):x.Vanish f:=
 have:=x.finite
 fun v=>World.vanish_pi (x.forward v) (fun i=>(h i).world v)
variable [Grading P]
lemma H_zero_of_vanish {f:α→A} (v:FinPlace K)
  (h:(x.world v).Vanish f):x.H f=0:=by
 obtain ⟨y,hy⟩:=Grading.image x f
 rw [←hy.e]
 apply Probing.quiet y v
 have:=y.nonempty
 obtain ⟨g,hg⟩:=
  (show Function.Injective ((↑):Set.range f→A) from Subtype.val_injective).hasLeftInverse
 rw [←hg.id]
 exact ((h.carry (hy.carry v)).comp g).quiet
lemma Vanish.H_zero {f:α→A} (h:x.Vanish f):x.H f=0:=
 H_zero_of_vanish Classical.ofNonempty (h.world _)
end OAI.NumberTheory.RankCircuits.DeskTheory.Desk
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Flow
namespace Deck
variable {F:Flow} {A B:Type}
structure Under (x y:Deck F A):Prop where
 support:x.support⊆y.support
 joint (z:F.Ctx) {B:Type} (h:A→z.Ω→B):
  ((x.prod (mk z 0 id)).push (Function.uncurry h)).ent≤
   ((y.prod (mk z 0 id)).push (Function.uncurry h)).ent
variable {x y z:Deck F A}
theorem Under.refl (x:Deck F A):Under x x:=⟨subset_rfl,fun _ _ _=>le_rfl⟩
theorem Under.trans (h:Under x y) (k:Under y z):Under x z:=
 ⟨h.support.trans k.support,fun d _ f=>(h.joint d f).trans (k.joint d f)⟩
section
variable [Laws F]
theorem under_mk (c c' :F.Ctx) (s s') (f:c.Ω→A) (g:c'.Ω→A):
   (mk c s f).Under (mk c' s' g)↔c.Dom f c' g:=by
 constructor
 · intro h
   exact ⟨h.support,fun d _ k=>by simpa only [prod_mk,push_mk,ent_mk] using! h.joint d k⟩
 · intro h
   exact ⟨h.1,fun d _ k=>by rw [prod_mk,prod_mk,push_mk,push_mk,ent_mk,ent_mk];exact h.2 d k⟩
theorem Under.le [AddCommGroup A] (h:Under x y):x≤y:=by
 obtain ⟨c,s,f,rfl⟩:=x.exists_mk
 obtain ⟨c',s',g,rfl⟩:=y.exists_mk
 rw [under_mk] at h
 exact mk_le h _ _
theorem Under.push (h:Under x y) (k:A→B):(x.push k).Under (y.push k):=by
 obtain ⟨c,s,f,rfl⟩:=x.exists_mk
 obtain ⟨c',s',g,rfl⟩:=y.exists_mk
 rw [under_mk] at h
 rw [push_mk,push_mk,under_mk]
 exact ⟨by rw [Set.range_comp,Set.range_comp];exact Set.image_mono h.1,
  fun d _ w=>h.2 d (w∘k)⟩
theorem Under.map [AddCommGroup A] [AddCommGroup B] (h:Under x y) (f:A →+B):
 (x.map f).Under (y.map f):=h.push _
private theorem k_under [AddCommGroup A] [AddCommGroup B]
  (p:Packet F A) (f:A →+B) {r:Request F} {ε}
  (g:Grade p.desk (f∘p.signal) r ε):
  (g.kDeck p f).Under p.deck:=
 Under.push ((under_mk _ _ 0 0 _ _).mpr g.k_dom) p.signal
end
variable [Good F]
theorem pack_under (x:Deck F A):
  ∃p:Packet F A,p.deck.Under x∧p.deck.ent=x.ent:=by
 obtain ⟨c,s,f,rfl⟩:=x.exists_mk
 obtain ⟨p,h,e,-⟩:=Good.pack c f
 rw [ent_mk]
 exact ⟨p,(under_mk ..).mpr h,p.ent_deck.trans e⟩
theorem kernel_under [AddCommGroup A] [AddCommGroup B] (x:Deck F A) (f:A →+B):
  ∃k,Kernel x f k∧k.Under x:=by
 obtain ⟨p,h,eq⟩:=x.pack_under
 obtain ⟨g⟩:=Good.grade p.desk (f∘p.signal) (.nil F) _ zero_lt_one
 have hk:=g.k_kernel p f
 have u:=(k_under p f g).trans h
 exact ⟨_,⟨u.le,hk.zero,eq.ge.trans
  (hk.size.trans (add_le_add_right (ent_mono (h.map f).le) _))⟩,u⟩
end Deck
end OAI.NumberTheory.RankCircuits.Flow
end
end
end
