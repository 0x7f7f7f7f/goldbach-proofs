import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P072
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
variable {I:NSA.Obj.{0}}
abbrev landSpace (p:HPrime) :
    Context ((ρ:(_:(_:(_:(_:Unit)×StationField)×Nat.Primes)×ℕ)×ℝ) ×
      ((p:Nat.Primes)→Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)):=(adLand (adLand (adLand (adLand (adLand start z.k) p) z.n) z.bar) (maps z))
abbrev landAxis (p:HPrime) (I:NSA.Obj.{0}):=(adLand (z.landSpace p) I)
abbrev Cell (p:HPrime):=(z.chip p).El
def parcel (p:HPrime) (I:NSA.Obj.{0}):=(by refine (obj (z.landAxis p I) ?_);exact (fun ρ=>∀ c:(ρ.1.2 ρ.1.1.1.1.2).Chip,c.P.Rack ρ.2))
abbrev Land (p:HPrime) (I:NSA.Obj.{0}):=(z.parcel p I).El
def vec (c:z.Cell p) (I:NSA.Obj.{0}):=(by refine (obj (adLand (z.landAxis p I) c) ?_);exact (fun ρ=>Atlas.Chip.Vec ρ.2 ρ.1.2))
def sea:z.Land p I:=(by refine (imLand (z.landAxis p I) _).pick ?_;exact (fun ρ=>Atlas.sea (ρ.1.2 ρ.1.1.1.1.2) ρ.2))
def earth:z.Land p I:=(by refine (imLand (z.landAxis p I) _).pick ?_;exact (fun ρ=>Atlas.earth (ρ.1.2 ρ.1.1.1.1.2) ρ.2))
namespace LandLift
universe u
variable {Γ:Type u} (C:Context Γ) (A:Γ→Type)
abbrev Carrier:=(obj C A).El
variable [∀ t,Lattice (A t)]
instance:LE (Carrier C A):=⟨fun X Y=>(by refine (pred (adLand (adLand C X) Y) ?_);exact (fun ρ=>ρ.1.2≤ρ.2))⟩
instance:Min (Carrier C A):=⟨fun X Y=>(by refine (imLand (adLand (adLand C X) Y) _).pick ?_;exact (fun ρ=>ρ.1.2⊓ρ.2))⟩
instance:Max (Carrier C A):=⟨fun X Y=>(by refine (imLand (adLand (adLand C X) Y) _).pick ?_;exact (fun ρ=>ρ.1.2⊔ρ.2))⟩
set_option maxHeartbeats 1600000 in
instance:Lattice (Carrier C A) where
  sup:=max
  inf:=min
  le_refl:=by intro X;refine (askLand (adLand C X) _).use ?_;intro t;exact le_refl _
  le_trans:=by intro X Y Z;refine (askLand (adLand (adLand (adLand C X) Y) Z) _).use ?_;intro t;exact le_trans
  le_antisymm:=by intro X Y;refine (askLand (adLand (adLand C X) Y) _).use ?_;intro t;exact le_antisymm
  inf_le_left:=by intro X Y;refine (askLand (adLand (adLand C X) Y) _).use ?_;intro t;exact inf_le_left
  inf_le_right:=by intro X Y;refine (askLand (adLand (adLand C X) Y) _).use ?_;intro t;exact inf_le_right
  le_inf:=by intro X Y Z;refine (askLand (adLand (adLand (adLand C X) Y) Z) _).use ?_;intro t;exact le_inf
  le_sup_left:=by intro X Y;refine (askLand (adLand (adLand C X) Y) _).use ?_;intro t;exact le_sup_left
  le_sup_right:=by intro X Y;refine (askLand (adLand (adLand C X) Y) _).use ?_;intro t;exact le_sup_right
  sup_le:=by intro X Y Z;refine (askLand (adLand (adLand (adLand C X) Y) Z) _).use ?_;intro t;exact sup_le
instance [∀ t,IsModularLattice (A t)]:IsModularLattice (Carrier C A) where
  sup_inf_le_assoc_of_le:=by
    intro X Y Z
    refine (askLand (adLand (adLand (adLand C X) Y) Z) _).use ?_
    intro t h
    exact IsModularLattice.sup_inf_le_assoc_of_le _ h
abbrev mkLat:(Lattice (Carrier C A)):=inferInstance
abbrev mkMod [∀ t,IsModularLattice (A t)]:(IsModularLattice (Carrier C A)):=inferInstance
end LandLift
namespace LandLift
universe u
variable {Γ:Type u} (C:Context Γ) (A:Γ→Type) [∀ t,AddCommGroup (A t)]
instance:Zero (Carrier C A):=⟨(by refine (imLand C _).pick ?_;exact (fun ρ=>0))⟩
instance:Add (Carrier C A):=⟨fun x y=>(by refine (imLand (adLand (adLand C x) y) _).pick ?_;exact (fun ρ=>ρ.1.2+ρ.2))⟩
instance:Sub (Carrier C A):=⟨fun x y=>(by refine (imLand (adLand (adLand C x) y) _).pick ?_;exact (fun ρ=>ρ.1.2 - ρ.2))⟩
instance:Neg (Carrier C A):=⟨fun x=>(by refine (imLand (adLand C x) _).pick ?_;exact (fun ρ => -ρ.2))⟩
set_option maxHeartbeats 920000 in
instance:AddCommGroup (Carrier C A):={ add_zero:=by intro x;refine (askLand (adLand C x) _).use ?_;intro t;exact add_zero _,zero_add:=by intro x;refine (askLand (adLand C x) _).use ?_;intro t;exact zero_add _,add_assoc:=by intro x y z;refine (askLand (adLand (adLand (adLand C x) y) z) _).use ?_;intro t;exact add_assoc _ _ _,add_comm:=by intro x y;refine (askLand (adLand (adLand C x) y) _).use ?_;intro t;exact add_comm _ _,neg_add_cancel:=by intro x;refine (askLand (adLand C x) _).use ?_;intro t;exact neg_add_cancel _,sub_eq_add_neg:=by intro x y;refine (askLand (adLand (adLand C x) y) _).use ?_;intro t;exact sub_eq_add_neg _ _,nsmul:=nsmulRec,zsmul:=zsmulRec }
abbrev mkAdd:(AddCommGroup (Carrier C A)):=inferInstance
end LandLift
namespace LandLift
universe u
variable {Γ:Type u} (C:Context Γ) {I:Obj.{0}} {F:Γ→Type}
  (v:Val C I F) (A:Γ→Type) [∀ t,AddCommGroup (A t)]
  (H:∀ t,F t→A t→Prop)
def related (X:I) (x:Carrier C A):Prop :=
  pred (Pin21.extend (Pin21.extend C X v) x (typeV (modelStepLand selfModelLand)))
    (fun t=>H t.1.1 t.1.2 t.2)
variable {C A H v} {X:I} {x y:Carrier C A}
universe v
lemma sumRelLand {Δ:Type v} {D:Context Δ} {g:Δ→Γ}
    {x y z:Carrier C A} {X Y Z:∀ t,A (g t)} (s:Model D C.e g)
    (hx:Val D x (a:=fun t=>A (g t)) X)
    (hy:Val D y (a:=fun t=>A (g t)) Y)
    (hz:Val D z (a:=fun t=>A (g t)) Z) :
    Pin21.Rel D (x+y=z) (fun t=>X t+Y t=Z t):=by
  refine eqV (a:=fun t=>A (g t)) (f:=fun t=>X t+Y t) ?_ hz
  apply dataD
  apply pushV
  · apply pushV
    · exact s
    · exact hx
  · exact hy
  all_goals rfl
lemma relateAdd (h:∀ t a x y,H t a x→H t a y→H t a (x+y)) :
    related C v A H X x → related C v A H X y → related C v A H X (x+y):=by
  let CX:=Pin21.extend C X v
  let Cx:=adLand CX x
  let D:=adLand Cx y
  refine Claim.use (C:=D) ?_ ?_
  · constructor
    apply impV
    · apply propV
      exact modelStepLand selfModelLand
    · apply impV
      · apply propV
        apply pushV
        · exact modelStepLand (modelStepLand selfModelLand)
        · exact here
      · apply propV
        apply pushV
        · exact modelStepLand (modelStepLand selfModelLand)
        · apply dataD
          apply pushV
          · apply pushV
            · exact modelStepLand (modelStepLand (modelStepLand selfModelLand))
            · exact here1
          · exact here
          all_goals rfl
  · intro t hx hy
    exact h _ _ _ _ hx hy
lemma relateSub (h:∀ t a x y,H t a x→H t a y→H t a (x-y)) :
    related C v A H X x → related C v A H X y → related C v A H X (x-y):=by
  let CX:=Pin21.extend C X v
  let Cx:=adLand CX x
  let D:=adLand Cx y
  refine Claim.use (C:=D) ?_ ?_
  · constructor
    apply impV
    · apply propV
      exact modelStepLand selfModelLand
    · apply impV
      · apply propV
        apply pushV
        · exact modelStepLand (modelStepLand selfModelLand)
        · exact here
      · apply propV
        apply pushV
        · exact modelStepLand (modelStepLand selfModelLand)
        · apply dataD
          apply pushV
          · apply pushV
            · exact modelStepLand (modelStepLand (modelStepLand selfModelLand))
            · exact here1
          · exact here
          all_goals rfl
  · intro t hx hy
    exact h _ _ _ _ hx hy
lemma relateZero (h:∀ t a,H t a 0):related C v A H X 0:=by
  refine Claim.use (C:=Pin21.extend C X v) ?_ ?_
  · constructor
    apply propV
    apply pushV
    · exact selfModelLand
    · apply dataD
      exact modelStepLand selfModelLand
      all_goals rfl
  · intro t
    exact h _ _
end LandLift
namespace LandLift
universe u
variable {Γ:Type u} {C:Context Γ} {J:Obj.{0}} {K:Γ→Type}
  (k:Val C J K) (c:J) (F:Γ→Type) [∀ t,Lattice (F t)]
  (A:Sigma K→Type) [∀ t,AddCommGroup (A t)]
  (H:∀ t:Sigma K,F t.1→A t→Prop)
abbrev atPoint (X:Carrier C F) (x:Carrier (Pin21.extend C c k) A) :=
  related (Pin21.extend C c k) (typeV (modelStepLand selfModelLand)) A H X x
variable {k c F A H} {X Y:Carrier C F} {x:Carrier (Pin21.extend C c k) A}
lemma relateInf (h:∀ t a b x,H t (a⊓b) x↔H t a x∧H t b x) :
    atPoint k c F A H (X⊓Y) x↔atPoint k c F A H X x∧atPoint k c F A H Y x:=by
  let E:=Pin21.extend C c k
  let D:=adLand (adLand (adLand E X) Y) x
  refine Claim.use (C:=D) ?_ ?_
  · constructor
    apply iffV
    · apply propV
      apply pushV
      · apply pushV
        · exact modelStepLand (modelStepLand (modelStepLand selfModelLand))
        · apply dataD
          apply pushV
          · apply pushV
            · exact modelStepLand (modelStepLand (modelStepLand (modelStepLand selfModelLand)))
            · exact here2
          · exact here1
          all_goals rfl
      · exact here
    · apply andV
      · apply propV
        apply pushV
        · exact modelStepLand (modelStepLand selfModelLand)
        · exact here
      · apply propV
        apply pushV
        · apply pushV
          · exact modelStepLand (modelStepLand (modelStepLand selfModelLand))
          · exact here1
        · exact here
  · intro t
    exact h _ _ _ _
lemma relateSup (h:∀ t a b x,H t (a⊔b) x ↔ ∃ y z,H t a y∧H t b z∧y+z=x) :
    atPoint k c F A H (X⊔Y) x ↔ ∃ y z,atPoint k c F A H X y∧atPoint k c F A H Y z∧y+z=x:=by
  let E:=Pin21.extend C c k
  let D:=adLand (adLand (adLand E X) Y) x
  refine Claim.use (C:=D) ?_ ?_
  · constructor
    apply iffV
    · apply propV
      apply pushV
      · apply pushV
        · exact modelStepLand (modelStepLand (modelStepLand selfModelLand))
        · apply dataD
          apply pushV
          · apply pushV
            · exact modelStepLand (modelStepLand (modelStepLand (modelStepLand selfModelLand)))
            · exact here2
          · exact here1
          all_goals rfl
      · exact here
    · apply someV (typeV (A:=A) (modelStepLand (modelStepLand (modelStepLand (selfModelLand (C:=E))))))
      intro y
      apply someV (typeV (A:=A) (modelStepLand (modelStepLand (modelStepLand (modelStepLand (selfModelLand (C:=E)))))))
      intro z
      apply andV
      · apply propV
        apply pushV
        · exact modelStepLand (modelStepLand (modelStepLand (modelStepLand selfModelLand)))
        · exact here1
      · apply andV
        · apply propV
          apply pushV
          · apply pushV
            · exact modelStepLand (modelStepLand (modelStepLand (modelStepLand (modelStepLand selfModelLand))))
            · exact prev here2
          · exact here
        · exact sumRelLand (C:=E) (A:=A)
            (modelStepLand (modelStepLand (modelStepLand (modelStepLand (modelStepLand selfModelLand)))))
            here1 here here2
  · intro t
    exact h _ _ _ _
end LandLift
variable {z} {c:z.Cell p}
instance:Lattice (z.Land p I) :=
  LandLift.mkLat (z.landAxis p I) (fun ρ=>∀ c:(ρ.1.2 ρ.1.1.1.1.2).Chip,c.P.Rack ρ.2)
instance:IsModularLattice (z.Land p I) :=
  @LandLift.mkMod _ (z.landAxis p I) (fun ρ=>∀ c:(ρ.1.2 ρ.1.1.1.1.2).Chip,c.P.Rack ρ.2)
    (fun _=>inferInstance)
    (fun _=>by
      constructor
      intro X Y Z h c
      exact IsModularLattice.sup_inf_le_assoc_of_le (Y c) (h c))
instance:AddCommGroup (z.vec c I) :=
  by
    let D:=adLand (z.landAxis p I) c
    exact @LandLift.mkAdd _ D (fun ρ=>Atlas.Chip.Vec ρ.2 ρ.1.2)
      (fun _=>by unfold Atlas.Chip.Vec;infer_instance)
namespace Land
variable {X Y:z.Land p I} {x y:z.vec c I}
def Holds (X:z.Land p I) (x:z.vec c I):=(by refine (pred (adLand (adLand (adLand (z.landAxis p I) c) X) x) ?_);exact (fun ρ=>Atlas.landHas ρ.1.2 ρ.2))
end Land
end Params
namespace Params.Land
variable [PrismAPI] {z:Params} {p:HPrime} {c:z.Cell p} {I:NSA.Obj.{0}}
    {X Y:z.Land p I} {x y:z.vec c I}
lemma le_iff:X≤Y ↔ ∀ ⦃c:z.Cell p⦄ ⦃x:z.vec c I⦄, (Holds X x)→(Holds Y x):=by
  (refine (askLand (adLand (adLand (z.landAxis p I) X) Y) _).use ?_;intro t);rfl
lemma Holds.mono (h:(Holds X x)) (le:X≤Y):(Holds Y x):=le_iff.mp le h
lemma Holds.add (h:Holds X x) (k:Holds X y):Holds X (x+y):=by
  let C:=adLand (z.landAxis p I) c
  let d:=imLand C (z.parcel p I)
  let A:=(imLand C (z.vec c I)).ty
  change LandLift.related C d.val A (fun ρ X x=>Atlas.landHas X x) X (x+y)
  exact LandLift.relateAdd (fun _ _ _ _ a b=>add_mem a b) h k
lemma Holds.sub (h:Holds X x) (k:Holds X y):Holds X (x-y):=by
  let C:=adLand (z.landAxis p I) c
  let d:=imLand C (z.parcel p I)
  let A:=(imLand C (z.vec c I)).ty
  change LandLift.related C d.val A (fun ρ X x=>Atlas.landHas X x) X (x-y)
  exact LandLift.relateSub (fun _ _ _ _ a b=>sub_mem a b) h k
@[simp] lemma holds_zero:Holds X ((0:z.vec c I)):=by
  let C:=adLand (z.landAxis p I) c
  let d:=imLand C (z.parcel p I)
  let A:=(imLand C (z.vec c I)).ty
  change LandLift.related C d.val A (fun ρ X x=>Atlas.landHas X x) X 0
  exact LandLift.relateZero (fun _ _=>zero_mem _)
@[simp] lemma holds_inf:Holds (X⊓Y) x↔Holds X x∧Holds Y x:=by
  let B:=z.landAxis p I
  let k:=imLand B (z.chip p)
  let F:=(imLand B (z.parcel p I)).ty
  let A:=(imLand (adLand B c) (z.vec c I)).ty
  exact LandLift.relateInf (k:=k.val) (c:=c) (F:=F) (A:=A)
    (H:=fun ρ X x=>Atlas.landHas X x) (fun t a b x=>Iff.rfl)
lemma holds_sup:(Holds (X⊔Y) x) ↔ ∃ y z,(Holds X y)∧(Holds Y z)∧y+z=x:=by
  let B:=z.landAxis p I
  let k:=imLand B (z.chip p)
  let F:=(imLand B (z.parcel p I)).ty
  let A:=(imLand (adLand B c) (z.vec c I)).ty
  refine LandLift.relateSup (k:=k.val) (c:=c) (F:=F) (A:=A)
    (H:=fun ρ X x=>Atlas.landHas X x) ?_
  intro t a b x
  simp only [exists_and_left]
  exact @Submodule.mem_sup _ _ _ _ _ x (a t.2) (b t.2)
lemma sea_earth:(z.sea:z.Land p I)≤z.earth:=by
  (refine (askLand (z.landAxis p I) _).use ?_;intro t);exact fun _=>lanes_mono _ (crate_O ..)
end Params.Land
end OAI.NumberTheory.RankCircuits.Square
end
section
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
variable {g G:Scale} {a b:(fixed ℝ)}
namespace Pin21
open ShelfModel Transfer Transfer.Prog
universe u
variable {Γ:Type u}
abbrev askSpiral (C:Context Γ) (p:Prop)
   (d:Claim C p:=by
     constructor
     repeat' first
       | apply here | apply hereD | (with_reducible apply here1) | (with_reducible apply here2)
       | (solve | repeat' first | apply selfModelLand | apply modelStepLand | rfl)
       | (solve | repeat' first | rfl | apply here | apply hereD | apply prev | apply backV)
       | apply emptyV | apply constV | apply pushV
       | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV)
       | (dsimp +instances only [imLand,Sigma.casesOn];rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try (solve | exact here1 | exact here2 | exact prev here | exact prev (prev here) | exact prev (prev (prev here)) | exact prev (prev (prev (prev here))) | exact prev (prev (prev (prev (prev here)))))
     all_goals try rfl):=d
end Pin21
set_option maxHeartbeats 1600000 in
lemma telescope_interval {f:(fixed ℝ)→(fixed ℝ)→G.R} (hG:g≤G) (hab:a≤b) (hb:g.Mod (b-a))
    (add:∀ x y:(fixed ℝ),a≤x→x≤y→y≤b →
      (AlmostLE g.v ((f a y).val) ((f a x).val+(f x y).val)))
    (small:∀ ε:(fixed ℝ),0<ε→ε≤1 → g.Mod ε⁻¹ →
      ∃ δ:(fixed ℝ),0<δ∧δ≤1∧g.Mod δ⁻¹ ∧
        ∀ x y:(fixed ℝ),a≤x→x≤y→y≤b→y - x≤δ →
          (AlmostLE g.v ((f x y).val) (ε*δ)))
    (lf:Legal (f a):=by assumption) :
    (AlmostLE g.v ((f a b).val) 0):=by
  by_contra bad
  have pos:0<(f a b).val:=lt_of_not_ge fun h=>bad (AlmostLE.of_le h)
  have length:=sub_nonneg.mpr hab
  let ε:=min 1 ((f a b).val/(4+2*(b-a)))
  have p:0<ε:=by unfold ε;positivity
  have q:ε≤1:=min_le_left _ _
  have eq:4*ε+2*ε*(b-a)≤(f a b).val:=by unfold ε;(have d:0<4+2*(b-a):=(by linarith);linarith [(le_div_iff₀ d).mp (min_le_right 1 ((f a b).val/(4+2*(b-a))))])
  have m2:g.Mod (2:Hy ℝ):=by convert g.mod_one.add g.mod_one using 1;norm_num
  have em:g.Mod ε⁻¹:=by
    have nu:¬ g.Tiny (f a b).val:=by
      intro h
      apply bad
      change g.Tiny (max ((f a b).val - 0) 0)
      rwa [sub_zero,max_eq_left pos.le]
    unfold ε
    rcases min_choice 1 ((f a b).val/(4+2*(b-a))) with h|h
    · rw [h,inv_one];exact g.mod_one
    · rw [h,inv_div,div_eq_mul_inv]
      have m4:g.Mod (4:Hy ℝ):=by convert m2.add m2 using 1;norm_num
      exact (m4.add (m2.mul hb)).mul (Scale.mod_inv_of_nontiny nu)
  obtain ⟨δ,d0,d1,dm,hsmall⟩:=small ε p q em
  obtain ⟨n,t,bounds,endpt,step,lim⟩:∃ n:(fixed ℕ), ∃ t:(Arr (HFin n) (fixed ℝ)),
      (∀ i,a≤t i∧t i≤b)∧(∃ i,t i=b) ∧
      (∀ i, ¬ t i - a≤δ → ∃ j,t j=t i - δ) ∧
      (n:(fixed ℝ))≤(b-a)/δ+1:=by
    revert hab d0
    refine (askSpiral (adLand (adLand (adLand start a) b) δ) _).use ?_
    dsimp only [askSpiral,imLand]
    rintro ⟨⟨⟨_,a⟩,b⟩,δ⟩ hab d0
    have p:0≤(b-a)/δ:=div_nonneg (sub_nonneg.mpr hab) d0.le
    refine ⟨⌊(b-a)/δ⌋₊+1,fun i=>b - i.val*δ, ?_,⟨0,by simp⟩, ?_, ?_⟩
    · intro i
      have:=(Nat.le_floor_iff p).mp (Nat.lt_succ_iff.mp i.isLt)
      rw [le_div_iff₀ d0] at this
      exact ⟨by linarith,sub_le_self _ (by positivity)⟩
    · intro i h
      have s:i.val+1 ≤ ⌊(b-a)/δ⌋₊ := by
        rw [Nat.le_floor_iff p,le_div_iff₀ d0]
        push_cast;linarith
      refine ⟨⟨i.val+1,Nat.lt_succ_of_le s⟩, ?_⟩
      dsimp;push_cast;ring
    · push_cast;linarith [Nat.floor_le p]
  have np:0≤(n:(fixed ℝ)):=by
    refine (askLand (adLand start n) _).use ?_
    rintro ⟨_,n⟩
    exact Nat.cast_nonneg n
  have:Nonempty (HFin n):=⟨endpt.choose⟩
  have:G.Small (HFin n):=Scale.small_hFin (by
    have m:g.Mod ((b-a)/δ):=by rw [div_eq_mul_inv];exact hb.mul dm
    exact ((m.add g.mod_one).of_between np lim).mono hG)
  have me:=g.mod_one.of_between p.le q
  have m (x) (ax:a≤x) (xb:x≤b):G.Mod (2*ε*(x-a)) :=
    ((m2.mul me).mul (hb.of_between (sub_nonneg.mpr ax) (by linarith only [xb]))).mono hG
  have l:Legal (fun x=>f a (t x) - G.res (2*ε*(t x-a))):=by
    have m (x):G.Mod (2*ε*(t x-a)):=m _ (bounds x).1 (bounds x).2
    change Legal (fun x=>f a (t x) - G.res' _ (m x))
    exact legal_fun fun J _ x =>
      (Scale.legal_sub.map (lf.map ((legal_ieval_const t).map x))).app
        ((Scale.legal_res'.map (Lift.plot_map₂ (· * ·) (legal_auto (2*ε) J)
          (Lift.plot_map₂ (· - ·) ((legal_ieval_const t).map x) (legal_auto a J)))).app (plot_proof _))
  letI:Testable (HFin n):=Scale.Small.testable G _
  obtain ⟨z,hz⟩:=l.exists_max
  let y:=t z
  obtain ⟨ya,yb⟩:=bounds z
  have maxe (x:(fixed ℝ)) (xt:∃ i,t i=x) :
      (AlmostLE g.v ((f a x).val - 2*ε*(x-a)) ((f a y).val - 2*ε*(y-a))):=by
    obtain ⟨i,e⟩:=xt
    obtain ⟨ax,xb⟩:a≤x∧x≤b:=e ▸ bounds i
    specialize hz i
    rw [e] at hz
    have ex:AlmostEq g.v (2*ε*(x-a)) (G.res (2*ε*(x-a))).val :=
      Scale.Tiny.mono (Scale.res_approx (m x ax xb)) hG
    have ey:AlmostEq g.v (2*ε*(y-a)) (G.res (2*ε*(y-a))).val :=
      Scale.Tiny.mono (Scale.res_approx (m y ya yb)) hG
    have hz':=Scale.R.val_le.mpr hz
    rw [Scale.R.val_sub,Scale.R.val_sub] at hz'
    change (f a x).val - (G.res (2*ε*(x-a))).val ≤
      (f a y).val - (G.res (2*ε*(y-a))).val at hz'
    exact AlmostLE.absorb ex.symm.le ey.le (by linarith only [hz'])
  change a≤y at ya;change y≤b at yb
  have clash:¬ AlmostLE g.v (ε*δ) 0:=by
    intro k
    unfold AlmostLE at k
    rw [sub_zero,max_eq_left (mul_pos p d0).le] at k
    apply k
    apply Grow.inverse _ (mul_pos p d0).ne'
    rw [mul_inv]
    exact em.mul dm
  by_cases near:y-a≤δ
  · have ed:ε*δ≤ε:=by nlinarith
    apply clash
    exact AlmostLE.absorb (maxe b endpt) (hsmall a y le_rfl ya yb near)
      (by linarith only [eq,ed,p,mul_nonneg p.le (sub_nonneg.mpr ya)])
  · have en:y - (y - δ)≤δ:=by norm_num
    have ax:a≤y - δ:=by linarith
    have xy:y - δ≤y:=by linarith
    apply clash
    exact AlmostLE.absorb ((maxe (y - δ) (step z near)).add (hsmall _ _ ax xy yb en))
      (add _ _ ax xy yb) (by linarith only [])
lemma telescope_quadratic {f:(fixed ℝ)→(fixed ℝ)→G.R} (hG:g≤G) (hab:a≤b) (hb:g.Mod (b-a))
    (C:(fixed ℝ)) (c:g.Mod C)
    (add:∀ x y:(fixed ℝ),a≤x→x≤y→y≤b →
      (AlmostLE g.v ((f a y).val) ((f a x).val+(f x y).val)))
    (small:∀ x y:(fixed ℝ),a≤x→x≤y→y≤b →
      (AlmostLE g.v ((f x y).val) (C*(y-x)^2)))
    (lf:Legal (f a):=by assumption) :
    (AlmostLE g.v ((f a b).val) 0):=by
  apply telescope_interval hG hab hb add
  intro ε p q em
  let δ:=ε/(|C|+1)
  have d0:0<δ:=by unfold δ;positivity
  have d1:δ≤1:=by unfold δ;exact (div_le_one (by positivity)).mpr (by linarith [abs_nonneg C])
  refine ⟨δ,d0,d1,by unfold δ;rw [inv_div,div_eq_mul_inv];exact (c.abs.add g.mod_one).mul em,?_⟩
  intro x y h1 h2 h3 h4
  have cost:C*(y-x)≤ε:=by (have u:= (le_div_iff₀ (show 0 < |C|+1 by positivity)).mp (show δ≤ε/(|C|+1) by rfl);linarith [mul_le_mul_of_nonneg_right (le_abs_self C) (sub_nonneg.mpr h2),mul_le_mul_of_nonneg_left h4 (abs_nonneg C)])
  have:C*(y-x)^2≤ε*δ:=by nlinarith
  (apply AlmostLE.balance (small x y h1 h2 h3);linarith only [this])
lemma telescope_chunk {f:(fixed ℝ)→(fixed ℝ)→G.R} (hG:g≤G) (hab:a≤b) (hb:g.Mod (b-a))
    {d:(fixed ℝ)} (d0:0<d) (dm:g.Mod d⁻¹)
    (add:∀ x y:(fixed ℝ),a≤x→x≤y→y≤b →
      (AlmostLE g.v ((f a y).val) ((f a x).val+(f x y).val)))
    (small:∀ x y:(fixed ℝ),a≤x→x≤y→y≤b→y-x≤d →
      (AlmostLE g.v ((f x y).val) 0))
    (lf:Legal (f a):=by assumption) :
    (AlmostLE g.v ((f a b).val) 0):=by
  apply telescope_interval hG hab hb add
  intro ε p _ _
  refine ⟨min d 1,by (positivity),min_le_right ..,by
    rcases min_choice d 1 with e|e
    · rwa [e]
    · rw [e,inv_one];exact g.mod_one,?_⟩
  intro x y h1 h2 h3 h4
  exact (small x y h1 h2 h3 (le_trans h4 (min_le_left ..))).trans (AlmostLE.of_le (mul_nonneg p.le (le_min d0.le zero_le_one)))
end OAI.NumberTheory.RankCircuits.NSA
end
end
end
section
open OAI.NumberTheory.RankCircuits.Growth
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.VF
open NSA Growth
def SliceOK (p:HPrime) (a b:(fixed ℝ)):Prop :=
  0<a∧a≤b∧b≤a*p.num
def share (p:HPrime) (a b:(fixed ℝ)):=hlog (b/a)/p.log
namespace SliceOK
variable {p:HPrime} {a b c:(fixed ℝ)}
lemma pos (r:SliceOK p a b):0<b:=r.1.trans_le r.2.1
lemma left (r:SliceOK p a c) (e:a≤b) (f:b≤c):SliceOK p a b :=
  ⟨r.1,e,f.trans r.2.2⟩
lemma right (r:SliceOK p a c) (e:a≤b) (f:b≤c):SliceOK p b c :=
  ⟨r.1.trans_le e,f,r.2.2.trans (mul_le_mul_of_nonneg_right e p.num_pos.le)⟩
lemma shell (p:HPrime) (h:0<a):SliceOK p a (a*p.num):=by
  exact ⟨h,le_mul_of_one_le_right h.le (by (linarith only [HPrime.num_two_le p])),le_rfl⟩
lemma compl (r:SliceOK p a b):SliceOK p b (a*p.num) :=
  (shell p r.1).right r.2.1 r.2.2
lemma mul (r:SliceOK p a b) (h:0<c):SliceOK p (a*c) (b*c) :=
  ⟨mul_pos r.1 h,mul_le_mul_of_nonneg_right r.2.1 h.le,by
    rw [mul_right_comm a];exact mul_le_mul_of_nonneg_right r.2.2 h.le⟩
lemma share_nonneg (r:SliceOK p a b):0 ≤ share p a b:=by
  have h:=(one_le_div r.1).mpr r.2.1
  refine div_nonneg ?_ p.log_pos.le
  generalize b/a=y at *
  revert h
  refine (askLand (adLand start y) _).use ?_
  rintro ⟨_,y⟩ h
  exact Real.log_nonneg h
lemma add (r:SliceOK p a c) (h:0<b) :
    share p a b+share p b c=share p a c:=by
  have ha:=r.1
  have hc:=r.pos
  unfold share
  rw [← add_div]
  congr 1
  (revert h ha hc;refine (askAt (ad (ad (ad start b) a) c) _).use ?_;rintro ⟨⟨⟨_,b⟩,a⟩,c⟩ h ha hc)
  rw [Real.log_div h.ne' ha.ne',Real.log_div hc.ne' h.ne',Real.log_div hc.ne' ha.ne']
  ring
lemma share_shell (p:HPrime) (h:0<a):share p a (a*p.num)=1:=by
  unfold share
  rw [mul_div_cancel_left₀ _ h.ne']
  exact div_self p.log_pos.ne'
lemma share_le (r:SliceOK p a b):share p a b≤1:=by
  rw [← share_shell p r.1, ← (shell p r.1).add r.pos]
  exact le_add_of_nonneg_right r.compl.share_nonneg
end SliceOK
lemma slide (p:HPrime) {a b:(fixed ℝ)} (ha:0<a) (hb:0<b) :
    ∃ k:(fixed ℤ),0<p.num^k∧a*p.num^k≤b∧b≤a*p.num^k*p.num:=by
  have q:1<p.num:=by (linarith only [HPrime.num_two_le p])
  generalize p.num=N at *
  revert q ha hb
  refine (askLand (adLand (adLand (adLand start N) a) b) _).use ?_
  dsimp only [askLand,imLand]
  rintro ⟨⟨⟨_,p⟩,a⟩,b⟩ ha hb q
  obtain ⟨k,l,u⟩:=exists_mem_Ico_zpow (div_pos hb ha) q
  refine ⟨k,by positivity,(le_div_iff₀' ha).mp l,?_⟩
  rw [zpow_add_one₀ (by positivity)] at u
  rw [mul_assoc];exact (div_le_iff₀' ha).mp u.le
variable {G g:Scale}
set_option maxHeartbeats 1100000 in
lemma spiral {p:HPrime} (num:g.Mod p.num) (gg:g≤G)
    {f:(fixed ℝ)→(fixed ℝ)→G.R} (lf:Legal f) {slope:(fixed ℝ)} (m:G.Mod slope)
    (subadd:∀ a b c,SliceOK p a c→a≤b→b≤c→f a c≤f a b+f b c)
    (short:∀ a b,SliceOK p a b→b≤2*a →
      (AlmostLE g.v ((f a b).val) (slope*share p a b)))
    {a b:(fixed ℝ)} (r:SliceOK p a b) :
    (AlmostLE g.v ((f a b).val) (slope*share p a b)):=by
  let s x y:=min 1 (max 0 (share p x y))
  have se {x y} (h:SliceOK p x y):s x y=share p x y:=by
    unfold s;rw [max_eq_right h.share_nonneg,min_eq_right h.share_le]
  have ms (x y):G.Mod (slope*s x y):=m.mul (G.mod_one.of_between (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _))
  let F x y:=f x y - G.res (slope*s x y)
  have e {x y} (h:SliceOK p x y) :
      (AlmostEq g.v ((F x y).val) ((f x y).val - slope*share p x y)):=by
    rw [← se h]
    unfold F
    exact (AlmostEq.refl _).sub (AlmostEq.symm (Scale.Tiny.mono (Scale.res_approx (ms x y)) gg))
  have rr {x y:(fixed ℝ)} (hx:1≤x) (xy:x≤y) (hy:y≤b/a) :
      a≤a*x∧a*x≤a*y∧a*y≤b :=
    ⟨le_mul_of_one_le_right r.1.le hx,mul_le_mul_of_nonneg_left xy r.1.le,
      (le_div_iff₀' r.1).mp hy⟩
  have hb:=(one_le_div r.1).mpr r.2.1
  have mb:g.Mod (b/a - 1):=by
    exact (num.of_between (zero_le_one.trans hb) ((div_le_iff₀' r.1).mpr r.2.2)).sub g.mod_one
  suffices (AlmostLE g.v ((F (a*1) (a*(b/a))).val) 0) by
    rw [mul_one,mul_div_cancel₀ _ r.1.ne'] at this
    (apply AlmostLE.absorb this (AlmostEq.le (AlmostEq.symm (e r)));linarith only [])
  refine telescope_chunk (f:=fun x y=>F (a*x) (a*y)) gg hb mb zero_lt_one (by (apply Grow.of_nonneg_le <;> first | positivity | linarith only [])) ?_ ?_ ?_
  · intro x y hx xy hy
    obtain ⟨l,w,h⟩:=rr hx xy hy
    rw [mul_one]
    have r':=r.left (l.trans w) h
    have r₁:=r'.left l w
    have r₂:=r'.right l w
    have add:=congrArg (slope * ·) (r'.add r₁.pos)
    rw [mul_add] at add
    have d:=Scale.R.val_le.mpr (subadd _ _ _ r' l w)
    rw [Scale.R.val_add] at d
    refine (e r').le.trans (AlmostLE.trans (AlmostLE.of_le ?_) ((e r₁).add (e r₂)).symm.le)
    linarith only [d,add]
  · intro x y hx xy hy step
    obtain ⟨l,w,h⟩:=rr hx xy hy
    have r':=(r.left (l.trans w) h).right l w
    have h₂:a*y≤2*(a*x):=by
      rw [mul_left_comm];exact mul_le_mul_of_nonneg_left (by linarith only [hx,step]) r.1.le
    (apply AlmostLE.absorb (short (a*x) (a*y) r' h₂) (AlmostEq.le (e r'));linarith only [])
  · change Legal (fun y=>f _ _ - G.res' _ (ms (a*1) (a*y)))
    refine legal_fun fun J y h => ?_
    have v:=Lift.plot_map₂ (fun x y:ℝ=>x*y) (legal_auto a J) h
    have b:=Lift.plot_map₂ (fun x y:ℝ=>x/y) v (legal_auto (a*1) J)
    have e:=Lift.plot_map₂ (fun x y:ℝ=>x/y) (Lift.plot_map Real.log b) (legal_auto p.log J)
    have m:=Lift.plot_map₂ (min:ℝ→ℝ→ℝ) (legal_auto (1:Hy ℝ) J)
        (Lift.plot_map₂ (max:ℝ→ℝ→ℝ) (legal_auto (0:Hy ℝ) J) e)
    exact (Scale.legal_sub.map ((lf.map (legal_auto (a*1) J)).app v)).app
      ((Scale.legal_res'.map (Lift.plot_map₂ (· * ·) (legal_auto slope J) m)).app (plot_proof _))
end OAI.NumberTheory.RankCircuits.VF
end
end
end
section
open OAI.NumberTheory.RankCircuits.Growth
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.VF
open NSA Growth Square
variable {p:HPrime} {x:(fixed ℝ)}
variable {a b:(fixed ℝ)}
lemma slot_exists (ha:0<a) (ab:a<b) (short:b≤2*a) (tx:0<x) :
    ∃ s:Slot,s.a=a∧s.b=b∧s.t=x:=by
  refine ⟨Slot.mk (HB.mk a b ha ab) x tx (by simpa), ?_⟩
  simp [Slot.a,Slot.b]
lemma SliceOK.share_mod (r:SliceOK p a b) (g:Scale) :
    g.Mod (share p a b):=by (exact Grow.of_nonneg_le (share_nonneg r) (share_le r))
lemma slot_slice (p:HPrime) (s:Slot):SliceOK p s.a s.b :=
  ⟨s.a_pos,s.lt.le,s.b_le.trans (by
    rw [mul_comm];exact mul_le_mul_of_nonneg_left p.num_two_le s.a_pos.le)⟩
lemma slot_share (p:HPrime) (s:Slot):s.t*p.log*share p s.a s.b=s.mu:=by
  have e:hlog (s.b/s.a)=s.ell:=by (refine (askAt (ad start s) _).use ?_;rintro ⟨_,s⟩);rfl
  rw [share,e,mul_assoc,mul_div_cancel₀ _ p.log_pos.ne']
  rfl
end OAI.NumberTheory.RankCircuits.VF
end
end
end
end
end
section
namespace OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
open ShelfModel Transfer Transfer.Prog
universe u v w
variable {Γ:Type u} {C:Context Γ} {p:Prop}
def hold (C:Context Γ) {p:Prop} (x:p) (d:Claim C p:=by exact askAt _ _) :
    Context {t // d.test t} where
  e:=assumeProof Γ d.test p C.e x
  valid j s:=C.valid j (fun i=>(s i).1)
  ok:=by
    obtain ⟨j,s,g⟩:=C.ok
    obtain ⟨r,_,h⟩:=reindex_of_eventually ((d.val.get g).mp x)
    exact ⟨r.stage,fun i=>⟨s (r i),h i⟩,C.ext g r⟩
  sound:=fun {j s} h =>
    models_assumeProof Γ d.test p C.e x (fun i=>(s i).1) (fun i=>(s i).2) (C.sound h)
  ext:=fun h r=>C.ext h r
structure Held (C:Context Γ) (p:Prop) (P:Γ→Prop):Prop where
  get:∀ t,P t
lemma kept {x:p} {d:Claim C p} {P:{t // d.test t}→Prop}
    (e:(fun t:{t // d.test t}=>d.test t.1)=P) :
    Held (hold C x d) p P:=by
  subst P
  exact ⟨fun t=>t.2⟩
lemma above {I:Obj.{v}} {a:Γ→Type v} {x:I} {h:Val C I a}
    {P:Γ→Prop} {Q:Sigma a→Prop}
    (k:Held C p P) (e:(fun t:Sigma a=>P t.1)=Q) :
    Held (extend C x h) p Q:=by
  subst Q
  exact ⟨fun t=>k.get t.1⟩
lemma heldModel {Δ:Type v} {P:Δ→Prop} {e:Env Δ} {x:p}
    {s:Γ→Δ} (he:Model C e s) (k:Held C p (fun t=>P (s t))) :
    Model C (assumeProof Δ P p e x) (fun t=>⟨s t,k.get t⟩) :=
  ⟨fun g=>models_assumeProof _ _ _ _ _ _ _ (he.get g)⟩
lemma heldPrev {x:p} {d:Claim C p} {J:Obj.{w}} {y:J}
    {b:Γ→Type w} {f:∀ t,b t} {a:{t // d.test t}→Type w} {z:∀ t,a t}
    (r:Val C y f) (e:(fun t:{t // d.test t}=>b t.1)=a)
    (u:HEq (fun t:{t // d.test t}=>f t.1) z) :
    Val (hold C x d) y z:=by
  subst a
  obtain rfl:=eq_of_heq u
  exact ⟨fun g=>r.get g⟩
abbrev inspectHeld (C:Context Γ) (p:Prop)
   (d:Claim C p:=by
     constructor
     repeat' first
       | apply here | apply hereD | apply here1 | apply here2
       | (solve | repeat' first | apply here | apply hereD | apply backV | apply heldPrev | rfl)
       | apply constV | apply emptyV | apply pushV | apply heldModel | apply kept | apply above
       | apply typeV | apply dataD | apply mapV | apply mapV₂
       | apply evalAt
       | apply ltAt | apply leAt | apply finiteAt | apply truthAt
       | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV)
       | (dsimp +instances only [im,Sigma.casesOn];rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try rfl):=d
abbrev imageHeld (C:Context Γ) (I:Obj.{v})
   (d:Image C I:=by
     constructor
     repeat' first
       | apply here | apply hereD | apply here1 | apply here2
       | (solve | repeat' first | apply here | apply hereD | apply backV | apply heldPrev | rfl)
       | apply constV | apply emptyV | apply pushV | apply heldModel | apply kept | apply above
       | apply typeV | apply dataD | apply mapV | apply mapV₂
       | apply evalAt
       | apply ltAt | apply leAt | apply finiteAt | apply truthAt
       | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV)
       | (dsimp +instances only [im,Sigma.casesOn];rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try rfl):=d
end
end OAI.NumberTheory.RankCircuits.NSA.Pin21
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tape
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage.Obj Filter Topology
variable {D:Script} {S:Square D} (t:Tape S)
variable {B:t.Hist} {X Y:t.Cut} {s w:ℝ}
variable {t}
variable (t) [t.Valid]
variable {t}
variable (t)
lemma sol_growth (B) :
    Tendsto (fun w=>len (t.sol B w) - w) atTop (𝓝 (t.deg B ⊤)):=by
  simpa only [sec_top,t.len_top,mul_one] using t.sec_growth B t.small_top
lemma len_sol (B:t.Hist) (hw:B.cost≤w):len (t.sol B w)=t.deg B ⊤ + w:=by
  simpa only [sec_top,t.len_top,mul_one] using (t.opt_top B).len_sec hw
lemma generic_sec (B) (h:t.Small X):t.generic (t.sec B X)=X:=by
  refine eq_of_len_eq ((t.generic_mono (t.sec_le_sat B X)).trans (t.generic_sat_le X)) ?_
  refine le_antisymm (len_mono ((t.generic_mono (t.sec_le_sat B X)).trans (t.generic_sat_le X))) ?_
  by_contra! k
  obtain ⟨w,hw⟩:=exists_gt (max 0 (-t.deg B X/(len X - len (t.generic (t.sec B X)))))
  obtain ⟨hw,hk⟩:=max_lt_iff.mp hw
  linarith [(div_lt_iff₀ (sub_pos.mpr k)).mp hk,t.le_len_sec B h w,
    t.len_le_generic (t.module_sec B X) hw.le]
lemma generic_sol (B):t.generic (t.sol B) = ⊤ := by
  simpa using t.generic_sec B t.small_top
lemma deg_motion (g B) (h:t.Small X) :
    t.deg (B.instCut (t.motion g)) (t.motion g X)=t.deg B X:=by
  refine tendsto_nhds_unique (t.sec_growth _ (h.motion g)) ?_
  simp_rw [t.sec_motion,(t.motion g).len_eq,(S.sendMotion _ g).len_eq]
  exact t.sec_growth B h
variable {t}
lemma Opt.motion (h:t.Opt B s X) (g) :
    t.Opt (B.instCut (t.motion g)) s (t.motion g X) :=
  ⟨h.small.motion g,by rw [t.deg_motion _ _ h.small,(t.motion g).len_eq,h.eq,t.sol_motion,
    (S.sendMotion _ _).len_eq]⟩
variable (t)
lemma hn_right (B s):Tendsto (t.hn B) (𝓝[>] s) (𝓝 (t.hn B s)) :=
  (t.delay_good B).right s
lemma opt_tendsto {f:ℝ→t.Cut} (h:∀ r,s<r→t.Opt B r (f r)) :
    Tendsto f (𝓝[>] s) (𝓝 (t.hn B s)) :=
  ((t.delay_good B).right_limit h).2
lemma span_tendsto (B s) :
    Tendsto (t.span (t.sol B)) (𝓝[>] s) (𝓝 (t.hn B s)) :=
  t.opt_tendsto (fun r _=>t.opt_span B r)
lemma hn_motion (g B s):t.hn (B.instCut (t.motion g)) s=t.motion g (t.hn B s) :=
  tendsto_nhds_unique
    (t.opt_tendsto (f:=t.motion g ∘ t.hn B) (fun r _=>(t.opt_hn B r).motion g))
    (((t.act (Op.gate g)).continuous_map.tendsto _).comp (t.hn_right B s))
end OAI.NumberTheory.RFS.Tape
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tape
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage.Obj Filter Topology
variable {D:Script} {S:Square D} (t:Tape S)
variable {X Y:t.Cut} {B:t.Hist} {f:D.R} {s w:ℝ}
lemma tendsto_sec_gap [t.Register] [t.Saturation] {ι:Type*} {l:Filter ι} {Z:ι→t.Cut}
    (B w) (h:Tendsto Z l (𝓝 X)) :
    Tendsto (fun i=>gap (t.sec B (Z i) w) (t.sec B X w)) l (𝓝 0):=by
  refine tendsto_gap_upper (f:=fun Y=>t.sec B Y w)
    (fun _ _ h=>t.sec_mono B h w) (fun Y _ => ?_) h
  simp only [sec,t.sat_iInf,iInf_apply]
  exact inf_iInf
end OAI.NumberTheory.RFS.Tape
end
noncomputable section
namespace OAI.NumberTheory.RFS.Activation.Scene
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable [TapeTheory] [FlagTheory.{1}]
variable {E:Geo} {u:Param} {d:ActData E u} (c:Scene d)
variable (x y:c.S.State)
lemma embed:Embed (actSlot c.q).width (c.S.realize c.slot) :=
  c.S.embed_realize c.slot
lemma cut_show (t):cut (c.showFlag x) t=c.S.realize c.slot (cut x t) :=
  c.embed.toPush.cut_push ..
lemma size_show:size (c.showFlag x) = √((actSlot c.q).width)*size x:=by
  apply (sq_eq_sq₀ (size_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (size_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (actSlot c.q).width_pos.le]
  exact c.embed.size_push_sq x
lemma dist_sq_show:dist (c.showFlag x) (c.showFlag y)^2 =
    (actSlot c.q).width*dist x y^2 :=
  c.embed.dist_push_sq ..
lemma len_show:len (c.showFlag x)=(actSlot c.q).width*len x :=
  c.embed.len_push ..
lemma show_cadd:c.showFlag (cadd x y)=cadd (c.showFlag x) (c.showFlag y) :=
  c.embed.push_cadd ..
lemma show_zero:c.showFlag 0=0:=c.embed.toPush.push_zero
lemma show_shift (r):c.showFlag (shift x r)=shift (c.showFlag x) r :=
  c.embed.toPush.push_shift ..
lemma show_dil (r):c.showFlag (dil r x)=dil r (c.showFlag x) :=
  c.embed.toPush.push_dil ..
lemma show_act (g):c.showFlag (c.S.meter.act g x) =
    c.P.route (fun _=>g) (c.showFlag x):=by
  refine cut_ext fun _ => ?_
  rw [c.P.cut_route,c.cut_show,c.cut_show,Meter.act,cut_gateAct,c.S.action]
  exact c.S.realize_motion ..
variable {x} {b:d.script.Bop} {G:Set Gate}
lemma stable_of_act {f:d.script.R} (hf:f.Rat d.n)
    (hs:f.Supported G) (hi:∀ g∈G,c.S.meter.act g x=x) (t) :
    c.S.tape.Stable f (cut x t:c.S.states).val:=by
  refine (c.S.inv _).stable_of_supported hf hs fun g hg => ?_
  have he:=congrArg (fun y=>cut y t) (hi g hg)
  rw [Meter.act,cut_gateAct,c.S.action] at he
  exact (congrArg Subtype.val he).le
lemma stable_show (hb:b.Rat)
    (hs:∀ σ,(b σ).Supported G) (hi:∀ g∈G,c.S.meter.act g x=x) (t) :
    (c.P.act b).Stable (cut (c.showFlag x) t):=by
  rw [c.cut_show]
  exact c.S.tie.stable_view_bop _ (c.S.good _) hb fun σ =>
    c.stable_of_act (hb σ) (hs σ) hi t
lemma warp_show (hb:b.Rat) (hs:∀ σ,(b σ).Supported G)
    (hi:∀ g∈G,c.S.meter.act g x=x) :
    warp (c.P.act b) (c.showFlag x)=c.showFlag x :=
  warp_eq <| c.stable_show hb hs hi
lemma route_show (g:d.script.Br→Gate)
    (hi:∀ σ,c.S.meter.act (g σ) x=x) :
    c.P.route g (c.showFlag x)=c.showFlag x:=by
  apply c.warp_show (G:=Set.range g) (d.script.rat_gates _)
  · exact fun σ=>(Op.supported_gate _).mono
      (Set.singleton_subset_iff.mpr (Set.mem_range_self σ))
  · rintro _ ⟨σ,rfl⟩;exact hi σ
lemma ch_marker (v):c.S.meter.Ch c.l.mark.bits (c.marker v):=by
  apply c.S.meter.ch_f _ (c.balanced v)
  intro _ _ h
  exact congrArg (c.tag v) (c.l.mark.dep h)
lemma ch_target (v):c.S.meter.Ch c.l.mark.bits (c.target v) :=
  (c.ch_marker v).dil _
end OAI.NumberTheory.RFS.Activation.Scene
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Filter OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} {T:D.R} {e:Gate →* Gate}
lemma Tape.Sp.stable_rename {S:Square D} {t:Tape S} [t.Register] {X}
    (h:t.Sp X) (he:Function.Injective e) (hg:∀ g,t.Stable (Op.gate (e g)) X)
    (hT:T.Rat D.n):t.Stable (Op.rename e T) X:=by
  obtain ⟨s,_,hs⟩:=hT.supp
  apply h.stable_of_supported (hT.rename he) (hs.rename e)
  rintro _ ⟨g,_,rfl⟩;exact hg g
namespace FinSum.Bin.Respects
variable [TapeTheory] {S:FinSum D} {b:S.Bin}
lemma stable_rename_lo (h:b.Respects e) (hT:T.Rat D.n) :
    S.tape.Stable (Op.rename e T) b.lo :=
  b.sp_lo.stable_rename h.inj h.stable_lo hT
lemma stable_rename_hi (h:b.Respects e) (hT:T.Rat D.n) :
    S.tape.Stable (Op.rename e T) b.hi :=
  b.sp_hi.stable_rename h.inj h.stable_hi hT
lemma stable_rename (h:b.Respects e) (hT:T.Rat D.n) :
    b.H.On (S.tape.Stable (Op.rename e T)) :=
  fun m hm=>(b.sp m hm).stable_rename h.inj (fun g=>h.stable g m hm) hT
end FinSum.Bin.Respects
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace FinSum.Bin
variable {S:FinSum D} (b:S.Bin)
def credit (f:Fee D):=S.phi b.H f b.hi - S.phi b.H f b.lo
end FinSum.Bin
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Cabinet
open Filter OAI.NumberTheory.RankCircuits NSA Growth
variable {D:Script} (C:Cabinet D) (s:C.menu) (p:Fee.Probe D)
lemma sends_shrink {T:D.Bop} (h:T.Rat) (hc:∀ E∈p.extra,Commute T E) {u}
    (k:((C.slot s).hot u T).Sends ((C.slot s).base u) ((C.slot s).base u)) :
    ((C.slot s).hot u T).Sends (C.shrink s p u) (C.shrink s p u):=by
  intro x hx
  rw [C.mem_shrink] at hx ⊢
  refine ⟨k hx.1,fun E hE => ?_⟩
  have e:=(p.okExtra E hE).rat
  rw [← Tower.Hom.mul_apply, ← (C.slot s).hot_mul e h,
    ← (hc E hE).eq,(C.slot s).hot_mul h e,Tower.Hom.mul_apply]
  exact k (hx.2 E hE)
lemma sends_lift {T:D.R} (h:T.Good D.n) (u) :
    ((C.slot s).hot u (D.lift T)).Sends ((C.slot s).base u) ((C.slot s).base u) :=
  (C.full s).base_maps (D.rat_lift h.rat) u ((D.good_lift h).integralAt _) (D.blockConst_lift T _)
lemma integral_shrunk {T:D.R} (h:T.Good D.n) (hc:∀ E∈p.extra,Commute (D.lift T) E)
    (w w') (k:w+T.cost D.n≤w') :
    (C.shrunk s p w).Integral (C.shrunk s p w') ((C.slot s).vert T):=by
  have hi:((C.slot s).can w).Integral ((C.slot s).can w') ((C.slot s).act (D.lift T)) :=
    (C.full s).integral h w w' k
  refine hi.modify _ _ _ _ ?_
  intro u
  rw [((C.slot s).sync (D.rat_lift h.rat) w w' u).hot]
  exact C.sends_shrink s p (D.rat_lift h.rat) hc (C.sends_lift s h u)
end OAI.NumberTheory.RFS.Cabinet
end
section
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
section
noncomputable section
namespace OAI.NumberTheory.RFS.Op.Short
open OAI.NumberTheory.RankCircuits NSA Square Growth
variable {S:Obj.{0}} {K G:Type} [Field K] [Group G] [HIdx S] [ne:Nonempty S]
variable {A:Op S K G}
lemma card_cast_pos:(0:(fixed ℝ))<hcard S:=by
  have f:=(inferInstance:HFinite S).out
  have hn:Nonempty S:=ne
  (revert f hn;refine (askSt (adB1 start S) _).use ?_;rintro ⟨_,S⟩ f hn;letI:=f;letI:=hn);exact_mod_cast Nat.card_pos
def rk (M:HMatrix S S K):(fixed ℕ):=(by refine (imB1 (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) M) _).pick ?_;exact (fun ρ => @Matrix.rank ρ.1.1.2 ρ.1.1.2 K ρ.1.2 _ ρ.2))
omit ne in
lemma rk_matrix (A:Op S K G):rk A.matrix=A.rawRank:=by (refine (askSt (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) A) _).use ?_;rintro ⟨⟨⟨_,S⟩,cap1⟩,A⟩;letI:=cap1);rfl
omit ne in
private def binFK (M:HMatrix S S K):Prop :=
  pred (adB1 (adB1 start S) M)
    (fun (ρ:(ρ:(_:Unit)×Type)×Matrix ρ.2 ρ.2 K) =>
      ∀ i j,ρ.2 i j=0∨ρ.2 i j=1)
omit ne in
private lemma binFK_apply {M:HMatrix S S K} (h:binFK M) (i j:S) :
    M i j=0∨M i j=1:=by
  revert h
  refine (askSt (adB1 (adB1 (adB1 (adB1 start S) M) i) j) _).use ?_
  rintro ⟨⟨⟨⟨_,S⟩,M⟩,i⟩,j⟩ h
  exact h i j
open scoped Classical in
private def dgFK {T:Type} [DecidableEq T] (f:T→Prop) (K G:Type) [Field K] [Group G] :=
  (Matrix.diagonal fun i=>if f i then (1:MonoidAlgebra K G) else 0).map (fun a=>a.coeff 1)
private lemma witnessFK {S:Type} [Fintype S] [DecidableEq S]
    (A:Matrix S S (MonoidAlgebra K G)) :
    ∃ (M:Matrix S S K) (f:S→Prop),(∀ i j,M i j=0∨M i j=1) ∧
      M*dgFK f K G=M∧((A.map fun a=>a.coeff 1)+M).rank=Nat.card S ∧
      (dgFK f K G).rank+(A.map fun a=>a.coeff 1).rank=Nat.card S:=by
  classical
  obtain ⟨M,f,b,m,u,k⟩:=complete (A.map (fun a=>a.coeff 1))
  refine ⟨M,f,b,?_⟩
  have e:dgFK f K G=Matrix.diagonal (fun i=>if f i then 1 else 0):=by
    ext;simp [dgFK,Matrix.diagonal_apply];split_ifs <;> simp [MonoidAlgebra.one_def]
  rw [e,Nat.card_eq_fintype_card]
  exact ⟨m,Matrix.rank_of_isUnit _ (Matrix.mulVec_injective_iff_isUnit.mp u),k⟩
set_option maxHeartbeats 520000 in
open NSA.Tiny NSA.ShelfModel NSA.Transfer Classical in
private lemma liftCompleteFK {j:NSA.ShelfModel.Stage} {T:Sample→Type}
    {F:∀ i,Fintype (T i)} {D:∀ i,DecidableEq (T i)}
    {X:∀ i,Matrix (T i) (T i) (MonoidAlgebra K G)}
    (hs:NSA.Rep j S T) (hf:NSA.Rep j (idxFin (I:=S)) F)
    (hd:NSA.Rep j (idxDec (I:=S)) D) (hx:NSA.Rep j A X) :
    ∃ (M:HMatrix S S K) (f:IPred S),binFK M ∧
      M*(mask f:Op S K G).matrix=M∧rk (A.matrix+M)=hcard S ∧
      rk (mask f:Op S K G).matrix+A.rawRank=hcard S:=by
  choose Y g hb hm hu hk using fun i => @witnessFK K G _ _ (T i) (F i) (D i) (X i)
  obtain ⟨M,hY⟩:=(repMatrix K hs hs).exists_represented Y
  obtain ⟨f,hg⟩:=(rep_arr hs (rep_std j Prop)).exists_represented g
  have b:Tr j (binFK M) (fun i=>∀ u v,Y i u v=0∨Y i u v=1) :=
    zq (zm (zm zk hs) hY)
  have hX:NSA.Rep j A.matrix (fun i=>(X i).map fun a=>a.coeff 1):=by
    exact zr (zm (zm zk hs) hx)
  have hmask:NSA.Rep j (mask f:Op S K G)
      (fun i=>letI:=D i;Matrix.diagonal fun u=>if g i u then (1:MonoidAlgebra K G) else 0):=by
    exact zr (zm (zm (zm zk hs) hd) hg)
  have hD:NSA.Rep j (mask f:Op S K G).matrix
      (fun i=>letI:=D i;dgFK (g i) K G):=by
    exact zr (zm (zm zk hs) hmask)
  have hm':NSA.Rep j (M*(mask f:Op S K G).matrix)
      (fun i=>letI:=F i;letI:=D i;Y i*dgFK (g i) K G):=by
    exact zr (zm (zm (zm (zm (zm (zm zk hs) hs) hs) hf) hY) hD)
  have hsum:NSA.Rep j (A.matrix+M) (fun i=>(X i).map (fun a=>a.coeff 1)+Y i):=by
    exact zr (zm (zm (zm (zm zk hs) hs) hX) hY)
  have hu':NSA.Rep j (rk (A.matrix+M))
      (fun i=>letI:=F i;((X i).map (fun a=>a.coeff 1)+Y i).rank):=by
    exact zr (zm (zm (zm zk hs) hf) hsum)
  have hk₁:NSA.Rep j (rk (mask f:Op S K G).matrix)
      (fun i=>letI:=F i;letI:=D i;(dgFK (g i) K G).rank):=by
    exact zr (zm (zm (zm zk hs) hf) hD)
  have hk₂:NSA.Rep j A.rawRank
      (fun i=>letI:=F i;((X i).map fun a=>a.coeff 1).rank):=by
    exact zr (zm (zm (zm zk hs) hf) hx)
  exact ⟨M,f,b.mpr (Filter.Eventually.of_forall hb),(hm'.eq_iff hY).mpr (Filter.Eventually.of_forall hm),
    (hu'.eq_iff (rep_hcard hs)).mpr (Filter.Eventually.of_forall hu),
    ((pa hk₁ hk₂).eq_iff (rep_hcard hs)).mpr (Filter.Eventually.of_forall hk)⟩
lemma op_complete (p:A.Pure) :
    ∃ (B:Op S K G) (f:IPred S),
      B.Binary∧B.Pure∧B*mask f=B∧IsUnit (A+B) ∧
      (mask f:Op S K G).rank+A.rank=1:=by
  obtain ⟨M,f,bm,m,u,k⟩ :
      ∃ (M:HMatrix S S K) (f:IPred S),
        binFK M ∧
        M*(mask f:Op S K G).matrix=M ∧
        rk (A.matrix+M)=hcard S ∧
        rk (mask f:Op S K G).matrix+A.rawRank=hcard S:=by
      let C:=adB1 (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) (idxDec (I:=S))) A
      obtain ⟨j,x,h⟩:=C.ok
      exact liftCompleteFK h.1.1.1.2 h.1.1.2 h.1.2 h.2
  refine ⟨ofMatrix M,f, ?_,pure_ofMatrix _, ?_, ?_, ?_⟩
  · intro i j g;rw [coeff_ofMatrix];split;exact binFK_apply bm i j;exact .inl rfl
  · rw [← (pure_mask f).ofMatrix_matrix, ←ofMatrix_mul,m]
  · rw [←p.ofMatrix_matrix, ←ofMatrix_add,(pure_ofMatrix _).isUnit_iff, ←rk_matrix,
      matrix_ofMatrix];exact u
  · rw [rk_matrix] at k
    have st:=(rank_hasSt (mask f:Op S K G)).add (rank_hasSt A)
    have e:((mask f:Op S K G).rawRank:(fixed ℝ))+A.rawRank=hcard S:=by
      rw [← hnatCast_add,k]
    rw [←add_div,e,div_self card_cast_pos.ne'] at st
    exact st.unique HasSt.one
variable [NumberField K] {n:(fixed ℕ)} [OAI.NumberTheory.RFS.Fits S n]
def htM (M:HMatrix S S K):(fixed ℝ):=(by refine (imB1 (adB1 (adB1 start S) M) _).pick ?_;exact (fun ρ=>rowHt ρ.2))
lemma htM_bounded (h:A.Good n):(Grow 2 (htM A.matrix) ((n:(fixed ℝ)))):=by
  have b:=A.bdd_logHouse
  have l:=A.logHouse_nonneg
  have f:=(inferInstance:HFinite S).out
  have:0≤htM A.matrix∧htM A.matrix≤hlog (hcard S)+A.logHouse:=by
    have hn:Nonempty S:=ne
    (revert b l f hn;refine (askSt (adB1 (adB1 start S) A) _).use ?_;rintro ⟨⟨_,S⟩,A⟩ b l f hn;letI:=f;letI:=hn)
    let:=Fintype.ofFinite S
    rw [Nat.card_eq_fintype_card]
    refine ⟨rowHt_nonneg _,rowHt_le.mpr
      ⟨add_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) l,fun v i => ?_⟩⟩
    rw [Real.exp_add,Real.exp_log (by positivity)]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>b i j 1 v)
  exact (Grow.of_nonneg_le this.1 this.2).trans ((OAI.NumberTheory.RFS.Fits.small (n:=n) (S:=S)).grow.add h.bound)
private lemma shortOrdFK {S:Type} [Fintype S] {ε:ℝ} (he:0<ε)
    (A:Matrix S S (MonoidAlgebra K G)) :
    let X:=A.map fun a=>a.coeff 1
    let c:=4*HR.rad K+rdLog K/2+2+(rowHt X+3)/ε
    ∃ Y:Matrix S S K,(∀ i j g,IsIntegral ℤ ((A i j).coeff g)) →
      0≤c∧X*Y=0∧(∀ i j g,IsIntegral ℤ (((Y.map (MonoidAlgebra.single (1:G))) i j).coeff g)) ∧
      (∀ i j g (v:Arch K), ‖v (((Y.map (MonoidAlgebra.single (1:G))) i j).coeff g)‖ ≤ Real.exp c) ∧
      (1-ε)*(Nat.card S:ℝ)≤(X.rank:ℝ)+(Y.rank:ℝ):=by
  classical
  intro X c
  by_cases i:∀ i j g,IsIntegral ℤ ((A i j).coeff g)
  swap
  · exact ⟨0,fun hi=>False.elim (i hi)⟩
  have d:=rdLog_nonneg K
  have f:=HR.one_le_rad K
  have u:=rowHt_nonneg X
  have l:0≤(rowHt X+3)/ε:=by positivity
  obtain ⟨B,m,ok,b,r⟩:=exists_short X c (fun _ _=>i _ _ _)
    (by unfold c;linarith) (ε:=ε) (by unfold c;linarith) (by unfold c;field_simp;nlinarith)
  refine ⟨B,fun _=>⟨by unfold c;linarith,m,?_,?_,by rw [Nat.card_eq_fintype_card];exact r⟩⟩
  · intro i j g
    rw [Matrix.map_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply]
    split;exact ok i j;exact isIntegral_zero
  · intro i j g v
    rw [Matrix.map_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply]
    split;exact b i j v;simp;positivity
set_option maxHeartbeats 520000 in
open NSA.Tiny NSA.Transfer NSA.ShelfModel in
private lemma short_witnessFK {ε:ℝ} (he:0<ε) (h:A.Good n) :
    let c:fixed ℝ:=std (4*HR.rad K+rdLog K/2+2)+(htM A.matrix+3)/std ε
    ∃ M:HMatrix S S K,0≤c∧A.matrix*M=0 ∧
      (ofMatrix M:Op S K G).Integral∧(ofMatrix M:Op S K G).Bdd c ∧
      std (1-ε)*(hcard S:(fixed ℝ))≤A.rawRank+(rk M:(fixed ℝ)):=by
  suffices H:∀ {j:NSA.ShelfModel.Stage} {T:Sample→Type}
      {F:∀ i,Fintype (T i)} {X:∀ i,Matrix (T i) (T i) (MonoidAlgebra K G)},
      NSA.Rep j S T→NSA.Rep j (idxFin (I:=S)) F→NSA.Rep j A X →
      let c:fixed ℝ:=std (4*HR.rad K+rdLog K/2+2)+(htM A.matrix+3)/std ε
      ∃ M:HMatrix S S K,0≤c∧A.matrix*M=0 ∧
        (ofMatrix M:Op S K G).Integral∧(ofMatrix M:Op S K G).Bdd c ∧
        std (1-ε)*(hcard S:(fixed ℝ))≤A.rawRank+(rk M:(fixed ℝ)) by
    let C:=adB1 (adB1 (adB1 start S) (idxFin (I:=S))) A
    obtain ⟨j,x,w⟩:=C.ok
    exact H w.1.1.2 w.1.2 w.2
  intro j T F X hs hf hx c
  letI fi (i):Fintype (T i):=F i
  choose Y hy using fun i=>shortOrdFK he (X i)
  obtain ⟨M,hm⟩:=(repMatrix K hs hs).exists_represented Y
  let P:=fun i=>(X i).map fun a=>a.coeff 1
  let W:=fun i=>(Y i).map (MonoidAlgebra.single (1:G))
  let C:=fun i=>4*HR.rad K+rdLog K/2+2+(rowHt (P i)+3)/ε
  have hp:NSA.Rep j A.matrix P:=by exact zr (zm (zm zk hs) hx)
  have hw:NSA.Rep j (ofMatrix M:Op S K G) W:=by exact zr (zm (zm zk hs) hm)
  have ht:NSA.Rep j (htM A.matrix) (fun i=>rowHt (P i)):=by exact zr (zm (zm zk hs) hp)
  have hc:NSA.Rep j c C:=by
    exact pa (rep_std j (4*HR.rad K+rdLog K/2+2)) (pd (pa ht (rep_std j 3)) (rep_std j ε))
  have hu:NSA.Rep j (A.matrix*M) (fun i=>P i*Y i):=by
    exact zr (zm (zm (zm (zm (zm (zm zk hs) hs) hs) hf) hp) hm)
  have hz:NSA.Rep j (0:HMatrix S S K) (fun i=>(0:Matrix (T i) (T i) K)):=by
    exact zr (zm (zm zk hs) hs)
  have hi:Tr j A.Integral (fun i=>∀ a b g,IsIntegral ℤ (((X i) a b).coeff g)):=by
    exact zq (zm (zm zk hs) hx)
  have hI:Tr j (ofMatrix M:Op S K G).Integral (fun i=>∀ a b g,IsIntegral ℤ (((W i) a b).coeff g)):=by
    exact zq (zm (zm zk hs) hw)
  have hB:Tr j ((ofMatrix M:Op S K G).Bdd c)
      (fun i=>∀ a b g (v:Arch K), ‖v (((W i) a b).coeff g)‖ ≤ Real.exp (C i)):=by
    exact zq (zm (zm (zm zk hs) hw) hc)
  have hR:NSA.Rep j A.rawRank (fun i=>(P i).rank):=by exact zr (zm (zm (zm zk hs) hf) hx)
  have hM:NSA.Rep j (rk M) (fun i=>(Y i).rank):=by exact zr (zm (zm (zm zk hs) hf) hm)
  have q:=(hi.mp h.integral).mono fun i v=>hy i v
  exact ⟨M,(ple (rep_std j (0:ℝ)) hc).mpr (q.mono fun i e=>e.1),
    (hu.eq_iff hz).mpr (q.mono fun i e=>e.2.1),hI.mpr (q.mono fun i e=>e.2.2.1),
    hB.mpr (q.mono fun i e=>e.2.2.2.1),
    (ple (pm (rep_std j (1-ε)) (phnat (α:=ℝ) (rep_hcard hs))) (pa (phnat hR) (phnat hM))).mpr
      (q.mono fun i e=>e.2.2.2.2)⟩
lemma short_kernel {ε:ℝ} (he:0<ε) (h:A.Good n) (p:A.Pure) :
    ∃ B:Op S K G,B.Good n∧B.Pure∧A*B=0∧1-ε≤A.rank+B.rank:=by
  let c:(fixed ℝ):=std (4*HR.rad K+rdLog K/2+2)+(htM A.matrix+3)/std ε
  have cb:(Grow 2 c ((n:(fixed ℝ)))):=by
    have e:(std ε:(fixed ℝ))⁻¹=std (ε⁻¹):=(std_inv ε).symm
    unfold c;rw [div_eq_mul_inv _ (std ε),e]
    have f:=(OAI.NumberTheory.RFS.Fits.large S (n:=n)).grow
    have z:Grow (2:fixed ℝ) 3 1:=by simpa using (trop_std 3).1
    refine ((trop_std _).1.trans f).add ?_
    simpa only [mul_one] using ((htM_bounded h).add (z.trans f)).mul (trop_std (ε⁻¹)).1
  obtain ⟨M,cn,m,ok,b,r⟩:=short_witnessFK he h
  have bd:=b
  refine ⟨ofMatrix M,⟨(pure_ofMatrix _).supp,ok, ?_⟩,pure_ofMatrix _, ?_, ?_⟩
  · exact (Grow.of_nonneg_le (ofMatrix M:Op S K G).logHouse_nonneg (bd.logHouse_le cn)).trans cb
  · rw [←p.ofMatrix_matrix, ←ofMatrix_mul,m,ofMatrix_zero]
  · apply ((HasSt.of_std _).le ((rank_hasSt _).add (rank_hasSt _))).mpr
    rw [←add_div, ←rk_matrix (ofMatrix _),matrix_ofMatrix]
    exact .of_le ((le_div_iff₀ card_cast_pos).mpr r)
lemma rat_kernel {ε:ℝ} (he:0<ε) (h:A.Rat n) (p:A.Pure) :
    ∃ B:Op S K G,B.Rat n∧B.Pure∧A*B=0∧1-ε≤A.rank+B.rank:=by
  obtain ⟨x,hx,_,g⟩:=h
  obtain ⟨B,b,q,k,r⟩:=short_kernel he g ((pure_scalar x).mul p)
  refine ⟨B,b.rat,q,?_,r.trans (add_le_add ?_ le_rfl)⟩
  · replace k:=congrArg (scalar x⁻¹ * ·) k
    rw [mul_zero, ←mul_assoc, ←mul_assoc, ←scalar_mul,inv_mul_cancel₀ hx,
      scalar_one,one_mul] at k
    exact k
  · exact (pure_scalar x).rank_mul_le_right p
end OAI.NumberTheory.RFS.Op.Short
end
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RFS.SpecAction
open OAI.NumberTheory.RankCircuits NSA
open Op Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj
variable {S:NSA.Obj.{0}} {K G:Type} [Field K] [Group G] [HIdx S]
variable {C:Stage} {V:C.Obj}
variable [NumberField K] [Nonempty S] {n:(fixed ℕ)} [Fits S n]
variable {act:Op S K G→((OAI.NumberTheory.RFS.Stage.Obj.Hom V V))}
variable (h:SpecAction n act)
variable (full:∀ A,A.Rat n→A.Pure→IsUnit A→len (act A).range=V.vol)
include h full
lemma rank_lower {A:Op S K G} (a:A.Rat n) (p:A.Pure) :
    V.vol*A.rank≤len (act A).range:=by
  obtain ⟨B,f,bin,q,m,u,k⟩:=Short.op_complete p
  have b:B.Rat n:=(bin.good q.supp).rat
  have cost:len (act B).range≤V.vol*((mask f:Op S K G).rank):=by
    rw [show V.vol=len (⊤ : V.Cut) from rfl, ←h.mask_formula (fun _ _ _=>le_top) f,
      ←Hom.map_top]
    conv_lhs=>rw [←m,h.mul b (rat_mask _),Hom.mul_map]
    exact Hom.len_map_le ..
  have sum:V.vol≤len (act A).range+len (act B).range:=by
    rw [←full _ (a.add b) (p.add q) u,h.add a b, ←len_val]
    refine le_add_of_nonneg_of_le (Cut.len_nonneg _) (len_mono ?_)
    exact Hom.add_map_le le_sup_left le_sup_right
  linarith [congrArg (V.vol * ·) k]
lemma rank_of_full:SpecRank n act where
  toSpecAction:=h
  range {A} a p:=by
    refine le_antisymm ?_ (h.rank_lower full a p)
    apply le_of_forall_pos_le_add
    intro ε e
    have v:=V.vol_nonneg
    obtain ⟨B,b,q,m,k⟩:=Short.rat_kernel (show 0<ε/(V.vol+1) by positivity) a p
    have ker:V.vol*B.rank≤len (act A).ker:=by
      refine (h.rank_lower full b q).trans (len_mono ?_)
      rw [Hom.ker, ←(act A).gc, ←Hom.map_top, ←Hom.mul_map, ←h.mul a b,m,h.zero,
        Hom.zero_map]
    have r:len (act A).range+len (act A).ker=V.vol:=by
      simpa only [top_inf_eq,Hom.map_top] using! (act A).rank ⊤
    linarith [mul_le_mul_of_nonneg_left k v,div_pos e (show 0<V.vol+1 by positivity),
      div_mul_cancel₀ ε (show V.vol+1≠0 by positivity)]
end OAI.NumberTheory.RFS.SpecAction
end
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
section
noncomputable section
namespace OAI.NumberTheory.RFS.Op
open OAI.NumberTheory.RankCircuits NSA Growth
variable {S:NSA.Obj.{0}} {K G:Type} [Field K] [Group G] [HIdx S]
variable {A B:Op S K G}
open Divisor Module
variable [NumberField K]
lemma inv_bdd_finite {x:K} {c:ℝ} (hi:IsIntegral ℤ x)
    (ha:∀ v:Arch K, ‖v x‖ ≤ Real.exp c) (hc:0≤c) (v:Place K) :
    v.abs (x⁻¹)≤Real.exp ((finrank ℚ K:ℝ)*c):=by
  have h:ht x≤c:=by
    simpa using (cost_arch.mpr ⟨hi,ha⟩).ht_le (by simpa using arch_mono (K:=K) hc)
  rw [← ht_inv,ht_eq,deg_def,psum,div_le_iff₀' (show (0:ℝ)<finrank ℚ K by exact_mod_cast finrank_pos)] at h
  refine (cost_bill x⁻¹ v).trans (Real.exp_le_exp.mpr (le_trans ?_ h))
  exact single_le_finsum v (bill x⁻¹).cofinite (bill_nonneg x⁻¹)
def placeBddFK (x:Hy K) (c:fixed ℝ):Prop :=
  pred (adB1 (adB1 start x) c)
    (fun (ρ:(ρ:(_:Unit)×K)×ℝ)=>∀ v:Place K,v.abs ρ.1.2≤Real.exp ρ.2)
def AllBdd (A:Op S K G) (c:(fixed ℝ)):Prop :=
  ∀ i j g,placeBddFK (A.coeff i j g) c
lemma AllBdd.arch {c:(fixed ℝ)} (h:A.AllBdd c):A.Bdd c:=by
  refine bdd_iff.mpr fun i j g => ?_
  have t:=h i j g
  revert t
  refine (askSt (adB1 (adB1 start (A.coeff i j g)) c) _).use ?_
  rintro ⟨⟨_,x⟩,c⟩ h
  exact fun v=>h (.arch v)
private lemma allBdd_cancel {x:Hy K} {c d:(fixed ℝ)} (hx:x≠0) (hi:hIntegral x)
    (ha:archBdd x c) (hc:0≤c) (hm:(scalar x*A).Integral)
    (hb:(scalar x*A).Bdd d) (hd:0≤d) :
    A.AllBdd (std (finrank ℚ K:ℝ)*c+d):=by
  intro i j g
  replace hm:=integral_iff.mp hm i j g
  replace hb:=bdd_iff.mp hb i j g
  rw [coeff_scalar_mul] at hm hb
  revert hx hi ha hc hm hb hd
  refine (askSt (adB1 (adB1 (adB1 (adB1 start x) c) (A.coeff i j g)) d) _).use ?_
  rintro ⟨⟨⟨⟨_,x⟩,c⟩,a⟩,d⟩ hx hi ha hc hd hm hb
  intro v
  rw [←inv_mul_cancel_left₀ hx a,map_mul,Real.exp_add]
  refine mul_le_mul (inv_bdd_finite hi ha hc v) ?_ (v.abs.nonneg _) (Real.exp_nonneg _)
  cases v with
  | arch w=>exact hb w
  | fin w=>exact (finEmb_norm_le_one w.2 ⟨_,hm⟩).trans (Real.one_le_exp hd)
variable [Nonempty S] {n:(fixed ℕ)}
lemma Rat.allBdd (h:A.Rat n):∃ c:(fixed ℝ),0≤c∧(Grow 2 c ((n:(fixed ℝ))))∧A.AllBdd c:=by
  obtain ⟨x,hx,g,k⟩:=h
  let X:=(scalar x:Op S K G)
  refine ⟨_, ?_, ?_,allBdd_cancel hx (integral_scalar_iff.mp g.integral)
    (bdd_scalar_iff.mp X.bdd_logHouse) X.logHouse_nonneg
    k.integral (X*A).bdd_logHouse (X*A).logHouse_nonneg⟩
  · exact add_nonneg (mul_nonneg (std_strictMono.monotone (Nat.cast_nonneg _)) X.logHouse_nonneg)
      (X*A).logHouse_nonneg
  · have:=g.bound
    have:=k.bound
    unfold X
    refine Grow.add ?_ k.bound
    simpa only [one_mul] using (trop_std (finrank ℚ K:ℝ)).1.mul g.bound
lemma Rat.bound (h:A.Rat n):(Grow 2 A.logHouse ((n:(fixed ℝ)))):=by
  obtain ⟨c,hc,hb,k⟩:=h.allBdd
  have:=k.arch.logHouse_le hc
  have:=A.logHouse_nonneg
  exact (Grow.of_nonneg_le A.logHouse_nonneg (k.arch.logHouse_le hc)).trans hb
variable [Fits S n]
lemma Rat.exists_divAt (h:A.Rat n) :
    ∃ d:ℝ,0≤d ∧ ∀ (p:Nat.Primes) (v:FinEmb K p),A.DivAt n v (-d):=by
  obtain ⟨c,hc,hb,k⟩:=h.allBdd
  have hn:=Fits.large S (n:=n)
  let d:=sts (c/n)
  have hd:HasSt (c/n) d:=has_sts (by
    rw [div_eq_mul_inv]
    have q:=hb.mul (Grow.refl (n:fixed ℝ)⁻¹)
    rw [mul_inv_cancel₀ (Op.cast_pos (Fits.large S (n:=n))).ne'] at q
    exact q)
  have hn':=cast_pos hn
  have hd0:0≤d:=(HasSt.zero.le hd).mpr (.of_le (div_nonneg hc hn'.le))
  refine ⟨d+1,by linarith,fun p v=>divAt_iff.mpr fun i j g => ?_⟩
  rw [qLog_neg,neg_neg]
  have e:c<qLog n p (d+1):=(div_lt_div_iff_of_pos_right hn').mp
    (hasSt_lt hd (qLog_hasSt hn p (d+1)) (by linarith))
  replace k:=k i j g
  revert k e
  refine (askSt (adB1 (adB1 (adB1 start (A.coeff i j g)) c) (qLog n p (d+1))) _).use ?_
  rintro ⟨⟨⟨_,a⟩,c⟩,d⟩ e k
  exact (k (.fin ⟨_,v⟩)).trans (Real.exp_le_exp.mpr e.le)
lemma Rat.exists_integralAt (h:A.Rat n) (p:Nat.Primes) :
    ∃ d:ℝ,0≤d ∧ ∀ v:FinEmb K p,(qpow n p d*A).IntegralAt v:=by
  obtain ⟨d,hd,k⟩:=h.exists_divAt
  exact ⟨d,hd,fun v=>by simpa [DivAt] using k p v⟩
open NumberField
end OAI.NumberTheory.RFS.Op
end
end
end
end
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Stage StagePortal WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open Tower StagePortal.Swing
namespace WCPortal
variable {D:Script} {I:Type} {s:ScoreScale I}
variable {W:I→WC D.wt} [∀ i,(W i).Sound] {R:WC D.wt}
variable {t:Stamp}
lemma enf_fin (B:∀ i,Plate D (W i) t) :
    ∀ᶠ u in cofinite, ∀ i,(B i).enf u=(B i).base u:=by
  rw [cofinite_finPlace]
  exact (cofinite_unram D.K).mono fun _ h _ i=>(B i).enf_eq h
private lemma exists_div {T:D.Bop} (h:T.Rat) (u:FinPlace D.K) :
    ∃ d,T.DivAt u.2 d:=by
  choose g _ hg using fun σ=>(h σ).exists_divAt
  obtain ⟨d,hb⟩:=(Set.finite_range g).bddAbove
  exact ⟨-d,fun σ=>(hg σ _ _).mono (neg_le_neg (hb (Set.mem_range_self _)))⟩
structure Slot (P:WCPortal s W R) (B:∀ i,Plate D (W i) t) where
  full (i):(B i).Full
  F:R.Face
  c:P.cold.Link (fun i=>(B i).obj) F.obj
  h (u):(P.swing u).TLink (fun i=>(B i).loc u) (F.loc u)
  ready (w):P.frame.Ready (fun i=>(B i).can w) F c h
lemma has_slot (P:WCPortal s W R) (B:∀ i,Plate D (W i) t)
    (full:∀ i,(B i).Full) (fit:∀ w,ScoreScale.FitsBundle s (fun i=>(B i).can w)) :
    Nonempty (P.Slot B):=by
  obtain ⟨F,c,h,e⟩:=P.frame.has (fit 0)
  exact ⟨full,F,c,h,fun w=>⟨fit w,e.join,e.track⟩⟩
namespace Slot
variable {P:WCPortal s W R} {B:∀ i,Plate D (W i) t} (L:P.Slot B)
lemma join (u):(L.h u).Join (fun i=>(B i).base u) (L.F.base u) :=
  (L.ready 0).join u
def enf (u):=(L.h u).lat (fun i=>(B i).enf u)
lemma join_enf (u):(L.h u).Join (fun i=>(B i).enf u) (L.enf u):=by
  have b:=(L.join u).bound
  refine TLink.Bound.join (b.between (b.down (-t.ram D u.1))
    (.of_forall fun i=>(B i).le_enf u) (.of_forall fun i => ?_))
  simpa only [Lat.down_down,add_neg_cancel,Lat.down_zero] using
    Lat.down_mono (-t.ram D u.1) ((B i).ram u)
def action:BAction D L.F.obj where
  act T:=L.c.map L.c (fun i=>(B i).act T)
  act_one:=(congrArg _ (funext fun i=>(B i).act_one)).trans L.c.map_id
  act_add h k:=(congrArg _ (funext fun i=>(B i).act_add h k)).trans (L.c.map_add L.c _ _)
  act_mul h k:=(congrArg _ (funext fun i=>(B i).act_mul h k)).trans
    (L.c.map_comp L.c L.c _ _)
def hot (u) (T:D.Bop):=(L.h u).map (L.h u) (fun i=>(B i).hot u T)
lemma maps (u) {T:D.Bop} (ht:T.Rat) :
    (L.h u).Maps (L.h u) (fun i=>(B i).hot u T) (L.hot u T):=by
  obtain ⟨d,hd⟩:=exists_div ht u
  have b:=(L.join u).bound
  exact (TLink.bounded_of_sends b (b.down _) (.of_forall fun i =>
    (L.full i).sends_lo ht hd)).maps
variable [R.Sound]
def board:Board D R t where
  toFace:=L.F
  toBAction:=L.action
  coat w:=P.coat (L.ready w)
  enf:=L.enf
  enf_fin:=(enf_fin B).mono fun u hu=>(L.join_enf u).eq (L.join u) (.of_forall hu)
  hot:=L.hot
  sync h w w' u:=(P.pair (L.ready w) (L.ready w')).sync (L.maps u h)
    (.of_forall fun i=>(B i).sync h w w' u)
  pow_pos u _ hd:=(L.maps u (D.rat_lift (D.rat_pow ..))).sends
    (L.join u) (L.join u) (.of_forall fun i=>(B i).pow_pos u hd)
  pow_lo u d:=(L.maps u (D.rat_lift (D.rat_pow ..))).sends
    (L.join u) ((L.join u).down _) (.of_forall fun i=>(B i).pow_lo u d)
end Slot
end WCPortal
end OAI.NumberTheory.RFS
end
end
end
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Stage StagePortal WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
namespace WCPortal
variable {D:Script} {I:Type} {s:ScoreScale I}
variable {W:I→WC D.wt} [∀ i,(W i).Sound] {R:WC D.wt}
variable {t:Stamp}
variable [R.Sound]
namespace Slot
variable {P:WCPortal s W R} {B:∀ i,Plate D (W i) t} (L:P.Slot B)
lemma stable (X) (hx:∀ᶠ i in s.filter,(B i).Stable (X i)) :
    L.board.Stable (L.c.cut X) :=
  fun q d =>
    (L.c.cut_map L.c (fun i=>(B i).vert (D.pow q d)) X).symm.trans_le
      (L.c.cut_mono' (hx.mono fun _ hi=>hi q d))
lemma reads_rate (u X) (hx:∀ᶠ i in s.filter,(B i).Stable (X i)) :
    s.Reads (fun i=>(B i).rate u (X i)) (L.board.rate u (L.c.cut X)):=by
  let U:=fun i=>(B i).red u (X i)
  have red:(L.h u).sub U=L.board.red u (L.c.cut X):=(L.ready 0).track u X
  have h':(L.board.flow u).Stable ((L.h u).sub U) :=
    red.symm ▸ L.board.stable_red u (L.stable X hx)
  have hr:=Swing.TLink.reads_response (F:=fun i=>(B i).flow u)
    (fun a=>L.maps u (D.rat_lift (D.rat_pow ..)))
    (hx.mono fun i=>(B i).stable_red u) h'
  rw [red,R.unit,one_mul] at hr
  exact hr.congr fun i=>by rw [(W i).unit,one_mul];rfl
lemma cal (X) (hx:∀ᶠ i in s.filter,(B i).Cal (X i)) :
    L.board.Cal (L.c.cut X) :=
  let h:=hx.mono fun _ hi=>hi.stable
  ⟨L.stable X h,fun u=>((L.reads_rate u X h).congr' (hx.mono fun _ hi =>
    hi.eq u)).unique ((L.c.reads_len X).const_mul _)⟩
def plate:Plate D R t where
  toBoard:=L.board
  calibrated:=L.c.cut_top ▸ L.cal _ (.of_forall fun i=>(B i).calibrated)
  fee_id w w':=L.c.map_id ▸ (P.pair (L.ready w) (L.ready w')).fee
    ((L.c.reads_vol.const_mul _).const_mul _)
    (.of_forall fun i=>(B i).fee_id w w')
  fee_pow q w w' d hd hw:=(P.pair (L.ready w) (L.ready w')).integral
    (.of_forall fun i=>(B i).fee_pow q w w' d hd hw)
  pow_other u _ hq d:=(L.maps u (D.rat_lift (D.rat_pow ..))).sends
    (L.join u) (L.join u) (.of_forall fun i=>(B i).pow_other u hq d)
  le_enf u:=(L.h u).mono (L.join u) (L.join_enf u) (.of_forall fun i=>(B i).le_enf u)
  ram u:=(L.h u).mono ((L.join_enf u).down _) (L.join u) (.of_forall fun i=>(B i).ram u)
abbrev pass (w):P.frame.Pass (fun i=>(B i).can w) (L.plate.can w) L.c L.h :=
  P.pass (L.ready w)
def sepAlter (w):(L.pass w).Alter where
  upper i:=(B i).enf
  lower:=L.enf
  join:=L.join_enf
  fin:=enf_fin B
lemma plate_full:L.plate.Full where
  rank_vert {T} hp ht:=by
    let f:=fun i=>(B i).vert T
    have hr:=L.c.reads_len (fun i=>(f i).range)
    rw [L.c.cut_range L.c f] at hr
    exact (hr.congr fun i=>(L.full i).rank_vert hp ht).unique (L.c.reads_vol.mul_const _)
  integral h w w' hc :=
    (P.pair (L.ready w) (L.ready w')).integral
      (.of_forall fun i=>(L.full i).integral h w w' hc)
  integral_pr σ w :=
    ((P.pair (L.ready w) (L.ready w)).modify (L.sepAlter w) (L.sepAlter w)).integral
      (.of_forall fun i=>(L.full i).integral_pr σ w)
  enf_maps h u hi:=(L.maps u h).sends (L.join_enf u) (L.join_enf u)
    (.of_forall fun i=>(L.full i).enf_maps h u hi)
  base_maps h u hi hb:=(L.maps u h).sends (L.join u) (L.join u)
    (.of_forall fun i=>(L.full i).base_maps h u hi hb)
end Slot
end WCPortal
end OAI.NumberTheory.RFS
end
end
end
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Stage StagePortal WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
namespace WCPortal
variable {I:Type} {D:Script} {s:ScoreScale I} {A:I→Cabinet D} {M:Menu}
variable {R:WC D.wt}
structure Receive (P:WCPortal s (fun i=>(A i).W) R) (f:ScoreScale.FitsCabinet s A M) where
  slot (t:M):P.Slot (f.slot t)
  F (w:ℝ):R.Face
  v (w):P.cold.Link (fun i=>((A i).V w).obj) (F w).obj
  h (w u):(P.swing u).TLink (fun i=>((A i).V w).loc u) ((F w).loc u)
  ready (w):P.frame.Ready (fun i=>(A i).V w) (F w) (v w) (h w)
lemma has_receive (P:WCPortal s (fun i=>(A i).W) R) (f:ScoreScale.FitsCabinet s A M) :
    Nonempty (P.Receive f):=by
  choose F v h e using fun w=>P.frame.has (f.fits_V w)
  exact ⟨fun t=>(P.has_slot _ (fun i=>(A i).full _) (f.fits_slot t)).some,F,v,h,e⟩
namespace Receive
variable {P:WCPortal s (fun i=>(A i).W) R} {f:ScoreScale.FitsCabinet s A M}
variable (L:P.Receive f)
abbrev c (t):=(L.slot t).c
def rhot (t r u):=((L.slot t).h u).map ((L.slot r).h u)
  (fun i=>(A i).rhot (f.atI t i) (f.atI r i) u)
lemma maps {t r:M} (h:r.val.Thin t.val) (u) :
    ((L.slot t).h u).Maps ((L.slot r).h u)
      (fun i=>(A i).rhot (f.atI t i) (f.atI r i) u) (L.rhot t r u) :=
  (Swing.TLink.bounded_of_sends ((L.slot t).join u).bound ((L.slot r).join u).bound
    (.of_forall fun i=>(A i).rhot_base h u)).maps
variable [R.Sound]
def square:Square D where
  W:=R
  menu:=M
  slot t:=(L.slot t).plate
  full t:=(L.slot t).plate_full
  V w:=(P.coat (L.ready w)).bundle
  neutral w:=(P.pass (L.ready w)).semistable (fun i=>(A i).neutral w)
  ev t w:=(L.v w).map (L.c t) (fun i=>(A i).ev (f.atI t i) w)
  send T w w':=(L.v w).map (L.v w') (fun i=>(A i).send T w w')
  res t r:=(L.c t).map (L.c r) (fun i=>(A i).res (f.atI t i) (f.atI r i))
  rhot:=L.rhot
  V_vol w:=(L.v w).reads_vol.unique (f.reads_V w)
  slot_vol t:=(L.c t).reads_vol.unique (f.reads_slot t)
  surj t :=
    let ⟨w,h⟩:=f.surj t
    ⟨w,(L.v w).surjective' (L.c t) h⟩
  inj t w h:=(L.v w).injective (L.c t) (fun i=>(A i).inj _ h)
  ev_integral t w :=
    (P.pair (L.ready w) ((L.slot t).ready w)).integral
      (.of_forall fun i=>(A i).ev_integral _ w)
  send_integral h w w' hw :=
    (P.pair (L.ready w) (L.ready w')).integral
      (.of_forall fun i=>(A i).send_integral h hw)
  ev_send t _ h w w' hw:=(L.v w).map_square (L.v w') (L.c t) (L.c t)
    (fun i=>(A i).ev_send _ h hw)
  radix q d w w' hd hw e:=(L.v d).range_inf_range (L.v w) (L.v w')
    (fun i=>(A i).radix q hd hw e)
  res_ev {t r} h w:=(L.v w).map_triangle (L.c t) (L.c r) (fun i=>(A i).res_ev h w)
  res_act {t r} h _ ht:=(L.c t).map_square (L.c t) (L.c r) (L.c r)
    (fun i=>(A i).res_act h ht)
  rsync {t r} h w w' u:=(P.pair ((L.slot t).ready w) ((L.slot r).ready w')).sync
    (L.maps h u) (.of_forall fun i=>(A i).rsync h w w' u)
  rhot_base {t r} h u:=(L.maps h u).sends ((L.slot t).join u) ((L.slot r).join u)
    (.of_forall fun i=>(A i).rhot_base h u)
  rhot_enf {t r} h u:=(L.maps h u).sends ((L.slot t).join_enf u) ((L.slot r).join_enf u)
    (.of_forall fun i=>(A i).rhot_enf h u)
end Receive
end WCPortal
end OAI.NumberTheory.RFS
end
end
end
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Stage StagePortal WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
namespace WCPortal
variable {I:Type} {D:Script} {s:ScoreScale I} {A:I→Cabinet D} {M:Menu}
variable {R:WC D.wt} [R.Sound]
namespace Receive
variable {P:WCPortal s (fun i=>(A i).W) R} {f:ScoreScale.FitsCabinet s A M}
variable (L:P.Receive f)
lemma bias_mono (t:M) {w w'} (h:w≤w') :
    ((L.slot t).pass w).bias≤((L.slot t).pass w').bias:=by
  let q:=(L.slot t).pass w'
  obtain ⟨X,cut,hx⟩:=((L.slot t).pass w).relax.attain (t:=0) (Bundle.deg_bot _)
  rw [zero_add] at hx
  have cmp (i):=(f.slot t i).deg_mono_width h (X i)
  obtain ⟨r,hr⟩:=BundleFam.exists_scores
    (A:=fun i=>(f.slot t i).can w') (X:=X) q.fits hx.2.bound
    (hx.1.mono fun i hi=>hi.price.symm.trans_le (cmp i))
  refine le_trans (hx.le hr.2 (hr.1.mono fun i hi=>(cmp i).trans_eq hi.price)) ?_
  have e:=q.relax.lower ⟨X,cut,hr⟩
  rw [Bundle.deg_bot] at e
  exact sub_nonpos.mp (WithBot.coe_le_coe.mp e)
abbrev toll (t:M):ℝ:=((L.slot t).pass t.val.width).bias
lemma ordinary_le (t:M) {r} (h:s.Reads (fun i=>(A i).ordinary (f.atI t i)) r) :
    L.square.ordinary t+L.toll t≤r:=by
  obtain ⟨w,hw,surj⟩:=f.surj_ge t t.val.width
  apply le_trans (add_le_add le_rfl (L.bias_mono t hw))
  apply le_of_add_le_add_right (a:=(w - t.val.width)*(L.square.slot t).capacity)
  unfold Cabinet.ordinary
  erw [add_right_comm, ← Plate.mass_width,Plate.capacity,L.square.slot_vol]
  exact ((L.slot t).pass w).mass_le (f.reads_mass t h w)
    (surj.mono fun i=>(A i).deg_le_mass _ w)
end Receive
end WCPortal
end OAI.NumberTheory.RFS
end
end
end
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Stage StagePortal WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
namespace WCPortal
variable {I:Type} {D:Script} {s:ScoreScale I} {A:I→Cabinet D} {M:Menu}
variable {R:WC D.wt} [R.Sound]
namespace Receive
variable {P:WCPortal s (fun i=>(A i).W) R} {f:ScoreScale.FitsCabinet s A M}
variable (L:P.Receive f)
variable (t:M) (p:Fee.Probe D)
lemma cut_suffix {r} (h:Fee.Available M t.val r) :
    (L.c t).cut (fun i=>(A i).suffix (f.atI t i) r)=L.square.suffix t r:=by
  cases r with
  | none=>exact (L.c t).cut_top
  | some r =>
    obtain ⟨hr,ht⟩:=h r rfl
    let z:M:=⟨r,hr⟩
    refine (congrArg _ (funext fun i=>(A i).suffix_some (f.atI t i)
      (v:=f.atI z i) ht)).trans ?_
    exact ((L.c t).cut_ker (L.c z) _).trans (L.square.suffix_some t (v:=z) ht).symm
lemma cut_web (h:Fee.Valid M ⟨t.val,some p⟩) :
    (L.c t).cut (fun i=>(A i).web (f.atI t i) p.block p.thinner) =
      L.square.web t p.block p.thinner:=by
  unfold Cabinet.web
  refine ((L.c t).cut_iSup _).trans (iSup_congr fun j => ?_)
  exact ((L.c t).cut_map (L.c t) _ _).trans (congrArg _ (L.cut_suffix t (h.thinner rfl j)))
lemma cut_probe (h:Fee.Valid M ⟨t.val,some p⟩) :
    (L.c t).cut (fun i=>(A i).probe (f.atI t i) p)=L.square.probe t p :=
  ((L.c t).cut_map (L.c t) _ _).trans (congrArg _ (L.cut_web t p h))
lemma join_shrink (u) :
    ((L.slot t).h u).Join (fun i=>(A i).shrink (f.atI t i) p u)
      (L.square.shrink t p u) :=
  ((L.slot t).join u).imposeSet ((L.slot t).join u)
    (fun T h=>(L.slot t).maps u (p.okExtra T h).rat)
lemma relax_shrink :
    Relax
      (BundleFam.Cap (fun i=>(A i).shrunk (f.atI t i) p t.val.width) (L.c t))
      (L.square.shrunk t p t.val.width).deg
      (L.toll t) :=
  let z:((L.slot t).pass t.val.width).Alter :=
    ⟨_,_,L.join_shrink t p,(enf_fin (f.slot t)).mono fun _ hu i =>
      (A i).shrink_eq _ _ (hu i)⟩
  z.recover
lemma extra_le (hp:Fee.Valid M ⟨t.val,some p⟩) {b}
    (hb:s.Reads (fun i=>(A i).extra (f.atI t i) p) b) :
    L.square.extra t p≤b:=by
  obtain ⟨r,hr⟩:∃ r,s.Reads (fun i=>(A i).ordinary (f.atI t i)) r :=
    ⟨_,(f.fee_bound t).reads⟩
  have h:=(L.relax_shrink t p).lower (t:=r - b)
    ⟨_,L.cut_probe t p hp,
     .of_forall (fun i=>(A i).good_shrunk_probe _ _ _),
     (hr.sub hb).congr fun _=>sub_sub_cancel ..⟩
  erw [(L.square.good_shrunk_probe _ _ _).price,WithBot.coe_le_coe] at h
  have h':=L.ordinary_le t hr
  unfold Cabinet.extra
  linarith only [h,h']
lemma fee_le {g:Fee D} {b} (hg:g.Valid M)
    (hb:s.Reads (fun i=>(A i).fee g) b) :
    L.square.fee g≤b:=by
  rcases g with ⟨t,_|p⟩
  · let z:M:=⟨t,hg.mem⟩
    rw [show (Fee.mk t none:Fee D) = .ordinary z.val from rfl,L.square.fee_ordinary z]
    have hr:=hb.congr fun i=>(A i).fee_ordinary (f.atI z i)
    exact (le_add_of_nonneg_right (((L.slot z).pass _).bias_nonneg)).trans (L.ordinary_le z hr)
  · let z:M:=⟨t,hg.mem⟩
    exact (L.square.fee_extra (s:=z) hg).trans_le
      (L.extra_le z p hg (hb.congr fun i =>
        (A i).fee_extra (s:=f.atI z i) (hg.mono (f.sub i))))
end Receive
end WCPortal
end OAI.NumberTheory.RFS
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RFS
lemma cabinetPortalTheory [StagePortalTheory]:CabinetPortalTheory where
  create {I D s A M} hs f:=by
    obtain ⟨R,hR,⟨P⟩⟩:=WCPortal.create s hs (fun i=>(A i).W) D.wt_pos ⟨_,f.fits_V 0⟩
    obtain ⟨L⟩:=P.has_receive f
    exact ⟨L.square,rfl,⟨{
      sub:=f.sub
      cold:=P.cold
      vLink:=L.v
      sLink:=L.c
      map_ev _ _:=rfl
      map_send _ _ _:=rfl
      map_act _ _:=rfl
      map_res _ _:=rfl
      neutral w _:=(P.pass (L.ready w)).neutral (fun i=>(A i).neutral w)
      cal t:=(L.slot t).cal
      fee_le:=L.fee_le
    }⟩⟩
end OAI.NumberTheory.RFS
end
end
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Filter OAI.NumberTheory.RankCircuits NSA Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RFS.Stage OAI.NumberTheory.RFS.Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open Classical Tower WC.Bundle
variable {D:Script}
def bad (D:Script):Finset Nat.Primes :=
  (show {p | ¬ Unram D.K p}.Finite from cofinite_unram D.K).toFinset
@[simp] theorem mem_bad (p):p∈bad D ↔ ¬ Unram D.K p:=Set.Finite.mem_toFinset _
namespace Plate
variable {W:WC D.wt} [W.Sound] {s:Stamp} (P:Plate D W s)
def bleed (L:P.Bases) (X:P.obj.Cut) (p:Nat.Primes) :=
  ∑ v:FinEmb D.K p,D.wt ⟨p,v⟩*(P.red ⟨p,v⟩ X).idx (P.enf ⟨p,v⟩) (L ⟨p,v⟩)
def gain (L:P.Bases) (X:P.obj.Cut) := ∑ p∈bad D,P.bleed L X p
lemma price_gain {X} (h:P.Good X) (w:ℝ) (L:P.Bases)
    (i:∀ᶠ u in cofinite,L u=P.base u)
    (e:∀ u,Unram D.K u.1→L u=P.enf u) :
    (P.sep w).price X=((P.can w).modify L i).price X+P.gain L X:=by
  let A:=(P.can w).modify L i
  let t:Finset (FinPlace D.K):=(bad D).sigma fun _=>Finset.univ
  have j:∀ᶠ u in cofinite,P.enf u=A.base u :=
    (P.enf_fin.and i).mono fun _ h=>h.1.trans h.2.symm
  have g:A.Good X:=((P.can w).good_modify).mpr (h.can _)
  apply price_eq
  change (A.modify P.enf j).deg X = ↑(A.price X+P.gain L X)
  rw [deg_modify_sum A P.enf j t,g.price,Finset.sum_sigma,WithBot.coe_add]
  · rfl
  · intro u hu
    exact (e _ (by simpa [t] using hu)).symm
lemma price_gain_can {X} (h:P.Good X) (w) :
    (P.sep w).price X=(P.can w).price X+P.gain P.base X :=
  P.price_gain h w _ (Eventually.of_forall fun _=>rfl) (fun _ k=>(P.enf_eq k).symm)
lemma bleed_sub_le {X Y} (h:X≤Y) (p) :
    P.bleed P.base Y p - P.bleed P.base X p ≤
      (len Y - len X)*s.ram D p:=by
  rw [bleed,bleed, ←Finset.sum_sub_distrib]
  apply le_trans (Finset.sum_le_sum (g:=fun v =>
    D.wt ⟨p,v⟩*((len Y - len X)*s.ram D p)) ?_)
  · rw [←Finset.sum_mul,D.sum_wt,one_mul]
  intro v _
  rw [←mul_sub]
  apply mul_le_mul_of_nonneg_left _ (D.wt_pos _).le
  let u:FinPlace D.K:=⟨p,v⟩
  have le:=Sub.idx_mono (P.red_mono u h) (P.ram u)
  have e (Z):=(P.red u Z).idx_add (P.enf u) (P.base u)
    ((P.enf u).down (s.ram D u.1))
  simp only [Sub.idx_down,P.rank_red,u] at e le
  linarith [e X,e Y]
lemma gain_sub_le {X Y} (h:X≤Y) :
    P.gain P.base Y - P.gain P.base X ≤
      (len Y - len X)*(6*s.t*rdLog D.K/s.a):=by
  rw [gain,gain, ← Finset.sum_sub_distrib,rdLog_sum (bad D)
    (fun p hp=>by simpa using hp),Finset.mul_sum,Finset.sum_div,Finset.mul_sum]
  exact Finset.sum_le_sum (fun p _=>P.bleed_sub_le h p)
end Plate
namespace Cabinet
variable (C:Cabinet D) (s:C.menu) (p:Fee.Probe D)
lemma price_gain {X} (h:(C.slot s).Good X) (w) :
    ((C.slot s).sep w).price X=(C.shrunk s p w).price X +
      (C.slot s).gain (C.shrink s p) X:=by
  apply (C.slot s).price_gain h
  intro u k
  rw [(C.slot s).enf_eq k]
  exact C.shrink_eq s p ((C.slot s).enf_eq k)
end Cabinet
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Square
open Stage.Obj
variable {D:Script} (S:Square D) (v:AllVPlace D.K)
variable {a b c d s t:ℝ}
def vshift (s a b c d:ℝ) :=
  S.pieceHom v.2 (S.vstep v.1 (b-a) (d-c) (a+s-c))
lemma val_vshift (ha:c≤a+s) (hb:d≤b+s) (x) :
    (S.vshift v s a b c d x).val=S.vstep v.1 (b-a) (d-c) (a+s-c) x.val :=
  S.val_pieceHom _ (S.vstep_spot v.1 v.2 (by linarith) (by linarith)) x
lemma vshift_low (a b d) :
    S.vshift v 0 a b a d=S.pieceHom v.2 (S.low v.1 (d-a) (b-a)):=by
  rw [vshift,add_zero,sub_self,S.vstep_zero]
lemma val_vshift_low (a) (h:d≤b) (x) :
    (S.vshift v 0 a b a d x).val=S.low v.1 (d-a) (b-a) x.val:=by
  rw [S.val_vshift v (by linarith) (by linarith),add_zero,sub_self,S.vstep_zero]
abbrev vbars:Tower.Bars (S.vertMotion v) where
  bar a b:=S.piece v.2 (b-a)
  trim _ _:=S.vshift v 0 _ _ _ _
  trim_self x:=by
    apply Subtype.ext
    rw [S.val_vshift_low v _ le_rfl,S.low_self];rfl
  inj {a b c} h:=by
    intro x y e
    apply Subtype.ext
    have p:=congrArg Subtype.val e
    have hc:c≤a+0:=by simpa
    have hb:b≤b+0:=by simp
    have hs:=sub_nonneg.mpr hc
    rw [S.val_vshift v hc hb,S.val_vshift v hc hb,
      S.vstep_full v.1 hs (by ring)] at p
    exact S.send_pow_inj v.1 hs (by linarith) p
  surj {a b d} h:=by
    rw [S.vshift_low]
    intro y
    have hd:d-a≤b-a:=by linarith
    obtain ⟨y,rfl⟩:=S.surj_ontoPiece _ _ y
    obtain ⟨x,rfl⟩:=S.low_surjective v.1 hd y
    exact ⟨_,S.pieceHom_onto _ (S.low_spot v.2 hd) x⟩
  exact {a b c} h k:=by
    rw [S.vshift_low,vshift,add_zero]
    have hs:0≤b-a:=by linarith
    exact S.pieceHom_exact v.2 (S.vstep_spot _ _ hs (by linarith))
      (S.low_spot _ (by linarith)) (S.vstep_exact _ hs (by ring))
  shift s _ _ _ _ _ _:=S.vshift v s _ _ _ _
  semi_shift _ _ _ _ _ _ _:=(S.vshift ..).isHom
  shift_zero _ _ _:=rfl
  shift_shift s t {a b c d e f} ha hb hc hd x:=by
    apply Subtype.ext
    rw [S.val_vshift v hc hd,S.val_vshift v ha hb,
      S.val_vshift v (by linarith) (by linarith), ← Hom.comp_apply,
      S.vstep_comp v.1 (sub_nonneg.mpr ha) (sub_nonneg.mpr hc) (by linarith),
      show a+s-c+(c+t-e)=a+(s+t)-e by ring]
abbrev vtower:=(S.vbars v).tower
def vread (d w):(OAI.NumberTheory.RFS.Stage.Obj.Hom ((S.V w).obj) ((S.vtower v).bar 0 d)) :=
  (S.ontoPiece v.2 (d-0)).comp (S.low v.1 (d-0) w)
lemma vread_low (d w x):S.vread v d d (S.low v.1 d w x)=S.vread v d w x:=by
  unfold vread
  rw [Hom.comp_apply,Hom.comp_apply, ← Hom.comp_apply (S.low ..),
    S.low_low v.1 (show d-0≤d by simp)]
lemma surj_vread (d):Function.Surjective (S.vread v d d) :=
  (S.surj_ontoPiece v.2 (d-0)).comp (S.low_surjective v.1 (by simp))
lemma ker_vread (d):(S.vread v d d).ker=(S.spot v.2 d).ker:=by
  have k (e) (he:e=d) :
      ((S.ontoPiece v.2 e).comp (S.low v.1 e d)).ker=(S.spot v.2 d).ker:=by
    subst e
    rw [S.low_self]
    apply Stage.Obj.Cut.ext;intro x
    rw [Hom.mem_ker,Hom.mem_ker, ← Subtype.val_injective.eq_iff]
    rfl
  exact k (d-0) (sub_zero d)
lemma trim_vread (h:d≤b) (w x) :
    (S.vtower v).trim le_rfl h (S.vread v b w x)=S.vread v d w x:=by
  rw [Tower.Bars.tower_trim]
  change S.vshift v 0 0 b 0 d ((S.ontoPiece _ _) _)=(S.ontoPiece _ _) _
  have hd:d-0≤b-0:=by linarith
  rw [S.vshift_low,S.pieceHom_onto _ (S.low_spot v.2 hd)]
  exact congrArg _ (DFunLike.congr_fun (S.low_low v.1 hd w) x)
variable {f:D.R}
def vbarOp (f:D.R) (a b):(OAI.NumberTheory.RFS.Stage.Obj.Hom ((S.vtower v).bar a b) ((S.vtower v).bar a b)) :=
  S.pieceHom v.2 (S.lowAct v.1 (b-a) f)
lemma val_vbarOp (hf:f.Good D.n) (a b) (x:S.piece v.2 (b-a)) :
    Subtype.val (S.vbarOp v f a b x)=S.lowAct v.1 (b-a) f x.val :=
  S.val_pieceHom v.2 (S.spot_commute v.2 _ hf).symm.eq x
lemma vbarOp_read (hf:f.Good D.n) (d) {w w'} (h:w+f.cost D.n≤w') (x) :
    S.vbarOp v f 0 d (S.vread v d w x)=S.vread v d w' (S.send f w w' x):=by
  have p:=S.pieceHom_onto v.2 (S.spot_commute v.2 (d-0) hf).symm.eq
    (S.low v.1 (d-0) w x)
  rw [← Hom.comp_apply (S.lowAct ..), ← S.low_send v.1 (d-0) hf h] at p
  exact p
lemma vbarOp_shift (hf:f.Good D.n) (s) (ha:c≤a+s) (hb:d≤b+s) (x) :
    S.vbarOp v f c d ((S.vtower v).bars.shift s ha hb x) =
    (S.vtower v).bars.shift s ha hb (S.vbarOp v f a b x):=by
  rw [Tower.Bars.tower_shift]
  apply Subtype.ext
  change Subtype.val (S.vbarOp v f c d (S.vshift v s a b c d x)) =
    (S.vshift v s a b c d (S.vbarOp v f a b x)).val
  erw [S.val_vbarOp v hf,S.val_vshift v ha hb,S.val_vshift v ha hb,S.val_vbarOp v hf,
    ← Hom.comp_apply, ← S.vstep_lowAct v.1 (sub_nonneg.mpr ha) (by linarith) hf]
  rfl
lemma shift_vread (hs:0 ≤ s) (d) {w w'} (h:w+s≤w') (x) :
    (S.vtower v).bars.shift s (by linarith) (by linarith) (S.vread v d w x) =
    S.vread v d w' (S.send (D.pow v.1 s) w w' x):=by
  rw [Tower.Bars.tower_shift,
    ← S.vbarOp_read v (D.good_pow v.1 hs) d (D.wc_pow v.1 hs h)]
  change S.vshift v s 0 d 0 d _=_
  rw [vshift,vstep,zero_add,sub_zero s,S.low_self]
  rfl
end OAI.NumberTheory.RFS.Square
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Tower WC Filter
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace Square
variable (S:Square D)
  (view:∀ s,S.tape.Cut→(S.slot s).obj.Cut)
  (B:S.tape.Hist) (s:S.menu)
variable (u:FinPlace D.K)
lemma adjust_mono:Monotone (S.adjust view B s u):=by
  induction B with
  | nil=>exact monotone_id
  | cons m B ih =>
    intro L K h
    rw [adjust_cons,adjust_cons]
    split
    · exact Sub.part_mono le_rfl (ih h) ((S.slot s).shift_mono u m.d (ih h))
    · exact ih h
lemma adjust_down (L:((S.slot s).loc u).Lat) (d) :
    S.adjust view B s u (L.down d)=(S.adjust view B s u L).down d:=by
  induction B with
  | nil=>rfl
  | cons m B ih =>
    rw [adjust_cons,adjust_cons,ih]
    split
    · rw [Board.shift_down,Sub.part_down]
    · rfl
lemma adjust_eq (h:B.At (fun v=>v.1≠u.1)) (L) :
    S.adjust view B s u L=L:=by
  induction B with
  | nil=>rfl
  | cons m B ih =>
    rw [adjust_cons,ite_eq_right (Ne.symm h.head),ih h.tail]
lemma bases_le_enfs:S.basesWith view B s u≤S.enfsWith view B s u :=
  S.adjust_mono view B s u ((S.slot s).le_enf u)
lemma enfs_eq (hu:Unram D.K u.1):S.enfsWith view B s u=S.basesWith view B s u :=
  congrArg _ ((S.slot s).enf_eq hu)
variable {S B s u} {t:S.menu}
lemma sends_adjust {w w' f g}
    (hi:(S.slot s).Inter (S.slot t).toBoard f)
    (hg:((S.slot s).can w).Sync ((S.slot t).can w') f u g)
    (h:∀ m∈B,f.map (S.guard view s m u)≤S.guard view t m u)
    {L K} (hk:g.Sends L K) :
    g.Sends (S.adjust view B s u L) (S.adjust view B t u K):=by
  induction B with
  | nil=>exact hk
  | cons m B ih =>
    obtain ⟨hm,h⟩:=List.forall_mem_cons.mp h
    rw [adjust_cons,adjust_cons]
    split
    · exact (hg.carries hm).part (ih h) (hi.sends_shift hg (ih h) m.d)
    · exact ih h
namespace Current
variable {Good:S.tape.Cut→Prop}
variable {view} (H:S.Current Good view B) (s)
include H
lemma avoids (hu:¬ Unram D.K u.1):B.At (fun v=>v.1≠u.1) :=
  H.active.imp fun _ h e=>hu (e ▸ h)
lemma bases_ram (hu:¬ Unram D.K u.1):S.basesWith view B s u=(S.slot s).base u :=
  S.adjust_eq view B s u (H.avoids hu) _
lemma enfs_ram (hu:¬ Unram D.K u.1):S.enfsWith view B s u=(S.slot s).enf u :=
  S.adjust_eq view B s u (H.avoids hu) _
variable {T:D.Bop}
lemma hot_adjust (ht:T.Rat) (h:S.Honors B u T)
    {L K} (hk:((S.slot s).hot u T).Sends L K) :
    ((S.slot s).hot u T).Sends (S.adjust view B s u L) (S.adjust view B s u K) :=
  S.sends_adjust view (fun q d=>((S.slot s).vert_pow_commute ht q d).symm.eq)
    ((S.slot s).sync ht 0 0 u)
    (fun m hm=>H.core.stable_guard s (H.good m hm) ht (h m hm))
    hk
lemma sends_bases (ht:T.Rat) (h:S.Honors B u T) (hi:T.IntegralAt u.2)
    (hb:T.BlockConst u.2) :
    ((S.slot s).hot u T).Sends (S.basesWith view B s u) (S.basesWith view B s u) :=
  H.hot_adjust s ht h ((S.full s).base_maps ht u hi hb)
lemma sends_enfs (ht:T.Rat) (h:S.Honors B u T) (hi:T.IntegralAt u.2) :
    ((S.slot s).hot u T).Sends (S.enfsWith view B s u) (S.enfsWith view B s u) :=
  H.hot_adjust s ht h ((S.full s).enf_maps ht u hi)
lemma sends_bases_unram (ht:T.Rat) (h:S.Honors B u T) (hu:Unram D.K u.1)
    (hi:T.IntegralAt u.2) :
    ((S.slot s).hot u T).Sends (S.basesWith view B s u) (S.basesWith view B s u) :=
  H.hot_adjust s ht h ((S.full s).sends_base_unram ht hu hi)
lemma sends_down (ht:T.Rat) (h:S.Honors B u T) {L:((S.slot s).loc u).Lat} {d}
    (hk:((S.slot s).hot u T).Sends L (L.down d)) :
    ((S.slot s).hot u T).Sends (S.adjust view B s u L) ((S.adjust view B s u L).down d):=by
  rw [← adjust_down]
  exact H.hot_adjust s ht h hk
lemma sends_lo (ht:T.Rat) (h:S.Honors B u T) {d} (hi:T.DivAt u.2 d) :
    ((S.slot s).hot u T).Sends (S.basesWith view B s u)
      ((S.basesWith view B s u).down (s.val.lo u.1 d - s.val.ram D u.1)) :=
  H.sends_down s ht h ((S.full s).sends_lo ht hi)
lemma splitLat_enfs (u):(S.slot s).SplitLat u (S.enfsWith view B s u) :=
  fun _=>H.sends_enfs s (D.rat_proj _) (H.honors_proj _ _) ((D.good_proj _).integralAt _)
lemma splitLat_bases (hu:Unram D.K u.1) :
    (S.slot s).SplitLat u (S.basesWith view B s u):=by
  rw [← S.enfs_eq view B s u hu]
  exact H.splitLat_enfs s u
end Current
lemma Honors.mul {T U:D.Bop} (h:S.Honors B u T) (k:S.Honors B u U)
    (ht:T.Rat) (hu:U.Rat):S.Honors B u (T*U):=by
  intro m hm σ e
  change (S.tape.act (T σ*U σ)).map m.X ≤ m.X
  rw [S.tape.act_mul (ht σ) (hu σ),Stage.Obj.Hom.mul_map]
  exact ((S.tape.act (T σ)).map_mono (k m hm σ e)).trans (h m hm σ e)
namespace Current
variable {Good:S.tape.Cut→Prop}
variable {view} (H:S.Current Good view B) (s) {T:D.Bop}
include H
lemma sends_shift_enfs (ht:T.Rat) (h:S.Honors B u T) {d} (hi:T.DivAt u.2 d) :
    ((S.slot s).hot u T).Sends (S.enfsWith view B s u)
      ((S.slot s).shift u d (S.enfsWith view B s u)):=by
  intro x hx
  rw [Board.mem_shift, ← Hom.mul_apply,Board.power,
    ← Board.hot_mul _ (D.rat_lift (D.rat_pow ..)) ht]
  exact H.sends_enfs s ((D.rat_lift (D.rat_pow ..)).mul ht)
    ((H.honors_pow _ _ _).mul h (D.rat_lift (D.rat_pow ..)) ht) hi hx
lemma sends_shift_unram (ht:T.Rat) (h:S.Honors B u T) (hu:Unram D.K u.1)
    {d} (hi:T.DivAt u.2 d) :
    ((S.slot s).hot u T).Sends (S.basesWith view B s u)
      ((S.slot s).shift u d (S.basesWith view B s u)):=by
  rw [← S.enfs_eq view B s u hu]
  exact H.sends_shift_enfs s ht h hi
end Current
end Square
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.FinSum
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
variable {D:Script} [TapeTheory] (S:FinSum D)
structure Stored (B:S.tape.Hist):Prop where
  active:B.Active
  on_states:B.On (· ∈ S.states)
namespace Stored
variable {S} {A B:S.tape.Hist}
lemma append (h:S.Stored A) (k:S.Stored B):S.Stored (A ++ B) :=
  ⟨(History.at_append ..).mpr ⟨h.active,k.active⟩,
    (History.on_append ..).mpr ⟨h.on_states,k.on_states⟩⟩
lemma good (h:S.Stored B):B.On S.Good :=
  h.on_states.imp fun X hx=>S.good ⟨X,hx⟩
lemma inv (h:S.Stored B):B.On S.tape.Sp :=
  h.on_states.imp fun X hx=>S.inv ⟨X,hx⟩
lemma nice_hn (h:S.Stored B) (w):S.Nice (S.tape.hn B w) :=
  ⟨⟨S.tie.good_hn h.active h.good _,((S.tape.delay_good B).opt_leader w).1⟩,
    S.tape.sp_hn h.inv w⟩
lemma lives [FlagTheory.{1}] (h:S.Stored B) :
    Lives S.states (S.tape.price B):=by
  intro t
  rw [S.tape.cut_price]
  exact (h.nice_hn _).mem_states
end Stored
variable [FlagTheory.{1}]
open Classical in
def quoteFlag (B:S.tape.Hist):S.State :=
  if h:S.Stored B then h.lives.restrict else 0
lemma Stored.raw_quoteFlag {S:FinSum D} {B} (h:S.Stored B) :
    S.rawFlag (S.quoteFlag B)=S.tape.price B:=by
  rw [quoteFlag,dite_eq_left h]
  exact h.lives.pushSub_restrict
variable {p:Nat.Primes}
def charges (g:Levels) (Q:VPlace D.K p→S.State):S.tape.Hist :=
  (g.moves Q).instCut (Subtype.val:S.states→_)
def gridPrice (g:Levels) (Q:VPlace D.K p→S.State):S.State :=
  shift (S.quoteFlag (S.charges g Q)) g.hi
open Classical in
def simplePrice (Q:VPlace D.K p→S.State):S.State :=
  if h:∃ g:Levels, ∀ v,g.Supports (Q v)
  then S.gridPrice h.choose Q else 0
def price:(VPlace D.K p→S.State)→S.State :=
  Ops.cashExtend dense_simple S.simplePrice
variable (g:Levels) (Q:VPlace D.K p→S.State)
@[simp]
lemma on_charges (P:S.tape.Cut→Prop) :
    (S.charges g Q).On P ↔ ∀ v (i:Fin g.n),P (cut (Q v) (g i.succ):S.states).val:=by
  rw [charges,History.on_instCut]
  exact g.on_moves Q (fun x=>P (x:S.states).val)
lemma charges_eq :
    S.charges g Q=g.rounds fun v i=>(cut (Q v) (g i.succ):S.states).val :=
  g.instCut_moves Q (Subtype.val:S.states→_)
lemma charges_at:(S.charges g Q).At (fun v=>v.1=p):=by
  rw [charges,History.at_instCut]
  exact g.moves_at Q
lemma cost_charges:(S.charges g Q).cost=g.hi - g.lo:=by
  rw [charges,History.cost_instCut,Levels.cost_moves]
lemma stored_charges (hp:Unram D.K p):S.Stored (S.charges g Q) where
  active:=(S.charges_at g Q).imp fun v hv=>by rw [hv];exact hp
  on_states:=(S.on_charges ..).mpr fun _ _=>Subtype.property _
lemma raw_gridPrice (hp:Unram D.K p) :
    S.rawFlag (S.gridPrice g Q)=shift (S.tape.price (S.charges g Q)) g.hi:=by
  rw [← (S.stored_charges g Q hp).raw_quoteFlag]
  exact S.states.embed.toPush.push_shift ..
end OAI.NumberTheory.RFS.FinSum
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Assembly
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR Terminal
variable {E:Geo} {u:Param} {a:ActData E u} {n k:ℕ}
variable [TapeTheory] [FlagTheory.{1}]
namespace Experiment
variable (x:Experiment a n k) (S:Model a.script) {d:ℝ}
lemma cheap {A y} (h:S.meter.Ch A y) (t):S.Cheap (cut y t):=by
  obtain ⟨z,_,rfl⟩:=h
  rw [Meter.eval,Meter.act,cut_gateAct,S.action]
  exact Tape.Cheap.motion (S.cheap_dial _ t) _
def projection (hd:0<d) (q:Nat.Primes) :
    Projection S.meter x.moves (S.V d).obj.Cut d where
  read:=S.readout q d
  grade:=S.grade_readout q hd.le
  add h h':=S.push_readout_cadd q hd.le (cheap S h) (cheap S h')
  gate g y z:=by
    rw [Meter.act,S.action,S.push_readout_motion q hd.le,S.push_readout_motion q hd.le,
      pair_gateAct]
  dom:={z | (S.V d).Good z}
  lattice:=(S.V d).lattice_good
  top_mem:=(S.V d).good_top
  bot_mem:=(S.V d).good_bot
  mem _:=(S.neutral_readout ..).good
  link i b:=((x.event i b).probe S.toCabinet d).link
  free i b y z h:=by
    apply (x.event i b).free _ _ (S.neutral_readout ..) (S.neutral_readout ..)
    intro w _
    rw [← S.readout_motion, ← S.action,h ((x.event i b).gate w) (x.allowed i b w)]
def family (hd:0<d):Family S.meter x.moves where
  d:=d
  pos:=hd
  M:=(S.V d).obj.Cut
  proj:=x.projection S hd
  limit:=S.dist_push_readout_tendsto hd.le
end Experiment
end Assembly
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Arch
open OAI.NumberTheory.RankCircuits NSA NumberField Stage Obj Paint
lemma Paint.Rate.mul' {D:Script} {M N:Paint D} (h:Rate M 0) (k:Rate N 0) :
    Rate (M*N) 0:=by simpa using h.mul k
namespace Canvas
variable {D:Script} {S:Square D} {n:ℕ} {w:ℝ} {t:Tape S}
    (c:Canvas t n w)
    {M N:Paint D} {f:D.R}
open Classical in
def bracket (M:Paint D) :=
  if h:∃ f,Ticket M c.q w (w+w) f then c.compress (t.act h.choose) else 0
variable [t.Register]
lemma bracket_eq {a} (h:Ticket M c.q w a f) (ha:a≤w+w) :
    c.bracket M=c.compress (t.act f):=by
  have ht:∃ f,Ticket M c.q w (w+w) f:=⟨_,h.pad ha⟩
  rw [bracket,dite_eq_left ht]
  exact c.compress_eq ht.choose_spec (h.pad ha)
lemma bracket_tiny (h:Rate M (-w)):c.bracket M=0:=by
  rw [c.bracket_eq (Ticket.tiny c.wide.le (add_nonneg c.wide.le c.wide.le) h) le_rfl]
  apply c.compress_zero
  exact Ticket.tiny c.wide.le (add_nonneg c.wide.le c.wide.le) Rate.zero
lemma bracket_zero:c.bracket 0=0:=c.bracket_tiny Rate.zero
lemma commute_gate (M:Paint D) (g):Commute (t.act (Op.gate g)) (c.bracket M):=by
  unfold bracket
  split
  · rename_i h
    exact c.tiles.commute_keep
      (fun i=>c.palette.commute i (Op.good_gate g) (by simp))
      (t.act_commute (Op.rat_gate g) h.choose_spec.rat (h.choose_spec.pure.commute g).symm) _
  · exact .zero_right _
lemma stable_bracket {X:t.Cut} (hx:t.Cheap X) (hs:t.Sp X) (M:Paint D) :
    (c.bracket M).Stable X:=by
  unfold bracket
  split
  · rename_i h
    exact c.tiles.stable_keep (fun i=>c.palette.cheap i hx)
      (hs.stable h.choose_spec.rat h.choose_spec.pure) _
  · exact .zero
lemma bracket_slow {a} (hf:f.Good D.n) (hp:f.Pure)
    (hc:f.cost D.n≤a) (ha:a≤w+w) :
    c.bracket (wet D (D.pow c.q (-a)*f))=c.compress (t.act (D.pow c.q (-a)*f)) :=
  c.bracket_eq (Ticket.slow c.wide.le hf hp hc) ha
lemma bracket_wet (hf:f.Good D.n) (hp:f.Pure) (hc:f.cost D.n≤0) :
    c.bracket (wet D f)=t.act f:=by
  have e:=c.bracket_slow hf hp hc (add_nonneg c.wide.le c.wide.le)
  rw [neg_zero,D.pow_zero,one_mul] at e
  rw [e]
  exact c.tiles.keep_self fun _ _ h=>congrArg Stripe.stripe
    (c.tiles.cell_diag (fun i=>c.palette.commute i hf hc) h)
lemma bracket_one:c.bracket 1=1:=by
  rw [← wet_one,c.bracket_wet Op.good_one Op.pure_one (by simp),t.act_one]
lemma bracket_mask (p:IPred D.S) :
    c.bracket (wet D (Op.mask p))=t.act (Op.mask p) :=
  c.bracket_wet (Op.good_mask ..) (Op.pure_mask p) (Op.cost_mask ..).le
private lemma ticket (h:Ticket M c.q w w f):c.bracket M=c.compress (t.act f) :=
  c.bracket_eq h (le_add_of_nonneg_right c.wide.le)
variable [IsTotallyComplex D.K]
lemma bracket_mul (h:Rate M 0) (k:Rate N 0) :
    c.bracket (M*N)=c.bracket M*c.bracket N:=by
  obtain ⟨f,hf⟩:=exists_ticket c.q c.wide.le h
  obtain ⟨g,hg⟩:=exists_ticket c.q c.wide.le k
  rw [c.bracket_eq (hf.mul hg) le_rfl,c.ticket hf,c.ticket hg,c.compress_mul hf hg]
lemma bracket_add (h:Rate M 0) (k:Rate N 0) :
    c.bracket (M+N)=c.bracket M+c.bracket N:=by
  obtain ⟨f,hf⟩:=exists_ticket c.q c.wide.le h
  obtain ⟨g,hg⟩:=exists_ticket c.q c.wide.le k
  rw [c.ticket (hf.add hg),c.ticket hf,c.ticket hg,t.act_add hf.rat hg.rat]
  exact c.tiles.keep_add ..
lemma bracket_sub (h:Rate M 0) (k:Rate N 0) :
    c.bracket (M-N)=c.bracket M - c.bracket N:=by
  rw [eq_sub_iff_add_eq, ← c.bracket_add (h.sub k) k,sub_add_cancel]
lemma commute_bracket (h:Rate M 0) (k:Rate N 0) (e:Commute M N) :
    Commute (c.bracket M) (c.bracket N):=by
  rw [Commute,SemiconjBy, ← c.bracket_mul h k,e.eq,c.bracket_mul k h]
lemma bracket_sum {ι:Type*} {g:ι→Paint D} {s:Finset ι}
    (h:∀ i∈s,Rate (g i) 0) :
    c.bracket (∑ i∈s,g i) = ∑ i∈s,c.bracket (g i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using c.bracket_zero
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi,c.bracket_add h.1 (Rate.sum h.2),ih h.2,Finset.sum_insert hi]
end Canvas
end OAI.NumberTheory.RFS.Arch
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tape
open OAI.NumberTheory.RankCircuits NSA Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj
variable {D:Script} {S:Square D} (t:Tape S)
    {ι:Type} [Fintype ι] (b:(Arr D.S (fixed ι))) (r:ℝ)
def surcharge (w:ℝ) (a:ι→ℝ) (X:t.Cut) :=
  r*len X - len (t.sat X w⊓S.mold b w a)
variable [t.Valid]
lemma surcharge_bot (w a):t.surcharge b r w a ⊥ = 0:=by
  simp [surcharge,t.sat_bot]
lemma surcharge_separates (w a) :
    (t.blocks b).Separates {X | t.Small X} (t.surcharge b r w a) where
  base:=t.basis_small
  block_mem i:=(t.cheap_block b i).small
  bot:=t.surcharge_bot ..
  submod X _ Y _:=by
    let A:=S.mold b w a
    have e:=len_val (t.sat X w⊓A) (t.sat Y w⊓A)
    rw [inf_inf_inf_comm,inf_idem, ← Pi.inf_apply, ← t.sat_inf] at e
    have h:t.sat X w⊓A⊔t.sat Y w⊓A≤t.sat (X⊔Y) w⊓A :=
      sup_le (inf_le_inf_right _ (t.sat_mono le_sup_left _))
        (inf_le_inf_right _ (t.sat_mono le_sup_right _))
    unfold surcharge
    linarith only [e,len_mono h,congrArg (r * ·) (len_val X Y)]
  sum_le_top:=by
    have sp:(S.blocks b w).Split (S.mold b w a):=Blocks.split_glue ..
    simp_rw [surcharge,t.sat_block]
    rw [Finset.sum_sub_distrib, ← sp.len_eq, ← Finset.mul_sum,(t.blocks b).mass,
      t.sat_top,Pi.top_apply,top_inf_eq]
    exact le_rfl
lemma ht_separates:(t.blocks b).Separates {X | t.Small X} t.ht where
  base:=t.basis_small
  block_mem i:=(t.cheap_block b i).small
  bot:=t.ht_bot
  submod _ h _ k:=t.ht_submodular h k
  sum_le_top:=by simp [(t.cheap_block b _).ht]
variable {v w:ℝ} {a c:ι→ℝ} {X:t.Cut}
lemma surcharge_block {i} (h:X≤(t.blocks b).block i) (hw:a i≤w) :
    t.surcharge b r w a X=r*len X - len (t.sat X (a i)):=by
  have e:=t.sat_mono h w
  rw [t.sat_block] at e
  have p:=t.prefixClosed_sat X hw
  rw [surcharge]
  nth_rw 1 [← inf_eq_left.mpr e]
  rw [inf_assoc,Square.mold,Blocks.block_inf_glue, ← inf_assoc,inf_eq_left.mpr e,
    inf_comm, ← Hom.map_comap,p,Hom.len_map_of_injective (S.send_one_inj hw)]
lemma surcharge_map {f:D.R} (hg:f.Good D.n) (hi:Function.Injective (t.act f))
    (ha:∀ i,a i≤v) (hc:∀ i,c i≤w)
    (hw:v+f.cost D.n≤w)
    (hf:∀ i j,let y:=Op.block b i*f*Op.block b j;
                 y≠0→a j+y.cost D.n≤c i) (X:t.Cut) :
    t.surcharge b r w c ((t.act f).map X)≤t.surcharge b r v a X:=by
  rw [surcharge,surcharge,Hom.len_map_of_injective hi,sub_le_sub_iff_left,
    ← Hom.len_map_of_injective (t.send_inj hg hi hw),
    Hom.map_inf_of_injective (t.send_inj hg hi hw)]
  exact len_mono (inf_le_inf (t.map_sat_le hg hw le_rfl) (S.send_mold b hg ha hc hw hf))
lemma surcharge_diff (hc:∀ i,c i≤v) (hw:v≤w) {δ:ℝ} (hδ:0≤δ)
    (hx:t.Small X) (sx:(t.blocks b).Split X) :
    t.surcharge b r v (fun i=>c i - δ) X≤t.surcharge b r w c X+δ:=by
  suffices t.surcharge b r v (fun i=>c i - δ) X≤t.surcharge b r w c X+δ*len X from
    this.trans (by gcongr;exact mul_le_of_le_one_right hδ (t.len_le_one X))
  rw [(t.surcharge_separates ..).eq_sum hx sx,
    (t.surcharge_separates b r w c).eq_sum hx sx,sx.len_eq,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [t.surcharge_block b r inf_le_left ((sub_le_self _ hδ).trans (hc i)),
    t.surcharge_block b r inf_le_left ((hc i).trans hw)]
  have h:=t.len_sec_le [] ((t.cheap_block b i).small.inf hx) (sub_le_self (c i) hδ)
  rw [t.sec_nil,sub_sub_cancel] at h
  linarith only [h]
end OAI.NumberTheory.RFS.Tape
end
noncomputable section
namespace OAI.NumberTheory.RFS.Square
open Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open Stage Stage.Obj Tower WC WC.Bundle
variable {D:Script} (S:Square D)
variable {s:S.menu} {f:D.R}
variable {d w w' r:ℝ} {u:FinPlace D.K}
abbrev still (s):=(S.slot s).can 0
lemma still_spec (s w u) :
    (S.V w).Spec (S.still s) (S.ev s w) u (S.hotEval u s w) :=
  ⟨((S.slot s).sync_id u w 0).comp (S.ev_spec s w u).sync,(S.ev_spec s w u).sends⟩
lemma still_rational (s w) :
    (S.V w).Rational (S.still s) (S.ev s w) :=
  ((S.slot s).rational_id w 0).comp (S.integral_ev s w).rational
abbrev beam (u s w):=(S.still_spec s w u).bar
variable [TapeTheory]
lemma digit_spec (u:FinPlace D.K) (d w) :
    (S.V w).Spec (S.V d) (S.tape.digit u.1 d w) u (S.hotDigit S.tape u d w) :=
  Integral.specialize (S.tape.digit_integral u.1 d w) u
abbrev tick (u d w):=(S.digit_spec u d w).bar
lemma tick_image (u d) {X} (hx:(S.V w).Neutral X) (hr:0≤r) :
    (S.V d).trace u r ((S.tape.digit u.1 d w).map X) =
      (S.tick u d w r).map ((S.V w).trace u r X) :=
  (S.neutral w).trace_map (S.neutral d) (S.tape.digit_integral ..) (S.digit_spec ..) hx hr
lemma tick_ker_le (hd:0≤d) (hr:0≤r) (hlo:r ≤ s.val.lo u.1 d) (w) :
    (S.tick u d w r).ker≤(S.beam u s w r).ker:=by
  have h:=D.good_pow u.1 hd
  have k:=D.wc_pow u.1 hd (sub_add_cancel w d).le
  have ts:=S.send_spec h k u
  rw [tick, ← (S.neutral w).trace_ker (S.neutral d) (S.tape.digit_integral ..) _ hr,
    S.tape.digit_ker u.1 hd w,(S.neutral _).trace_range (S.neutral w) (S.integral_send h k) ts hr]
  have e:(S.beam u s w r).comp (ts.bar r)=0:=by
    rw [beam, ← Spec.bar_comp]
    apply Spec.bar_zero
    change ((S.hotEv s w u).comp _).Sends _ _
    rw [S.hotEv_send s h k u]
    exact fun _ hx=>Lat.down_anti _ hlo
      ((S.slot s).pow_lo u d ((S.ev_spec s _ u).sends hx))
  intro _ hx
  obtain ⟨x,rfl⟩:=Obj.Hom.mem_range.mp hx
  exact Obj.Hom.mem_ker.mpr (DFunLike.congr_fun e x)
omit [TapeTheory] in
private lemma beam_prefix (u s) (hw:w≤w') (r) :
    (S.beam u s w' r).comp ((S.send_spec Op.good_one (D.wc_one hw) u).bar r)
      = S.beam u s w r:=by
  rw [beam, ← Spec.bar_comp]
  exact Spec.bar_eq _ _ (S.ev_send_one s hw) _
lemma beam_tick (hd:0≤d) (hr:0≤r) (hlo:r ≤ s.val.lo u.1 d) (w) :
    (S.beam u s d r).comp (S.tick u d w r)=S.beam u s w r:=by
  rcases le_total w d with hw|hw
  · have e:S.tick u d w r=(S.send_spec Op.good_one (D.wc_one hw) u).bar r:=by
      refine (S.digit_spec ..).bar_eq _ ?_ r
      rw [← S.tape.digit_prefix u.1 d hw,S.tape.digit_self]
      rfl
    rw [e,S.beam_prefix u s hw]
  · let P:=(S.send_spec Op.good_one (D.wc_one hw) u).bar r
    have e:(S.tick u d w r).comp P=((S.V d).bar u r).id:=by
      unfold P tick
      rw [← Spec.bar_comp, ← Bundle.bar_id]
      exact Spec.bar_eq _ _ ((S.tape.digit_prefix u.1 d hw).trans (S.tape.digit_self u.1 d)) _
    rw [← S.beam_prefix u s hw]
    refine Obj.Hom.ext fun x => ?_
    have h:P (S.tick u d w r x) - x∈(S.tick u d w r).ker:=by
      rw [Obj.Hom.mem_ker,map_sub,sub_eq_zero]
      exact DFunLike.congr_fun e _
    have k:=S.tick_ker_le hd hr hlo w h
    rw [Obj.Hom.mem_ker,map_sub,sub_eq_zero] at k
    exact k
end OAI.NumberTheory.RFS.Square
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tape
open Stage Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {D:Script} {S:Square D}
namespace Trains
variable (q:Nat.Primes) (p:ℝ) (s:S.menu) {d d':ℝ}
def pile (U:(S.V d).obj.Cut):ℕ→(S.slot s).obj.Cut
  | 0=>⊥
  | k+1=>(S.ev s d).map U⊔((S.slot s).vert (D.pow q p)).map (pile U k)
lemma pile_mono (U:(S.V d).obj.Cut):Monotone (pile q p s U):=by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero=>exact bot_le
  | succ n ih=>exact sup_le_sup_left (Hom.map_mono _ ih) _
@[simp] lemma pile_bot (d) (n):pile q p s (d:=d) ⊥ n = ⊥ := by
  induction n <;> simp [pile, *]
lemma pile_sup (U V:(S.V d).obj.Cut) (n) :
    pile q p s (U⊔V) n=pile q p s U n⊔pile q p s V n:=by
  induction n with
  | zero=>simp [pile]
  | succ n ih =>
    simp only [pile,ih,Hom.map_sup]
    ac_rfl
lemma pile_send (U:(S.V d).obj.Cut) {f:D.R} (hf:f.Good D.n)
    (hw:d+f.cost D.n≤d') (n) :
    pile q p s ((S.send f d d').map U) n =
      ((S.slot s).vert f).map (pile q p s U n):=by
  have c:Commute ((S.slot s).vert (D.pow q p)) ((S.slot s).vert f) :=
    (S.slot s).vert_pow_commute (D.rat_lift hf.rat) _ _
  induction n with
  | zero=>simp [pile]
  | succ n ih =>
    rw [pile,pile,ih, ← Hom.comp_map,S.ev_send s hf hw,Hom.comp_map,
      ← Hom.mul_map,c.eq,Hom.mul_map,Hom.map_sup]
variable {p}
lemma pile_model (hp:0≤p) (hd:d≤p) {U:(S.V d).obj.Cut}
    {T} (hT:S.Module T) (hU:U≤T d) (n:ℕ) :
    ∃ V≤T (n*p),(S.ev s _).map V=pile q p s U n∧len V=n*len U:=by
  induction n with
  | zero=>exact ⟨⊥,bot_le,Hom.map_bot _,by simp⟩
  | succ n ih =>
    obtain ⟨V,hV,e,l⟩:=ih
    have hn:0≤(n:ℝ)*p:=by positivity
    let w:ℝ:=(n.succ:ℝ)*p
    have hw:w=p+n*p:=by dsimp [w];push_cast;ring
    have a:p≤w:=by rw [hw];simpa
    have b:(n:ℝ)*p+p≤w:=by rw [hw,add_comm]
    refine ⟨(S.send 1 p w).map ((S.send 1 d p).map U) ⊔
      (S.send (D.pow q p) _ w).map V, ?_, ?_, ?_⟩
    · exact sup_le ((Hom.map_mono _ ((Hom.map_mono _ hU).trans
        (hT.one hd))).trans (hT.one a))
        ((Hom.map_mono _ hV).trans (hT.pow q hp b))
    · rw [Hom.map_sup, ← Hom.comp_map,S.ev_send_one s a,
        ← Hom.comp_map,S.ev_send_one s hd, ← Hom.comp_map,
        S.ev_send s (D.good_pow q hp) (D.wc_pow q hp b),Hom.comp_map,e,pile]
    · rw [S.len_radix q hp hn hw,Hom.len_map_of_injective (S.send_one_inj hd),l]
      push_cast;ring
end Trains
end OAI.NumberTheory.RFS.Tape
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D:Script} {S:Square D}
namespace Square
variable (S)
def forward (f:D.R) (c:ℝ) (T:S.Sections):S.Sections :=
  fun w=>(S.send f (w-c) w).map (T (w-c))
def backward (f:D.R) (c:ℝ) (T:S.Sections):S.Sections :=
  fun w=>(S.send f w (w+c)).comap (T (w+c))
lemma forward_le_iff (f c) (T U) :
    S.forward f c T≤U ↔ ∀ w,(S.send f w (w+c)).map (T w)≤U (w+c):=by
  constructor
  · intro h w
    specialize h (w+c)
    rwa [forward,add_sub_cancel_right] at h
  · intro h w
    specialize h (w-c)
    rwa [sub_add_cancel] at h
lemma forward_gc (f c) (T U) :
    S.forward f c T≤U↔T≤S.backward f c U:=by
  rw [S.forward_le_iff]
  exact forall_congr' fun _=>Hom.gc ..
variable {S} {T:S.Sections} {f:D.R} {c:ℝ}
lemma Neutral.forward (h:S.Neutral T) (hf:f.Good D.n) (hc:f.cost D.n≤c) :
    S.Neutral (S.forward f c T) :=
  fun _=>(S.neutral _).map (S.neutral _) (S.send_integral hf (by linarith)) (h _)
lemma Neutral.backward (h:S.Neutral T) (hf:f.Good D.n) (hc:f.cost D.n≤c) :
    S.Neutral (S.backward f c T) :=
  fun _=>(S.neutral _).comap (S.neutral _) (S.send_integral hf (by linarith)) (h _)
lemma Module.forward (h:S.Module T) (hf:f.Good D.n) (hc:f.cost D.n≤c) :
    S.Module (S.forward f c T):=by
  intro g hg hsc v w hw
  have h':v-c+g.cost D.n≤w-c:=by linarith
  unfold Square.forward
  rw [← Hom.comp_map,S.send_comm hg hf (hsc.commute _) hw (by linarith) (by linarith) h',
    Hom.comp_map]
  exact Hom.map_mono _ (h hg hsc h')
lemma Module.backward (h:S.Module T) (hf:f.Good D.n) (hc:f.cost D.n≤c) :
    S.Module (S.backward f c T):=by
  intro g hg hsc v w hw
  have h':v+c+g.cost D.n≤w+c:=by linarith
  unfold Square.backward
  rw [Hom.gc, ← Hom.comp_comap,S.send_comm hf hg (hsc.commute _).symm (by linarith) hw h'
    (by linarith),Hom.comp_comap]
  exact Hom.comap_mono _ ((Hom.gc ..).mp (h hg hsc h'))
end Square
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Stage.Obj Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D:Script} {S:Square D}
namespace Tape
variable (t:Tape S)
def bridge (B:t.Hist) (m:Move D.K t.Cut) (f:D.R):S.Sections :=
  fun w=>t.sec B m.X w⊔(S.send f (w - m.cost) w).map (t.sol B (w - m.cost))
variable {m:Move D.K t.Cut} {f:D.R}
lemma wc_bridge (hf:D.Clears m.v m.d f) (w) :
    w - m.cost+f.cost D.n≤w :=
  (add_le_add_right hf.cost _).trans_eq (sub_add_cancel ..)
lemma len_bridge_of [t.Saturation] {B} (h:S.Module (t.sol B)) (hf:D.Clears m.v m.d f) (w) :
    len (t.bridge B m f w) =
      len (t.sol B (w - m.cost))+len (t.sec B m.X w) - len (t.sec B m.X (w - m.cost)):=by
  have e:t.sol B (w - m.cost)⊓(S.send f (w - m.cost) w).comap (t.sec B m.X w) =
      t.sec B m.X (w - m.cost):=by
    rw [sec,Hom.comap_inf,t.comap_sat_scalar hf.good hf.scalar hf.ne (t.wc_bridge hf w), ← inf_assoc,
      inf_eq_left.mpr ((Hom.gc ..).mp (h hf.good hf.scalar (t.wc_bridge hf w)))]
    rfl
  rw [bridge,sup_comm,← e,← Hom.len_grade (S.send f (w - m.cost) w),add_sub_cancel_left]
lemma dist_bridge_of [t.Saturation] {B}
    (h:S.Module (t.sol B))
    (hf:D.Clears m.v m.d f)
    (hle:t.bridge B m f≤t.sol (m :: B))
    (r s:ℝ)
    (h₁:Tendsto (fun w=>len (t.sol B w) - w) atTop (𝓝 r))
    (h₂:Tendsto (fun w=>len (t.sec B m.X w) - w*len m.X) atTop (𝓝 s))
    (h₃:Tendsto (fun w=>len (t.sol (m :: B) w) - w)
      atTop (𝓝 (r - m.cost*(1 - len m.X)))) :
    Tendsto (fun w=>dist (t.bridge B m f w) (t.sol (m :: B) w)) atTop (𝓝 0):=by
  have ht:Tendsto (fun w=>w - m.cost) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_id
  have ht':=(((h₃.sub (h₁.comp ht)).sub h₂).add (h₂.comp ht)).add_const
    (m.cost*(1 - len m.X))
  rw [show r - m.cost*(1 - len m.X) - r - s+s+m.cost*(1 - len m.X)=0 by ring] at ht'
  refine ht'.congr (fun w => ?_)
  rw [dist_rank_of_le (hle w),t.len_bridge_of h hf w]
  simp only [Function.comp_apply]
  ring
variable [t.Valid]
lemma sol_shift_clears (B) (hf:D.Clears m.v m.d f) {w w'} (hw:w+m.cost≤w') :
    (S.send f w w').map (t.sol B w)≤t.sol (m :: B) w' :=
  t.sol_shift m B hf.good hf.scalar hf.divAt ((add_le_add_right hf.cost _).trans hw)
lemma bridge_le (B) (hm:t.Small m.X) (hf:D.Clears m.v m.d f) :
    t.bridge B m f≤t.sol (m :: B) :=
  fun _=>sup_le (t.sol_cons hm B _) (t.sol_shift_clears B hf (sub_add_cancel ..).le)
lemma dist_bridge (B) (hm:t.Small m.X) (hf:D.Clears m.v m.d f) :
    Tendsto (fun w=>dist (t.bridge B m f w) (t.sol (m :: B) w)) atTop (𝓝 0) :=
  t.dist_bridge_of (t.module_sol B) hf (t.bridge_le B hm hf) _ _ (t.sol_growth B)
    (t.sec_growth B hm) ((t.deg_cons_top hm.adm B) ▸ (t.sol_growth (m :: B)))
lemma clears_append (A:t.Hist) :
    ∃ f:D.R,f.Good D.n∧f.Scalar∧f≠0∧f.cost D.n≤A.cost ∧
      ∀ (B:t.Hist) {w w'},w+A.cost≤w' →
        (S.send f w w').map (t.sol B w)≤t.sol (A ++ B) w':=by
  induction A with
  | nil =>
    exact ⟨1,Op.good_one,Op.scalar_one',one_ne_zero,by simp,
      fun B _ _ hw=>(t.module_sol B).one (by simpa using hw)⟩
  | cons m A ih =>
    obtain ⟨g,hg,hgs,hgne,hgc,h⟩:=ih
    obtain ⟨f,hf⟩:=D.exists_clears m.v m.nonneg
    refine ⟨f*g,hf.good.mul hg,hf.scalar.mul hgs, ?_,(hf.good.cost_mul_le hg).trans
      (add_le_add hf.cost hgc), ?_⟩
    · obtain ⟨u,_,_,hu,-⟩:=D.inverse_scalar hf.good.rat hf.scalar hf.ne
      intro he
      exact hgne (by rw [← one_mul g, ← hu,mul_assoc,he,mul_zero])
    intro B w w' hw
    rw [History.cost_cons] at hw
    have hv:w+History.cost A+m.cost≤w':=by linarith
    rw [S.send_mul hf.good hg ((add_le_add_right hf.cost _).trans hv) (add_le_add_right hgc _),
      Hom.comp_map]
    exact (Hom.map_mono _ (h B le_rfl)).trans (t.sol_shift_clears _ hf hv)
lemma clearing (B:t.Hist) :
    ∃ f:D.R,f.Good D.n∧f.Scalar∧f≠0∧f.cost D.n≤B.cost ∧
      ∀ {w w'},w+B.cost≤w'→(S.send f w w').range≤t.sol B w':=by
  obtain ⟨f,hf,hfs,hne,hc,h⟩:=t.clears_append B
  exact ⟨f,hf,hfs,hne,hc,fun hw=>by simpa [t.sol_nil] using h [] hw⟩
end Tape
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tape
open Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D:Script} {S:Square D} (t:Tape S)
variable (q:Nat.Primes) {d v w:ℝ}
section Overlap
variable [t.Digits]
lemma digit_pow_ker (hd:0≤d) (h:v+d≤w) :
    (S.send (D.pow q d) v w).range≤(t.digit q d w).ker:=by
  rw [t.digit_ker q hd,
    ← S.send_comp_one (D.good_pow q hd) (D.wc_pow q hd (show w-d+d≤w by linarith))
      (show v≤w-d by linarith)]
  rw [← Hom.map_top,Hom.comp_map]
  exact Hom.map_le_range ..
lemma ker_digit (hd:0≤d) (h:v+d=w) :
    (t.digit q d w).ker=(S.send (D.pow q d) v w).range:=by
  rw [t.digit_ker q hd,show w-d=v by linarith]
variable {s x y z:ℝ}
include t
lemma overlap (hd:0≤d) (hs:s+d=x) (hy:s≤y) (hz:y+d≤z)
    (U:(S.V x).obj.Cut) (V:(S.V y).obj.Cut) :
    (S.send 1 x z).map U⊓(S.send (D.pow q d) y z).map V =
      (S.send (D.pow q d) s z).map
        ((S.send (D.pow q d) s x).comap U⊓(S.send 1 s y).comap V):=by
  have hx:x≤z:=by linarith
  have e:=S.one_comp_send (D.good_pow q hd) hx (D.wc_pow _ hd hs.le)
  have h:(S.send 1 x z).map U⊓(S.send (D.pow q d) y z).map V ≤
      (S.send (D.pow q d) s z).range:=by
    have hh:(S.send 1 x z).comap (t.digit q d z).ker=(S.send (D.pow q d) s x).range:=by
      rw [← t.ker_digit q hd hs,← t.digit_prefix q d hx]
      rfl
    refine (inf_le_inf (Hom.map_le_range ..)
      ((Hom.map_le_range ..).trans (t.digit_pow_ker q hd hz))).trans ?_
    rw [← Hom.map_comap,hh,← Hom.map_top,← Hom.comp_map,e,Hom.map_top]
  conv_lhs =>
    rw [← inf_eq_right.mpr h,← Hom.map_comap,Hom.comap_inf]
    arg 2
    congr
    · rw [← e,Hom.comp_comap,Hom.comap_map_of_injective (S.send_one_inj hx)]
    · rw [← S.send_comp_one (D.good_pow q hd) (D.wc_pow _ hd hz) hy,Hom.comp_comap,
        Hom.comap_map_of_injective (S.send_pow_inj q hd hz)]
lemma overlap_sections {T} (h:S.Module T) (hp:S.PrefixClosed T)
    (hd:0≤d) (hs:s+d=x) (hy:s≤y) (hz:y+d≤z) :
    (S.send 1 x z).map (T x)⊓(S.send (D.pow q d) y z).map (T y) =
      (S.send (D.pow q d) s z).map (T s):=by
  rw [t.overlap q hd hs hy hz,hp hy,inf_eq_right.mpr]
  exact (Hom.gc ..).mp (h.pow q hd hs.le)
lemma len_overlap_sections {T} (h:S.Module T) (hp:S.PrefixClosed T)
    (hd:0≤d) (hs:s+d=x) (hy:s≤y) (hz:y+d≤z) :
    len ((S.send 1 x z).map (T x)⊓(S.send (D.pow q d) y z).map (T y)) =
      len (T s):=by
  rw [t.overlap_sections q h hp hd hs hy hz,
    Hom.len_map_of_injective (S.send_pow_inj q hd (by linarith))]
end Overlap
variable [t.Valid] {X:t.Cut}
lemma digit_sat_le_read (d w) (h:t.Small X) :
    (t.digit q d w).map (t.sat X w)≤t.read q d X:=by
  rw [t.read_sat q d h]
  exact le_iSup (f:=fun w=>(t.digit q d w).map (t.sat X w)) w
variable {q} {B:t.Hist}
lemma ker_digit_sec (hq:B.At (fun v=>v.1≠q)) (hd:0≤d)
    (hw:v+d=w) (X) :
    t.sec B X w⊓(t.digit q d w).ker=(S.send (D.pow q d) v w).map (t.sec B X v):=by
  rw [t.ker_digit q hd hw,inf_comm, ← Hom.map_comap,t.comap_sec_block hq hd hw.le]
lemma len_digit_sec (hq:B.At (fun v=>v.1≠q)) (hd:0≤d)
    (hw:v+d=w) (X) :
    len ((t.digit q d w).map (t.sec B X w))=len (t.sec B X w) - len (t.sec B X v):=by
  rw [Hom.len_map,gap_eq,t.ker_digit_sec hq hd hw,
    Hom.len_map_of_injective (S.send_pow_inj q hd hw.le)]
lemma ker_digit_sol (hq:B.At (fun v=>v.1≠q)) (hd:0≤d)
    (hw:v+d=w) :
    t.sol B w⊓(t.digit q d w).ker=(S.send (D.pow q d) v w).map (t.sol B v):=by
  simpa using t.ker_digit_sec hq hd hw ⊤
variable {t}
lemma Opt.digit_sec {s} (h:t.Opt B s X) (hq:B.At (fun v=>v.1≠q))
    (hd:0≤d) (hw:s+d≤w) :
    (t.digit q d w).map (t.sec B X w)=t.read q d X:=by
  refine eq_of_len_eq (((t.digit q d w).map_mono (t.sec_le_sat ..)).trans
    (t.digit_sat_le_read q d w h.small)) ?_
  rw [t.len_digit_sec hq hd (sub_add_cancel w d),h.len_sec (by linarith),h.len_sec (by linarith),
    t.len_read q hd h.small.adm]
  ring
end OAI.NumberTheory.RFS.Tape
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tape
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {D:Script} {S:Square D} (t:Tape S)
def Regular (B:t.Hist) (s:ℝ):Prop:=ContinuousAt (t.hn B) s
structure Approx (B:t.Hist) {ι:Type*} (f:ι→t.Cut→t.Cut) (l:Filter ι):Prop where
  adm:B.On t.Adm
  adm' (i):(B.instCut (f i)).On t.Adm
  limit:B.On fun X=>Tendsto (fun i=>f i X) l (𝓝 X)
lemma exists_approx {B:t.Hist} {P:t.Cut→Prop} (hp:∀ X,P X→t.Adm X)
    (hB:B.On fun X=>X∈closure {Y | P Y}) :
    ∃ f:ℕ→t.Cut→t.Cut,t.Approx B f atTop ∧ ∀ i,(B.instCut (f i)).On P:=by
  classical
  have all (X:t.Cut):∃ g:ℕ→t.Cut,X∈closure {Y | P Y} →
      (∀ i,P (g i))∧Tendsto g atTop (𝓝 X):=by
    by_cases hx:X∈closure {Y | P Y}
    · obtain ⟨g,hg⟩:=mem_closure_iff_seq_limit.mp hx
      exact ⟨g,fun _=>hg⟩
    · exact ⟨fun _=>X,fun h=>(hx h).elim⟩
  choose g hg using all
  have him (i):(B.instCut fun X=>g X i).On P :=
    (History.on_instCut ..).mpr (hB.imp fun X h=>(hg X h).1 i)
  exact ⟨_,⟨hB.imp (fun _ h=>closure_minimal (fun X=>hp X) t.isClosed_adm h),
    (fun i=>(him i).imp hp),hB.imp fun X h=>(hg X h).2⟩,him⟩
variable [t.Valid]
lemma countable_irregular (B):{s | ¬ t.Regular B s}.Countable :=
  (t.delay_good B).countable
lemma dense_regular (B):Dense {s | t.Regular B s}:=by
  simpa only [Set.compl_ofPred,not_not] using (t.countable_irregular B).dense_compl ℝ
lemma exists_regular_chain (B) (s) :
    ∃ v:ℕ→ℝ,Tendsto v atTop (𝓝[>] s)∧(∀ n,s<v n) ∧ ∀ n,t.Regular B (v n):=by
  have h:Set.Ioi s ⊆ closure (Set.Ioi s ∩ {r | t.Regular B r}) :=
    fun r hr=>isOpen_Ioi.inter_closure ⟨hr,t.dense_regular B r⟩
  have h':s∈closure (Set.Ioi s ∩ {r | t.Regular B r}) :=
    closure_minimal h isClosed_closure (by simp)
  obtain ⟨v,hv,hl⟩:=mem_closure_iff_seq_limit.mp h'
  exact ⟨v,tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall fun n=>(hv n).1⟩,
    fun n=>(hv n).1,fun n=>(hv n).2⟩
variable {t} {B:t.Hist}
namespace Approx
variable {ι:Type*} {f:ι→t.Cut→t.Cut} {l:Filter ι}
variable (h:t.Approx B f l)
include h
lemma eventually_close {ε:ℝ} (hε:0<ε) :
    ∀ᶠ i in l,(∀ w,dist (t.sol (B.instCut (f i)) w) (t.sol B w)<ε) ∧
      (∀ X, |t.deg (B.instCut (f i)) X - t.deg B X| < ε):=by
  obtain ⟨δ,hδ,k⟩:=t.close_history h.adm hε
  have ev:∀ᶠ i in l, ∀ m ∈ {m | m∈B},dist (f i m.X) m.X<δ :=
    (eventually_all_finite B.finite_toSet).mpr fun m hm=>(Metric.tendsto_nhds.mp (h.limit m hm)) δ hδ
  exact ev.mono fun i hi=>k (f i) fun m hm=>⟨(History.on_instCut ..).mp (h.adm' i) m hm,hi m hm⟩
lemma tendsto_sol (w) :
    Tendsto (fun i=>t.sol (B.instCut (f i)) w) l (𝓝 (t.sol B w)) :=
  Metric.tendsto_nhds.mpr fun _ hε=>(h.eventually_close hε).mono fun _ k=>k.1 w
lemma tendsto_opt {s} (hr:t.Regular B s) {F:ι→t.Cut}
    (hF:∀ᶠ i in l,t.Opt (B.instCut (f i)) s (F i)) :
    Tendsto F l (𝓝 (t.hn B s)):=by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,k⟩:=(t.delay_good B).stable hr hε
  filter_upwards [h.eventually_close (half_pos hδ),
    (h.tendsto_sol s).len.eventually_const_lt
      (show len (t.sol B s) - δ/2<_ by linarith),hF] with i hi hs hF
  exact k _ hF.small
    (show len (t.sol B s) - (t.deg B (F i)+s*len (F i))<δ by
      linarith [hF.eq,(abs_lt.mp (hi.2 (F i))).2])
end Approx
end OAI.NumberTheory.RFS.Tape
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace Pack
abbrev ultra:Filter ℕ:=(hyperfilter ℕ:Filter ℕ)
end Pack
structure Pack (D:Script) [TapeTheory] where
  S:ℕ→FinSum D
  J:ℕ→Type
  [finite (n:ℕ):Fintype (J n)]
  bin (n:ℕ) (j:J n):(S n).Bin
  e:Gate →* Gate
  respects (n j):(bin n j).Respects e
  m:ℝ
  pos:0 < m
  mass:Tendsto (fun n => ∑ j,(bin n j).mass) Pack.ultra (𝓝 m)
  mesh:∀ ε:ℝ,0<ε → ∀ᶠ n in Pack.ultra, ∀ j,(bin n j).δ≤ε
instance rinst532d38c2:rankInstanceType (@Pack.finite) := @Pack.finite
namespace Pack
variable (P:Pack D)
abbrev I:=Σ n,P.J n
abbrev b (i:P.I):=P.bin i.1 i.2
def credits (f:Fee D) (n) := ∑ j,(P.bin n j).credit f
structure Fits (M:Menu):Prop where
  sub (n:ℕ):M≤(P.S n).menu
  bound (s:M):∃ C, ∀ᶠ n in ultra,P.credits (.ordinary s.val) n≤C
abbrev Cuts:=∀ i:P.I,(P.S i.1).tape.Cut
def lo:P.Cuts:=fun i=>(P.b i).lo
def hi:P.Cuts:=fun i=>(P.b i).hi
abbrev Hist:=History D.K P.Cuts
abbrev run (B:P.Hist) (i:P.I):=B.instCut (fun X=>X i)
def wt (X:P.Cuts) (n) := ∑ j,(P.bin n j).wt (X ⟨n,j⟩)
def value (B:P.Hist) (w) (n) := ∑ j,(P.bin n j).value (P.run B ⟨n,j⟩) w
def score (B:P.Hist) (X:P.Cuts) (n) :=
  ∑ j,(P.bin n j).score (P.run B ⟨n,j⟩) (X ⟨n,j⟩)
def Good (X:P.Cuts):Prop:=∀ i,(P.b i).Good (X i)
structure Bounded (X:P.Cuts):Prop where
  fine (i):(P.b i).Fine (X i)
  bound:∃ C, ∀ᶠ n in ultra,C≤P.score [] X n
structure Valid (B:P.Hist):Prop where
  active:B.Active
  bounded:B.On P.Bounded
end Pack
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Cabinet
open Filter OAI.NumberTheory.RankCircuits NSA Growth
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open Stage.Obj
variable {D:Script} (C:Cabinet D) (s:C.menu)
variable {ι:Type} (b:(Arr D.S (fixed ι)))
lemma stable_block_web {κ:Type} (d:(Arr D.S (fixed κ))) (t) (i) :
    ((C.slot s).block b i).Stable (C.web s d t):=by
  refine Hom.Stable.iSup fun k=>(C.block_suffix s b i _).map ?_
  exact ((C.slot s).act_commute (D.rat_lift (Op.rat_block ..))
    (D.rat_lift (Op.rat_block ..)) ((Op.block_commute ..).map D.lift)).eq
variable [Fintype ι]
private lemma gain_sum (L:(C.slot s).Bases)
    (h:∀ᶠ u in cofinite,L u=(C.slot s).base u)
    (e:∀ u,Unram D.K u.1→L u=(C.slot s).enf u)
    (k:let A:=((C.slot s).can 0).modify L h; ∀ i,A.Integral A ((C.slot s).block b i))
    {X} (g:(C.slot s).Good X) (hs:∀ i,((C.slot s).block b i).Stable X) :
    (C.slot s).gain L X =
      ∑ i,(C.slot s).gain L (((C.slot s).block b i).map X):=by
  let A:=((C.slot s).can 0).modify L h
  have j (i):((C.slot s).sep 0).Integral ((C.slot s).sep 0) ((C.slot s).block b i) :=
    (C.full s).integral_sep_vert (Op.good_block ..) (by simp)
  have ga:A.Good X:=((C.slot s).can 0).good_modify.mpr g
  have key {Y} (g:(C.slot s).Good Y) :
      (C.slot s).gain L Y=((C.slot s).sep 0).price Y - A.price Y :=
    eq_sub_of_add_eq' ((C.slot s).price_gain g 0 L h e).symm
  have o:=(C.slot s).block_ortho b
  have r:=(C.slot s).sum_block b
  rw [key g,o.price_eq_sum j r (g.sep 0) hs,o.price_eq_sum k r ga hs, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _=>(key (g.map (C.full s)
    (D.rat_lift (Op.rat_block ..)))).symm
lemma gain_web {κ:Type} [Finite κ] (d:(Arr D.S (fixed κ))) (t) :
    (C.slot s).gain (C.slot s).base (C.web s d t) =
      ∑ i,(C.slot s).gain (C.slot s).base (((C.slot s).block b i).map (C.web s d t)) :=
  C.gain_sum s b _ (Eventually.of_forall fun _=>rfl)
    (fun _ u=>((C.slot s).enf_eq u).symm)
    (fun i=>C.integral_block s b 0 i) (C.good_web s d t) (C.stable_block_web s b d t)
lemma gain_probe (p:Fee.Probe D) (a:∀ i,Commute (D.lift (Op.block b i)) p.A)
    (e:∀ i E,E∈p.extra → Commute (D.lift (Op.block b i)) E) :
    (C.slot s).gain (C.shrink s p) (C.probe s p) =
      ∑ i,(C.slot s).gain (C.shrink s p) (((C.slot s).act p.A).map
        (((C.slot s).block b i).map (C.web s p.block p.thinner))):=by
  have k (i):Commute ((C.slot s).block b i) ((C.slot s).act p.A) :=
    (C.slot s).act_commute (D.rat_lift (Op.rat_block ..)) p.okA.rat (a i)
  rw [C.gain_sum s b _ (C.shrink_fin s p) _ _ (C.good_probe s p)
      (fun i=>(C.stable_block_web s b _ _ i).map (k i).eq)]
  · refine Finset.sum_congr rfl ?_
    intro i _
    rw [probe, ← Hom.mul_map,(k i).eq,Hom.mul_map]
  · intro u hu
    rw [(C.slot s).enf_eq hu]
    exact C.shrink_eq s p ((C.slot s).enf_eq hu)
  · exact fun i=>C.integral_shrunk s p (Op.good_block ..) (e i) 0 0 (by simp)
end OAI.NumberTheory.RFS.Cabinet
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Tower WC Filter
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace Square
variable (S:Square D)
  (view:∀ s,S.tape.Cut→(S.slot s).obj.Cut)
  (B:S.tape.Hist) (s:S.menu)
lemma good_charged (w) {X} :
    (S.chargedWith view B s w).Good X↔(S.slot s).Good X :=
  (Bundle.good_modify _).trans ((S.slot s).good_can _)
lemma good_apart (w) {X} :
    (S.apartWith view B s w).Good X↔(S.slot s).Good X :=
  (Bundle.good_modify _).trans ((S.slot s).good_sep _)
namespace Current
variable {Good:S.tape.Cut→Prop}
variable {S view B} (H:S.Current Good view B)
include H
variable {T:D.Bop}
lemma fee_charged_iff (ht:T.Rat) (h:∀ u,S.Honors B u T)
    (hi:∀ u:FinPlace D.K,Unram D.K u.1→T.IntegralAt u.2) {w w' k} :
    (S.chargedWith view B s w).Fee (S.chargedWith view B s w') ((S.slot s).act T) k ↔
    ((S.slot s).can w).Fee ((S.slot s).can w') ((S.slot s).act T) k:=by
  unfold chargedWith
  rw [Bundle.fee_modify_iff]
  intro u
  by_cases hu:Unram D.K u.1
  · exact .inr ⟨_,⟨(S.slot s).sync ht w w' u,
      (S.full s).sends_base_unram ht hu (hi u hu)⟩,
      H.sends_bases_unram s ht (h u) hu (hi u hu)⟩
  · exact .inl ⟨H.bases_ram s hu,H.bases_ram s hu⟩
lemma fee_apart_iff (ht:T.Rat) (h:∀ u,S.Honors B u T)
    (hi:∀ u:FinPlace D.K,Unram D.K u.1→T.IntegralAt u.2) {w w' k} :
    (S.apartWith view B s w).Fee (S.apartWith view B s w') ((S.slot s).act T) k ↔
    ((S.slot s).sep w).Fee ((S.slot s).sep w') ((S.slot s).act T) k:=by
  unfold apartWith
  rw [Bundle.fee_modify_iff]
  intro u
  by_cases hu:Unram D.K u.1
  · exact .inr ⟨_,⟨(S.slot s).sync ht w w' u,
      (S.full s).enf_maps ht u (hi u hu)⟩,
      H.sends_enfs s ht (h u) (hi u hu)⟩
  · exact .inl ⟨H.enfs_ram s hu,H.enfs_ram s hu⟩
lemma integral_vert {T:D.R} (ht:T.Good D.n) (h:B.On (S.tape.Stable T))
    {w w'} (hw:w+T.cost D.n≤w') :
    (S.chargedWith view B s w).Integral (S.chargedWith view B s w') ((S.slot s).vert T) :=
  (H.fee_charged_iff s (D.good_lift ht).rat (S.honors_lift h)
    (fun _ _=>(D.good_lift ht).integralAt _)).mpr
      ((S.full s).integral ht w w' hw)
lemma integral_pr (σ w) :
    (S.apartWith view B s w).Integral (S.apartWith view B s w) ((S.slot s).pr {σ}) :=
  (H.fee_apart_iff s (D.good_proj _).rat (H.honors_proj _)
    (fun _ _=>(D.good_proj _).integralAt _)).mpr
    ((S.full s).integral_pr σ w)
omit H in
lemma fee_id (w w') :
    (S.chargedWith view B s w).Fee (S.chargedWith view B s w') (S.slot s).obj.id
      (max (w - w') 0*(S.slot s).capacity) :=
  ((S.slot s).fee_id w w').modify _ _ (S.bases_fin view B s) (S.bases_fin view B s)
    (fun u=>⟨_,⟨(S.slot s).sync_id u w w',fun _ h=>h⟩,fun _ h=>h⟩)
lemma pow_pos (u) {d} (hd:0≤d) :
    ((S.slot s).power u d).Sends (S.basesWith view B s u) (S.basesWith view B s u) :=
  H.hot_adjust s (D.rat_lift (D.rat_pow ..)) (H.honors_pow _ _ _)
    ((S.slot s).pow_pos u hd)
lemma shift_pos (u) {d} (hd:0≤d) :
    (S.slot s).shift u d (S.basesWith view B s u)≤S.basesWith view B s u :=
  ((S.slot s).shift_le u).mpr (H.pow_pos s u hd)
abbrev plate:Plate D S.W s.val where
  toFace:=(S.slot s).reset (S.basesWith view B s)
  toBAction:=(S.slot s).toBAction
  coat w:=(S.chargedWith view B s w).coat
  enf:=S.enfsWith view B s
  enf_fin:=((S.enfs_fin view B s).and (S.bases_fin view B s)).mono
    (fun _ h=>h.1.trans h.2.symm)
  hot:=(S.slot s).hot
  sync ht w w' u:=(S.slot s).sync ht w w' u
  pow_pos:=H.pow_pos s
  pow_lo u d:=H.sends_down s (D.rat_lift (D.rat_pow ..)) (H.honors_pow _ _ _)
    ((S.slot s).pow_lo u d)
  calibrated:=⟨(S.slot s).stable_top,(S.slot s).calibrated.eq⟩
  fee_id:=fee_id s
  fee_pow q w w' d hd hw :=
    H.integral_vert s (D.good_pow q hd) (H.adm.imp (fun _ =>
      S.tape.stable_scalar (D.rat_pow ..) (D.scalar_pow ..)))
      (show w+(D.pow q d).cost D.n≤w' by rwa [D.cost_pow q hd])
  pow_other u _ hq d:=H.hot_adjust s (D.rat_lift (D.rat_pow ..)) (H.honors_pow _ _ _)
    ((S.slot s).pow_other u hq d)
  le_enf:=S.bases_le_enfs view B s
  ram u:=(S.adjust_down view B s u _ _).ge.trans (S.adjust_mono view B s u ((S.slot s).ram u))
lemma capacity:(H.plate s).capacity=s.val.nu:=by
  change s.val.rate*(S.slot s).obj.vol=_
  rw [S.slot_vol,s.val.rate_mul]
end Current
end Square
end OAI.NumberTheory.RFS
end
