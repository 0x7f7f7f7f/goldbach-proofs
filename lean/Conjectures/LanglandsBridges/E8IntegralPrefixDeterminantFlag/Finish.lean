import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Leading
import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Residues
import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Jump

noncomputable section
namespace Flag8.Lab
open EIC Matrix
variable {l : Lab} {k : Type} [Field k] [CharP (F k) 3] {c : k} {d : L}
  {n p B : Mat (F k)} {w : Dim → J}

theorem prefix_bound (hn : l.Neg n) (hp : l.Arc p) (hd : Small d)
    {τ lam d' : L} {a b n' p' : Mat (F k)} (ht : Edge τ) (hl : Bounded τ lam)
    (ha : l.Arc a) (hb : l.Arc b) (hn' : l.Neg n') (hp' : l.Arc p')
    (e : n * l.T d * p * (a * l.T lam * b) = n' * l.T d' * p')
    (hd' : Small d') :
    d' 6 - d 6 ≤ τ 6 ∧
      (d' 6 - d 6 = τ 6 →
        lam = τ ∧ ∃ u, l.Arc u ∧ p * (a * l.T lam * b) = l.T (if τ = ν then δ d else μ) * u) := by
  obtain ⟨N,Q,hN,hQ,eq,he⟩ := compare hn hn' hp' e
  obtain ⟨h₁,h₂⟩ := jump ht hl (hp.mul ha) (hb.mul hQ) hN eq
  refine ⟨h₁,fun h6 => ?_⟩
  obtain ⟨heq,h7,hA⟩ := h₂ h6
  rw [hd.diff hd' ht h6 h7] at he
  exact ⟨heq,_,hA.mul hp',he⟩

theorem frame_transport [IsAlgClosed k] (hc : c ≠ 0) (hd : Small d) (hB : l.Wd eligible B)
    (h : B *ᵥ l.source = l.target c) (hw : l.plane ν w) {r : Mat (F k)} (hr : l.Neg r) :
    l.Transport w (δ d) (14*d 6) (l.T (-d) * r * B) := by
  obtain ⟨S,hS,es⟩ := shift_outside hB (outside hr)
  have hs : l.Keep S := hS.mono (fun a _ ha he => rt_neg_coord ha he.1 3)
  rw [mul_assoc,es,← mul_assoc]
  exact (transport hc hw hd hB h).right hw hs

omit [Field k] [CharP (F k) 3] in
theorem sub_frame {U V K : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Field K] (q : Matrix V V K) {M B P : Matrix V V K} {C : Matrix U U K} {w w' : U → V}
    (e : M*B*pick (K:=K) w = P*pick (K:=K) w'*C) :
    (q*M*B).submatrix id w = (q*P).submatrix id w' * C := by
  let E := pick (K:=K) w
  let G := pick (K:=K) w'
  calc
    (q*M*B).submatrix id w = q*M*B*E := (mul_pick (q*M*B) w).symm
    _ = q*(M*B)*E := congrArg (fun Z : Matrix V V K => Z*E) (Matrix.mul_assoc q M B)
    _ = q*(M*B*E) := Matrix.mul_assoc _ _ _
    _ = q*(P*G*C) := congrArg (fun Z : Matrix V U K => q*Z) e
    _ = q*(P*G)*C := (Matrix.mul_assoc _ _ _).symm
    _ = q*P*G*C := congrArg (fun Z : Matrix V U K => Z*C) (Matrix.mul_assoc q P G).symm
    _ = (q*P).submatrix id w' * C := congrArg (fun Z : Matrix V U K => Z*C) (mul_pick (q*P) w')

omit [CharP (F k) 3] in
theorem apply_frame {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {A M B p q q' P : Matrix V V (F k)} {C : Matrix U U (F k)} {w w' : U → V}
    {s : k} {n : ℤ} (hp : Over (reg k) p) (hq : Over (reg k) q) (eq : p*q = 1)
    (hP : Over (reg k) P ∧ initial P = 1) (hw : Function.Injective w')
    (hC : C.det = HahnSeries.single n s)
    (e : M*B*pick (K:=F k) w = P*pick (K:=F k) w'*C)
    (eA : A = q*M) (eq' : q' = q) :
    Leading ((A*B).submatrix id w) q' w' s n := by
  rw [eA,eq',sub_frame q e]
  exact leading hp hq eq hP hw hC

theorem flags [IsAlgClosed k] (hc : c ≠ 0) (hn : l.Neg n) (hp : l.Arc p) (hd : Small d)
    (hB : l.Wd eligible B) (h : B *ᵥ l.source = l.target c) (hw : l.plane ν w) :
    ∃ (w' : Dim → J) (s : k), l.plane (δ d) w' ∧ s ≠ 0 ∧
      Leading ((((n * l.T d * p)⁻¹ : Matrix J J (F k)) * (B : Matrix J J (F k))).submatrix id w) p⁻¹ w' s (14*d 6) := by
  obtain ⟨q,hq,eq⟩ := arc_back hp
  obtain ⟨r,hr,er⟩ := neg_back hn
  obtain ⟨w',hw',P,hP,C,⟨s,hs,hC⟩,eC⟩ := frame_transport hc hd hB h hw hr
  refine ⟨w',s,hw',hs,?_⟩
  have result := apply_frame (U:=Dim) (V:=J) (k:=k) (A:=(n*l.T d*p)⁻¹) (M:=l.T (-d)*r) (B:=B)
    (p:=p) (q:=q) (q':=p⁻¹) (P:=P) (C:=C) (w:=w) (w':=w') (s:=s) (n:=14*d 6)
    (arc_over hp) (arc_over hq) eq hP hw'.1 hC eC (frame_inv er eq l d) (Matrix.inv_eq_right_inv eq)

  exact result
end Flag8.Lab
