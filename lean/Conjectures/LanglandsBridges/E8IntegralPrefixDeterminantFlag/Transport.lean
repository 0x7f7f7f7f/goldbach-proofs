import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Scale
import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Keep

noncomputable section
namespace Flag8.Lab
open EIC Matrix HahnSeries
variable {k : Type} [Field k] {l : Lab} {a b d τ : L} {w : Dim → J}
  {A B : Mat (F k)} {n : ℤ}

def Transport (l : Lab) (w : Dim → J) (τ : L) (n : ℤ) (A : Mat (F k)) : Prop :=
  ∃ w' : Dim → J, l.plane τ w' ∧
    ∃ P : Mat (F k), Flag8.Near (k:=k) P ∧
      ∃ C : Block (F k), Flag8.Scale (k:=k) C n ∧
        A * pick (K:=F k) w = P * pick (K:=F k) w' * C

theorem Transport.left (h : l.Transport w τ n A) (g : Near B) : l.Transport w τ n (B*A) := by
  obtain ⟨w',hw',P,hP,C,hC,e⟩ := h
  exact ⟨w',hw',B*P,g.mul hP,C,hC,by rw [Matrix.mul_assoc,e,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]⟩

theorem Transport.right (h : l.Transport w τ n A) (hw : l.plane ν w) (hb : l.Keep B) :
    l.Transport w τ n (A*B) := by
  obtain ⟨w',hw',P,hP,C,hC,e⟩ := h
  obtain ⟨D,ed,hD⟩ := keep hb hw
  have hc := hC.mul (Scale.unit hD)
  rw [add_zero] at hc
  exact ⟨w',hw',P,hP,C*D,hc,by rw [Matrix.mul_assoc,ed,← Matrix.mul_assoc,e,Matrix.mul_assoc]⟩

theorem Transport.shift (h : l.Transport w τ n (l.T (-d) * A)) (g : l.Shallow d B) :
    l.Transport w τ n (l.T (-d) * (B*A)) := by
  obtain ⟨P,hP,he⟩ := g
  rw [← mul_assoc,he,mul_assoc]
  exact h.left hP

theorem transport_T (hw : l.plane ν w) (d : L) :
    l.Transport (k:=k) w ν (21*d 3) (l.T (-d)) := by
  obtain ⟨C,hC,e⟩ := scale_T (k:=k) hw d
  refine ⟨w,hw,1,.one,C,hC,?_⟩
  exact e.trans (congrArg (fun E : Frame (F k) => E * C)
    (Matrix.one_mul (pick (K:=F k) w)).symm)

theorem Transport.pre_T (h : l.Transport w τ n A) (hw : l.plane ν w) (d : L) :
    l.Transport w τ (n+21*d 3) (A*l.T (-d)) := by
  obtain ⟨w',hw',P,hP,C,hC,e⟩ := h
  obtain ⟨D,hD,ed⟩ := scale_T (k:=k) hw d
  refine ⟨w',hw',P,hP,C*D,hC.mul hD,?_⟩
  let E := pick (K:=F k) w
  let G := pick (K:=F k) w'
  let T₀ : Mat (F k) := l.T (-d)
  calc
    A * T₀ * E = A * (T₀ * E) := Matrix.mul_assoc _ _ _
    _ = A * (E * D) := congrArg (fun Y : Frame (F k) => A * Y) ed
    _ = A * E * D := (Matrix.mul_assoc _ _ _).symm
    _ = P * G * C * D := congrArg (fun Y : Frame (F k) => Y * D) e
    _ = P * G * (C * D) := Matrix.mul_assoc _ _ _

theorem flip_product {K : Type} [Field K] {X Y P Q : Mat K} {E G H : Frame K} {C D : Block K}
    (eC : Y * E = P * G * C) (eD : X * G = Q * H * D) (h : X * P = P * X) :
    X * Y * E = P * Q * H * (D * C) := by
  calc
    X * Y * E = X * (Y * E) := Matrix.mul_assoc _ _ _
    _ = X * (P * G * C) := congrArg (fun Z : Frame K => X * Z) eC
    _ = X * (P * G) * C := (Matrix.mul_assoc _ _ _).symm
    _ = X * P * G * C := congrArg (fun Z : Frame K => Z * C) (Matrix.mul_assoc X P G).symm
    _ = P * X * G * C := congrArg (fun Z : Mat K => Z * G * C) h
    _ = P * (X * G) * C := congrArg (fun Z : Frame K => Z * C) (Matrix.mul_assoc P X G)
    _ = P * (Q * H * D) * C := congrArg (fun Z : Frame K => P * Z * C) eD
    _ = P * (Q * H) * D * C :=
      congrArg (fun Z : Frame K => Z * C) (Matrix.mul_assoc P (Q * H) D).symm
    _ = P * Q * H * D * C :=
      congrArg (fun Z : Frame K => Z * D * C) (Matrix.mul_assoc P Q H).symm
    _ = P * Q * H * (D * C) := Matrix.mul_assoc _ _ _

variable [CharP (F k) 3]

theorem two_flips (hw : l.plane ν w) (ha : Rt a) (hb : Rt b) (hab : ip a b = 0)
    (hva : ip a ν = 1) (hvb : ip b ν = 1) {z y : k} (hz : z ≠ 0) (hy : y ≠ 0)
    {r : ℤ} (hr : 0 < r) :
    l.Transport w (ν - (a+b)) (-14*r) (l.X a (pole r z) * l.X b (pole r y)) := by
  have ha' : ip a (EIC.refl b ν) = 1 := by
    rw [EIC.refl,ip_sub_right,ip_smul_right,hab,mul_zero,sub_zero,hva]
  have hd : EIC.refl a (EIC.refl b ν) = ν - (a+b) := by
    rw [EIC.refl,ha',one_smul,EIC.refl,hvb,one_smul]
    abel
  have hne : -b ≠ -a := by intro he; rw [neg_inj.mp he,ip_self ha] at hab; omega
  have hnr : ¬ Rt (a + -b) := by rw [rt_add_iff ha (rt_neg hb),ip_neg_right,hab]; decide
  have hcomm := l.X_commute ha (rt_neg hb) hne hnr (pole r z) (tail r y)
  have h₁ := hw.layer.reflected hb
  have h₂ := h₁.reflected ha
  obtain ⟨C,hC,eC⟩ := one_flip hw.layer hb hvb hy r
  obtain ⟨D,hD,eD⟩ := one_flip h₁ ha ha' hz r
  have hN : Near (l.X (-b) (tail r y) * l.X (-a) (tail r z)) :=
    (l.near_single _ hr _).mul (l.near_single _ hr _)
  have hS := hD.mul hC
  rw [show -7*r + -7*r = -14*r by ring] at hS
  rw [← hd]
  exact ⟨_,h₂.basis,_,hN,_,hS,flip_product eC eD hcomm⟩

theorem transport_pair (hw : l.plane ν w) (ha : Rt a) (hb : Rt b) (hab : ip a b = 0)
    (hva : ip a ν = 1) (hvb : ip b ν = 1) (hda : ip a d = 1) (hdb : ip b d = 1)
    {z : k} (hz : z ≠ 0) {m : ℤ} (hm : m < 3) :
    l.Transport w (ν - (a+b)) (-14*(3-m)+21*d 3)
      (l.T (-d) * (l.X a (single m z) * l.X b (-single m z))) := by
  rw [← HahnSeries.single_neg,← mul_assoc,l.shift_X hda,mul_assoc,l.shift_X hdb,← mul_assoc,
    show m - 3 = -(3-m) by omega]
  exact (two_flips hw ha hb hab hva hvb hz (neg_ne_zero.mpr hz) (show 0 < 3-m by omega)).pre_T hw d

end Flag8.Lab
