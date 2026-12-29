import Mathlib

open Polynomial

noncomputable def P111 : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: l => C a + X * P111 l

def N111 : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => N111 l n

noncomputable def M111 : Polynomial ℤ := P111 [-1, -42, 861, 12341, -123410, -1086008, 7059052, 45379620, -215553195, -1101716330, 4076350421, 17417133617, -52251400851, -192928249296, 482320623240, 1575580702584, -3348108992991, -9847379391150, 18053528883775, 48459472266975, -77535155627160, -191991813933920, 270533919634160, 623404249591760, -779255311989700, -1683191473897752, 1877405874732108, 3824345300380220, -3824345300380220, -7384942649010080, 6646448384109072, 12220888964329584, -9929472283517787, -17451799771031262, 12832205713993575, 21631432489303455, -14420954992868970, -23385332420868600, 14154280149473100, 22138745874816900, -12176310231149295, -18412956934908690, 9206478467454345, 13488561475572645, -6131164307078475, -8719878125622720, 3601688791018080, 4981058966301600, -1867897112363100, -2515943049305400, 855420636763836, 1123787895356412, -345780890878896, -443643407165376, 123234279768160, 154603005527328, -38650751381832, -47465835030320, 10638894058520, 12802736917880, -2560547383576, -3022285436352, 536211932256, 621324937376, -97082021465, -110524147514, 15071474661, 16871053725, -1984829850, -2186189400, 218618940, 237093780, -19757815, -21111090, 1426425, 1502501, -79079, -82160, 3160, 3240, -81, -82, 1, 1]

noncomputable def H111 : Polynomial ℤ := P111 [57912614113275649087721, -2403373485700939437140422, 49269156456869258461378651, -665133612167734989228611645, 6651336121677349892286116450, -52545555361251064149060332296, 341546109848131916968892159924, -1878503604164725543328906375364, 8922892119782446330812305282979, -37178717165760193045051283987590, 137561253513312714266689750754083, -456453250294174006430379442213529, 1369359750882522019291138326640587, -3739405473563810129602725901649328, 9348513683909525324006814754123320, -21501581472991908245215657857129528, 45690860630107805021083272946400247, -90037872418153615776840665750523810, 165069432766614962257541220542626985, -282355608679736119651056875835312375, 451768973887577791441691001336499800, -677653460831366687162538348079883680, 954875331171471241001758581385290640, -1266247721770864036980587020230067280, 1582809652213580046225733775287584100, -1867715389612024454546381439945589032, 2083221011490334968532502375323926228, -2198955512128686911228717740510908572, 2198955512128686911228717740510908572, -2085216433915134139958332759886212960, 1876694790523620725962499483897591664, -1604271353189546749612997196744971760, 1303470474466506734060560222355289555, -1007227184815027930865128800187928562, 740608224128697007989065294255829825, -518425756890087905592162388754595255, 345617171260058603728108259169730170, -219513608773280464530209582918516040, 132863500046985544320916326503312340, -76652019257876275569577954006404900, 42158610591831951563267874703522695, -22107564090838706307715791737592990, 11053782045419353153857895868796495, -5269826323978993945336828513409325, 2395375601808633611516740233367875, -1037996094117074565058711482315840, 428737517135313407306859090521760, -168758384404325490071830825088160, 63284394151622058776936559408060, -22601569339865021010823231547400, 7684533575554107143679898726116, -2486172627385152302804078639196, 764976193041585323939716504368, -223719452681973069697283985984, 62144292411659186027023329440, -16383495272164693377721788960, 4095873818041173344430447240, -970075377957120341669942608, 217430688162802835201883688, -46065823763305595264008760, 9213164752661119052801752, -1736908109108264743949376, 308161116132111486829728, -51360186022014325488032, 8025029065939738357505, -1172888863484247006262, 159939390475124591763, -20290818194492884965, 2387155081705045290, -259473378460583400, 25947337846058340, -2375460505493940, 197955042124495, -14914421117310, 1007731156575, -60463859885, 3182308415, -144650896, 5563496, -176040, 4401, -82, 1]

theorem F111 : ∀ l : List ℤ, ((l.map C).foldr (fun a b => a + X * b) 0) = P111 l := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [P111, ih]

theorem C111 : ∀ (l : List ℤ) (n : ℕ), (P111 l).coeff n = N111 l n := by
  intro l
  induction l with
  | nil => intro n; simp [P111, N111]
  | cons a l ih =>
    intro n
    cases n with
    | zero => simp [P111, N111]
    | succ n =>
      show (C a + X * P111 l).coeff (n + 1) = N111 l n
      rw [coeff_add, coeff_X_mul, ih, coeff_C]
      simp

theorem D111 : ∀ l : List ℤ, (P111 l).natDegree ≤ l.length - 1 := by
  intro l
  induction l with
  | nil => simp [P111]
  | cons a l ih =>
    cases l with
    | nil => simp [P111]
    | cons b l =>
      show (C a + X * P111 (b :: l)).natDegree ≤ l.length + 1
      refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · have hc0 : (C a).natDegree ≤ 0 := by simp
        omega
      · refine le_trans natDegree_mul_le ?_
        have hx : (X : Polynomial ℤ).natDegree ≤ 1 := natDegree_X_le
        simp only [List.length_cons] at ih
        omega

theorem E111 : ∀ l : List ℤ, eval 2 (P111 l) = l.foldr (fun a b => a + 2 * b) 0 := by
  intro l
  induction l with
  | nil => simp [P111]
  | cons a l ih => simp [P111, ih]

theorem HC111_0 : M111.coeff 0 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 0 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_1 : M111.coeff 1 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 1 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_2 : M111.coeff 2 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 2 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_3 : M111.coeff 3 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 3 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_4 : M111.coeff 4 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 4 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_5 : M111.coeff 5 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 5 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_6 : M111.coeff 6 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 6 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_7 : M111.coeff 7 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 7 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_8 : M111.coeff 8 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 8 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_9 : M111.coeff 9 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 9 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_10 : M111.coeff 10 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 10 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_11 : M111.coeff 11 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 11 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_12 : M111.coeff 12 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 12 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_13 : M111.coeff 13 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 13 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_14 : M111.coeff 14 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 14 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_15 : M111.coeff 15 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 15 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_16 : M111.coeff 16 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 16 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_17 : M111.coeff 17 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 17 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_18 : M111.coeff 18 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 18 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_19 : M111.coeff 19 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 19 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_20 : M111.coeff 20 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 20 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_21 : M111.coeff 21 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 21 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_22 : M111.coeff 22 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 22 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_23 : M111.coeff 23 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 23 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_24 : M111.coeff 24 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 24 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_25 : M111.coeff 25 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 25 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_26 : M111.coeff 26 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 26 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_27 : M111.coeff 27 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 27 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_28 : M111.coeff 28 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 28 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_29 : M111.coeff 29 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 29 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_30 : M111.coeff 30 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 30 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_31 : M111.coeff 31 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 31 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_32 : M111.coeff 32 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 32 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_33 : M111.coeff 33 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 33 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_34 : M111.coeff 34 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 34 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_35 : M111.coeff 35 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 35 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_36 : M111.coeff 36 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 36 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_37 : M111.coeff 37 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 37 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_38 : M111.coeff 38 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 38 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_39 : M111.coeff 39 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 39 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_40 : M111.coeff 40 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 40 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_41 : M111.coeff 41 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 41 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_42 : M111.coeff 42 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 42 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_43 : M111.coeff 43 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 43 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_44 : M111.coeff 44 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 44 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_45 : M111.coeff 45 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 45 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_46 : M111.coeff 46 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 46 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_47 : M111.coeff 47 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 47 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_48 : M111.coeff 48 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 48 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_49 : M111.coeff 49 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 49 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_50 : M111.coeff 50 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 50 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_51 : M111.coeff 51 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 51 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_52 : M111.coeff 52 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 52 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_53 : M111.coeff 53 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 53 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_54 : M111.coeff 54 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 54 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_55 : M111.coeff 55 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 55 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_56 : M111.coeff 56 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 56 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_57 : M111.coeff 57 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 57 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_58 : M111.coeff 58 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 58 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_59 : M111.coeff 59 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 59 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_60 : M111.coeff 60 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 60 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_61 : M111.coeff 61 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 61 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_62 : M111.coeff 62 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 62 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_63 : M111.coeff 63 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 63 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_64 : M111.coeff 64 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 64 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_65 : M111.coeff 65 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 65 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_66 : M111.coeff 66 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 66 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_67 : M111.coeff 67 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 67 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_68 : M111.coeff 68 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 68 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_69 : M111.coeff 69 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 69 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_70 : M111.coeff 70 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 70 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_71 : M111.coeff 71 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 71 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_72 : M111.coeff 72 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 72 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_73 : M111.coeff 73 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 73 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_74 : M111.coeff 74 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 74 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_75 : M111.coeff 75 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 75 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_76 : M111.coeff 76 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 76 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_77 : M111.coeff 77 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 77 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_78 : M111.coeff 78 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 78 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_79 : M111.coeff 79 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 79 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_80 : M111.coeff 80 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 80 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_81 : M111.coeff 81 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 81 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_82 : M111.coeff 82 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 82 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HC111_83 : M111.coeff 83 = ((X - C (2 : ℤ)) ^ 83 + C 167 * H111).coeff 83 := by
  simp only [M111, H111, C111, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N111, Nat.choose_eq_factorial_div_factorial]

theorem HD1_111 : M111.natDegree ≤ 83 := by
  have hh := D111 [-1, -42, 861, 12341, -123410, -1086008, 7059052, 45379620, -215553195, -1101716330, 4076350421, 17417133617, -52251400851, -192928249296, 482320623240, 1575580702584, -3348108992991, -9847379391150, 18053528883775, 48459472266975, -77535155627160, -191991813933920, 270533919634160, 623404249591760, -779255311989700, -1683191473897752, 1877405874732108, 3824345300380220, -3824345300380220, -7384942649010080, 6646448384109072, 12220888964329584, -9929472283517787, -17451799771031262, 12832205713993575, 21631432489303455, -14420954992868970, -23385332420868600, 14154280149473100, 22138745874816900, -12176310231149295, -18412956934908690, 9206478467454345, 13488561475572645, -6131164307078475, -8719878125622720, 3601688791018080, 4981058966301600, -1867897112363100, -2515943049305400, 855420636763836, 1123787895356412, -345780890878896, -443643407165376, 123234279768160, 154603005527328, -38650751381832, -47465835030320, 10638894058520, 12802736917880, -2560547383576, -3022285436352, 536211932256, 621324937376, -97082021465, -110524147514, 15071474661, 16871053725, -1984829850, -2186189400, 218618940, 237093780, -19757815, -21111090, 1426425, 1502501, -79079, -82160, 3160, 3240, -81, -82, 1, 1]
  simpa [M111] using hh

theorem HDH111 : H111.natDegree ≤ 82 := by
  have hh := D111 [57912614113275649087721, -2403373485700939437140422, 49269156456869258461378651, -665133612167734989228611645, 6651336121677349892286116450, -52545555361251064149060332296, 341546109848131916968892159924, -1878503604164725543328906375364, 8922892119782446330812305282979, -37178717165760193045051283987590, 137561253513312714266689750754083, -456453250294174006430379442213529, 1369359750882522019291138326640587, -3739405473563810129602725901649328, 9348513683909525324006814754123320, -21501581472991908245215657857129528, 45690860630107805021083272946400247, -90037872418153615776840665750523810, 165069432766614962257541220542626985, -282355608679736119651056875835312375, 451768973887577791441691001336499800, -677653460831366687162538348079883680, 954875331171471241001758581385290640, -1266247721770864036980587020230067280, 1582809652213580046225733775287584100, -1867715389612024454546381439945589032, 2083221011490334968532502375323926228, -2198955512128686911228717740510908572, 2198955512128686911228717740510908572, -2085216433915134139958332759886212960, 1876694790523620725962499483897591664, -1604271353189546749612997196744971760, 1303470474466506734060560222355289555, -1007227184815027930865128800187928562, 740608224128697007989065294255829825, -518425756890087905592162388754595255, 345617171260058603728108259169730170, -219513608773280464530209582918516040, 132863500046985544320916326503312340, -76652019257876275569577954006404900, 42158610591831951563267874703522695, -22107564090838706307715791737592990, 11053782045419353153857895868796495, -5269826323978993945336828513409325, 2395375601808633611516740233367875, -1037996094117074565058711482315840, 428737517135313407306859090521760, -168758384404325490071830825088160, 63284394151622058776936559408060, -22601569339865021010823231547400, 7684533575554107143679898726116, -2486172627385152302804078639196, 764976193041585323939716504368, -223719452681973069697283985984, 62144292411659186027023329440, -16383495272164693377721788960, 4095873818041173344430447240, -970075377957120341669942608, 217430688162802835201883688, -46065823763305595264008760, 9213164752661119052801752, -1736908109108264743949376, 308161116132111486829728, -51360186022014325488032, 8025029065939738357505, -1172888863484247006262, 159939390475124591763, -20290818194492884965, 2387155081705045290, -259473378460583400, 25947337846058340, -2375460505493940, 197955042124495, -14914421117310, 1007731156575, -60463859885, 3182308415, -144650896, 5563496, -176040, 4401, -82, 1]
  simpa [H111] using hh

theorem HD2_111 : ((X - C (2 : ℤ)) ^ 83 + C (167 : ℤ) * H111).natDegree ≤ 83 := by
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans natDegree_pow_le ?_
    have hx : (X - C (2 : ℤ)).natDegree ≤ 1 := natDegree_X_sub_C_le 2
    omega
  · refine le_trans (natDegree_C_mul_le (167 : ℤ) _) ?_
    have hh := HDH111
    omega

theorem HDG111 : ∀ n : ℕ, ¬ n < 84 → M111.coeff n = ((X - C (2 : ℤ)) ^ 83 + C (167 : ℤ) * H111).coeff n := by
  intro n hn
  have h1 := HD1_111
  have h2 := HD2_111
  rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem HM111 : M111 = (X - C (2 : ℤ)) ^ 83 + C 167 * H111 := by
  ext n
  by_cases hn : n < 84
  ·
    by_cases h0_84 : n < 42
    ·
      by_cases h0_42 : n < 21
      ·
        by_cases h0_21 : n < 10
        ·
          by_cases h0_10 : n < 5
          ·
            by_cases h0_5 : n < 2
            ·
              by_cases h0_2 : n < 1
              ·
                have hnk : n = 0 := by omega
                subst hnk
                exact HC111_0
              ·
                have hnk : n = 1 := by omega
                subst hnk
                exact HC111_1
            ·
              by_cases h2_5 : n < 3
              ·
                have hnk : n = 2 := by omega
                subst hnk
                exact HC111_2
              ·
                by_cases h3_5 : n < 4
                ·
                  have hnk : n = 3 := by omega
                  subst hnk
                  exact HC111_3
                ·
                  have hnk : n = 4 := by omega
                  subst hnk
                  exact HC111_4
          ·
            by_cases h5_10 : n < 7
            ·
              by_cases h5_7 : n < 6
              ·
                have hnk : n = 5 := by omega
                subst hnk
                exact HC111_5
              ·
                have hnk : n = 6 := by omega
                subst hnk
                exact HC111_6
            ·
              by_cases h7_10 : n < 8
              ·
                have hnk : n = 7 := by omega
                subst hnk
                exact HC111_7
              ·
                by_cases h8_10 : n < 9
                ·
                  have hnk : n = 8 := by omega
                  subst hnk
                  exact HC111_8
                ·
                  have hnk : n = 9 := by omega
                  subst hnk
                  exact HC111_9
        ·
          by_cases h10_21 : n < 15
          ·
            by_cases h10_15 : n < 12
            ·
              by_cases h10_12 : n < 11
              ·
                have hnk : n = 10 := by omega
                subst hnk
                exact HC111_10
              ·
                have hnk : n = 11 := by omega
                subst hnk
                exact HC111_11
            ·
              by_cases h12_15 : n < 13
              ·
                have hnk : n = 12 := by omega
                subst hnk
                exact HC111_12
              ·
                by_cases h13_15 : n < 14
                ·
                  have hnk : n = 13 := by omega
                  subst hnk
                  exact HC111_13
                ·
                  have hnk : n = 14 := by omega
                  subst hnk
                  exact HC111_14
          ·
            by_cases h15_21 : n < 18
            ·
              by_cases h15_18 : n < 16
              ·
                have hnk : n = 15 := by omega
                subst hnk
                exact HC111_15
              ·
                by_cases h16_18 : n < 17
                ·
                  have hnk : n = 16 := by omega
                  subst hnk
                  exact HC111_16
                ·
                  have hnk : n = 17 := by omega
                  subst hnk
                  exact HC111_17
            ·
              by_cases h18_21 : n < 19
              ·
                have hnk : n = 18 := by omega
                subst hnk
                exact HC111_18
              ·
                by_cases h19_21 : n < 20
                ·
                  have hnk : n = 19 := by omega
                  subst hnk
                  exact HC111_19
                ·
                  have hnk : n = 20 := by omega
                  subst hnk
                  exact HC111_20
      ·
        by_cases h21_42 : n < 31
        ·
          by_cases h21_31 : n < 26
          ·
            by_cases h21_26 : n < 23
            ·
              by_cases h21_23 : n < 22
              ·
                have hnk : n = 21 := by omega
                subst hnk
                exact HC111_21
              ·
                have hnk : n = 22 := by omega
                subst hnk
                exact HC111_22
            ·
              by_cases h23_26 : n < 24
              ·
                have hnk : n = 23 := by omega
                subst hnk
                exact HC111_23
              ·
                by_cases h24_26 : n < 25
                ·
                  have hnk : n = 24 := by omega
                  subst hnk
                  exact HC111_24
                ·
                  have hnk : n = 25 := by omega
                  subst hnk
                  exact HC111_25
          ·
            by_cases h26_31 : n < 28
            ·
              by_cases h26_28 : n < 27
              ·
                have hnk : n = 26 := by omega
                subst hnk
                exact HC111_26
              ·
                have hnk : n = 27 := by omega
                subst hnk
                exact HC111_27
            ·
              by_cases h28_31 : n < 29
              ·
                have hnk : n = 28 := by omega
                subst hnk
                exact HC111_28
              ·
                by_cases h29_31 : n < 30
                ·
                  have hnk : n = 29 := by omega
                  subst hnk
                  exact HC111_29
                ·
                  have hnk : n = 30 := by omega
                  subst hnk
                  exact HC111_30
        ·
          by_cases h31_42 : n < 36
          ·
            by_cases h31_36 : n < 33
            ·
              by_cases h31_33 : n < 32
              ·
                have hnk : n = 31 := by omega
                subst hnk
                exact HC111_31
              ·
                have hnk : n = 32 := by omega
                subst hnk
                exact HC111_32
            ·
              by_cases h33_36 : n < 34
              ·
                have hnk : n = 33 := by omega
                subst hnk
                exact HC111_33
              ·
                by_cases h34_36 : n < 35
                ·
                  have hnk : n = 34 := by omega
                  subst hnk
                  exact HC111_34
                ·
                  have hnk : n = 35 := by omega
                  subst hnk
                  exact HC111_35
          ·
            by_cases h36_42 : n < 39
            ·
              by_cases h36_39 : n < 37
              ·
                have hnk : n = 36 := by omega
                subst hnk
                exact HC111_36
              ·
                by_cases h37_39 : n < 38
                ·
                  have hnk : n = 37 := by omega
                  subst hnk
                  exact HC111_37
                ·
                  have hnk : n = 38 := by omega
                  subst hnk
                  exact HC111_38
            ·
              by_cases h39_42 : n < 40
              ·
                have hnk : n = 39 := by omega
                subst hnk
                exact HC111_39
              ·
                by_cases h40_42 : n < 41
                ·
                  have hnk : n = 40 := by omega
                  subst hnk
                  exact HC111_40
                ·
                  have hnk : n = 41 := by omega
                  subst hnk
                  exact HC111_41
    ·
      by_cases h42_84 : n < 63
      ·
        by_cases h42_63 : n < 52
        ·
          by_cases h42_52 : n < 47
          ·
            by_cases h42_47 : n < 44
            ·
              by_cases h42_44 : n < 43
              ·
                have hnk : n = 42 := by omega
                subst hnk
                exact HC111_42
              ·
                have hnk : n = 43 := by omega
                subst hnk
                exact HC111_43
            ·
              by_cases h44_47 : n < 45
              ·
                have hnk : n = 44 := by omega
                subst hnk
                exact HC111_44
              ·
                by_cases h45_47 : n < 46
                ·
                  have hnk : n = 45 := by omega
                  subst hnk
                  exact HC111_45
                ·
                  have hnk : n = 46 := by omega
                  subst hnk
                  exact HC111_46
          ·
            by_cases h47_52 : n < 49
            ·
              by_cases h47_49 : n < 48
              ·
                have hnk : n = 47 := by omega
                subst hnk
                exact HC111_47
              ·
                have hnk : n = 48 := by omega
                subst hnk
                exact HC111_48
            ·
              by_cases h49_52 : n < 50
              ·
                have hnk : n = 49 := by omega
                subst hnk
                exact HC111_49
              ·
                by_cases h50_52 : n < 51
                ·
                  have hnk : n = 50 := by omega
                  subst hnk
                  exact HC111_50
                ·
                  have hnk : n = 51 := by omega
                  subst hnk
                  exact HC111_51
        ·
          by_cases h52_63 : n < 57
          ·
            by_cases h52_57 : n < 54
            ·
              by_cases h52_54 : n < 53
              ·
                have hnk : n = 52 := by omega
                subst hnk
                exact HC111_52
              ·
                have hnk : n = 53 := by omega
                subst hnk
                exact HC111_53
            ·
              by_cases h54_57 : n < 55
              ·
                have hnk : n = 54 := by omega
                subst hnk
                exact HC111_54
              ·
                by_cases h55_57 : n < 56
                ·
                  have hnk : n = 55 := by omega
                  subst hnk
                  exact HC111_55
                ·
                  have hnk : n = 56 := by omega
                  subst hnk
                  exact HC111_56
          ·
            by_cases h57_63 : n < 60
            ·
              by_cases h57_60 : n < 58
              ·
                have hnk : n = 57 := by omega
                subst hnk
                exact HC111_57
              ·
                by_cases h58_60 : n < 59
                ·
                  have hnk : n = 58 := by omega
                  subst hnk
                  exact HC111_58
                ·
                  have hnk : n = 59 := by omega
                  subst hnk
                  exact HC111_59
            ·
              by_cases h60_63 : n < 61
              ·
                have hnk : n = 60 := by omega
                subst hnk
                exact HC111_60
              ·
                by_cases h61_63 : n < 62
                ·
                  have hnk : n = 61 := by omega
                  subst hnk
                  exact HC111_61
                ·
                  have hnk : n = 62 := by omega
                  subst hnk
                  exact HC111_62
      ·
        by_cases h63_84 : n < 73
        ·
          by_cases h63_73 : n < 68
          ·
            by_cases h63_68 : n < 65
            ·
              by_cases h63_65 : n < 64
              ·
                have hnk : n = 63 := by omega
                subst hnk
                exact HC111_63
              ·
                have hnk : n = 64 := by omega
                subst hnk
                exact HC111_64
            ·
              by_cases h65_68 : n < 66
              ·
                have hnk : n = 65 := by omega
                subst hnk
                exact HC111_65
              ·
                by_cases h66_68 : n < 67
                ·
                  have hnk : n = 66 := by omega
                  subst hnk
                  exact HC111_66
                ·
                  have hnk : n = 67 := by omega
                  subst hnk
                  exact HC111_67
          ·
            by_cases h68_73 : n < 70
            ·
              by_cases h68_70 : n < 69
              ·
                have hnk : n = 68 := by omega
                subst hnk
                exact HC111_68
              ·
                have hnk : n = 69 := by omega
                subst hnk
                exact HC111_69
            ·
              by_cases h70_73 : n < 71
              ·
                have hnk : n = 70 := by omega
                subst hnk
                exact HC111_70
              ·
                by_cases h71_73 : n < 72
                ·
                  have hnk : n = 71 := by omega
                  subst hnk
                  exact HC111_71
                ·
                  have hnk : n = 72 := by omega
                  subst hnk
                  exact HC111_72
        ·
          by_cases h73_84 : n < 78
          ·
            by_cases h73_78 : n < 75
            ·
              by_cases h73_75 : n < 74
              ·
                have hnk : n = 73 := by omega
                subst hnk
                exact HC111_73
              ·
                have hnk : n = 74 := by omega
                subst hnk
                exact HC111_74
            ·
              by_cases h75_78 : n < 76
              ·
                have hnk : n = 75 := by omega
                subst hnk
                exact HC111_75
              ·
                by_cases h76_78 : n < 77
                ·
                  have hnk : n = 76 := by omega
                  subst hnk
                  exact HC111_76
                ·
                  have hnk : n = 77 := by omega
                  subst hnk
                  exact HC111_77
          ·
            by_cases h78_84 : n < 81
            ·
              by_cases h78_81 : n < 79
              ·
                have hnk : n = 78 := by omega
                subst hnk
                exact HC111_78
              ·
                by_cases h79_81 : n < 80
                ·
                  have hnk : n = 79 := by omega
                  subst hnk
                  exact HC111_79
                ·
                  have hnk : n = 80 := by omega
                  subst hnk
                  exact HC111_80
            ·
              by_cases h81_84 : n < 82
              ·
                have hnk : n = 81 := by omega
                subst hnk
                exact HC111_81
              ·
                by_cases h82_84 : n < 83
                ·
                  have hnk : n = 82 := by omega
                  subst hnk
                  exact HC111_82
                ·
                  have hnk : n = 83 := by omega
                  subst hnk
                  exact HC111_83
  · exact HDG111 n hn

theorem MM111 : Polynomial.map (Int.castRingHom (ZMod 167)) M111 = (X - C (2 : ZMod 167)) ^ 83 := by
  rw [HM111]
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, show Int.castRingHom (ZMod 167) 167 = 0 by decide, show Int.castRingHom (ZMod 167) 2 = 2 by decide]
  have h167p : (167 : Polynomial (ZMod 167)) = 0 := by
    rw [← Polynomial.C_ofNat, show (167 : ZMod 167) = 0 by decide]
    exact Polynomial.C_0
  have h2p : (2 : Polynomial (ZMod 167)) = C 2 := by first | rfl | simp [Polynomial.C_ofNat]
  rw [h167p, h2p]
  simp

theorem G111 : ∀ (u v : Polynomial ℤ), Polynomial.map (Int.castRingHom (ZMod 167)) u = (X - C (2 : ZMod 167)) ^ 83 → (Polynomial.map (Int.castRingHom (ZMod 167)) v).natDegree ≤ 82 → ((Polynomial.resultant u v 83 82 : ℤ) : ZMod 167) = ((eval 2 v : ℤ) : ZMod 167) ^ 83 := by
  intro u v hm hd
  have h1 := Polynomial.resultant_map_map u v 83 82 (Int.castRingHom (ZMod 167))
  rw [hm, Polynomial.resultant_X_sub_C_pow_left _ _ _ _ hd] at h1
  change Int.castRingHom (ZMod 167) (Polynomial.resultant u v 83 82) = ((eval 2 v : ℤ) : ZMod 167) ^ 83
  rw [← h1]
  congr 1
  have h2 : (2 : ZMod 167) = ((2 : ℤ) : ZMod 167) := by decide
  rw [h2, Polynomial.eval_intCast_map]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiOneHundredSixtySevenTraceNormSieve : ∀ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg sgn res : ℤ, (sgn = 1 ∨ sgn = (-1)) → res = Polynomial.resultant (([-1, -42, 861, 12341, -123410, -1086008, 7059052, 45379620, -215553195, -1101716330, 4076350421, 17417133617, -52251400851, -192928249296, 482320623240, 1575580702584, -3348108992991, -9847379391150, 18053528883775, 48459472266975, -77535155627160, -191991813933920, 270533919634160, 623404249591760, -779255311989700, -1683191473897752, 1877405874732108, 3824345300380220, -3824345300380220, -7384942649010080, 6646448384109072, 12220888964329584, -9929472283517787, -17451799771031262, 12832205713993575, 21631432489303455, -14420954992868970, -23385332420868600, 14154280149473100, 22138745874816900, -12176310231149295, -18412956934908690, 9206478467454345, 13488561475572645, -6131164307078475, -8719878125622720, 3601688791018080, 4981058966301600, -1867897112363100, -2515943049305400, 855420636763836, 1123787895356412, -345780890878896, -443643407165376, 123234279768160, 154603005527328, -38650751381832, -47465835030320, 10638894058520, 12802736917880, -2560547383576, -3022285436352, 536211932256, 621324937376, -97082021465, -110524147514, 15071474661, 16871053725, -1984829850, -2186189400, 218618940, 237093780, -19757815, -21111090, 1426425, 1502501, -79079, -82160, 3160, 3240, -81, -82, 1, 1].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) (([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) 83 82 → (res = 1 ∨ res = (-1) ∨ res = 2 ∨ res = (-2) ∨ res = 5 ∨ res = (-5)) → (∃ wit : ℤ, ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg].foldr (fun a b => a + 2 * b) 0) = sgn + 167 * wit) → res = sgn := by
  intro A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg sgn res hsgn hres hvals hcong
  obtain ⟨wit, hwit⟩ := hcong
  have hd : (P111 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg]).natDegree ≤ 82 := by
    have hh := D111 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg]
    simpa using hh
  have heval : eval 2 (P111 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg]) = ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg].foldr (fun a b => a + 2 * b) 0) := E111 _
  have hG := G111 _ _ MM111 (le_trans natDegree_map_le hd)
  rw [heval] at hG
  have key : ((res : ℤ) : ZMod 167) = ((([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg].foldr (fun a b => a + 2 * b) 0) : ℤ) : ZMod 167) ^ 83 := by
    rw [hres, F111, F111]
    exact hG
  have hmod : ((res : ℤ) : ZMod 167) = ((sgn : ℤ) : ZMod 167) := by
    rw [key, hwit]
    push_cast
    rw [show (167 : ZMod 167) = 0 by decide]
    simp
    rcases hsgn with rfl | rfl <;> decide
  have hdvd : (167 : ℤ) ∣ res - sgn := by
    have hmeq := (ZMod.intCast_eq_intCast_iff res sgn 167).mp hmod
    have hd2 := (Int.modEq_iff_dvd).mp hmeq
    have hneg : sgn - res = - (res - sgn) := by ring
    rw [hneg] at hd2
    exact dvd_neg.mp hd2
  obtain ⟨w111, hk⟩ := hdvd
  rcases hvals with h | h | h | h | h | h <;> rcases hsgn with hs | hs <;> omega
