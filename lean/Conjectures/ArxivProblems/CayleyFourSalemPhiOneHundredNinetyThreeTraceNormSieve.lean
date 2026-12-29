import Mathlib

open Polynomial

noncomputable def P116 : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: l => C a + X * P116 l

def N116 : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => N116 l n

noncomputable def M116 : Polynomial ℤ := P116 [1, -48, -1176, 18424, 230300, -2118760, -18009460, 115775100, 752538150, -3679075400, -19499099620, 76223753060, 343006888770, -1108176102180, -4353548972850, 11899700525790, 41648951840265, -97997533741800, -310325523515700, 636983969321700, 1847253511032930, -3342649210440540, -8964377427999630, 14420954992868970, 36052387482172425, -51915437974328292, -121801604478231762, 157890968768078210, 349615716557887465, -409894288378212890, -860778005594247069, 916312070471295267, 1832624140942590534, -1777090076065542336, -3397378086595889760, 3009106305270645216, 5516694892996182896, -4472995859186094240, -7886597962249166160, 5864393356544251760, 9969468706125227992, -6808417652963570336, -11185257572725865552, 7023301266595310928, 11173433833219812840, -6455761770304780752, -9964327949818248552, 5300174441392685400, 7950261662089028100, -3894005712043605600, -5685248339583664176, 2563935525694593648, 3648677478873075576, -1514545368588823824, -2103535234151144200, 803167998494073240, 1090013712241956540, -382460951663844400, -507749884105448600, 163512674542432600, 212566476905162380, -62724534168736440, -79923196763389980, 21566576904406820, 26958221130508525, -6635869816740560, -8144022047817960, 1823288518168200, 2198671448379300, -446107250395800, -528955739755020, 96851050941060, 112992892764570, -18574174153080, -21335200040700, 3129162672636, 3540894603246, -459856441980, -512916800670, 58433559570, 64276915527, -6348337336, -6890268572, 581106988, 622614630, -43949268, -46504458, 2672670, 2794155, -125580, -129766, 4278, 4371, -94, -95, 1, 1]

noncomputable def H116 : Polynomial ℤ := P116 [-410508614063545790640124095, 19704413475050197950725956560, -467979820032442201329741468312, 7331683847174927820832616336888, -85230824723408535917179164914020, 784123587455358530438048317208984, -5946270538203135522488533072344692, 38226024888448728358854855465073020, -212632263441996051496130133517232730, 1039535510160869585092191763862026680, -4521979469199782695151034172983769828, 17676828834144605081044951767118372964, -62605435454262142995367537505368247870, 202263714544539231215802813478882031580, -599567439542741292532558339994835168690, 1638817668083492866255659462652549461086, -4148257222336341317709638014467400181943, 9760605229026685453434442386982118075160, -21419105919253004189481137463044023935540, 43965533202677219125777071634669312288740, -84633651415153646817120862880813826922782, 153146607322658979954790132831948829669796, -261045353390895988559301362857700259901710, 419942525020137025073658714162387374624490, -638662590134791725632855960821527569889975, 919674129794100084911312583582999700641564, -1255708907988098192859676797813623398459218, 1627770806651238398151432886054696998002690, -2005646172480990169150872660355055787394775, 2351447236701850543142402429381789543842150, -2625782747650399773175682719641236463593949, 2795188086208490081122500959618090428987107, -2838862900055497738640040022794746990826042, 2752836751568967504135796385740360718376768, -2550422284541837540596399618804894137107040, 2258945452022770393099668233798620521437664, -1913828785741513805264996656286243701903504, 1551753069520146328593240532123981379921760, -1204650409232745176144752577214615271072080, 895765688916656669440969865108303663104880, -638233053353117876976690955584749403159080, 435866475460665867203593823326170324108640, -285388763694483603526162703468535961780304, 179197595808164123144334720782569092280656, -107925824748098846893746967933805628358680, 62357143187790444871942692583976585273904, -34567546767144703135533519321136697323368, 18386992961247182518900808149540796448600, -9385027657303249410688898949511017013500, 4596748240311795629725174995678865476000, -2160471672946543945970871188026187209776, 974330362309225701124118378913770702448, -421585252922261120678680414573019105928, 174997652156410276508131492841630572272, -69674991136348536017140451273691698440, 26603178433878531933817263213591375768, -9738663533830534011479505569274574404, 3417074924151064565431405462903359440, -1148844155533547569415579948318059160, 369966761951481420659254559627849560, -114073084935040104701907550264066676, 33660910308700358764497309913986888, -9501063393584778684033309525469980, 2563779010967321232199464475126820, -660974276265012505007935552927955, 162701360311387693540414905336112, -38210167951916806866581302137576, 8554515213115703029831634806920, -1824124567502613132660506553180, 370112231087486722568798431080, -71378787424015299681891485964, 13069355443833787265698441092, -2268985320110031838829236710, 372983888237265507752751240, -57963712361196792246536700, 8501344479642196196158716, -1174527855740019677346450, 152536085161041516538500, -18578112936283645324830, 2116493878817124150930, -224877474623954231289, 22210120950513998152, -2031413501610111644, 171324030256274476, -13257216623514650, 935803526365740, -59847900197514, 3439534494110, -175885271445, 7904956020, -307415654, 10134582, -275373, 5922, -95, 1]

theorem F116 : ∀ l : List ℤ, ((l.map C).foldr (fun a b => a + X * b) 0) = P116 l := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [P116, ih]

theorem C116 : ∀ (l : List ℤ) (n : ℕ), (P116 l).coeff n = N116 l n := by
  intro l
  induction l with
  | nil => intro n; simp [P116, N116]
  | cons a l ih =>
    intro n
    cases n with
    | zero => simp [P116, N116]
    | succ n =>
      show (C a + X * P116 l).coeff (n + 1) = N116 l n
      rw [coeff_add, coeff_X_mul, ih, coeff_C]
      simp

theorem D116 : ∀ l : List ℤ, (P116 l).natDegree ≤ l.length - 1 := by
  intro l
  induction l with
  | nil => simp [P116]
  | cons a l ih =>
    cases l with
    | nil => simp [P116]
    | cons b l =>
      show (C a + X * P116 (b :: l)).natDegree ≤ l.length + 1
      refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · have hc0 : (C a).natDegree ≤ 0 := by simp
        omega
      · refine le_trans natDegree_mul_le ?_
        have hx : (X : Polynomial ℤ).natDegree ≤ 1 := natDegree_X_le
        simp only [List.length_cons] at ih
        omega

theorem E116 : ∀ l : List ℤ, eval 2 (P116 l) = l.foldr (fun a b => a + 2 * b) 0 := by
  intro l
  induction l with
  | nil => simp [P116]
  | cons a l ih => simp [P116, ih]

theorem HC116_0 : M116.coeff 0 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 0 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_1 : M116.coeff 1 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 1 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_2 : M116.coeff 2 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 2 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_3 : M116.coeff 3 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 3 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_4 : M116.coeff 4 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 4 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_5 : M116.coeff 5 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 5 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_6 : M116.coeff 6 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 6 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_7 : M116.coeff 7 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 7 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_8 : M116.coeff 8 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 8 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_9 : M116.coeff 9 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 9 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_10 : M116.coeff 10 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 10 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_11 : M116.coeff 11 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 11 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_12 : M116.coeff 12 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 12 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_13 : M116.coeff 13 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 13 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_14 : M116.coeff 14 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 14 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_15 : M116.coeff 15 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 15 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_16 : M116.coeff 16 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 16 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_17 : M116.coeff 17 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 17 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_18 : M116.coeff 18 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 18 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_19 : M116.coeff 19 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 19 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_20 : M116.coeff 20 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 20 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_21 : M116.coeff 21 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 21 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_22 : M116.coeff 22 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 22 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_23 : M116.coeff 23 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 23 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_24 : M116.coeff 24 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 24 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_25 : M116.coeff 25 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 25 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_26 : M116.coeff 26 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 26 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_27 : M116.coeff 27 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 27 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_28 : M116.coeff 28 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 28 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_29 : M116.coeff 29 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 29 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_30 : M116.coeff 30 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 30 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_31 : M116.coeff 31 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 31 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_32 : M116.coeff 32 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 32 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_33 : M116.coeff 33 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 33 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_34 : M116.coeff 34 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 34 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_35 : M116.coeff 35 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 35 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_36 : M116.coeff 36 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 36 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_37 : M116.coeff 37 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 37 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_38 : M116.coeff 38 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 38 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_39 : M116.coeff 39 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 39 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_40 : M116.coeff 40 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 40 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_41 : M116.coeff 41 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 41 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_42 : M116.coeff 42 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 42 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_43 : M116.coeff 43 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 43 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_44 : M116.coeff 44 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 44 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_45 : M116.coeff 45 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 45 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_46 : M116.coeff 46 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 46 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_47 : M116.coeff 47 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 47 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_48 : M116.coeff 48 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 48 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_49 : M116.coeff 49 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 49 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_50 : M116.coeff 50 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 50 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_51 : M116.coeff 51 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 51 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_52 : M116.coeff 52 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 52 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_53 : M116.coeff 53 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 53 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_54 : M116.coeff 54 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 54 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_55 : M116.coeff 55 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 55 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_56 : M116.coeff 56 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 56 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_57 : M116.coeff 57 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 57 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_58 : M116.coeff 58 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 58 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_59 : M116.coeff 59 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 59 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_60 : M116.coeff 60 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 60 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_61 : M116.coeff 61 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 61 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_62 : M116.coeff 62 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 62 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_63 : M116.coeff 63 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 63 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_64 : M116.coeff 64 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 64 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_65 : M116.coeff 65 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 65 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_66 : M116.coeff 66 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 66 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_67 : M116.coeff 67 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 67 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_68 : M116.coeff 68 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 68 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_69 : M116.coeff 69 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 69 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_70 : M116.coeff 70 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 70 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_71 : M116.coeff 71 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 71 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_72 : M116.coeff 72 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 72 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_73 : M116.coeff 73 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 73 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_74 : M116.coeff 74 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 74 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_75 : M116.coeff 75 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 75 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_76 : M116.coeff 76 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 76 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_77 : M116.coeff 77 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 77 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_78 : M116.coeff 78 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 78 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_79 : M116.coeff 79 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 79 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_80 : M116.coeff 80 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 80 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_81 : M116.coeff 81 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 81 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_82 : M116.coeff 82 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 82 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_83 : M116.coeff 83 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 83 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_84 : M116.coeff 84 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 84 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_85 : M116.coeff 85 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 85 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_86 : M116.coeff 86 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 86 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_87 : M116.coeff 87 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 87 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_88 : M116.coeff 88 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 88 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_89 : M116.coeff 89 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 89 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_90 : M116.coeff 90 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 90 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_91 : M116.coeff 91 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 91 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_92 : M116.coeff 92 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 92 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_93 : M116.coeff 93 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 93 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_94 : M116.coeff 94 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 94 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_95 : M116.coeff 95 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 95 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HC116_96 : M116.coeff 96 = ((X - C (2 : ℤ)) ^ 96 + C 193 * H116).coeff 96 := by
  simp only [M116, H116, C116, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N116, Nat.choose_eq_factorial_div_factorial]

theorem HD1_116 : M116.natDegree ≤ 96 := by
  have hh := D116 [1, -48, -1176, 18424, 230300, -2118760, -18009460, 115775100, 752538150, -3679075400, -19499099620, 76223753060, 343006888770, -1108176102180, -4353548972850, 11899700525790, 41648951840265, -97997533741800, -310325523515700, 636983969321700, 1847253511032930, -3342649210440540, -8964377427999630, 14420954992868970, 36052387482172425, -51915437974328292, -121801604478231762, 157890968768078210, 349615716557887465, -409894288378212890, -860778005594247069, 916312070471295267, 1832624140942590534, -1777090076065542336, -3397378086595889760, 3009106305270645216, 5516694892996182896, -4472995859186094240, -7886597962249166160, 5864393356544251760, 9969468706125227992, -6808417652963570336, -11185257572725865552, 7023301266595310928, 11173433833219812840, -6455761770304780752, -9964327949818248552, 5300174441392685400, 7950261662089028100, -3894005712043605600, -5685248339583664176, 2563935525694593648, 3648677478873075576, -1514545368588823824, -2103535234151144200, 803167998494073240, 1090013712241956540, -382460951663844400, -507749884105448600, 163512674542432600, 212566476905162380, -62724534168736440, -79923196763389980, 21566576904406820, 26958221130508525, -6635869816740560, -8144022047817960, 1823288518168200, 2198671448379300, -446107250395800, -528955739755020, 96851050941060, 112992892764570, -18574174153080, -21335200040700, 3129162672636, 3540894603246, -459856441980, -512916800670, 58433559570, 64276915527, -6348337336, -6890268572, 581106988, 622614630, -43949268, -46504458, 2672670, 2794155, -125580, -129766, 4278, 4371, -94, -95, 1, 1]
  simpa [M116] using hh

theorem HDH116 : H116.natDegree ≤ 95 := by
  have hh := D116 [-410508614063545790640124095, 19704413475050197950725956560, -467979820032442201329741468312, 7331683847174927820832616336888, -85230824723408535917179164914020, 784123587455358530438048317208984, -5946270538203135522488533072344692, 38226024888448728358854855465073020, -212632263441996051496130133517232730, 1039535510160869585092191763862026680, -4521979469199782695151034172983769828, 17676828834144605081044951767118372964, -62605435454262142995367537505368247870, 202263714544539231215802813478882031580, -599567439542741292532558339994835168690, 1638817668083492866255659462652549461086, -4148257222336341317709638014467400181943, 9760605229026685453434442386982118075160, -21419105919253004189481137463044023935540, 43965533202677219125777071634669312288740, -84633651415153646817120862880813826922782, 153146607322658979954790132831948829669796, -261045353390895988559301362857700259901710, 419942525020137025073658714162387374624490, -638662590134791725632855960821527569889975, 919674129794100084911312583582999700641564, -1255708907988098192859676797813623398459218, 1627770806651238398151432886054696998002690, -2005646172480990169150872660355055787394775, 2351447236701850543142402429381789543842150, -2625782747650399773175682719641236463593949, 2795188086208490081122500959618090428987107, -2838862900055497738640040022794746990826042, 2752836751568967504135796385740360718376768, -2550422284541837540596399618804894137107040, 2258945452022770393099668233798620521437664, -1913828785741513805264996656286243701903504, 1551753069520146328593240532123981379921760, -1204650409232745176144752577214615271072080, 895765688916656669440969865108303663104880, -638233053353117876976690955584749403159080, 435866475460665867203593823326170324108640, -285388763694483603526162703468535961780304, 179197595808164123144334720782569092280656, -107925824748098846893746967933805628358680, 62357143187790444871942692583976585273904, -34567546767144703135533519321136697323368, 18386992961247182518900808149540796448600, -9385027657303249410688898949511017013500, 4596748240311795629725174995678865476000, -2160471672946543945970871188026187209776, 974330362309225701124118378913770702448, -421585252922261120678680414573019105928, 174997652156410276508131492841630572272, -69674991136348536017140451273691698440, 26603178433878531933817263213591375768, -9738663533830534011479505569274574404, 3417074924151064565431405462903359440, -1148844155533547569415579948318059160, 369966761951481420659254559627849560, -114073084935040104701907550264066676, 33660910308700358764497309913986888, -9501063393584778684033309525469980, 2563779010967321232199464475126820, -660974276265012505007935552927955, 162701360311387693540414905336112, -38210167951916806866581302137576, 8554515213115703029831634806920, -1824124567502613132660506553180, 370112231087486722568798431080, -71378787424015299681891485964, 13069355443833787265698441092, -2268985320110031838829236710, 372983888237265507752751240, -57963712361196792246536700, 8501344479642196196158716, -1174527855740019677346450, 152536085161041516538500, -18578112936283645324830, 2116493878817124150930, -224877474623954231289, 22210120950513998152, -2031413501610111644, 171324030256274476, -13257216623514650, 935803526365740, -59847900197514, 3439534494110, -175885271445, 7904956020, -307415654, 10134582, -275373, 5922, -95, 1]
  simpa [H116] using hh

theorem HD2_116 : ((X - C (2 : ℤ)) ^ 96 + C (193 : ℤ) * H116).natDegree ≤ 96 := by
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans natDegree_pow_le ?_
    have hx : (X - C (2 : ℤ)).natDegree ≤ 1 := natDegree_X_sub_C_le 2
    omega
  · refine le_trans (natDegree_C_mul_le (193 : ℤ) _) ?_
    have hh := HDH116
    omega

theorem HDG116 : ∀ n : ℕ, ¬ n < 97 → M116.coeff n = ((X - C (2 : ℤ)) ^ 96 + C (193 : ℤ) * H116).coeff n := by
  intro n hn
  have h1 := HD1_116
  have h2 := HD2_116
  rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem HM116 : M116 = (X - C (2 : ℤ)) ^ 96 + C 193 * H116 := by
  ext n
  by_cases hn : n < 97
  ·
    by_cases h0_97 : n < 48
    ·
      by_cases h0_48 : n < 24
      ·
        by_cases h0_24 : n < 12
        ·
          by_cases h0_12 : n < 6
          ·
            by_cases h0_6 : n < 3
            ·
              by_cases h0_3 : n < 1
              ·
                have hnk : n = 0 := by omega
                subst hnk
                exact HC116_0
              ·
                by_cases h1_3 : n < 2
                ·
                  have hnk : n = 1 := by omega
                  subst hnk
                  exact HC116_1
                ·
                  have hnk : n = 2 := by omega
                  subst hnk
                  exact HC116_2
            ·
              by_cases h3_6 : n < 4
              ·
                have hnk : n = 3 := by omega
                subst hnk
                exact HC116_3
              ·
                by_cases h4_6 : n < 5
                ·
                  have hnk : n = 4 := by omega
                  subst hnk
                  exact HC116_4
                ·
                  have hnk : n = 5 := by omega
                  subst hnk
                  exact HC116_5
          ·
            by_cases h6_12 : n < 9
            ·
              by_cases h6_9 : n < 7
              ·
                have hnk : n = 6 := by omega
                subst hnk
                exact HC116_6
              ·
                by_cases h7_9 : n < 8
                ·
                  have hnk : n = 7 := by omega
                  subst hnk
                  exact HC116_7
                ·
                  have hnk : n = 8 := by omega
                  subst hnk
                  exact HC116_8
            ·
              by_cases h9_12 : n < 10
              ·
                have hnk : n = 9 := by omega
                subst hnk
                exact HC116_9
              ·
                by_cases h10_12 : n < 11
                ·
                  have hnk : n = 10 := by omega
                  subst hnk
                  exact HC116_10
                ·
                  have hnk : n = 11 := by omega
                  subst hnk
                  exact HC116_11
        ·
          by_cases h12_24 : n < 18
          ·
            by_cases h12_18 : n < 15
            ·
              by_cases h12_15 : n < 13
              ·
                have hnk : n = 12 := by omega
                subst hnk
                exact HC116_12
              ·
                by_cases h13_15 : n < 14
                ·
                  have hnk : n = 13 := by omega
                  subst hnk
                  exact HC116_13
                ·
                  have hnk : n = 14 := by omega
                  subst hnk
                  exact HC116_14
            ·
              by_cases h15_18 : n < 16
              ·
                have hnk : n = 15 := by omega
                subst hnk
                exact HC116_15
              ·
                by_cases h16_18 : n < 17
                ·
                  have hnk : n = 16 := by omega
                  subst hnk
                  exact HC116_16
                ·
                  have hnk : n = 17 := by omega
                  subst hnk
                  exact HC116_17
          ·
            by_cases h18_24 : n < 21
            ·
              by_cases h18_21 : n < 19
              ·
                have hnk : n = 18 := by omega
                subst hnk
                exact HC116_18
              ·
                by_cases h19_21 : n < 20
                ·
                  have hnk : n = 19 := by omega
                  subst hnk
                  exact HC116_19
                ·
                  have hnk : n = 20 := by omega
                  subst hnk
                  exact HC116_20
            ·
              by_cases h21_24 : n < 22
              ·
                have hnk : n = 21 := by omega
                subst hnk
                exact HC116_21
              ·
                by_cases h22_24 : n < 23
                ·
                  have hnk : n = 22 := by omega
                  subst hnk
                  exact HC116_22
                ·
                  have hnk : n = 23 := by omega
                  subst hnk
                  exact HC116_23
      ·
        by_cases h24_48 : n < 36
        ·
          by_cases h24_36 : n < 30
          ·
            by_cases h24_30 : n < 27
            ·
              by_cases h24_27 : n < 25
              ·
                have hnk : n = 24 := by omega
                subst hnk
                exact HC116_24
              ·
                by_cases h25_27 : n < 26
                ·
                  have hnk : n = 25 := by omega
                  subst hnk
                  exact HC116_25
                ·
                  have hnk : n = 26 := by omega
                  subst hnk
                  exact HC116_26
            ·
              by_cases h27_30 : n < 28
              ·
                have hnk : n = 27 := by omega
                subst hnk
                exact HC116_27
              ·
                by_cases h28_30 : n < 29
                ·
                  have hnk : n = 28 := by omega
                  subst hnk
                  exact HC116_28
                ·
                  have hnk : n = 29 := by omega
                  subst hnk
                  exact HC116_29
          ·
            by_cases h30_36 : n < 33
            ·
              by_cases h30_33 : n < 31
              ·
                have hnk : n = 30 := by omega
                subst hnk
                exact HC116_30
              ·
                by_cases h31_33 : n < 32
                ·
                  have hnk : n = 31 := by omega
                  subst hnk
                  exact HC116_31
                ·
                  have hnk : n = 32 := by omega
                  subst hnk
                  exact HC116_32
            ·
              by_cases h33_36 : n < 34
              ·
                have hnk : n = 33 := by omega
                subst hnk
                exact HC116_33
              ·
                by_cases h34_36 : n < 35
                ·
                  have hnk : n = 34 := by omega
                  subst hnk
                  exact HC116_34
                ·
                  have hnk : n = 35 := by omega
                  subst hnk
                  exact HC116_35
        ·
          by_cases h36_48 : n < 42
          ·
            by_cases h36_42 : n < 39
            ·
              by_cases h36_39 : n < 37
              ·
                have hnk : n = 36 := by omega
                subst hnk
                exact HC116_36
              ·
                by_cases h37_39 : n < 38
                ·
                  have hnk : n = 37 := by omega
                  subst hnk
                  exact HC116_37
                ·
                  have hnk : n = 38 := by omega
                  subst hnk
                  exact HC116_38
            ·
              by_cases h39_42 : n < 40
              ·
                have hnk : n = 39 := by omega
                subst hnk
                exact HC116_39
              ·
                by_cases h40_42 : n < 41
                ·
                  have hnk : n = 40 := by omega
                  subst hnk
                  exact HC116_40
                ·
                  have hnk : n = 41 := by omega
                  subst hnk
                  exact HC116_41
          ·
            by_cases h42_48 : n < 45
            ·
              by_cases h42_45 : n < 43
              ·
                have hnk : n = 42 := by omega
                subst hnk
                exact HC116_42
              ·
                by_cases h43_45 : n < 44
                ·
                  have hnk : n = 43 := by omega
                  subst hnk
                  exact HC116_43
                ·
                  have hnk : n = 44 := by omega
                  subst hnk
                  exact HC116_44
            ·
              by_cases h45_48 : n < 46
              ·
                have hnk : n = 45 := by omega
                subst hnk
                exact HC116_45
              ·
                by_cases h46_48 : n < 47
                ·
                  have hnk : n = 46 := by omega
                  subst hnk
                  exact HC116_46
                ·
                  have hnk : n = 47 := by omega
                  subst hnk
                  exact HC116_47
    ·
      by_cases h48_97 : n < 72
      ·
        by_cases h48_72 : n < 60
        ·
          by_cases h48_60 : n < 54
          ·
            by_cases h48_54 : n < 51
            ·
              by_cases h48_51 : n < 49
              ·
                have hnk : n = 48 := by omega
                subst hnk
                exact HC116_48
              ·
                by_cases h49_51 : n < 50
                ·
                  have hnk : n = 49 := by omega
                  subst hnk
                  exact HC116_49
                ·
                  have hnk : n = 50 := by omega
                  subst hnk
                  exact HC116_50
            ·
              by_cases h51_54 : n < 52
              ·
                have hnk : n = 51 := by omega
                subst hnk
                exact HC116_51
              ·
                by_cases h52_54 : n < 53
                ·
                  have hnk : n = 52 := by omega
                  subst hnk
                  exact HC116_52
                ·
                  have hnk : n = 53 := by omega
                  subst hnk
                  exact HC116_53
          ·
            by_cases h54_60 : n < 57
            ·
              by_cases h54_57 : n < 55
              ·
                have hnk : n = 54 := by omega
                subst hnk
                exact HC116_54
              ·
                by_cases h55_57 : n < 56
                ·
                  have hnk : n = 55 := by omega
                  subst hnk
                  exact HC116_55
                ·
                  have hnk : n = 56 := by omega
                  subst hnk
                  exact HC116_56
            ·
              by_cases h57_60 : n < 58
              ·
                have hnk : n = 57 := by omega
                subst hnk
                exact HC116_57
              ·
                by_cases h58_60 : n < 59
                ·
                  have hnk : n = 58 := by omega
                  subst hnk
                  exact HC116_58
                ·
                  have hnk : n = 59 := by omega
                  subst hnk
                  exact HC116_59
        ·
          by_cases h60_72 : n < 66
          ·
            by_cases h60_66 : n < 63
            ·
              by_cases h60_63 : n < 61
              ·
                have hnk : n = 60 := by omega
                subst hnk
                exact HC116_60
              ·
                by_cases h61_63 : n < 62
                ·
                  have hnk : n = 61 := by omega
                  subst hnk
                  exact HC116_61
                ·
                  have hnk : n = 62 := by omega
                  subst hnk
                  exact HC116_62
            ·
              by_cases h63_66 : n < 64
              ·
                have hnk : n = 63 := by omega
                subst hnk
                exact HC116_63
              ·
                by_cases h64_66 : n < 65
                ·
                  have hnk : n = 64 := by omega
                  subst hnk
                  exact HC116_64
                ·
                  have hnk : n = 65 := by omega
                  subst hnk
                  exact HC116_65
          ·
            by_cases h66_72 : n < 69
            ·
              by_cases h66_69 : n < 67
              ·
                have hnk : n = 66 := by omega
                subst hnk
                exact HC116_66
              ·
                by_cases h67_69 : n < 68
                ·
                  have hnk : n = 67 := by omega
                  subst hnk
                  exact HC116_67
                ·
                  have hnk : n = 68 := by omega
                  subst hnk
                  exact HC116_68
            ·
              by_cases h69_72 : n < 70
              ·
                have hnk : n = 69 := by omega
                subst hnk
                exact HC116_69
              ·
                by_cases h70_72 : n < 71
                ·
                  have hnk : n = 70 := by omega
                  subst hnk
                  exact HC116_70
                ·
                  have hnk : n = 71 := by omega
                  subst hnk
                  exact HC116_71
      ·
        by_cases h72_97 : n < 84
        ·
          by_cases h72_84 : n < 78
          ·
            by_cases h72_78 : n < 75
            ·
              by_cases h72_75 : n < 73
              ·
                have hnk : n = 72 := by omega
                subst hnk
                exact HC116_72
              ·
                by_cases h73_75 : n < 74
                ·
                  have hnk : n = 73 := by omega
                  subst hnk
                  exact HC116_73
                ·
                  have hnk : n = 74 := by omega
                  subst hnk
                  exact HC116_74
            ·
              by_cases h75_78 : n < 76
              ·
                have hnk : n = 75 := by omega
                subst hnk
                exact HC116_75
              ·
                by_cases h76_78 : n < 77
                ·
                  have hnk : n = 76 := by omega
                  subst hnk
                  exact HC116_76
                ·
                  have hnk : n = 77 := by omega
                  subst hnk
                  exact HC116_77
          ·
            by_cases h78_84 : n < 81
            ·
              by_cases h78_81 : n < 79
              ·
                have hnk : n = 78 := by omega
                subst hnk
                exact HC116_78
              ·
                by_cases h79_81 : n < 80
                ·
                  have hnk : n = 79 := by omega
                  subst hnk
                  exact HC116_79
                ·
                  have hnk : n = 80 := by omega
                  subst hnk
                  exact HC116_80
            ·
              by_cases h81_84 : n < 82
              ·
                have hnk : n = 81 := by omega
                subst hnk
                exact HC116_81
              ·
                by_cases h82_84 : n < 83
                ·
                  have hnk : n = 82 := by omega
                  subst hnk
                  exact HC116_82
                ·
                  have hnk : n = 83 := by omega
                  subst hnk
                  exact HC116_83
        ·
          by_cases h84_97 : n < 90
          ·
            by_cases h84_90 : n < 87
            ·
              by_cases h84_87 : n < 85
              ·
                have hnk : n = 84 := by omega
                subst hnk
                exact HC116_84
              ·
                by_cases h85_87 : n < 86
                ·
                  have hnk : n = 85 := by omega
                  subst hnk
                  exact HC116_85
                ·
                  have hnk : n = 86 := by omega
                  subst hnk
                  exact HC116_86
            ·
              by_cases h87_90 : n < 88
              ·
                have hnk : n = 87 := by omega
                subst hnk
                exact HC116_87
              ·
                by_cases h88_90 : n < 89
                ·
                  have hnk : n = 88 := by omega
                  subst hnk
                  exact HC116_88
                ·
                  have hnk : n = 89 := by omega
                  subst hnk
                  exact HC116_89
          ·
            by_cases h90_97 : n < 93
            ·
              by_cases h90_93 : n < 91
              ·
                have hnk : n = 90 := by omega
                subst hnk
                exact HC116_90
              ·
                by_cases h91_93 : n < 92
                ·
                  have hnk : n = 91 := by omega
                  subst hnk
                  exact HC116_91
                ·
                  have hnk : n = 92 := by omega
                  subst hnk
                  exact HC116_92
            ·
              by_cases h93_97 : n < 95
              ·
                by_cases h93_95 : n < 94
                ·
                  have hnk : n = 93 := by omega
                  subst hnk
                  exact HC116_93
                ·
                  have hnk : n = 94 := by omega
                  subst hnk
                  exact HC116_94
              ·
                by_cases h95_97 : n < 96
                ·
                  have hnk : n = 95 := by omega
                  subst hnk
                  exact HC116_95
                ·
                  have hnk : n = 96 := by omega
                  subst hnk
                  exact HC116_96
  · exact HDG116 n hn

theorem MM116 : Polynomial.map (Int.castRingHom (ZMod 193)) M116 = (X - C (2 : ZMod 193)) ^ 96 := by
  rw [HM116]
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, show Int.castRingHom (ZMod 193) 193 = 0 by decide, show Int.castRingHom (ZMod 193) 2 = 2 by decide]
  have h193p : (193 : Polynomial (ZMod 193)) = 0 := by
    rw [← Polynomial.C_ofNat, show (193 : ZMod 193) = 0 by decide]
    exact Polynomial.C_0
  have h2p : (2 : Polynomial (ZMod 193)) = C 2 := by first | rfl | simp [Polynomial.C_ofNat]
  rw [h193p, h2p]
  simp

theorem G116 : ∀ (u v : Polynomial ℤ), Polynomial.map (Int.castRingHom (ZMod 193)) u = (X - C (2 : ZMod 193)) ^ 96 → (Polynomial.map (Int.castRingHom (ZMod 193)) v).natDegree ≤ 95 → ((Polynomial.resultant u v 96 95 : ℤ) : ZMod 193) = ((eval 2 v : ℤ) : ZMod 193) ^ 96 := by
  intro u v hm hd
  have h1 := Polynomial.resultant_map_map u v 96 95 (Int.castRingHom (ZMod 193))
  rw [hm, Polynomial.resultant_X_sub_C_pow_left _ _ _ _ hd] at h1
  change Int.castRingHom (ZMod 193) (Polynomial.resultant u v 96 95) = ((eval 2 v : ℤ) : ZMod 193) ^ 96
  rw [← h1]
  congr 1
  have h2 : (2 : ZMod 193) = ((2 : ℤ) : ZMod 193) := by decide
  rw [h2, Polynomial.eval_intCast_map]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiOneHundredNinetyThreeTraceNormSieve : ∀ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg bh bi bj bk bl bm bn bo bp bq br bs bt sgn res : ℤ, (sgn = 1 ∨ sgn = (-1)) → res = Polynomial.resultant (([1, -48, -1176, 18424, 230300, -2118760, -18009460, 115775100, 752538150, -3679075400, -19499099620, 76223753060, 343006888770, -1108176102180, -4353548972850, 11899700525790, 41648951840265, -97997533741800, -310325523515700, 636983969321700, 1847253511032930, -3342649210440540, -8964377427999630, 14420954992868970, 36052387482172425, -51915437974328292, -121801604478231762, 157890968768078210, 349615716557887465, -409894288378212890, -860778005594247069, 916312070471295267, 1832624140942590534, -1777090076065542336, -3397378086595889760, 3009106305270645216, 5516694892996182896, -4472995859186094240, -7886597962249166160, 5864393356544251760, 9969468706125227992, -6808417652963570336, -11185257572725865552, 7023301266595310928, 11173433833219812840, -6455761770304780752, -9964327949818248552, 5300174441392685400, 7950261662089028100, -3894005712043605600, -5685248339583664176, 2563935525694593648, 3648677478873075576, -1514545368588823824, -2103535234151144200, 803167998494073240, 1090013712241956540, -382460951663844400, -507749884105448600, 163512674542432600, 212566476905162380, -62724534168736440, -79923196763389980, 21566576904406820, 26958221130508525, -6635869816740560, -8144022047817960, 1823288518168200, 2198671448379300, -446107250395800, -528955739755020, 96851050941060, 112992892764570, -18574174153080, -21335200040700, 3129162672636, 3540894603246, -459856441980, -512916800670, 58433559570, 64276915527, -6348337336, -6890268572, 581106988, 622614630, -43949268, -46504458, 2672670, 2794155, -125580, -129766, 4278, 4371, -94, -95, 1, 1].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) (([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) 96 95 → (res = 1 ∨ res = (-1) ∨ res = 2 ∨ res = (-2) ∨ res = 5 ∨ res = (-5)) → (∃ wit : ℤ, ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt].foldr (fun a b => a + 2 * b) 0) = sgn + 193 * wit) → res = 1 := by
  intro A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg bh bi bj bk bl bm bn bo bp bq br bs bt sgn res hsgn hres hvals hcong
  obtain ⟨wit, hwit⟩ := hcong
  have hd : (P116 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt]).natDegree ≤ 95 := by
    have hh := D116 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt]
    simpa using hh
  have heval : eval 2 (P116 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt]) = ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt].foldr (fun a b => a + 2 * b) 0) := E116 _
  have hG := G116 _ _ MM116 (le_trans natDegree_map_le hd)
  rw [heval] at hG
  have key : ((res : ℤ) : ZMod 193) = ((([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt].foldr (fun a b => a + 2 * b) 0) : ℤ) : ZMod 193) ^ 96 := by
    rw [hres, F116, F116]
    exact hG
  have hmod : ((res : ℤ) : ZMod 193) = ((1 : ℤ) : ZMod 193) := by
    rw [key, hwit]
    push_cast
    rw [show (193 : ZMod 193) = 0 by decide]
    simp
    rcases hsgn with rfl | rfl <;> decide
  have hdvd : (193 : ℤ) ∣ res - 1 := by
    have hmeq := (ZMod.intCast_eq_intCast_iff res 1 193).mp hmod
    have hd2 := (Int.modEq_iff_dvd).mp hmeq
    have hneg : 1 - res = - (res - 1) := by ring
    rw [hneg] at hd2
    exact dvd_neg.mp hd2
  obtain ⟨w116, hk⟩ := hdvd
  rcases hvals with h | h | h | h | h | h <;> omega
