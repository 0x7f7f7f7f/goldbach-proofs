import Mathlib

open Polynomial

noncomputable def P119 : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: l => C a + X * P119 l

def N119 : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => N119 l n

noncomputable def M119 : Polynomial ℤ := P119 [1, 53, -1378, -24804, 316251, 3478761, -28989675, -231917400, 1420494075, 8996462475, -43183019880, -227692286640, 891794789340, 4047376351620, -13298522298180, -53194089192720, 149608375854525, 536830054536825, -1312251244423350, -4282083008118300, 9206478467454345, 27619435402363035, -52728013040874885, -146721427591999680, 250649105469666120, 651687674221131912, -1002596421878664480, -2450791253481179840, 3413602103063071920, 7886597962249166160, -9989690752182277136, -21912870037044995008, 25336755980333275478, 52976853413424121454, -56093138908331422716, -112186277816662845432, 109069992321755544170, 209296471752557936110, -187265264199657100730, -345720487753213109040, 285219402396400814958, 507829667681396572974, -386917842042968817504, -665858611887899825472, 469127658375565786128, 781879430625942976880, -509921367799528028400, -824553701122641067200, 498167861094928978100, 782835210292031251300, -438387717763537500728, -670475333050116177584, 348131422929868015284, 518912875687916475612, -249846940146033858628, -363413731121503794368, 162238272822099908200, 230549124536668290600, -95399637739311016800, -132589327027517006400, 50825908693881519120, 69156564288396165360, -24539426037817994160, -32719234717090658880, 10735998891545372445, 14039383165867025505, -4254358535111219850, -5460818418202461300, 1525816910968334775, 1923856105133987325, -494705855605882455, -613156553427009240, 144773075114710515, 176504160071359395, -38163061637050680, -45795673964460816, 9038619861406740, 10682005290753420, -1917283000904460, -2232785266876080, 362827605867363, 416579843773639, -60962903966874, -69042324974532, 9041256841903, 10104934117421, -1174992339235, -1296543270880, 132601016340, 144520208820, -12846240784, -13834413152, 1052618392, 1120529256, -71523144, -75287520, 3921225, 4082925, -166650, -171700, 5151, 5253, -103, -104, 1, 1]

noncomputable def H119 : Polynomial ℤ := P119 [192250327996698297857319917403, -10093142219826660637509295663657, 262421697715493176575241687255082, -4504905810782632864541648964545804, 57437549087478569022906024297959001, -580119245783533547131350845409354285, 4834327048196112892761257045077952375, -34185598412243941170240317675910448200, 209386790274994139667721945764951495225, -1128362147593023974876057152177715252375, 5416138308446515079405074330453033211400, -23387869968291769661067366426958242641040, 91602490709142764505847185172253117010740, -327655062921164503809376470039178772584980, 1076580921026683369659379830128730252779220, -3265628793780939554633452151390925050840240, 9184580982508892497406584175786976705488175, -24041991395390924478505470342496803482723325, 58769312299844482058568927503881075179990350, -134550793949643945765670965601025415576410100, 289284206991734483396192576042204643489281715, -585456133197557883063723070561385433764797415, 1117688981558974140394380407435372191732795065, -2016699684117279427233338561243230867975279680, 3445195293700352354856953375457186066124436120, -5581216375794570814868264468235628445012193192, 8586486731991647407489637643439428376941835680, -12561712070876669355401506922828100707412660800, 17496670384435360887880670356796283128181920400, -23228338268991772213220889956377589633912841360, 29422561807389578136746460611411613536289599056, -35591808637971263875096524933320333967321003328, 41153028737654273855580356954151636149714910098, -45517743906799424112990394812541404287103866086, 48195258254258213766695712154455604539286446444, -48883761943604759677648508043177729445680987432, 47525879667393516353269382819756125849967626670, -44314671581758819302372802898028414747648793190, 39649969309994733060017771014025423721580499170, -34058306971405732243861418693935495558276289040, 28098103251409729101185670422496783835577938458, -22272886723678443799720348502159409108733721766, 16969818456135957180739313144502406939987597536, -12431378636471689562634613121983366037932412352, 8758471312059599464583477426851916981270563248, -5936297222618172970439912472987103083132650800, 3871498188664025850286899438904632445521294000, -2429982905650824735818373057503134915800897600, 1468114672164039944556933722241477344963042300, -853903431768880375915767568057105587428208500, 478185921790573010512829838111979128959796760, -257845349985112897825545505240652645650258064, 133881239415347081563264012336492719856864764, -66940619707673540781632002883987653042885068, 32230668748139112228193186573771832946574292, -14943310055955406578525934228266396602810432, 6671120560694377936841934923333212769111800, -2867411469070390516712760078991707049005000, 1186515090649816765536314515444844296140000, -472594993733401593052600657843605264657600, 181161414264470610670163585506715351452080, -66821833130337520329158282966340138801840, 23710973046248797536152939117088436349040, -8091840007846811857576197789371750642880, 2655135002574735140767189899637605679695, -837388731581262621318800383740386826885, 253754161085231097369333449618299038450, -73853823002418005950807902191408759100, 20635627015381501662725737377011270925, -5532740576587793924053090333611947025, 1422704719694004151899366085785929235, -350666656262606657161778301817700040, 82796293839782127385419876818068065, -18714230799402809613521115478640655, 4046320172843850727247808752138520, -836239502387729150552300886355632, 165047270208104437609006753885980, -31080330104123562867679064943420, 5578520787919613848044960374460, -953291527049554277306942601360, 154909873145552570062378172721, -23905844621227246226739805251, 3498416286033255545376556866, -484720328787740593413040812, 63475281150775553899326773, -7841064142154574062523649, 911751644436578379363215, -99559087610897495403680, 10182179414750880211740, -972455337363103160580, 86440474432275836496, -7124214925807603232, 542059831311448072, -37885902182775304, 2418249075496296, -140003894220960, 7291869490675, -338282585025, 13807452450, -488143100, 14644293, -362457, 7107, -104, 1]

theorem F119 : ∀ l : List ℤ, ((l.map C).foldr (fun a b => a + X * b) 0) = P119 l := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [P119, ih]

theorem C119 : ∀ (l : List ℤ) (n : ℕ), (P119 l).coeff n = N119 l n := by
  intro l
  induction l with
  | nil => intro n; simp [P119, N119]
  | cons a l ih =>
    intro n
    cases n with
    | zero => simp [P119, N119]
    | succ n =>
      show (C a + X * P119 l).coeff (n + 1) = N119 l n
      rw [coeff_add, coeff_X_mul, ih, coeff_C]
      simp

theorem D119 : ∀ l : List ℤ, (P119 l).natDegree ≤ l.length - 1 := by
  intro l
  induction l with
  | nil => simp [P119]
  | cons a l ih =>
    cases l with
    | nil => simp [P119]
    | cons b l =>
      show (C a + X * P119 (b :: l)).natDegree ≤ l.length + 1
      refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · have hc0 : (C a).natDegree ≤ 0 := by simp
        omega
      · refine le_trans natDegree_mul_le ?_
        have hx : (X : Polynomial ℤ).natDegree ≤ 1 := natDegree_X_le
        simp only [List.length_cons] at ih
        omega

theorem E119 : ∀ l : List ℤ, eval 2 (P119 l) = l.foldr (fun a b => a + 2 * b) 0 := by
  intro l
  induction l with
  | nil => simp [P119]
  | cons a l ih => simp [P119, ih]

theorem HC119_0 : M119.coeff 0 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 0 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_1 : M119.coeff 1 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 1 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_2 : M119.coeff 2 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 2 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_3 : M119.coeff 3 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 3 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_4 : M119.coeff 4 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 4 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_5 : M119.coeff 5 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 5 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_6 : M119.coeff 6 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 6 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_7 : M119.coeff 7 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 7 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_8 : M119.coeff 8 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 8 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_9 : M119.coeff 9 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 9 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_10 : M119.coeff 10 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 10 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_11 : M119.coeff 11 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 11 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_12 : M119.coeff 12 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 12 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_13 : M119.coeff 13 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 13 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_14 : M119.coeff 14 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 14 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_15 : M119.coeff 15 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 15 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_16 : M119.coeff 16 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 16 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_17 : M119.coeff 17 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 17 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_18 : M119.coeff 18 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 18 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_19 : M119.coeff 19 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 19 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_20 : M119.coeff 20 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 20 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_21 : M119.coeff 21 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 21 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_22 : M119.coeff 22 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 22 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_23 : M119.coeff 23 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 23 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_24 : M119.coeff 24 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 24 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_25 : M119.coeff 25 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 25 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_26 : M119.coeff 26 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 26 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_27 : M119.coeff 27 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 27 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_28 : M119.coeff 28 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 28 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_29 : M119.coeff 29 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 29 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_30 : M119.coeff 30 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 30 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_31 : M119.coeff 31 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 31 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_32 : M119.coeff 32 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 32 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_33 : M119.coeff 33 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 33 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_34 : M119.coeff 34 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 34 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_35 : M119.coeff 35 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 35 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_36 : M119.coeff 36 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 36 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_37 : M119.coeff 37 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 37 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_38 : M119.coeff 38 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 38 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_39 : M119.coeff 39 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 39 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_40 : M119.coeff 40 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 40 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_41 : M119.coeff 41 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 41 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_42 : M119.coeff 42 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 42 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_43 : M119.coeff 43 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 43 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_44 : M119.coeff 44 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 44 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_45 : M119.coeff 45 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 45 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_46 : M119.coeff 46 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 46 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_47 : M119.coeff 47 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 47 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_48 : M119.coeff 48 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 48 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_49 : M119.coeff 49 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 49 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_50 : M119.coeff 50 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 50 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_51 : M119.coeff 51 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 51 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_52 : M119.coeff 52 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 52 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_53 : M119.coeff 53 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 53 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_54 : M119.coeff 54 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 54 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_55 : M119.coeff 55 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 55 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_56 : M119.coeff 56 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 56 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_57 : M119.coeff 57 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 57 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_58 : M119.coeff 58 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 58 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_59 : M119.coeff 59 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 59 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_60 : M119.coeff 60 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 60 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_61 : M119.coeff 61 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 61 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_62 : M119.coeff 62 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 62 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_63 : M119.coeff 63 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 63 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_64 : M119.coeff 64 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 64 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_65 : M119.coeff 65 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 65 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_66 : M119.coeff 66 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 66 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_67 : M119.coeff 67 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 67 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_68 : M119.coeff 68 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 68 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_69 : M119.coeff 69 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 69 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_70 : M119.coeff 70 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 70 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_71 : M119.coeff 71 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 71 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_72 : M119.coeff 72 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 72 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_73 : M119.coeff 73 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 73 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_74 : M119.coeff 74 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 74 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_75 : M119.coeff 75 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 75 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_76 : M119.coeff 76 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 76 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_77 : M119.coeff 77 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 77 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_78 : M119.coeff 78 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 78 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_79 : M119.coeff 79 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 79 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_80 : M119.coeff 80 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 80 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_81 : M119.coeff 81 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 81 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_82 : M119.coeff 82 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 82 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_83 : M119.coeff 83 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 83 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_84 : M119.coeff 84 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 84 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_85 : M119.coeff 85 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 85 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_86 : M119.coeff 86 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 86 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_87 : M119.coeff 87 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 87 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_88 : M119.coeff 88 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 88 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_89 : M119.coeff 89 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 89 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_90 : M119.coeff 90 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 90 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_91 : M119.coeff 91 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 91 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_92 : M119.coeff 92 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 92 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_93 : M119.coeff 93 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 93 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_94 : M119.coeff 94 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 94 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_95 : M119.coeff 95 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 95 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_96 : M119.coeff 96 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 96 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_97 : M119.coeff 97 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 97 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_98 : M119.coeff 98 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 98 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_99 : M119.coeff 99 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 99 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_100 : M119.coeff 100 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 100 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_101 : M119.coeff 101 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 101 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_102 : M119.coeff 102 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 102 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_103 : M119.coeff 103 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 103 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_104 : M119.coeff 104 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 104 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HC119_105 : M119.coeff 105 = ((X - C (2 : ℤ)) ^ 105 + C 211 * H119).coeff 105 := by
  simp only [M119, H119, C119, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N119, Nat.choose_eq_factorial_div_factorial]

theorem HD1_119 : M119.natDegree ≤ 105 := by
  have hh := D119 [1, 53, -1378, -24804, 316251, 3478761, -28989675, -231917400, 1420494075, 8996462475, -43183019880, -227692286640, 891794789340, 4047376351620, -13298522298180, -53194089192720, 149608375854525, 536830054536825, -1312251244423350, -4282083008118300, 9206478467454345, 27619435402363035, -52728013040874885, -146721427591999680, 250649105469666120, 651687674221131912, -1002596421878664480, -2450791253481179840, 3413602103063071920, 7886597962249166160, -9989690752182277136, -21912870037044995008, 25336755980333275478, 52976853413424121454, -56093138908331422716, -112186277816662845432, 109069992321755544170, 209296471752557936110, -187265264199657100730, -345720487753213109040, 285219402396400814958, 507829667681396572974, -386917842042968817504, -665858611887899825472, 469127658375565786128, 781879430625942976880, -509921367799528028400, -824553701122641067200, 498167861094928978100, 782835210292031251300, -438387717763537500728, -670475333050116177584, 348131422929868015284, 518912875687916475612, -249846940146033858628, -363413731121503794368, 162238272822099908200, 230549124536668290600, -95399637739311016800, -132589327027517006400, 50825908693881519120, 69156564288396165360, -24539426037817994160, -32719234717090658880, 10735998891545372445, 14039383165867025505, -4254358535111219850, -5460818418202461300, 1525816910968334775, 1923856105133987325, -494705855605882455, -613156553427009240, 144773075114710515, 176504160071359395, -38163061637050680, -45795673964460816, 9038619861406740, 10682005290753420, -1917283000904460, -2232785266876080, 362827605867363, 416579843773639, -60962903966874, -69042324974532, 9041256841903, 10104934117421, -1174992339235, -1296543270880, 132601016340, 144520208820, -12846240784, -13834413152, 1052618392, 1120529256, -71523144, -75287520, 3921225, 4082925, -166650, -171700, 5151, 5253, -103, -104, 1, 1]
  simpa [M119] using hh

theorem HDH119 : H119.natDegree ≤ 104 := by
  have hh := D119 [192250327996698297857319917403, -10093142219826660637509295663657, 262421697715493176575241687255082, -4504905810782632864541648964545804, 57437549087478569022906024297959001, -580119245783533547131350845409354285, 4834327048196112892761257045077952375, -34185598412243941170240317675910448200, 209386790274994139667721945764951495225, -1128362147593023974876057152177715252375, 5416138308446515079405074330453033211400, -23387869968291769661067366426958242641040, 91602490709142764505847185172253117010740, -327655062921164503809376470039178772584980, 1076580921026683369659379830128730252779220, -3265628793780939554633452151390925050840240, 9184580982508892497406584175786976705488175, -24041991395390924478505470342496803482723325, 58769312299844482058568927503881075179990350, -134550793949643945765670965601025415576410100, 289284206991734483396192576042204643489281715, -585456133197557883063723070561385433764797415, 1117688981558974140394380407435372191732795065, -2016699684117279427233338561243230867975279680, 3445195293700352354856953375457186066124436120, -5581216375794570814868264468235628445012193192, 8586486731991647407489637643439428376941835680, -12561712070876669355401506922828100707412660800, 17496670384435360887880670356796283128181920400, -23228338268991772213220889956377589633912841360, 29422561807389578136746460611411613536289599056, -35591808637971263875096524933320333967321003328, 41153028737654273855580356954151636149714910098, -45517743906799424112990394812541404287103866086, 48195258254258213766695712154455604539286446444, -48883761943604759677648508043177729445680987432, 47525879667393516353269382819756125849967626670, -44314671581758819302372802898028414747648793190, 39649969309994733060017771014025423721580499170, -34058306971405732243861418693935495558276289040, 28098103251409729101185670422496783835577938458, -22272886723678443799720348502159409108733721766, 16969818456135957180739313144502406939987597536, -12431378636471689562634613121983366037932412352, 8758471312059599464583477426851916981270563248, -5936297222618172970439912472987103083132650800, 3871498188664025850286899438904632445521294000, -2429982905650824735818373057503134915800897600, 1468114672164039944556933722241477344963042300, -853903431768880375915767568057105587428208500, 478185921790573010512829838111979128959796760, -257845349985112897825545505240652645650258064, 133881239415347081563264012336492719856864764, -66940619707673540781632002883987653042885068, 32230668748139112228193186573771832946574292, -14943310055955406578525934228266396602810432, 6671120560694377936841934923333212769111800, -2867411469070390516712760078991707049005000, 1186515090649816765536314515444844296140000, -472594993733401593052600657843605264657600, 181161414264470610670163585506715351452080, -66821833130337520329158282966340138801840, 23710973046248797536152939117088436349040, -8091840007846811857576197789371750642880, 2655135002574735140767189899637605679695, -837388731581262621318800383740386826885, 253754161085231097369333449618299038450, -73853823002418005950807902191408759100, 20635627015381501662725737377011270925, -5532740576587793924053090333611947025, 1422704719694004151899366085785929235, -350666656262606657161778301817700040, 82796293839782127385419876818068065, -18714230799402809613521115478640655, 4046320172843850727247808752138520, -836239502387729150552300886355632, 165047270208104437609006753885980, -31080330104123562867679064943420, 5578520787919613848044960374460, -953291527049554277306942601360, 154909873145552570062378172721, -23905844621227246226739805251, 3498416286033255545376556866, -484720328787740593413040812, 63475281150775553899326773, -7841064142154574062523649, 911751644436578379363215, -99559087610897495403680, 10182179414750880211740, -972455337363103160580, 86440474432275836496, -7124214925807603232, 542059831311448072, -37885902182775304, 2418249075496296, -140003894220960, 7291869490675, -338282585025, 13807452450, -488143100, 14644293, -362457, 7107, -104, 1]
  simpa [H119] using hh

theorem HD2_119 : ((X - C (2 : ℤ)) ^ 105 + C (211 : ℤ) * H119).natDegree ≤ 105 := by
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans natDegree_pow_le ?_
    have hx : (X - C (2 : ℤ)).natDegree ≤ 1 := natDegree_X_sub_C_le 2
    omega
  · refine le_trans (natDegree_C_mul_le (211 : ℤ) _) ?_
    have hh := HDH119
    omega

theorem HDG119 : ∀ n : ℕ, ¬ n < 106 → M119.coeff n = ((X - C (2 : ℤ)) ^ 105 + C (211 : ℤ) * H119).coeff n := by
  intro n hn
  have h1 := HD1_119
  have h2 := HD2_119
  rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem HM119 : M119 = (X - C (2 : ℤ)) ^ 105 + C 211 * H119 := by
  ext n
  by_cases hn : n < 106
  ·
    by_cases h0_106 : n < 53
    ·
      by_cases h0_53 : n < 26
      ·
        by_cases h0_26 : n < 13
        ·
          by_cases h0_13 : n < 6
          ·
            by_cases h0_6 : n < 3
            ·
              by_cases h0_3 : n < 1
              ·
                have hnk : n = 0 := by omega
                subst hnk
                exact HC119_0
              ·
                by_cases h1_3 : n < 2
                ·
                  have hnk : n = 1 := by omega
                  subst hnk
                  exact HC119_1
                ·
                  have hnk : n = 2 := by omega
                  subst hnk
                  exact HC119_2
            ·
              by_cases h3_6 : n < 4
              ·
                have hnk : n = 3 := by omega
                subst hnk
                exact HC119_3
              ·
                by_cases h4_6 : n < 5
                ·
                  have hnk : n = 4 := by omega
                  subst hnk
                  exact HC119_4
                ·
                  have hnk : n = 5 := by omega
                  subst hnk
                  exact HC119_5
          ·
            by_cases h6_13 : n < 9
            ·
              by_cases h6_9 : n < 7
              ·
                have hnk : n = 6 := by omega
                subst hnk
                exact HC119_6
              ·
                by_cases h7_9 : n < 8
                ·
                  have hnk : n = 7 := by omega
                  subst hnk
                  exact HC119_7
                ·
                  have hnk : n = 8 := by omega
                  subst hnk
                  exact HC119_8
            ·
              by_cases h9_13 : n < 11
              ·
                by_cases h9_11 : n < 10
                ·
                  have hnk : n = 9 := by omega
                  subst hnk
                  exact HC119_9
                ·
                  have hnk : n = 10 := by omega
                  subst hnk
                  exact HC119_10
              ·
                by_cases h11_13 : n < 12
                ·
                  have hnk : n = 11 := by omega
                  subst hnk
                  exact HC119_11
                ·
                  have hnk : n = 12 := by omega
                  subst hnk
                  exact HC119_12
        ·
          by_cases h13_26 : n < 19
          ·
            by_cases h13_19 : n < 16
            ·
              by_cases h13_16 : n < 14
              ·
                have hnk : n = 13 := by omega
                subst hnk
                exact HC119_13
              ·
                by_cases h14_16 : n < 15
                ·
                  have hnk : n = 14 := by omega
                  subst hnk
                  exact HC119_14
                ·
                  have hnk : n = 15 := by omega
                  subst hnk
                  exact HC119_15
            ·
              by_cases h16_19 : n < 17
              ·
                have hnk : n = 16 := by omega
                subst hnk
                exact HC119_16
              ·
                by_cases h17_19 : n < 18
                ·
                  have hnk : n = 17 := by omega
                  subst hnk
                  exact HC119_17
                ·
                  have hnk : n = 18 := by omega
                  subst hnk
                  exact HC119_18
          ·
            by_cases h19_26 : n < 22
            ·
              by_cases h19_22 : n < 20
              ·
                have hnk : n = 19 := by omega
                subst hnk
                exact HC119_19
              ·
                by_cases h20_22 : n < 21
                ·
                  have hnk : n = 20 := by omega
                  subst hnk
                  exact HC119_20
                ·
                  have hnk : n = 21 := by omega
                  subst hnk
                  exact HC119_21
            ·
              by_cases h22_26 : n < 24
              ·
                by_cases h22_24 : n < 23
                ·
                  have hnk : n = 22 := by omega
                  subst hnk
                  exact HC119_22
                ·
                  have hnk : n = 23 := by omega
                  subst hnk
                  exact HC119_23
              ·
                by_cases h24_26 : n < 25
                ·
                  have hnk : n = 24 := by omega
                  subst hnk
                  exact HC119_24
                ·
                  have hnk : n = 25 := by omega
                  subst hnk
                  exact HC119_25
      ·
        by_cases h26_53 : n < 39
        ·
          by_cases h26_39 : n < 32
          ·
            by_cases h26_32 : n < 29
            ·
              by_cases h26_29 : n < 27
              ·
                have hnk : n = 26 := by omega
                subst hnk
                exact HC119_26
              ·
                by_cases h27_29 : n < 28
                ·
                  have hnk : n = 27 := by omega
                  subst hnk
                  exact HC119_27
                ·
                  have hnk : n = 28 := by omega
                  subst hnk
                  exact HC119_28
            ·
              by_cases h29_32 : n < 30
              ·
                have hnk : n = 29 := by omega
                subst hnk
                exact HC119_29
              ·
                by_cases h30_32 : n < 31
                ·
                  have hnk : n = 30 := by omega
                  subst hnk
                  exact HC119_30
                ·
                  have hnk : n = 31 := by omega
                  subst hnk
                  exact HC119_31
          ·
            by_cases h32_39 : n < 35
            ·
              by_cases h32_35 : n < 33
              ·
                have hnk : n = 32 := by omega
                subst hnk
                exact HC119_32
              ·
                by_cases h33_35 : n < 34
                ·
                  have hnk : n = 33 := by omega
                  subst hnk
                  exact HC119_33
                ·
                  have hnk : n = 34 := by omega
                  subst hnk
                  exact HC119_34
            ·
              by_cases h35_39 : n < 37
              ·
                by_cases h35_37 : n < 36
                ·
                  have hnk : n = 35 := by omega
                  subst hnk
                  exact HC119_35
                ·
                  have hnk : n = 36 := by omega
                  subst hnk
                  exact HC119_36
              ·
                by_cases h37_39 : n < 38
                ·
                  have hnk : n = 37 := by omega
                  subst hnk
                  exact HC119_37
                ·
                  have hnk : n = 38 := by omega
                  subst hnk
                  exact HC119_38
        ·
          by_cases h39_53 : n < 46
          ·
            by_cases h39_46 : n < 42
            ·
              by_cases h39_42 : n < 40
              ·
                have hnk : n = 39 := by omega
                subst hnk
                exact HC119_39
              ·
                by_cases h40_42 : n < 41
                ·
                  have hnk : n = 40 := by omega
                  subst hnk
                  exact HC119_40
                ·
                  have hnk : n = 41 := by omega
                  subst hnk
                  exact HC119_41
            ·
              by_cases h42_46 : n < 44
              ·
                by_cases h42_44 : n < 43
                ·
                  have hnk : n = 42 := by omega
                  subst hnk
                  exact HC119_42
                ·
                  have hnk : n = 43 := by omega
                  subst hnk
                  exact HC119_43
              ·
                by_cases h44_46 : n < 45
                ·
                  have hnk : n = 44 := by omega
                  subst hnk
                  exact HC119_44
                ·
                  have hnk : n = 45 := by omega
                  subst hnk
                  exact HC119_45
          ·
            by_cases h46_53 : n < 49
            ·
              by_cases h46_49 : n < 47
              ·
                have hnk : n = 46 := by omega
                subst hnk
                exact HC119_46
              ·
                by_cases h47_49 : n < 48
                ·
                  have hnk : n = 47 := by omega
                  subst hnk
                  exact HC119_47
                ·
                  have hnk : n = 48 := by omega
                  subst hnk
                  exact HC119_48
            ·
              by_cases h49_53 : n < 51
              ·
                by_cases h49_51 : n < 50
                ·
                  have hnk : n = 49 := by omega
                  subst hnk
                  exact HC119_49
                ·
                  have hnk : n = 50 := by omega
                  subst hnk
                  exact HC119_50
              ·
                by_cases h51_53 : n < 52
                ·
                  have hnk : n = 51 := by omega
                  subst hnk
                  exact HC119_51
                ·
                  have hnk : n = 52 := by omega
                  subst hnk
                  exact HC119_52
    ·
      by_cases h53_106 : n < 79
      ·
        by_cases h53_79 : n < 66
        ·
          by_cases h53_66 : n < 59
          ·
            by_cases h53_59 : n < 56
            ·
              by_cases h53_56 : n < 54
              ·
                have hnk : n = 53 := by omega
                subst hnk
                exact HC119_53
              ·
                by_cases h54_56 : n < 55
                ·
                  have hnk : n = 54 := by omega
                  subst hnk
                  exact HC119_54
                ·
                  have hnk : n = 55 := by omega
                  subst hnk
                  exact HC119_55
            ·
              by_cases h56_59 : n < 57
              ·
                have hnk : n = 56 := by omega
                subst hnk
                exact HC119_56
              ·
                by_cases h57_59 : n < 58
                ·
                  have hnk : n = 57 := by omega
                  subst hnk
                  exact HC119_57
                ·
                  have hnk : n = 58 := by omega
                  subst hnk
                  exact HC119_58
          ·
            by_cases h59_66 : n < 62
            ·
              by_cases h59_62 : n < 60
              ·
                have hnk : n = 59 := by omega
                subst hnk
                exact HC119_59
              ·
                by_cases h60_62 : n < 61
                ·
                  have hnk : n = 60 := by omega
                  subst hnk
                  exact HC119_60
                ·
                  have hnk : n = 61 := by omega
                  subst hnk
                  exact HC119_61
            ·
              by_cases h62_66 : n < 64
              ·
                by_cases h62_64 : n < 63
                ·
                  have hnk : n = 62 := by omega
                  subst hnk
                  exact HC119_62
                ·
                  have hnk : n = 63 := by omega
                  subst hnk
                  exact HC119_63
              ·
                by_cases h64_66 : n < 65
                ·
                  have hnk : n = 64 := by omega
                  subst hnk
                  exact HC119_64
                ·
                  have hnk : n = 65 := by omega
                  subst hnk
                  exact HC119_65
        ·
          by_cases h66_79 : n < 72
          ·
            by_cases h66_72 : n < 69
            ·
              by_cases h66_69 : n < 67
              ·
                have hnk : n = 66 := by omega
                subst hnk
                exact HC119_66
              ·
                by_cases h67_69 : n < 68
                ·
                  have hnk : n = 67 := by omega
                  subst hnk
                  exact HC119_67
                ·
                  have hnk : n = 68 := by omega
                  subst hnk
                  exact HC119_68
            ·
              by_cases h69_72 : n < 70
              ·
                have hnk : n = 69 := by omega
                subst hnk
                exact HC119_69
              ·
                by_cases h70_72 : n < 71
                ·
                  have hnk : n = 70 := by omega
                  subst hnk
                  exact HC119_70
                ·
                  have hnk : n = 71 := by omega
                  subst hnk
                  exact HC119_71
          ·
            by_cases h72_79 : n < 75
            ·
              by_cases h72_75 : n < 73
              ·
                have hnk : n = 72 := by omega
                subst hnk
                exact HC119_72
              ·
                by_cases h73_75 : n < 74
                ·
                  have hnk : n = 73 := by omega
                  subst hnk
                  exact HC119_73
                ·
                  have hnk : n = 74 := by omega
                  subst hnk
                  exact HC119_74
            ·
              by_cases h75_79 : n < 77
              ·
                by_cases h75_77 : n < 76
                ·
                  have hnk : n = 75 := by omega
                  subst hnk
                  exact HC119_75
                ·
                  have hnk : n = 76 := by omega
                  subst hnk
                  exact HC119_76
              ·
                by_cases h77_79 : n < 78
                ·
                  have hnk : n = 77 := by omega
                  subst hnk
                  exact HC119_77
                ·
                  have hnk : n = 78 := by omega
                  subst hnk
                  exact HC119_78
      ·
        by_cases h79_106 : n < 92
        ·
          by_cases h79_92 : n < 85
          ·
            by_cases h79_85 : n < 82
            ·
              by_cases h79_82 : n < 80
              ·
                have hnk : n = 79 := by omega
                subst hnk
                exact HC119_79
              ·
                by_cases h80_82 : n < 81
                ·
                  have hnk : n = 80 := by omega
                  subst hnk
                  exact HC119_80
                ·
                  have hnk : n = 81 := by omega
                  subst hnk
                  exact HC119_81
            ·
              by_cases h82_85 : n < 83
              ·
                have hnk : n = 82 := by omega
                subst hnk
                exact HC119_82
              ·
                by_cases h83_85 : n < 84
                ·
                  have hnk : n = 83 := by omega
                  subst hnk
                  exact HC119_83
                ·
                  have hnk : n = 84 := by omega
                  subst hnk
                  exact HC119_84
          ·
            by_cases h85_92 : n < 88
            ·
              by_cases h85_88 : n < 86
              ·
                have hnk : n = 85 := by omega
                subst hnk
                exact HC119_85
              ·
                by_cases h86_88 : n < 87
                ·
                  have hnk : n = 86 := by omega
                  subst hnk
                  exact HC119_86
                ·
                  have hnk : n = 87 := by omega
                  subst hnk
                  exact HC119_87
            ·
              by_cases h88_92 : n < 90
              ·
                by_cases h88_90 : n < 89
                ·
                  have hnk : n = 88 := by omega
                  subst hnk
                  exact HC119_88
                ·
                  have hnk : n = 89 := by omega
                  subst hnk
                  exact HC119_89
              ·
                by_cases h90_92 : n < 91
                ·
                  have hnk : n = 90 := by omega
                  subst hnk
                  exact HC119_90
                ·
                  have hnk : n = 91 := by omega
                  subst hnk
                  exact HC119_91
        ·
          by_cases h92_106 : n < 99
          ·
            by_cases h92_99 : n < 95
            ·
              by_cases h92_95 : n < 93
              ·
                have hnk : n = 92 := by omega
                subst hnk
                exact HC119_92
              ·
                by_cases h93_95 : n < 94
                ·
                  have hnk : n = 93 := by omega
                  subst hnk
                  exact HC119_93
                ·
                  have hnk : n = 94 := by omega
                  subst hnk
                  exact HC119_94
            ·
              by_cases h95_99 : n < 97
              ·
                by_cases h95_97 : n < 96
                ·
                  have hnk : n = 95 := by omega
                  subst hnk
                  exact HC119_95
                ·
                  have hnk : n = 96 := by omega
                  subst hnk
                  exact HC119_96
              ·
                by_cases h97_99 : n < 98
                ·
                  have hnk : n = 97 := by omega
                  subst hnk
                  exact HC119_97
                ·
                  have hnk : n = 98 := by omega
                  subst hnk
                  exact HC119_98
          ·
            by_cases h99_106 : n < 102
            ·
              by_cases h99_102 : n < 100
              ·
                have hnk : n = 99 := by omega
                subst hnk
                exact HC119_99
              ·
                by_cases h100_102 : n < 101
                ·
                  have hnk : n = 100 := by omega
                  subst hnk
                  exact HC119_100
                ·
                  have hnk : n = 101 := by omega
                  subst hnk
                  exact HC119_101
            ·
              by_cases h102_106 : n < 104
              ·
                by_cases h102_104 : n < 103
                ·
                  have hnk : n = 102 := by omega
                  subst hnk
                  exact HC119_102
                ·
                  have hnk : n = 103 := by omega
                  subst hnk
                  exact HC119_103
              ·
                by_cases h104_106 : n < 105
                ·
                  have hnk : n = 104 := by omega
                  subst hnk
                  exact HC119_104
                ·
                  have hnk : n = 105 := by omega
                  subst hnk
                  exact HC119_105
  · exact HDG119 n hn

theorem MM119 : Polynomial.map (Int.castRingHom (ZMod 211)) M119 = (X - C (2 : ZMod 211)) ^ 105 := by
  rw [HM119]
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, show Int.castRingHom (ZMod 211) 211 = 0 by decide, show Int.castRingHom (ZMod 211) 2 = 2 by decide]
  have h211p : (211 : Polynomial (ZMod 211)) = 0 := by
    rw [← Polynomial.C_ofNat, show (211 : ZMod 211) = 0 by decide]
    exact Polynomial.C_0
  have h2p : (2 : Polynomial (ZMod 211)) = C 2 := by first | rfl | simp [Polynomial.C_ofNat]
  rw [h211p, h2p]
  simp

theorem G119 : ∀ (u v : Polynomial ℤ), Polynomial.map (Int.castRingHom (ZMod 211)) u = (X - C (2 : ZMod 211)) ^ 105 → (Polynomial.map (Int.castRingHom (ZMod 211)) v).natDegree ≤ 104 → ((Polynomial.resultant u v 105 104 : ℤ) : ZMod 211) = ((eval 2 v : ℤ) : ZMod 211) ^ 105 := by
  intro u v hm hd
  have h1 := Polynomial.resultant_map_map u v 105 104 (Int.castRingHom (ZMod 211))
  rw [hm, Polynomial.resultant_X_sub_C_pow_left _ _ _ _ hd] at h1
  change Int.castRingHom (ZMod 211) (Polynomial.resultant u v 105 104) = ((eval 2 v : ℤ) : ZMod 211) ^ 105
  rw [← h1]
  congr 1
  have h2 : (2 : ZMod 211) = ((2 : ℤ) : ZMod 211) := by decide
  rw [h2, Polynomial.eval_intCast_map]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiTwoHundredElevenTraceNormSieve : ∀ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg bh bi bj bk bl bm bn bo bp bq br bs bt bu bv bw bx bz ca cb cc cd sgn res : ℤ, (sgn = 1 ∨ sgn = (-1)) → res = Polynomial.resultant (([1, 53, -1378, -24804, 316251, 3478761, -28989675, -231917400, 1420494075, 8996462475, -43183019880, -227692286640, 891794789340, 4047376351620, -13298522298180, -53194089192720, 149608375854525, 536830054536825, -1312251244423350, -4282083008118300, 9206478467454345, 27619435402363035, -52728013040874885, -146721427591999680, 250649105469666120, 651687674221131912, -1002596421878664480, -2450791253481179840, 3413602103063071920, 7886597962249166160, -9989690752182277136, -21912870037044995008, 25336755980333275478, 52976853413424121454, -56093138908331422716, -112186277816662845432, 109069992321755544170, 209296471752557936110, -187265264199657100730, -345720487753213109040, 285219402396400814958, 507829667681396572974, -386917842042968817504, -665858611887899825472, 469127658375565786128, 781879430625942976880, -509921367799528028400, -824553701122641067200, 498167861094928978100, 782835210292031251300, -438387717763537500728, -670475333050116177584, 348131422929868015284, 518912875687916475612, -249846940146033858628, -363413731121503794368, 162238272822099908200, 230549124536668290600, -95399637739311016800, -132589327027517006400, 50825908693881519120, 69156564288396165360, -24539426037817994160, -32719234717090658880, 10735998891545372445, 14039383165867025505, -4254358535111219850, -5460818418202461300, 1525816910968334775, 1923856105133987325, -494705855605882455, -613156553427009240, 144773075114710515, 176504160071359395, -38163061637050680, -45795673964460816, 9038619861406740, 10682005290753420, -1917283000904460, -2232785266876080, 362827605867363, 416579843773639, -60962903966874, -69042324974532, 9041256841903, 10104934117421, -1174992339235, -1296543270880, 132601016340, 144520208820, -12846240784, -13834413152, 1052618392, 1120529256, -71523144, -75287520, 3921225, 4082925, -166650, -171700, 5151, 5253, -103, -104, 1, 1].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) (([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) 105 104 → (res = 1 ∨ res = (-1) ∨ res = 2 ∨ res = (-2) ∨ res = 5 ∨ res = (-5)) → (∃ wit : ℤ, ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd].foldr (fun a b => a + 2 * b) 0) = sgn + 211 * wit) → res = sgn := by
  intro A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg bh bi bj bk bl bm bn bo bp bq br bs bt bu bv bw bx bz ca cb cc cd sgn res hsgn hres hvals hcong
  obtain ⟨wit, hwit⟩ := hcong
  have hd : (P119 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd]).natDegree ≤ 104 := by
    have hh := D119 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd]
    simpa using hh
  have heval : eval 2 (P119 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd]) = ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd].foldr (fun a b => a + 2 * b) 0) := E119 _
  have hG := G119 _ _ MM119 (le_trans natDegree_map_le hd)
  rw [heval] at hG
  have key : ((res : ℤ) : ZMod 211) = ((([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd].foldr (fun a b => a + 2 * b) 0) : ℤ) : ZMod 211) ^ 105 := by
    rw [hres, F119, F119]
    exact hG
  have hmod : ((res : ℤ) : ZMod 211) = ((sgn : ℤ) : ZMod 211) := by
    rw [key, hwit]
    push_cast
    rw [show (211 : ZMod 211) = 0 by decide]
    simp
    rcases hsgn with rfl | rfl <;> decide
  have hdvd : (211 : ℤ) ∣ res - sgn := by
    have hmeq := (ZMod.intCast_eq_intCast_iff res sgn 211).mp hmod
    have hd2 := (Int.modEq_iff_dvd).mp hmeq
    have hneg : sgn - res = - (res - sgn) := by ring
    rw [hneg] at hd2
    exact dvd_neg.mp hd2
  obtain ⟨w119, hk⟩ := hdvd
  rcases hsgn with rfl | rfl <;> rcases hvals with h | h | h | h | h | h <;> omega
