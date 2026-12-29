import Mathlib
import Conjectures.OddPerfect.ZelinskyZ11
import Conjectures.OddPerfect.ZelinskyZ12.PanelsA
import Conjectures.OddPerfect.ZelinskyZ12.PanelsB
import Conjectures.OddPerfect.ZelinskyZ12.PanelsC

-- SPDX-License-Identifier: Apache-2.0

/-!
# Zelinsky Z12

This proof adapts the fleet's December 26–27 argument for Z12, including
its interval and divisor certificates. The arithmetic batches, evaluation
trees and sharing of polynomial terms have been revised for kernel replay.
We use the registered Z11 classification of the first four primes and the
gap inequality from Z01. The kernel checks every numerical hint.
-/

namespace Zed12

theorem range4307439600 : ClearBlock 17 257 65537 4294967295 4294967296 4307439600 4307716080 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4307439600) (by decide) b4307439600)
    (Compact.complete (x := 4307470320) (by decide) b4307470320))
    (clear_join (Compact.complete (x := 4307501040) (by decide) b4307501040)
    (Compact.complete (x := 4307531760) (by decide) b4307531760)))
    (clear_join (clear_join (Compact.complete (x := 4307562480) (by decide) b4307562480)
    (Compact.complete (x := 4307593200) (by decide) b4307593200))
    (clear_join (Compact.complete (x := 4307623920) (by decide) b4307623920)
    (clear_join (Compact.complete (x := 4307654640) (by decide) b4307654640)
    (Compact.complete (x := 4307685360) (by decide) b4307685360)))))

theorem range4307716080 : ClearBlock 17 257 65537 4294967295 4294967296 4307716080 4307992560 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4307716080) (by decide) b4307716080)
    (Compact.complete (x := 4307746800) (by decide) b4307746800))
    (clear_join (Compact.complete (x := 4307777520) (by decide) b4307777520)
    (Compact.complete (x := 4307808240) (by decide) b4307808240)))
    (clear_join (clear_join (Compact.complete (x := 4307838960) (by decide) b4307838960)
    (Compact.complete (x := 4307869680) (by decide) b4307869680))
    (clear_join (Compact.complete (x := 4307900400) (by decide) b4307900400)
    (clear_join (Compact.complete (x := 4307931120) (by decide) b4307931120)
    (Compact.complete (x := 4307961840) (by decide) b4307961840)))))

theorem range4307992560 : ClearBlock 17 257 65537 4294967295 4294967296 4307992560 4308269040 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4307992560) (by decide) b4307992560)
    (Compact.complete (x := 4308023280) (by decide) b4308023280))
    (clear_join (Compact.complete (x := 4308054000) (by decide) b4308054000)
    (Compact.complete (x := 4308084720) (by decide) b4308084720)))
    (clear_join (clear_join (Compact.complete (x := 4308115440) (by decide) b4308115440)
    (Compact.complete (x := 4308146160) (by decide) b4308146160))
    (clear_join (Compact.complete (x := 4308176880) (by decide) b4308176880)
    (clear_join (Compact.complete (x := 4308207600) (by decide) b4308207600)
    (Compact.complete (x := 4308238320) (by decide) b4308238320)))))

theorem range4308269040 : ClearBlock 17 257 65537 4294967295 4294967296 4308269040 4308576240 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4308269040) (by decide) b4308269040)
    (Compact.complete (x := 4308299760) (by decide) b4308299760))
    (clear_join (Compact.complete (x := 4308330480) (by decide) b4308330480)
    (clear_join (Compact.complete (x := 4308361200) (by decide) b4308361200)
    (Compact.complete (x := 4308391920) (by decide) b4308391920))))
    (clear_join (clear_join (Compact.complete (x := 4308422640) (by decide) b4308422640)
    (Compact.complete (x := 4308453360) (by decide) b4308453360))
    (clear_join (Compact.complete (x := 4308484080) (by decide) b4308484080)
    (clear_join (Compact.complete (x := 4308514800) (by decide) b4308514800)
    (Compact.complete (x := 4308545520) (by decide) b4308545520)))))

theorem range4308576240 : ClearBlock 17 257 65537 4294967295 4294967296 4308576240 4308852720 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4308576240) (by decide) b4308576240)
    (Compact.complete (x := 4308606960) (by decide) b4308606960))
    (clear_join (Compact.complete (x := 4308637680) (by decide) b4308637680)
    (Compact.complete (x := 4308668400) (by decide) b4308668400)))
    (clear_join (clear_join (Compact.complete (x := 4308699120) (by decide) b4308699120)
    (Compact.complete (x := 4308729840) (by decide) b4308729840))
    (clear_join (Compact.complete (x := 4308760560) (by decide) b4308760560)
    (clear_join (Compact.complete (x := 4308791280) (by decide) b4308791280)
    (Compact.complete (x := 4308822000) (by decide) b4308822000)))))

theorem range4308852720 : ClearBlock 17 257 65537 4294967295 4294967296 4308852720 4309129200 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4308852720) (by decide) b4308852720)
    (Compact.complete (x := 4308883440) (by decide) b4308883440))
    (clear_join (Compact.complete (x := 4308914160) (by decide) b4308914160)
    (Compact.complete (x := 4308944880) (by decide) b4308944880)))
    (clear_join (clear_join (Compact.complete (x := 4308975600) (by decide) b4308975600)
    (Compact.complete (x := 4309006320) (by decide) b4309006320))
    (clear_join (Compact.complete (x := 4309037040) (by decide) b4309037040)
    (clear_join (Compact.complete (x := 4309067760) (by decide) b4309067760)
    (Compact.complete (x := 4309098480) (by decide) b4309098480)))))

theorem range4309129200 : ClearBlock 17 257 65537 4294967295 4294967296 4309129200 4309405680 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4309129200) (by decide) b4309129200)
    (Compact.complete (x := 4309159920) (by decide) b4309159920))
    (clear_join (Compact.complete (x := 4309190640) (by decide) b4309190640)
    (Compact.complete (x := 4309221360) (by decide) b4309221360)))
    (clear_join (clear_join (Compact.complete (x := 4309252080) (by decide) b4309252080)
    (Compact.complete (x := 4309282800) (by decide) b4309282800))
    (clear_join (Compact.complete (x := 4309313520) (by decide) b4309313520)
    (clear_join (Compact.complete (x := 4309344240) (by decide) b4309344240)
    (Compact.complete (x := 4309374960) (by decide) b4309374960)))))

theorem range4309405680 : ClearBlock 17 257 65537 4294967295 4294967296 4309405680 4309682160 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4309405680) (by decide) b4309405680)
    (Compact.complete (x := 4309436400) (by decide) b4309436400))
    (clear_join (Compact.complete (x := 4309467120) (by decide) b4309467120)
    (Compact.complete (x := 4309497840) (by decide) b4309497840)))
    (clear_join (clear_join (Compact.complete (x := 4309528560) (by decide) b4309528560)
    (Compact.complete (x := 4309559280) (by decide) b4309559280))
    (clear_join (Compact.complete (x := 4309590000) (by decide) b4309590000)
    (clear_join (Compact.complete (x := 4309620720) (by decide) b4309620720)
    (Compact.complete (x := 4309651440) (by decide) b4309651440)))))

theorem range4309682160 : ClearBlock 17 257 65537 4294967295 4294967296 4309682160 4309989360 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4309682160) (by decide) b4309682160)
    (Compact.complete (x := 4309712880) (by decide) b4309712880))
    (clear_join (Compact.complete (x := 4309743600) (by decide) b4309743600)
    (clear_join (Compact.complete (x := 4309774320) (by decide) b4309774320)
    (Compact.complete (x := 4309805040) (by decide) b4309805040))))
    (clear_join (clear_join (Compact.complete (x := 4309835760) (by decide) b4309835760)
    (Compact.complete (x := 4309866480) (by decide) b4309866480))
    (clear_join (Compact.complete (x := 4309897200) (by decide) b4309897200)
    (clear_join (Compact.complete (x := 4309927920) (by decide) b4309927920)
    (Compact.complete (x := 4309958640) (by decide) b4309958640)))))

theorem range4309989360 : ClearBlock 17 257 65537 4294967295 4294967296 4309989360 4310265840 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4309989360) (by decide) b4309989360)
    (Compact.complete (x := 4310020080) (by decide) b4310020080))
    (clear_join (Compact.complete (x := 4310050800) (by decide) b4310050800)
    (Compact.complete (x := 4310081520) (by decide) b4310081520)))
    (clear_join (clear_join (Compact.complete (x := 4310112240) (by decide) b4310112240)
    (Compact.complete (x := 4310142960) (by decide) b4310142960))
    (clear_join (Compact.complete (x := 4310173680) (by decide) b4310173680)
    (clear_join (Compact.complete (x := 4310204400) (by decide) b4310204400)
    (Compact.complete (x := 4310235120) (by decide) b4310235120)))))

theorem range4310265840 : ClearBlock 17 257 65537 4294967295 4294967296 4310265840 4310542320 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4310265840) (by decide) b4310265840)
    (Compact.complete (x := 4310296560) (by decide) b4310296560))
    (clear_join (Compact.complete (x := 4310327280) (by decide) b4310327280)
    (Compact.complete (x := 4310358000) (by decide) b4310358000)))
    (clear_join (clear_join (Compact.complete (x := 4310388720) (by decide) b4310388720)
    (Compact.complete (x := 4310419440) (by decide) b4310419440))
    (clear_join (Compact.complete (x := 4310450160) (by decide) b4310450160)
    (clear_join (Compact.complete (x := 4310480880) (by decide) b4310480880)
    (Compact.complete (x := 4310511600) (by decide) b4310511600)))))

theorem range4310542320 : ClearBlock 17 257 65537 4294967295 4294967296 4310542320 4310818800 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4310542320) (by decide) b4310542320)
    (Compact.complete (x := 4310573040) (by decide) b4310573040))
    (clear_join (Compact.complete (x := 4310603760) (by decide) b4310603760)
    (Compact.complete (x := 4310634480) (by decide) b4310634480)))
    (clear_join (clear_join (Compact.complete (x := 4310665200) (by decide) b4310665200)
    (Compact.complete (x := 4310695920) (by decide) b4310695920))
    (clear_join (Compact.complete (x := 4310726640) (by decide) b4310726640)
    (clear_join (Compact.complete (x := 4310757360) (by decide) b4310757360)
    (Compact.complete (x := 4310788080) (by decide) b4310788080)))))

theorem range4310818800 : ClearBlock 17 257 65537 4294967295 4294967296 4310818800 4311095280 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4310818800) (by decide) b4310818800)
    (Compact.complete (x := 4310849520) (by decide) b4310849520))
    (clear_join (Compact.complete (x := 4310880240) (by decide) b4310880240)
    (Compact.complete (x := 4310910960) (by decide) b4310910960)))
    (clear_join (clear_join (Compact.complete (x := 4310941680) (by decide) b4310941680)
    (Compact.complete (x := 4310972400) (by decide) b4310972400))
    (clear_join (Compact.complete (x := 4311003120) (by decide) b4311003120)
    (clear_join (Compact.complete (x := 4311033840) (by decide) b4311033840)
    (Compact.complete (x := 4311064560) (by decide) b4311064560)))))

theorem range4311095280 : ClearBlock 17 257 65537 4294967295 4294967296 4311095280 4311371760 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4311095280) (by decide) b4311095280)
    (Compact.complete (x := 4311126000) (by decide) b4311126000))
    (clear_join (Compact.complete (x := 4311156720) (by decide) b4311156720)
    (Compact.complete (x := 4311187440) (by decide) b4311187440)))
    (clear_join (clear_join (Compact.complete (x := 4311218160) (by decide) b4311218160)
    (Compact.complete (x := 4311248880) (by decide) b4311248880))
    (clear_join (Compact.complete (x := 4311279600) (by decide) b4311279600)
    (clear_join (Compact.complete (x := 4311310320) (by decide) b4311310320)
    (Compact.complete (x := 4311341040) (by decide) b4311341040)))))

theorem range4311371760 : ClearBlock 17 257 65537 4294967295 4294967296 4311371760 4311648240 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4311371760) (by decide) b4311371760)
    (Compact.complete (x := 4311402480) (by decide) b4311402480))
    (clear_join (Compact.complete (x := 4311433200) (by decide) b4311433200)
    (Compact.complete (x := 4311463920) (by decide) b4311463920)))
    (clear_join (clear_join (Compact.complete (x := 4311494640) (by decide) b4311494640)
    (Compact.complete (x := 4311525360) (by decide) b4311525360))
    (clear_join (Compact.complete (x := 4311556080) (by decide) b4311556080)
    (clear_join (Compact.complete (x := 4311586800) (by decide) b4311586800)
    (Compact.complete (x := 4311617520) (by decide) b4311617520)))))

theorem range4311648240 : ClearBlock 17 257 65537 4294967295 4294967296 4311648240 4311924720 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4311648240) (by decide) b4311648240)
    (Compact.complete (x := 4311678960) (by decide) b4311678960))
    (clear_join (Compact.complete (x := 4311709680) (by decide) b4311709680)
    (Compact.complete (x := 4311740400) (by decide) b4311740400)))
    (clear_join (clear_join (Compact.complete (x := 4311771120) (by decide) b4311771120)
    (Compact.complete (x := 4311801840) (by decide) b4311801840))
    (clear_join (Compact.complete (x := 4311832560) (by decide) b4311832560)
    (clear_join (Compact.complete (x := 4311863280) (by decide) b4311863280)
    (Compact.complete (x := 4311894000) (by decide) b4311894000)))))

theorem range4311924720 : ClearBlock 17 257 65537 4294967295 4294967296 4311924720 4312201200 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4311924720) (by decide) b4311924720)
    (Compact.complete (x := 4311955440) (by decide) b4311955440))
    (clear_join (Compact.complete (x := 4311986160) (by decide) b4311986160)
    (Compact.complete (x := 4312016880) (by decide) b4312016880)))
    (clear_join (clear_join (Compact.complete (x := 4312047600) (by decide) b4312047600)
    (Compact.complete (x := 4312078320) (by decide) b4312078320))
    (clear_join (Compact.complete (x := 4312109040) (by decide) b4312109040)
    (clear_join (Compact.complete (x := 4312139760) (by decide) b4312139760)
    (Compact.complete (x := 4312170480) (by decide) b4312170480)))))

theorem range4312201200 : ClearBlock 17 257 65537 4294967295 4294967296 4312201200 4312477680 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4312201200) (by decide) b4312201200)
    (Compact.complete (x := 4312231920) (by decide) b4312231920))
    (clear_join (Compact.complete (x := 4312262640) (by decide) b4312262640)
    (Compact.complete (x := 4312293360) (by decide) b4312293360)))
    (clear_join (clear_join (Compact.complete (x := 4312324080) (by decide) b4312324080)
    (Compact.complete (x := 4312354800) (by decide) b4312354800))
    (clear_join (Compact.complete (x := 4312385520) (by decide) b4312385520)
    (clear_join (Compact.complete (x := 4312416240) (by decide) b4312416240)
    (Compact.complete (x := 4312446960) (by decide) b4312446960)))))

theorem range4312477680 : ClearBlock 17 257 65537 4294967295 4294967296 4312477680 4312754160 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4312477680) (by decide) b4312477680)
    (Compact.complete (x := 4312508400) (by decide) b4312508400))
    (clear_join (Compact.complete (x := 4312539120) (by decide) b4312539120)
    (Compact.complete (x := 4312569840) (by decide) b4312569840)))
    (clear_join (clear_join (Compact.complete (x := 4312600560) (by decide) b4312600560)
    (Compact.complete (x := 4312631280) (by decide) b4312631280))
    (clear_join (Compact.complete (x := 4312662000) (by decide) b4312662000)
    (clear_join (Compact.complete (x := 4312692720) (by decide) b4312692720)
    (Compact.complete (x := 4312723440) (by decide) b4312723440)))))

theorem range4312754160 : ClearBlock 17 257 65537 4294967295 4294967296 4312754160 4313030640 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4312754160) (by decide) b4312754160)
    (Compact.complete (x := 4312784880) (by decide) b4312784880))
    (clear_join (Compact.complete (x := 4312815600) (by decide) b4312815600)
    (Compact.complete (x := 4312846320) (by decide) b4312846320)))
    (clear_join (clear_join (Compact.complete (x := 4312877040) (by decide) b4312877040)
    (Compact.complete (x := 4312907760) (by decide) b4312907760))
    (clear_join (Compact.complete (x := 4312938480) (by decide) b4312938480)
    (clear_join (Compact.complete (x := 4312969200) (by decide) b4312969200)
    (Compact.complete (x := 4312999920) (by decide) b4312999920)))))

theorem range4313030640 : ClearBlock 17 257 65537 4294967295 4294967296 4313030640 4313307120 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4313030640) (by decide) b4313030640)
    (Compact.complete (x := 4313061360) (by decide) b4313061360))
    (clear_join (Compact.complete (x := 4313092080) (by decide) b4313092080)
    (Compact.complete (x := 4313122800) (by decide) b4313122800)))
    (clear_join (clear_join (Compact.complete (x := 4313153520) (by decide) b4313153520)
    (Compact.complete (x := 4313184240) (by decide) b4313184240))
    (clear_join (Compact.complete (x := 4313214960) (by decide) b4313214960)
    (clear_join (Compact.complete (x := 4313245680) (by decide) b4313245680)
    (Compact.complete (x := 4313276400) (by decide) b4313276400)))))

theorem range4313307120 : ClearBlock 17 257 65537 4294967295 4294967296 4313307120 4313583600 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4313307120) (by decide) b4313307120)
    (Compact.complete (x := 4313337840) (by decide) b4313337840))
    (clear_join (Compact.complete (x := 4313368560) (by decide) b4313368560)
    (Compact.complete (x := 4313399280) (by decide) b4313399280)))
    (clear_join (clear_join (Compact.complete (x := 4313430000) (by decide) b4313430000)
    (Compact.complete (x := 4313460720) (by decide) b4313460720))
    (clear_join (Compact.complete (x := 4313491440) (by decide) b4313491440)
    (clear_join (Compact.complete (x := 4313522160) (by decide) b4313522160)
    (Compact.complete (x := 4313552880) (by decide) b4313552880)))))

theorem range4313583600 : ClearBlock 17 257 65537 4294967295 4294967296 4313583600 4313860080 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4313583600) (by decide) b4313583600)
    (Compact.complete (x := 4313614320) (by decide) b4313614320))
    (clear_join (Compact.complete (x := 4313645040) (by decide) b4313645040)
    (Compact.complete (x := 4313675760) (by decide) b4313675760)))
    (clear_join (clear_join (Compact.complete (x := 4313706480) (by decide) b4313706480)
    (Compact.complete (x := 4313737200) (by decide) b4313737200))
    (clear_join (Compact.complete (x := 4313767920) (by decide) b4313767920)
    (clear_join (Compact.complete (x := 4313798640) (by decide) b4313798640)
    (Compact.complete (x := 4313829360) (by decide) b4313829360)))))

theorem range4313860080 : ClearBlock 17 257 65537 4294967295 4294967296 4313860080 4314136560 :=
  (clear_join (clear_join (clear_join (Compact.complete (x := 4313860080) (by decide) b4313860080)
    (Compact.complete (x := 4313890800) (by decide) b4313890800))
    (clear_join (Compact.complete (x := 4313921520) (by decide) b4313921520)
    (Compact.complete (x := 4313952240) (by decide) b4313952240)))
    (clear_join (clear_join (Compact.complete (x := 4313982960) (by decide) b4313982960)
    (Compact.complete (x := 4314013680) (by decide) b4314013680))
    (clear_join (Compact.complete (x := 4314044400) (by decide) b4314044400)
    (clear_join (Compact.complete (x := 4314075120) (by decide) b4314075120)
    (Compact.complete (x := 4314105840) (by decide) b4314105840)))))

theorem range4314136560 : ClearBlock 17 257 65537 4294967295 4294967296 4314136560 4314167280 :=
  (Compact.complete (x := 4314136560) (by decide) b4314136560)

end Zed12

namespace Zed12

/-- Exclusion of the first 19,200,000 positions in the largest fifth-prime branch. -/
theorem firstTable : ClearBlock 17 257 65537 4294967295 4294967296 4294967280 4314167280 :=
  (clear_join (clear_join (clear_join (clear_join (clear_join (clear_join range4294967280
    range4295243760)
    (clear_join range4295520240
    range4295796720))
    (clear_join (clear_join range4296073200
    range4296349680)
    (clear_join range4296626160
    range4296902640)))
    (clear_join (clear_join (clear_join range4297179120
    range4297455600)
    (clear_join range4297732080
    range4298008560))
    (clear_join (clear_join range4298285040
    range4298561520)
    (clear_join range4298838000
    (clear_join range4299114480
    range4299390960)))))
    (clear_join (clear_join (clear_join (clear_join range4299667440
    range4299943920)
    (clear_join range4300220400
    range4300527600))
    (clear_join (clear_join range4300804080
    range4301080560)
    (clear_join range4301357040
    (clear_join range4301633520
    range4301910000))))
    (clear_join (clear_join (clear_join range4302186480
    range4302462960)
    (clear_join range4302739440
    range4303015920))
    (clear_join (clear_join range4303292400
    range4303568880)
    (clear_join range4303845360
    (clear_join range4304121840
    range4304398320))))))
    (clear_join (clear_join (clear_join (clear_join (clear_join range4304674800
    range4304951280)
    (clear_join range4305227760
    range4305504240))
    (clear_join (clear_join range4305780720
    range4306057200)
    (clear_join range4306333680
    range4306610160)))
    (clear_join (clear_join (clear_join range4306886640
    range4307163120)
    (clear_join range4307439600
    range4307716080))
    (clear_join (clear_join range4307992560
    range4308269040)
    (clear_join range4308576240
    (clear_join range4308852720
    range4309129200)))))
    (clear_join (clear_join (clear_join (clear_join range4309405680
    range4309682160)
    (clear_join range4309989360
    range4310265840))
    (clear_join (clear_join range4310542320
    range4310818800)
    (clear_join range4311095280
    (clear_join range4311371760
    range4311648240))))
    (clear_join (clear_join (clear_join range4311924720
    range4312201200)
    (clear_join range4312477680
    range4312754160))
    (clear_join (clear_join range4313030640
    range4313307120)
    (clear_join range4313583600
    (clear_join range4313860080
    range4314136560)))))))

theorem fermatFloor {y z w : ℕ} (h : Frame 17 257 65537 y z w) : 4314167280 ≤ y := by
  have hy : 4294967296 < 1*y := h.sixth.lo
  exact h.outside firstTable (by omega) (by omega)

end Zed12

namespace Zed12.Fermat

set_option maxRecDepth 10000 in
theorem hot0 : Closed 17 257 65537 702358699176232666420584809999374366495951273918 730862330048108914069287003121097155562904551424 19199984 22999999 :=
  Slice.close (Slice.join
(Slice.join
(Slice.join
(Slice.join
(Slice.join
p4314167280
(Slice.join
p4314244080
p4314320880))
(Slice.join
p4314397680
(Slice.join
p4314474480
p4314551280)))
(Slice.join
(Slice.join
p4314628080
(Slice.join
p4314704880
p4314781680))
(Slice.join
p4314858480
(Slice.join
p4314935280
p4315012080))))
(Slice.join
(Slice.join
(Slice.join
p4315088880
(Slice.join
p4315165680
p4315242480))
(Slice.join
p4315319280
(Slice.join
p4315396080
p4315472880)))
(Slice.join
(Slice.join
p4315549680
(Slice.join
p4315626480
p4315703280))
(Slice.join
p4315780080
(Slice.join
p4315856880
p4315933680)))))
(Slice.join
(Slice.join
(Slice.join
(Slice.join
p4316010480
(Slice.join
p4316087280
p4316164080))
(Slice.join
p4316240880
(Slice.join
p4316317680
p4316394480)))
(Slice.join
(Slice.join
p4316471280
(Slice.join
p4316548080
p4316624880))
(Slice.join
p4316701680
(Slice.join
p4316778480
p4316855280))))
(Slice.join
(Slice.join
(Slice.join
p4316932080
(Slice.join
p4317008880
p4317085680))
(Slice.join
p4317162480
(Slice.join
p4317239280
p4317316080)))
(Slice.join
(Slice.join
p4317392880
(Slice.join
p4317469680
p4317546480))
(Slice.join
p4317623280
(Slice.join
p4317776880
p4317930480)))))) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem hot1 : Closed 17 257 65537 703747337603324073357316455305304451091520792566 730862330048108914069287003121097155562904551424 23000000 27999999 :=
  Slice.close (Slice.join
(Slice.join
(Slice.join
(Slice.join
(Slice.join
p4317967290
p4318120890)
(Slice.join
p4318274490
p4318428090))
(Slice.join
(Slice.join
p4318581690
p4318735290)
(Slice.join
p4318888890
p4319042490)))
(Slice.join
(Slice.join
(Slice.join
p4319196090
p4319349690)
(Slice.join
p4319503290
p4319656890))
(Slice.join
(Slice.join
p4319810490
p4319964090)
(Slice.join
p4320117690
p4320271290))))
(Slice.join
(Slice.join
(Slice.join
(Slice.join
p4320424890
p4320578490)
(Slice.join
p4320732090
p4320885690))
(Slice.join
(Slice.join
p4321039290
p4321192890)
(Slice.join
p4321346490
p4321500090)))
(Slice.join
(Slice.join
(Slice.join
p4321653690
p4321807290)
(Slice.join
p4321960890
p4322114490))
(Slice.join
(Slice.join
p4322268090
p4322421690)
(Slice.join
p4322575290
(Slice.join
p4322728890
p4322882490)))))) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem hot2 : Closed 17 257 65537 705282148496425102076861958011858755118202892124 730862330048108914069287003121097155562904551424 28000000 34999999 :=
  Slice.close (Slice.join
(Slice.join
(Slice.join
(Slice.join
p4322967270
p4323274470)
(Slice.join
p4323581670
(Slice.join
p4323888870
p4324196070)))
(Slice.join
(Slice.join
p4324503270
(Slice.join
p4324810470
p4325117670))
(Slice.join
p4325424870
(Slice.join
p4325732070
p4326039270))))
(Slice.join
(Slice.join
(Slice.join
p4326346470
(Slice.join
p4326653670
p4326960870))
(Slice.join
p4327268070
(Slice.join
p4327575270
p4327882470)))
(Slice.join
(Slice.join
p4328189670
(Slice.join
p4328496870
p4328804070))
(Slice.join
p4329111270
(Slice.join
p4329418470
p4329725670))))) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem hot3 : Closed 17 257 65537 706670786923516509013593603317788839713772410771 730862330048108914069287003121097155562904551424 35000000 42999999 :=
  Slice.close (Slice.join
(Slice.join
(Slice.join
p4329967290
(Slice.join
p4330489530
p4331042490))
(Slice.join
(Slice.join
p4331595450
p4332179130)
(Slice.join
p4332762810
p4333377210)))
(Slice.join
(Slice.join
p4333991610
(Slice.join
p4334606010
p4335220410))
(Slice.join
(Slice.join
p4335834810
p4336449210)
(Slice.join
p4337063610
p4337678010)))) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem hot4 : Closed 17 257 65537 707620907952579050601883676421846266016004186688 730862330048108914069287003121097155562904551424 43000000 52999999 :=
  Slice.close (Slice.join
(Slice.join
(Slice.join
p4337967270
(Slice.join
p4338581670
p4339196070))
(Slice.join
p4339810470
(Slice.join
p4340424870
p4341223590)))
(Slice.join
(Slice.join
p4342083750
(Slice.join
p4342943910
p4343804070))
(Slice.join
(Slice.join
p4344725670
p4345647270)
(Slice.join
p4346568870
p4347490470)))) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem hot5 : Closed 17 257 65537 708936460146665646647208393027464240896017414881 730862330048108914069287003121097155562904551424 53000000 63999999 :=
  Slice.close (Slice.join
(Slice.join
(Slice.join
p4347967290
p4348950330)
(Slice.join
p4349933370
(Slice.join
p4350977850
p4352022330)))
(Slice.join
(Slice.join
p4353066810
(Slice.join
p4354172730
p4355278650))
(Slice.join
p4356384570
(Slice.join
p4357490490
p4358657850)))) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem hot6 : Closed 17 257 65537 710398184806761864475346967033706435207143223984 730862330048108914069287003121097155562904551424 64000000 76999999 :=
  Slice.close (Slice.join
(Slice.join
(Slice.join
p4358967270
p4360134630)
(Slice.join
p4361301990
(Slice.join
p4362469350
p4363698150)))
(Slice.join
(Slice.join
p4364926950
(Slice.join
p4366155750
p4367384550))
(Slice.join
p4368613350
(Slice.join
p4369842150
p4371070950)))) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem hot7 : Closed 17 257 65537 712079168165872514977706327140884958664937904452 730862330048108914069287003121097155562904551424 77000000 91999999 :=
  Slice.close (Slice.join
(Slice.join
(Slice.join
p4371967290
(Slice.join
p4373196090
p4374424890))
(Slice.join
p4375653690
(Slice.join
p4376882490
p4378111290)))
(Slice.join
(Slice.join
p4379340090
(Slice.join
p4380568890
p4381797690))
(Slice.join
(Slice.join
p4383026490
p4384255290)
(Slice.join
p4385484090
p4386712890)))) (by decide) (by decide)

end Zed12.Fermat

namespace Zed12.Fermat

set_option maxRecDepth 10000 in
theorem hot8 : Closed 17 257 65537 713906323990992787262879544648687701553845165830 730862330048108914069287003121097155562904551424 92000000 108999999 :=
  Slice.close (Slice.join
(Slice.join
(Slice.join
speed4386967290
speed4388933370)
(Slice.join
speed4390899450
speed4392865530))
(Slice.join
(Slice.join
speed4394831610
speed4396797690)
(Slice.join
speed4398763770
(Slice.join
speed4400729850
speed4402695930)))) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem hot9 : Closed 17 257 65537 715952738515127492222273548257426773589421298574 730862330048108914069287003121097155562904551424 109000000 126999999 :=
  Slice.close (Slice.join
(Slice.join
(Slice.join
speed4403967270
speed4405933350)
(Slice.join
speed4407899430
(Slice.join
speed4409865510
speed4411831590)))
(Slice.join
(Slice.join
speed4413797670
speed4415763750)
(Slice.join
speed4417729830
(Slice.join
speed4419695910
speed4421661990)))) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem hot10 : Closed 17 257 65537 717999153039262197181667551866165845624997431318 730862330048108914069287003121097155562904551424 127000000 146999999 :=
  Slice.close (Slice.join
(Slice.join
(Slice.join
speed4421967270
speed4423933350)
(Slice.join
speed4425899430
(Slice.join
speed4427865510
speed4429831590)))
(Slice.join
(Slice.join
speed4431797670
(Slice.join
speed4433763750
speed4435729830))
(Slice.join
speed4437695910
(Slice.join
speed4439661990
speed4441628070)))) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem hot11 : Closed 17 257 65537 720118653796401713032468484175217027376129854518 730862330048108914069287003121097155562904551424 147000000 164999999 :=
  Slice.close (Slice.join
(Slice.join
(Slice.join
speed4441967280
speed4443933360)
(Slice.join
speed4445899440
(Slice.join
speed4447865520
speed4449831600)))
(Slice.join
(Slice.join
speed4451797680
speed4453763760)
(Slice.join
speed4455729840
(Slice.join
speed4457695920
speed4459662000)))) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem hot12 : Closed 17 257 65537 722091982087531607100455559083643989696149696806 730862330048108914069287003121097155562904551424 165000000 180999999 :=
  Slice.close (Slice.join
(Slice.join
(Slice.join
speed4459967280
speed4461933360)
(Slice.join
speed4463899440
speed4465865520))
(Slice.join
(Slice.join
speed4467831600
speed4469797680)
(Slice.join
speed4471763760
(Slice.join
speed4473729840
speed4475695920)))) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem hot13 : Closed 17 257 65537 723772965446642257602814919190822513153944377275 730862330048108914069287003121097155562904551424 181000000 195999999 :=
  Slice.close (Slice.join
(Slice.join
(Slice.join
speed4475967270
speed4477933350)
(Slice.join
speed4479899430
speed4481865510))
(Slice.join
(Slice.join
speed4483831590
speed4485797670)
(Slice.join
speed4487763750
speed4489729830))) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem hot14 : Closed 17 257 65537 725453948805752908105174279298001036611739057743 730862330048108914069287003121097155562904551424 196000000 208999999 :=
  Slice.close (Slice.join
(Slice.join
speed4490967270
(Slice.join
speed4492933350
speed4494899430))
(Slice.join
(Slice.join
speed4496865510
speed4498831590)
(Slice.join
speed4500797670
speed4502763750))) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem hot15 : Closed 17 257 65537 726769500999839504150498995903619011491752285936 730862330048108914069287003121097155562904551424 209000000 219999999 :=
  Slice.close (Slice.join
(Slice.join
speed4503967290
(Slice.join
speed4505933370
speed4507899450))
(Slice.join
speed4509865530
(Slice.join
speed4511831610
speed4513797690))) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem hot16 : Closed 17 257 65537 728011966960921289304416783808924876656209223673 730862330048108914069287003121097155562904551424 220000000 229999999 :=
  Slice.close (Slice.join
(Slice.join
speed4514967270
(Slice.join
speed4516933350
speed4518899430))
(Slice.join
speed4520865510
(Slice.join
speed4522831590
speed4524797670))) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem hot17 : Closed 17 257 65537 729181346688998263566927643013918632105109870955 730862330048108914069287003121097155562904551424 230000000 239999999 :=
  Slice.close (Slice.join
(Slice.join
speed4524967290
(Slice.join
speed4526933370
speed4528899450))
(Slice.join
speed4530865530
(Slice.join
speed4532831610
speed4534797690))) (by decide) (by decide)

end Zed12.Fermat

namespace Zed12.Fermat

set_option maxRecDepth 10000 in
theorem warm : Closed 17 257 65537 9887923813067800438147969543933868408203124 10842021724855044340074528008699417114257812 245000000 300000000 :=
  Slice.close (Slice.join
(Slice.join
(Slice.join
(Slice.join
half4539967290
half4542670650)
(Slice.join
half4545374010
(Slice.join
half4548077370
half4550780730)))
(Slice.join
(Slice.join
half4553484090
half4556187450)
(Slice.join
half4558890810
(Slice.join
half4561594170
half4564297530))))
(Slice.join
(Slice.join
(Slice.join
half4567000890
half4569704250)
(Slice.join
half4572407610
(Slice.join
half4575110970
half4577814330)))
(Slice.join
(Slice.join
half4580517690
(Slice.join
half4583221050
half4585924410))
(Slice.join
half4588627770
(Slice.join
half4591331130
half4594034490))))) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem cool : Closed 17 257 65537 16774776012695724602963309735059738159179 17347234759768070944119244813919067382812 2998000000 3268000000 :=
  Slice.close (Slice.join
(Slice.join
(Slice.join
(Slice.join
(Slice.join
half7292967270
half7299602790)
(Slice.join
half7306238310
(Slice.join
half7312873830
half7319509350)))
(Slice.join
(Slice.join
half7326144870
half7332780390)
(Slice.join
half7339415910
(Slice.join
half7346051430
half7352686950))))
(Slice.join
(Slice.join
(Slice.join
half7359322470
half7365957990)
(Slice.join
half7372593510
(Slice.join
half7379229030
half7385864550)))
(Slice.join
(Slice.join
half7392500070
half7399135590)
(Slice.join
half7405771110
(Slice.join
half7412406630
half7419042150)))))
(Slice.join
(Slice.join
(Slice.join
(Slice.join
half7425677670
half7432313190)
(Slice.join
half7438948710
(Slice.join
half7445584230
half7452219750)))
(Slice.join
(Slice.join
half7458855270
half7465490790)
(Slice.join
half7472126310
(Slice.join
half7478761830
half7485397350))))
(Slice.join
(Slice.join
(Slice.join
half7492032870
half7498668390)
(Slice.join
half7505303910
(Slice.join
half7511939430
half7518574950)))
(Slice.join
(Slice.join
half7525210470
(Slice.join
half7531845990
half7538481510))
(Slice.join
half7545117030
(Slice.join
half7551752550
half7558388070)))))) (by decide) (by decide)

end Zed12.Fermat

namespace Zed12.Fermat

theorem cold : Closed 17 257 65537 1000000000000000000000000000000000000000000000000000000000 18758318447710200939817546252699930140608038935405193546400412618347168378388480 19199984 8589934592 :=
  along coldLower coldUpper

theorem exclude {y z w : ℕ} (h : Frame 17 257 65537 y z w) : False := by
  have hu := fermatFloor h
  have hg : gap (A5 17 257 65537) (C5 17 257 65537) y + 4294967296 = 1*y :=
    h.gap_formula
  have hv : gap (A5 17 257 65537) (C5 17 257 65537) y ≤ 8589934592 := h.gap_lt.le
  exact assemble
    hot0 cold hot1 hot2 hot3 hot4 hot5 hot6 hot7 hot8 hot9 hot10 hot11 hot12 hot13 hot14 hot15 hot16 hot17 warm blue cool red
    y z w h h.rad_pos (h.rad_le hv) (by omega) hv

end Zed12.Fermat

namespace Zed12.Second

theorem clearlow : ClearBlock 17 257 65539 4295098365 4295098368 1431699450 1431945210 :=
  (clear_join
(clear_join
(clear_join
w1431699450
w1431730170)
(clear_join
w1431760890
w1431791610))
(clear_join
(clear_join
w1431822330
w1431853050)
(clear_join
w1431883770
w1431914490)))

theorem secondFloor {y z w : ℕ} (f : Frame 17 257 65539 y z w) : 1431939456 ≤ y := by
  have hy : 4295098368 < 3*y := f.sixth.lo
  exact le_trans (by decide) (f.outside clearlow (by omega) (by omega))

theorem clearmoss : ClearBlock 17 257 65539 4295098365 4295098368 1433429430 1433613750 :=
  (clear_join
(clear_join
w1433429430
(clear_join
w1433460150
w1433490870))
(clear_join
w1433521590
(clear_join
w1433552310
w1433583030)))

theorem moss : Closed 17 257 65539 695262214219828889900973119499255342678184720428 731085398759020914722369210829921495981266793300 5189998 5700000 := by
  apply Slice.close (x := 1433429430) (t := 1433613750) _ (by decide) (by decide)
  exact fun y _ _ f _ _ hx ht => ht.not_ge (f.outside clearmoss (by omega) hx)

theorem clearlime : ClearBlock 17 257 65539 4295098365 4295098368 1441049430 1441387350 :=
  (clear_join
(clear_join
(clear_join
w1441049430
w1441080150)
(clear_join
w1441110870
(clear_join
w1441141590
w1441172310)))
(clear_join
(clear_join
w1441203030
(clear_join
w1441233750
w1441264470))
(clear_join
w1441295190
(clear_join
w1441325910
w1441356630))))

theorem lime : Closed 17 257 65539 1037117726905158604431397088293781079635105259 1060447573522657059745804793756422371815036053 28049998 29040000 := by
  apply Slice.close (x := 1441049430) (t := 1441387350) _ (by decide) (by decide)
  exact fun y _ _ f _ _ hx ht => ht.not_ge (f.outside clearlime (by omega) hx)

theorem clearcyan : ClearBlock 17 257 65539 4295098365 4295098368 1447289430 1447873110 :=
  (clear_join
(clear_join
(clear_join
(clear_join
w1447289430
w1447320150)
(clear_join
w1447350870
w1447381590))
(clear_join
(clear_join
w1447412310
w1447443030)
(clear_join
w1447473750
(clear_join
w1447504470
w1447535190))))
(clear_join
(clear_join
(clear_join
w1447565910
w1447596630)
(clear_join
w1447627350
(clear_join
w1447658070
w1447688790)))
(clear_join
(clear_join
w1447719510
w1447750230)
(clear_join
w1447780950
(clear_join
w1447811670
w1447842390)))))

theorem cyan : Closed 17 257 65539 1037117726905158604431397088293781079635105259 1060447573522657059745804793756422371815036053 46769998 48480000 := by
  apply Slice.close (x := 1447289430) (t := 1447873110) _ (by decide) (by decide)
  exact fun y _ _ f _ _ hx ht => ht.not_ge (f.outside clearcyan (by omega) hx)

end Zed12.Second

namespace Zed12.Second

set_option maxRecDepth 10000 in
theorem bronze : Closed 17 257 65539 9898765834792655482488044071942567825317382 10842021724855044340074528008699417114257812 2270999998 2499000000 :=
  Slice.close (Slice.join
(Slice.join
(Slice.join
(Slice.join
g2188699440
g2192631600)
(Slice.join
g2196563760
(Slice.join
g2200495920
g2204428080)))
(Slice.join
(Slice.join
g2208360240
g2212292400)
(Slice.join
g2216224560
(Slice.join
g2220156720
g2224088880))))
(Slice.join
(Slice.join
(Slice.join
g2228021040
g2231953200)
(Slice.join
g2235885360
(Slice.join
g2239817520
g2243749680)))
(Slice.join
(Slice.join
g2247681840
g2251614000)
(Slice.join
g2255546160
(Slice.join
g2259478320
g2263410480))))) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem silver : Closed 17 257 65539 9898765834792655482488044071942567825317382 10842021724855044340074528008699417114257812 2499000001 3030000000 :=
  Slice.close (Slice.join
(Slice.join
(Slice.join
(Slice.join
(Slice.join
g2264699430
g2268631590)
(Slice.join
g2272563750
(Slice.join
g2276495910
g2280428070)))
(Slice.join
(Slice.join
g2284360230
(Slice.join
g2288292390
g2292224550))
(Slice.join
g2296156710
(Slice.join
g2300088870
g2304021030))))
(Slice.join
(Slice.join
(Slice.join
g2307953190
(Slice.join
g2311885350
g2315817510))
(Slice.join
g2319749670
(Slice.join
g2323681830
g2327613990)))
(Slice.join
(Slice.join
g2331546150
(Slice.join
g2335478310
g2339410470))
(Slice.join
g2343342630
(Slice.join
g2347274790
g2351206950)))))
(Slice.join
(Slice.join
(Slice.join
(Slice.join
g2355139110
g2359071270)
(Slice.join
g2363003430
(Slice.join
g2366935590
g2370867750)))
(Slice.join
(Slice.join
g2374799910
(Slice.join
g2378732070
g2382664230))
(Slice.join
g2386596390
(Slice.join
g2390528550
g2394460710))))
(Slice.join
(Slice.join
(Slice.join
g2398392870
(Slice.join
g2402325030
g2406257190))
(Slice.join
g2410189350
(Slice.join
g2414121510
g2418053670)))
(Slice.join
(Slice.join
g2421985830
(Slice.join
g2425917990
g2429850150))
(Slice.join
g2433782310
(Slice.join
g2437714470
g2441646630)))))) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem copper : Closed 17 257 65539 9952975943416930704188416711986064910888671 10842021724855044340074528008699417114257812 3030000001 3570000000 :=
  Slice.close (Slice.join
(Slice.join
(Slice.join
(Slice.join
(Slice.join
g2441699430
g2445631590)
(Slice.join
g2449563750
(Slice.join
g2453495910
g2457428070)))
(Slice.join
(Slice.join
g2461360230
(Slice.join
g2465292390
g2469224550))
(Slice.join
g2473156710
(Slice.join
g2477088870
g2481021030))))
(Slice.join
(Slice.join
(Slice.join
g2484953190
(Slice.join
g2488885350
g2492817510))
(Slice.join
g2496749670
(Slice.join
g2500681830
g2504613990)))
(Slice.join
(Slice.join
g2508546150
(Slice.join
g2512478310
g2516410470))
(Slice.join
g2520342630
(Slice.join
g2524274790
g2528206950)))))
(Slice.join
(Slice.join
(Slice.join
(Slice.join
g2532139110
g2536071270)
(Slice.join
g2540003430
(Slice.join
g2543935590
g2547867750)))
(Slice.join
(Slice.join
g2551799910
(Slice.join
g2555732070
g2559664230))
(Slice.join
g2563596390
(Slice.join
g2567528550
g2571460710))))
(Slice.join
(Slice.join
(Slice.join
g2575392870
(Slice.join
g2579325030
g2583257190))
(Slice.join
g2587189350
(Slice.join
g2591121510
g2595053670)))
(Slice.join
(Slice.join
g2598985830
(Slice.join
g2602917990
g2606850150))
(Slice.join
g2610782310
(Slice.join
g2614714470
g2618646630)))))) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem ivory : Closed 17 257 65539 10126448291014611413629609160125255584716796 10842021724855044340074528008699417114257812 3570000001 4305000000 :=
  Slice.close (Slice.join
(Slice.join
(Slice.join
(Slice.join
(Slice.join
g2621699430
(Slice.join
g2625631590
g2629563750))
(Slice.join
(Slice.join
g2633495910
g2637428070)
(Slice.join
g2641360230
g2645292390)))
(Slice.join
(Slice.join
(Slice.join
g2649224550
g2653156710)
(Slice.join
g2657088870
g2661021030))
(Slice.join
(Slice.join
g2664953190
g2668885350)
(Slice.join
g2672817510
g2676749670))))
(Slice.join
(Slice.join
(Slice.join
(Slice.join
g2680681830
g2684613990)
(Slice.join
g2688546150
g2692478310))
(Slice.join
(Slice.join
g2696410470
g2700342630)
(Slice.join
g2704274790
g2708206950)))
(Slice.join
(Slice.join
(Slice.join
g2712139110
g2716071270)
(Slice.join
g2720003430
g2723935590))
(Slice.join
(Slice.join
g2727867750
g2731799910)
(Slice.join
g2735732070
g2739664230)))))
(Slice.join
(Slice.join
(Slice.join
(Slice.join
(Slice.join
g2743596390
g2747528550)
(Slice.join
g2751460710
g2755392870))
(Slice.join
(Slice.join
g2759325030
g2763257190)
(Slice.join
g2767189350
g2771121510)))
(Slice.join
(Slice.join
(Slice.join
g2775053670
g2778985830)
(Slice.join
g2782917990
g2786850150))
(Slice.join
(Slice.join
g2790782310
g2794714470)
(Slice.join
g2798646630
g2802578790))))
(Slice.join
(Slice.join
(Slice.join
(Slice.join
g2806510950
g2810443110)
(Slice.join
g2814375270
g2818307430))
(Slice.join
(Slice.join
g2822239590
g2826171750)
(Slice.join
g2830103910
g2834036070)))
(Slice.join
(Slice.join
(Slice.join
g2837968230
g2841900390)
(Slice.join
g2845832550
g2849764710))
(Slice.join
(Slice.join
g2853696870
g2857629030)
(Slice.join
g2861561190
g2865493350)))))) (by decide) (by decide)

end Zed12.Second

namespace Zed12.Second

set_option maxRecDepth 10000 in
theorem white : Closed 17 257 65539 9887923813067800438147969543933868408203124 10842021724855044340074528008699417114257812 77999998 94800000 :=
  Slice.close (Slice.join
(Slice.join
half1457699430
half1459051110)
(Slice.join
half1460402790
(Slice.join
half1461754470
half1463106150))) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem pale : Closed 17 257 65539 16844164951734796886739786714315414428710 17347234759768070944119244813919067382812 524999998 552000000 :=
  Slice.close (Slice.join
half1606699440
(Slice.join
half1609771440
half1612843440)) (by decide) (by decide)

end Zed12.Second

namespace Zed12.Second

theorem exclude {y z w : ℕ} (h : Frame 17 257 65539 y z w) : False := by
  have hu := secondFloor h
  have hg : gap (A5 17 257 65539) (C5 17 257 65539) y + 4295098368 = 3*y :=
    h.gap_formula
  have hv : gap (A5 17 257 65539) (C5 17 257 65539) y ≤ 8590196736 := h.gap_lt.le
  exact assemble
    black moss lime cyan white navy pale teal bronze silver copper ivory
    y z w h h.rad_pos (h.rad_le hv) (by omega) hv

end Zed12.Second

namespace Zed12.Third

set_option maxRecDepth 10000 in
theorem short : Closed 17 257 65543 65117568855912849260712923176326159301 69644458669425507230709008744733860216 1701000000 1855000000 :=
  Slice.close (Slice.join
g856622910
(Slice.join
g864487230
g872351550)) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem last : Closed 17 257 65543 996820719111297636161056506131037029506133889 1060447573522657059745804793756422371815036053 3738000000 4305000000 :=
  Slice.close (Slice.join
(Slice.join
(Slice.join
g1147622910
g1155487230)
(Slice.join
g1163351550
(Slice.join
g1171215870
g1179080190)))
(Slice.join
(Slice.join
g1186944510
(Slice.join
g1194808830
g1202673150))
(Slice.join
g1210537470
(Slice.join
g1218401790
g1226266110)))) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem far : Closed 17 257 65543 9540979117872439019265584647655487060546874 10842021724855044340074528008699417114257812 194600000 290500000 :=
  Slice.close (Slice.join
(Slice.join
(Slice.join
g641422920
(Slice.join
g642405960
g643389000))
(Slice.join
(Slice.join
g644372040
g645355080)
(Slice.join
g646338120
g647321160)))
(Slice.join
(Slice.join
g648304200
(Slice.join
g649287240
g650270280))
(Slice.join
(Slice.join
g651253320
g652236360)
(Slice.join
g653219400
g654202440)))) (by decide) (by decide)

set_option maxRecDepth 10000 in
theorem shorter : Closed 17 257 65543 16826817716975028815795667469501495361327 17347234759768070944119244813919067382812 200900000 210700000 :=
  Slice.close (Slice.join
g642322920
g643305960) (by decide) (by decide)

end Zed12.Third

namespace Zed12.Third

theorem clearlow : ClearBlock 17 257 65543 4295360505 4295360512 613622910 614006910 :=
  (clear_join
(clear_join
(clear_join
w613622910
(clear_join
w613653630
w613684350))
(clear_join
w613715070
(clear_join
w613745790
w613776510)))
(clear_join
(clear_join
w613807230
(clear_join
w613837950
w613868670))
(clear_join
(clear_join
w613899390
w613930110)
(clear_join
w613960830
w613991550))))

theorem thirdFloor {y z w : ℕ} (f : Frame 17 257 65543 y z w) : 614002931 ≤ y := by
  have hy : 4295360512 < 7*y := f.sixth.lo
  exact le_trans (by decide) (f.outside clearlow (by omega) (by omega))

theorem clearlower : ClearBlock 17 257 65543 4295360505 4295360512 615322920 615415080 :=
  (clear_join
w615322920
(clear_join
w615353640
w615384360))

theorem lower : Closed 17 257 65543 1033936384184590633252159673912511812519660151 1060447573522657059745804793756422371815036053 11900000 12460000 := by
  apply Slice.close (x := 615322920) (t := 615415080) _ (by decide) (by decide)
  exact fun y _ _ f _ _ hx ht => ht.not_ge (f.outside clearlower (by omega) hx)

theorem clearnear : ClearBlock 17 257 65543 4295360505 4295360512 617622930 619435410 :=
  (clear_join
(clear_join
(clear_join
(clear_join
(clear_join
w617622930
(clear_join
w617653650
w617684370))
(clear_join
(clear_join
w617715090
w617745810)
(clear_join
w617776530
w617807250)))
(clear_join
(clear_join
w617837970
(clear_join
w617868690
w617899410))
(clear_join
(clear_join
w617930130
w617960850)
(clear_join
w617991570
w618022290))))
(clear_join
(clear_join
(clear_join
w618053010
(clear_join
w618083730
w618114450))
(clear_join
(clear_join
w618145170
w618175890)
(clear_join
w618206610
w618237330)))
(clear_join
(clear_join
(clear_join
w618268050
w618298770)
(clear_join
w618329490
w618360210))
(clear_join
(clear_join
w618390930
w618421650)
(clear_join
w618452370
w618483090)))))
(clear_join
(clear_join
(clear_join
(clear_join
w618513810
(clear_join
w618544530
w618575250))
(clear_join
(clear_join
w618605970
w618636690)
(clear_join
w618667410
w618698130)))
(clear_join
(clear_join
(clear_join
w618728850
w618759570)
(clear_join
w618790290
w618821010))
(clear_join
(clear_join
w618851730
w618882450)
(clear_join
w618913170
w618943890))))
(clear_join
(clear_join
(clear_join
w618974610
(clear_join
w619005330
w619036050))
(clear_join
(clear_join
w619066770
w619097490)
(clear_join
w619128210
w619158930)))
(clear_join
(clear_join
(clear_join
w619189650
w619220370)
(clear_join
w619251090
w619281810))
(clear_join
(clear_join
w619312530
w619343250)
(clear_join
w619373970
w619404690))))))

theorem near : Closed 17 257 65543 9432558900623888575864839367568492889404296 10842021724855044340074528008699417114257812 28000000 40600000 := by
  apply Slice.close (x := 617622930) (t := 619435410) _ (by decide) (by decide)
  exact fun y _ _ f _ _ hx ht => ht.not_ge (f.outside clearnear (by omega) hx)

theorem tiny : Closed 17 257 65543 39079456876112732386928732214357046665035587 39275836056394705916511288657645273030186520 28000000 40600000 := by
  apply Slice.close (x := 617622930) (t := 619435410) _ (by decide) (by decide)
  exact fun y _ _ f _ _ hx ht => ht.not_ge (f.outside clearnear (by omega) hx)

end Zed12.Third

namespace Zed12.Third

theorem exclude {y z w : ℕ} (h : Frame 17 257 65543 y z w) : False := by
  have hu := thirdFloor h
  have hg : gap (A5 17 257 65543) (C5 17 257 65543) y + 4295360512 = 7*y :=
    h.gap_formula
  have hv : gap (A5 17 257 65543) (C5 17 257 65543) y ≤ 8590721024 := h.gap_lt.le
  exact assemble
    extra lower near tiny highEnd far shorter deep short last
    y z w h h.rad_pos (h.rad_le hv) (by omega) hv

end Zed12.Third

namespace Zed12.Roll

theorem batch257 : Grid.Void 17 257 65544 262144 :=
  (Grid.Void.join
(Grid.Void.join
(Grid.Void.join
(Grid.Void.join
(Grid.Void.join
close257_65557
(Grid.Void.join
close257_65563
close257_65579))
(Grid.Void.join
close257_65599
(Grid.Void.join
close257_65609
close257_65617)))
(Grid.Void.join
(Grid.Void.join
close257_65629
(Grid.Void.join
close257_65647
close257_65677))
(Grid.Void.join
close257_65699
(Grid.Void.join
close257_65713
close257_65719))))
(Grid.Void.join
(Grid.Void.join
(Grid.Void.join
close257_65729
(Grid.Void.join
close257_65789
close257_65827))
(Grid.Void.join
close257_65839
(Grid.Void.join
close257_65867
close257_65929)))
(Grid.Void.join
(Grid.Void.join
close257_66337
(Grid.Void.join
close257_67139
close257_68743))
(Grid.Void.join
(Grid.Void.join
close257_71963
close257_78427)
(Grid.Void.join
close257_86753
close257_91367)))))
(Grid.Void.join
(Grid.Void.join
(Grid.Void.join
(Grid.Void.join
close257_99707
(Grid.Void.join
close257_108127
close257_116849))
(Grid.Void.join
close257_117203
(Grid.Void.join
close257_123503
close257_129959)))
(Grid.Void.join
(Grid.Void.join
close257_136397
(Grid.Void.join
close257_142873
close257_149417))
(Grid.Void.join
close257_155719
(Grid.Void.join
close257_162629
close257_168887))))
(Grid.Void.join
(Grid.Void.join
(Grid.Void.join
close257_175327
(Grid.Void.join
close257_181927
close257_188369))
(Grid.Void.join
close257_194963
(Grid.Void.join
close257_201709
close257_208409)))
(Grid.Void.join
(Grid.Void.join
close257_214939
(Grid.Void.join
close257_221737
close257_228457))
(Grid.Void.join
(Grid.Void.join
close257_235273
close257_242227)
(Grid.Void.join
close257_249079
close257_255659))))))

theorem batch263 : Grid.Void 17 263 9582 38327 :=
  (Grid.Void.join
(Grid.Void.join
(Grid.Void.join
close263_9587
(Grid.Void.join
close263_9613
close263_9649))
(Grid.Void.join
close263_9719
(Grid.Void.join
close263_9857
close263_10139)))
(Grid.Void.join
(Grid.Void.join
close263_10709
(Grid.Void.join
close263_11839
close263_14107))
(Grid.Void.join
(Grid.Void.join
close263_18637
close263_26017)
(Grid.Void.join
close263_27697
close263_35107))))

theorem batch269 : Grid.Void 17 269 5278 21111 :=
  (Grid.Void.join
(Grid.Void.join
(Grid.Void.join
close269_5279
(Grid.Void.join
close269_5297
close269_5323))
(Grid.Void.join
close269_5387
(Grid.Void.join
close269_5503
close269_5737)))
(Grid.Void.join
(Grid.Void.join
close269_6197
(Grid.Void.join
close269_7127
close269_8999))
(Grid.Void.join
close269_12739
(Grid.Void.join
close269_19867
close269_20219))))

theorem batch277 : Grid.Void 17 277 3365 13459 :=
  (Grid.Void.join
(Grid.Void.join
(Grid.Void.join
close277_3373
close277_3389)
(Grid.Void.join
close277_3433
close277_3517))
(Grid.Void.join
(Grid.Void.join
close277_3677
close277_4003)
(Grid.Void.join
close277_4643
(Grid.Void.join
close277_5923
close277_8513))))

theorem batch283 : Grid.Void 17 283 2674 10696 :=
  (Grid.Void.join
(Grid.Void.join
(Grid.Void.join
close283_2677
close283_2683)
(Grid.Void.join
close283_2693
(Grid.Void.join
close283_2713
close283_2753)))
(Grid.Void.join
(Grid.Void.join
close283_2833
(Grid.Void.join
close283_2999
close283_3329))
(Grid.Void.join
close283_3989
(Grid.Void.join
close283_5309
close283_7949))))

theorem batch293 : Grid.Void 17 293 2021 8082 :=
  (Grid.Void.join
(Grid.Void.join
(Grid.Void.join
close293_2027
close293_2039)
(Grid.Void.join
close293_2063
close293_2113))
(Grid.Void.join
(Grid.Void.join
close293_2207
close293_2399)
(Grid.Void.join
close293_2797
(Grid.Void.join
close293_3583
close293_5147))))

theorem batch313 : Grid.Void 17 313 1402 5606 :=
  (Grid.Void.join
(Grid.Void.join
(Grid.Void.join
close313_1409
close313_1423)
(Grid.Void.join
close313_1447
close313_1493))
(Grid.Void.join
(Grid.Void.join
close313_1597
close313_1823)
(Grid.Void.join
close313_2267
(Grid.Void.join
close313_3137
close313_4877))))

theorem batch317 : Grid.Void 17 317 1327 5305 :=
  (Grid.Void.join
(Grid.Void.join
close317_1367
(Grid.Void.join
close317_1409
close317_1493))
(Grid.Void.join
(Grid.Void.join
close317_1663
close317_2003)
(Grid.Void.join
close317_2683
close317_4049)))

theorem batch337 : Grid.Void 17 337 1062 4248 :=
  (Grid.Void.join
(Grid.Void.join
(Grid.Void.join
close337_1063
close337_1069)
(Grid.Void.join
close337_1087
close337_1117))
(Grid.Void.join
(Grid.Void.join
close337_1187
close337_1319)
(Grid.Void.join
close337_1579
(Grid.Void.join
close337_2099
close337_3137))))

theorem batch347 : Grid.Void 17 347 974 3894 :=
  (Grid.Void.join
(Grid.Void.join
(Grid.Void.join
close347_977
close347_983)
(Grid.Void.join
close347_997
close347_1033))
(Grid.Void.join
(Grid.Void.join
close347_1093
close347_1213)
(Grid.Void.join
close347_1453
(Grid.Void.join
close347_1933
close347_2897))))

theorem batch349 : Grid.Void 17 349 958 3832 :=
  (Grid.Void.join
(Grid.Void.join
(Grid.Void.join
close349_967
close349_977)
(Grid.Void.join
close349_997
close349_1039))
(Grid.Void.join
(Grid.Void.join
close349_1129
close349_1303)
(Grid.Void.join
close349_1657
(Grid.Void.join
close349_2357
close349_3767))))

theorem batch353 : Grid.Void 17 353 929 3716 :=
  (Grid.Void.join
(Grid.Void.join
(Grid.Void.join
close353_929
close353_937)
(Grid.Void.join
close353_947
close353_967))
(Grid.Void.join
(Grid.Void.join
close353_1009
close353_1093)
(Grid.Void.join
close353_1277
(Grid.Void.join
close353_1627
close353_2333))))

theorem batch359 : Grid.Void 17 359 890 3560 :=
  (Grid.Void.join
(Grid.Void.join
close359_907
(Grid.Void.join
close359_929
close359_977))
(Grid.Void.join
(Grid.Void.join
close359_1069
close359_1249)
(Grid.Void.join
close359_1609
close359_2333)))

theorem batch367 : Grid.Void 17 367 845 3377 :=
  (Grid.Void.join
(Grid.Void.join
(Grid.Void.join
close367_853
close367_863)
(Grid.Void.join
close367_883
close367_929))
(Grid.Void.join
(Grid.Void.join
close367_1019
close367_1213)
(Grid.Void.join
close367_1583
close367_2333)))

theorem batch373 : Grid.Void 17 373 814 3256 :=
  (Grid.Void.join
(Grid.Void.join
(Grid.Void.join
close373_823
close373_839)
(Grid.Void.join
close373_877
close373_947))
(Grid.Void.join
(Grid.Void.join
close373_1087
close373_1367)
(Grid.Void.join
close373_1933
close373_3067)))

theorem batch379 : Grid.Void 17 379 787 3147 :=
  (Grid.Void.join
(Grid.Void.join
(Grid.Void.join
close379_787
close379_797)
(Grid.Void.join
close379_809
close379_839))
(Grid.Void.join
(Grid.Void.join
close379_907
close379_1033)
(Grid.Void.join
close379_1283
(Grid.Void.join
close379_1783
close379_2797))))

theorem batch383 : Grid.Void 17 383 771 3081 :=
  (Grid.Void.join
(Grid.Void.join
(Grid.Void.join
close383_773
close383_787)
(Grid.Void.join
close383_809
close383_853))
(Grid.Void.join
(Grid.Void.join
close383_937
close383_1109)
(Grid.Void.join
close383_1453
close383_2137)))

theorem batch389 : Grid.Void 17 389 747 2988 :=
  (Grid.Void.join
(Grid.Void.join
(Grid.Void.join
close389_757
close389_769)
(Grid.Void.join
close389_797
close389_853))
(Grid.Void.join
(Grid.Void.join
close389_967
close389_1193)
(Grid.Void.join
close389_1657
close389_2579)))

theorem batch397 : Grid.Void 17 397 719 2876 :=
  (Grid.Void.join
(Grid.Void.join
(Grid.Void.join
close397_719
close397_727)
(Grid.Void.join
close397_739
close397_769))
(Grid.Void.join
(Grid.Void.join
close397_823
close397_929)
(Grid.Void.join
close397_1153
(Grid.Void.join
close397_1597
close397_2477))))

theorem batch97 : Grid.Void 19 97 9217 36864 :=
  (Grid.Void.join
(Grid.Void.join
(Grid.Void.join
close97_9227
(Grid.Void.join
close97_9239
close97_9277))
(Grid.Void.join
close97_9343
(Grid.Void.join
close97_9473
close97_9733)))
(Grid.Void.join
(Grid.Void.join
close97_10253
(Grid.Void.join
close97_11299
close97_13397))
(Grid.Void.join
(Grid.Void.join
close97_17579
close97_25037)
(Grid.Void.join
close97_25943
close97_33487))))

theorem batch103 : Grid.Void 19 103 1399 5596 :=
  (Grid.Void.join
(Grid.Void.join
(Grid.Void.join
close103_1399
close103_1409)
(Grid.Void.join
close103_1423
close103_1453))
(Grid.Void.join
(Grid.Void.join
close103_1523
close103_1657)
(Grid.Void.join
close103_1933
(Grid.Void.join
close103_2477
close103_3557))))

end Zed12.Roll

open Zed12 Zed12.Roll
open Finset

theorem Conjectures.OddPerfect.ZelinskyZ12 : (
open scoped Classical in
let σ := fun n : ℕ => ∑ d ∈ n.divisors, d
let prim := fun n : ℕ => 2*n ≤ σ n ∧ ∀ d ∈ n.properDivisors, σ d < 2*d
let rad := fun n : ℕ => ∏ p ∈ n.primeFactors, p
let P := fun n p : ℕ => p^(n.factorization p+1)
∀ n : ℕ, 2 ≤ n → Odd n → 3 ∣ n → n.primeFactors.card = 8 → prim n →
 ∃ p ∈ n.primeFactors, P n p < 2*rad n
) := by
  exact conclude (Z11.classify_all fun _ _ _ h => Z11.clear_all h)
    (reduce_frame (Roll.empty (fun _ _ _ h => Fermat.exclude h)
      (fun _ _ _ h => Second.exclude h) (fun _ _ _ h => Third.exclude h)
      batch257 batch263 batch269 batch277 batch283 batch293 batch313 batch317 batch337 batch347 batch349 batch353 batch359 batch367 batch373 batch379 batch383 batch389 batch397 batch97 batch103))

