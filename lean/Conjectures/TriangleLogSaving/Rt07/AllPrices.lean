import Conjectures.TriangleLogSaving.Rt07.Prices0
import Conjectures.TriangleLogSaving.Rt07.Prices1
import Conjectures.TriangleLogSaving.Rt07.Prices2
import Conjectures.TriangleLogSaving.Rt07.Prices3
import Conjectures.TriangleLogSaving.Rt07.Prices4
import Conjectures.TriangleLogSaving.Rt07.Prices5
import Conjectures.TriangleLogSaving.Rt07.Prices6
import Conjectures.TriangleLogSaving.Rt07.Prices7
import Conjectures.TriangleLogSaving.Rt07.Prices8
import Conjectures.TriangleLogSaving.Rt07.Prices9
import Conjectures.TriangleLogSaving.Rt07.Prices10
import Conjectures.TriangleLogSaving.Rt07.Prices11
import Conjectures.TriangleLogSaving.Rt07.Prices12
import Conjectures.TriangleLogSaving.Rt07.Prices13
import Conjectures.TriangleLogSaving.Rt07.Prices14
import Conjectures.TriangleLogSaving.Rt07.Prices15
import Conjectures.TriangleLogSaving.Rt07.Prices16
import Conjectures.TriangleLogSaving.Rt07.Prices17
import Conjectures.TriangleLogSaving.Rt07.Prices18
import Conjectures.TriangleLogSaving.Rt07.Prices19
import Conjectures.TriangleLogSaving.Rt07.Prices20
import Conjectures.TriangleLogSaving.Rt07.Prices21
import Conjectures.TriangleLogSaving.Rt07.Prices22
import Conjectures.TriangleLogSaving.Rt07.Prices23
import Conjectures.TriangleLogSaving.Rt07.Prices24
import Conjectures.TriangleLogSaving.Rt07.Prices25
import Conjectures.TriangleLogSaving.Rt07.Prices26

namespace Crossing
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem allPrices : Window Fits 0 count :=
  (spanWindow Fits 0 435 1356
  (spanWindow Fits 0 254 435
  (spanWindow Fits 0 224 254
  (spanWindow Fits 0 43 224
  prices0 (spanWindow Fits 43 156 224
  prices43 prices156)) (spanWindow Fits 224 234 254
  prices224 (spanWindow Fits 234 244 254
  prices234 prices244))) (spanWindow Fits 254 284 435
  (spanWindow Fits 254 264 284
  prices254 (spanWindow Fits 264 274 284
  prices264 prices274)) (spanWindow Fits 284 418 435
  (spanWindow Fits 284 326 418
  prices284 prices326) (spanWindow Fits 418 429 435
  prices418 prices429)))) (spanWindow Fits 435 851 1356
  (spanWindow Fits 435 578 851
  (spanWindow Fits 435 441 578
  prices435 (spanWindow Fits 441 452 578
  prices441 prices452)) (spanWindow Fits 578 786 851
  (spanWindow Fits 578 704 786
  prices578 prices704) (spanWindow Fits 786 807 851
  prices786 prices807))) (spanWindow Fits 851 1094 1356
  (spanWindow Fits 851 977 1094
  prices851 (spanWindow Fits 977 1039 1094
  prices977 prices1039)) (spanWindow Fits 1094 1232 1356
  (spanWindow Fits 1094 1147 1232
  prices1094 prices1147) (spanWindow Fits 1232 1349 1356
  prices1232 prices1349)))))
end Crossing
