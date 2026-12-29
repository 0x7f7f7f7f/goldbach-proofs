import Conjectures.TriangleLogSaving.Rt07.Slices

noncomputable section
namespace Crossing
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q326p0 : slice 326 [1,32,39,63] [19,20,21,22] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q326p4 : slice 326 [1,32,39,63] [23,24,25,26,27] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q326p9 : slice 326 [1,32,39,63] [28,29,30,31,32] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q326p14 : slice 326 [1,32,39,63] [33,34,35,36,37] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q326 : exam 326 = true :=
  useSlice 326 1 [32,39,63] (by decide +kernel)
    (mergeSlice 326 1 [32,39,63] [19,20,21,22,23,24,25,26,27] [28,29,30,31,32,33,34,35,36,37]
    (mergeSlice 326 1 [32,39,63] [19,20,21,22] [23,24,25,26,27]
    q326p0 q326p4) (mergeSlice 326 1 [32,39,63] [28,29,30,31,32] [33,34,35,36,37]
    q326p9 q326p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q327p0 : slice 327 [1,32,39,63] [19,20,21,22] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q327p4 : slice 327 [1,32,39,63] [23,24,25,26,27] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q327p9 : slice 327 [1,32,39,63] [28,29,30,31,32] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q327p14 : slice 327 [1,32,39,63] [33,34,35,36,37] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q327 : exam 327 = true :=
  useSlice 327 1 [32,39,63] (by decide +kernel)
    (mergeSlice 327 1 [32,39,63] [19,20,21,22,23,24,25,26,27] [28,29,30,31,32,33,34,35,36,37]
    (mergeSlice 327 1 [32,39,63] [19,20,21,22] [23,24,25,26,27]
    q327p0 q327p4) (mergeSlice 327 1 [32,39,63] [28,29,30,31,32] [33,34,35,36,37]
    q327p9 q327p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q328p0 : slice 328 [1,32,39,63] [19,20,21,22] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q328p4 : slice 328 [1,32,39,63] [23,24,25,26,27] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q328p9 : slice 328 [1,32,39,63] [28,29,30,31,32] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q328p14 : slice 328 [1,32,39,63] [33,34,35,36,37] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q328 : exam 328 = true :=
  useSlice 328 1 [32,39,63] (by decide +kernel)
    (mergeSlice 328 1 [32,39,63] [19,20,21,22,23,24,25,26,27] [28,29,30,31,32,33,34,35,36,37]
    (mergeSlice 328 1 [32,39,63] [19,20,21,22] [23,24,25,26,27]
    q328p0 q328p4) (mergeSlice 328 1 [32,39,63] [28,29,30,31,32] [33,34,35,36,37]
    q328p9 q328p14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q329 : exam 329 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q330 : exam 330 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q331 : exam 331 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q332 : exam 332 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q333 : exam 333 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q334 : exam 334 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q335 : exam 335 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q336 : exam 336 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q337 : exam 337 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q338 : exam 338 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q339 : exam 339 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q340 : exam 340 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q341 : exam 341 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q342 : exam 342 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q343 : exam 343 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q344 : exam 344 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q345 : exam 345 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q346 : exam 346 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q347 : exam 347 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q348 : exam 348 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q349 : exam 349 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q350 : exam 350 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q351 : exam 351 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q352 : exam 352 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q353 : exam 353 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q354 : exam 354 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q355 : exam 355 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q356 : exam 356 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q357 : exam 357 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q358 : exam 358 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q359 : exam 359 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q360 : exam 360 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q361 : exam 361 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q362 : exam 362 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q363 : exam 363 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q364 : exam 364 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q365 : exam 365 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q366 : exam 366 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q367 : exam 367 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q368 : exam 368 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q369 : exam 369 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q370 : exam 370 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q371 : exam 371 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q372 : exam 372 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q373 : exam 373 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q374 : exam 374 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q375 : exam 375 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q376 : exam 376 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q377 : exam 377 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q378 : exam 378 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q379 : exam 379 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q380 : exam 380 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q381 : exam 381 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q382 : exam 382 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q383 : exam 383 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q384 : exam 384 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q385 : exam 385 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q386 : exam 386 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q387 : exam 387 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q388 : exam 388 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q389 : exam 389 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q390 : exam 390 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q391 : exam 391 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q392 : exam 392 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q393 : exam 393 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q394 : exam 394 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q395 : exam 395 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q396 : exam 396 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q397 : exam 397 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q398 : exam 398 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q399 : exam 399 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q400 : exam 400 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q401 : exam 401 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q402 : exam 402 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q403 : exam 403 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q404 : exam 404 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q405 : exam 405 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q406 : exam 406 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q407 : exam 407 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q408 : exam 408 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q409 : exam 409 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q410p0 : slice 410 [5,17,43,60] [95,96,97] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q410p3 : slice 410 [5,17,43,60] [98,99,100] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q410p6 : slice 410 [5,17,43,60] [101,102,103] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q410p9 : slice 410 [5,17,43,60] [104,105,106,107] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q410 : exam 410 = true :=
  useSlice 410 5 [17,43,60] (by decide +kernel)
    (mergeSlice 410 5 [17,43,60] [95,96,97,98,99,100] [101,102,103,104,105,106,107]
    (mergeSlice 410 5 [17,43,60] [95,96,97] [98,99,100]
    q410p0 q410p3) (mergeSlice 410 5 [17,43,60] [101,102,103] [104,105,106,107]
    q410p6 q410p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q411p0 : slice 411 [5,17,43,60] [95,96,97] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q411p3 : slice 411 [5,17,43,60] [98,99,100] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q411p6 : slice 411 [5,17,43,60] [101,102,103] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q411p9 : slice 411 [5,17,43,60] [104,105,106,107] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q411 : exam 411 = true :=
  useSlice 411 5 [17,43,60] (by decide +kernel)
    (mergeSlice 411 5 [17,43,60] [95,96,97,98,99,100] [101,102,103,104,105,106,107]
    (mergeSlice 411 5 [17,43,60] [95,96,97] [98,99,100]
    q411p0 q411p3) (mergeSlice 411 5 [17,43,60] [101,102,103] [104,105,106,107]
    q411p6 q411p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q412p0 : slice 412 [5,17,43,60] [95,96,97] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q412p3 : slice 412 [5,17,43,60] [98,99,100] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q412p6 : slice 412 [5,17,43,60] [101,102,103] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q412p9 : slice 412 [5,17,43,60] [104,105,106,107] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q412 : exam 412 = true :=
  useSlice 412 5 [17,43,60] (by decide +kernel)
    (mergeSlice 412 5 [17,43,60] [95,96,97,98,99,100] [101,102,103,104,105,106,107]
    (mergeSlice 412 5 [17,43,60] [95,96,97] [98,99,100]
    q412p0 q412p3) (mergeSlice 412 5 [17,43,60] [101,102,103] [104,105,106,107]
    q412p6 q412p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q413p0 : slice 413 [5,17,43,60] [95,96,97] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q413p3 : slice 413 [5,17,43,60] [98,99,100] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q413p6 : slice 413 [5,17,43,60] [101,102,103] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q413p9 : slice 413 [5,17,43,60] [104,105,106,107] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q413 : exam 413 = true :=
  useSlice 413 5 [17,43,60] (by decide +kernel)
    (mergeSlice 413 5 [17,43,60] [95,96,97,98,99,100] [101,102,103,104,105,106,107]
    (mergeSlice 413 5 [17,43,60] [95,96,97] [98,99,100]
    q413p0 q413p3) (mergeSlice 413 5 [17,43,60] [101,102,103] [104,105,106,107]
    q413p6 q413p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q414p0 : slice 414 [5,17,43,60] [95,96,97] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q414p3 : slice 414 [5,17,43,60] [98,99,100] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q414p6 : slice 414 [5,17,43,60] [101,102,103] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q414p9 : slice 414 [5,17,43,60] [104,105,106,107] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q414 : exam 414 = true :=
  useSlice 414 5 [17,43,60] (by decide +kernel)
    (mergeSlice 414 5 [17,43,60] [95,96,97,98,99,100] [101,102,103,104,105,106,107]
    (mergeSlice 414 5 [17,43,60] [95,96,97] [98,99,100]
    q414p0 q414p3) (mergeSlice 414 5 [17,43,60] [101,102,103] [104,105,106,107]
    q414p6 q414p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q415p0 : slice 415 [5,17,43,60] [95,96,97] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q415p3 : slice 415 [5,17,43,60] [98,99,100] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q415p6 : slice 415 [5,17,43,60] [101,102,103] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q415p9 : slice 415 [5,17,43,60] [104,105,106,107] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q415 : exam 415 = true :=
  useSlice 415 5 [17,43,60] (by decide +kernel)
    (mergeSlice 415 5 [17,43,60] [95,96,97,98,99,100] [101,102,103,104,105,106,107]
    (mergeSlice 415 5 [17,43,60] [95,96,97] [98,99,100]
    q415p0 q415p3) (mergeSlice 415 5 [17,43,60] [101,102,103] [104,105,106,107]
    q415p6 q415p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q416p0 : slice 416 [5,17,43,60] [95,96,97] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q416p3 : slice 416 [5,17,43,60] [98,99,100] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q416p6 : slice 416 [5,17,43,60] [101,102,103] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q416p9 : slice 416 [5,17,43,60] [104,105,106,107] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q416 : exam 416 = true :=
  useSlice 416 5 [17,43,60] (by decide +kernel)
    (mergeSlice 416 5 [17,43,60] [95,96,97,98,99,100] [101,102,103,104,105,106,107]
    (mergeSlice 416 5 [17,43,60] [95,96,97] [98,99,100]
    q416p0 q416p3) (mergeSlice 416 5 [17,43,60] [101,102,103] [104,105,106,107]
    q416p6 q416p9))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q417p0 : slice 417 [5,17,43,60] [95,96,97] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q417p3 : slice 417 [5,17,43,60] [98,99,100] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q417p6 : slice 417 [5,17,43,60] [101,102,103] = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 38000000 in
theorem q417p9 : slice 417 [5,17,43,60] [104,105,106,107] = true := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem q417 : exam 417 = true :=
  useSlice 417 5 [17,43,60] (by decide +kernel)
    (mergeSlice 417 5 [17,43,60] [95,96,97,98,99,100] [101,102,103,104,105,106,107]
    (mergeSlice 417 5 [17,43,60] [95,96,97] [98,99,100]
    q417p0 q417p3) (mergeSlice 417 5 [17,43,60] [101,102,103] [104,105,106,107]
    q417p6 q417p9))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
theorem prices326 : Window Fits 326 418 :=
  (spanWindow Fits 326 372 418
  (spanWindow Fits 326 349 372
  (spanWindow Fits 326 337 349
  (spanWindow Fits 326 331 337
  (spanWindow Fits 326 328 331
  (spanWindow Fits 326 327 328
  (single Fits 326 q326) (single Fits 327 q327)) (spanWindow Fits 328 329 331
  (single Fits 328 q328) (spanWindow Fits 329 330 331
  (single Fits 329 q329) (single Fits 330 q330)))) (spanWindow Fits 331 334 337
  (spanWindow Fits 331 332 334
  (single Fits 331 q331) (spanWindow Fits 332 333 334
  (single Fits 332 q332) (single Fits 333 q333))) (spanWindow Fits 334 335 337
  (single Fits 334 q334) (spanWindow Fits 335 336 337
  (single Fits 335 q335) (single Fits 336 q336))))) (spanWindow Fits 337 343 349
  (spanWindow Fits 337 340 343
  (spanWindow Fits 337 338 340
  (single Fits 337 q337) (spanWindow Fits 338 339 340
  (single Fits 338 q338) (single Fits 339 q339))) (spanWindow Fits 340 341 343
  (single Fits 340 q340) (spanWindow Fits 341 342 343
  (single Fits 341 q341) (single Fits 342 q342)))) (spanWindow Fits 343 346 349
  (spanWindow Fits 343 344 346
  (single Fits 343 q343) (spanWindow Fits 344 345 346
  (single Fits 344 q344) (single Fits 345 q345))) (spanWindow Fits 346 347 349
  (single Fits 346 q346) (spanWindow Fits 347 348 349
  (single Fits 347 q347) (single Fits 348 q348)))))) (spanWindow Fits 349 360 372
  (spanWindow Fits 349 354 360
  (spanWindow Fits 349 351 354
  (spanWindow Fits 349 350 351
  (single Fits 349 q349) (single Fits 350 q350)) (spanWindow Fits 351 352 354
  (single Fits 351 q351) (spanWindow Fits 352 353 354
  (single Fits 352 q352) (single Fits 353 q353)))) (spanWindow Fits 354 357 360
  (spanWindow Fits 354 355 357
  (single Fits 354 q354) (spanWindow Fits 355 356 357
  (single Fits 355 q355) (single Fits 356 q356))) (spanWindow Fits 357 358 360
  (single Fits 357 q357) (spanWindow Fits 358 359 360
  (single Fits 358 q358) (single Fits 359 q359))))) (spanWindow Fits 360 366 372
  (spanWindow Fits 360 363 366
  (spanWindow Fits 360 361 363
  (single Fits 360 q360) (spanWindow Fits 361 362 363
  (single Fits 361 q361) (single Fits 362 q362))) (spanWindow Fits 363 364 366
  (single Fits 363 q363) (spanWindow Fits 364 365 366
  (single Fits 364 q364) (single Fits 365 q365)))) (spanWindow Fits 366 369 372
  (spanWindow Fits 366 367 369
  (single Fits 366 q366) (spanWindow Fits 367 368 369
  (single Fits 367 q367) (single Fits 368 q368))) (spanWindow Fits 369 370 372
  (single Fits 369 q369) (spanWindow Fits 370 371 372
  (single Fits 370 q370) (single Fits 371 q371))))))) (spanWindow Fits 372 395 418
  (spanWindow Fits 372 383 395
  (spanWindow Fits 372 377 383
  (spanWindow Fits 372 374 377
  (spanWindow Fits 372 373 374
  (single Fits 372 q372) (single Fits 373 q373)) (spanWindow Fits 374 375 377
  (single Fits 374 q374) (spanWindow Fits 375 376 377
  (single Fits 375 q375) (single Fits 376 q376)))) (spanWindow Fits 377 380 383
  (spanWindow Fits 377 378 380
  (single Fits 377 q377) (spanWindow Fits 378 379 380
  (single Fits 378 q378) (single Fits 379 q379))) (spanWindow Fits 380 381 383
  (single Fits 380 q380) (spanWindow Fits 381 382 383
  (single Fits 381 q381) (single Fits 382 q382))))) (spanWindow Fits 383 389 395
  (spanWindow Fits 383 386 389
  (spanWindow Fits 383 384 386
  (single Fits 383 q383) (spanWindow Fits 384 385 386
  (single Fits 384 q384) (single Fits 385 q385))) (spanWindow Fits 386 387 389
  (single Fits 386 q386) (spanWindow Fits 387 388 389
  (single Fits 387 q387) (single Fits 388 q388)))) (spanWindow Fits 389 392 395
  (spanWindow Fits 389 390 392
  (single Fits 389 q389) (spanWindow Fits 390 391 392
  (single Fits 390 q390) (single Fits 391 q391))) (spanWindow Fits 392 393 395
  (single Fits 392 q392) (spanWindow Fits 393 394 395
  (single Fits 393 q393) (single Fits 394 q394)))))) (spanWindow Fits 395 406 418
  (spanWindow Fits 395 400 406
  (spanWindow Fits 395 397 400
  (spanWindow Fits 395 396 397
  (single Fits 395 q395) (single Fits 396 q396)) (spanWindow Fits 397 398 400
  (single Fits 397 q397) (spanWindow Fits 398 399 400
  (single Fits 398 q398) (single Fits 399 q399)))) (spanWindow Fits 400 403 406
  (spanWindow Fits 400 401 403
  (single Fits 400 q400) (spanWindow Fits 401 402 403
  (single Fits 401 q401) (single Fits 402 q402))) (spanWindow Fits 403 404 406
  (single Fits 403 q403) (spanWindow Fits 404 405 406
  (single Fits 404 q404) (single Fits 405 q405))))) (spanWindow Fits 406 412 418
  (spanWindow Fits 406 409 412
  (spanWindow Fits 406 407 409
  (single Fits 406 q406) (spanWindow Fits 407 408 409
  (single Fits 407 q407) (single Fits 408 q408))) (spanWindow Fits 409 410 412
  (single Fits 409 q409) (spanWindow Fits 410 411 412
  (single Fits 410 q410) (single Fits 411 q411)))) (spanWindow Fits 412 415 418
  (spanWindow Fits 412 413 415
  (single Fits 412 q412) (spanWindow Fits 413 414 415
  (single Fits 413 q413) (single Fits 414 q414))) (spanWindow Fits 415 416 418
  (single Fits 415 q415) (spanWindow Fits 416 417 418
  (single Fits 416 q416) (single Fits 417 q417))))))))
end Crossing
end
