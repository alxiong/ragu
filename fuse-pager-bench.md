# Fuse pager benchmark and iteration log

At width 19, the monolithic Standard fold verifies with **24 Fuse pages and 5,920 compressed bytes**. The monolithic Aggregator verifies with **130 Fuse pages and 19,040 bytes**. The preceding constituent-page implementation used 25 and 85 pages respectively. [Monolithic measurements](#8-let-each-nested-page-use-the-stages-it-reads)

Rank 14, 19 header fields and three application steps. The starting point on `fuse-pager` is `a357eb25`. The comparison is the last packing commit measured in [PR #1045](https://github.com/tachyon-zcash/ragu/pull/1045), `bdc205952`. Standalone walks count only dedicated walk pages. A fold or walk-finish circuit that absorbs a tail counts under other Fuse.

| Fuse circuits | Standard baseline | Standard #1045 | Aggregator baseline | Aggregator #1045 |
|---|---:|---:|---:|---:|
| Other Fuse | 12 | 5 | 12 | 7 |
| Standalone walk | 20 | 13 | 77 | 69 |
| **Total Fuse** | **32** | **18** | **89** | **76** |

| Measurement | Standard baseline | Standard #1045 | Aggregator baseline | Aggregator #1045 |
|---|---:|---:|---:|---:|
| Native transcript | 1,165 / 1,610 | 3,046 | 1,333 / 1,774 | 2,770 |
| Native fold | 636 | In transcript | 1,974 | 3,330 |
| Native `bind_beta` | 153 | In `bind_challenges` | 293 | In fold |
| Native `bind_challenges` | 1,728 / 1,733 / 1,733 / 2,479 | 3,199 | 2,137 / 2,142 / 2,142 / 2,888 | 4,080 |
| Native `batch_eval` | 1,413 | 2,717 | 3,665 | 3,787 |
| Native `walk_finish` | 797 | 2,015 | 1,745 | 1,659 |
| Native walk, largest / last | 3,694 / 1,509 | 4,072 / 4,072 | 3,952 / 3,952 | 3,908 / 3,905 |
| Nested fold | 1,403 / 1,145 | 3,543 | 3,818 / 3,647 | 5,482 (3,486 / 3,281) |
| Nested walk, largest / last | 3,715 / 2,404 | 4,084 / 4,084 | 3,977 / 3,103 | 3,887 / 3,887 |
| Decompression pages | 0 | 0 | 111 | 93 |
| Total circuits | 32 | 18 | 200 | 169 |
| Compressed proof bytes, including envelope | 6,176 | 5,760 | 17,728 | 16,800 |

## Iterations

### 0. Provider-sized pages (`a357eb25`)

Standard registers nine native and eleven nested walk circuits. Aggregator registers 37 and 40. The native β check occupies a full slot even after its arithmetic shrinks. Both profiles have four challenge binder slots. At widths 4 and 50 the pinned layouts have the same Fuse totals as the width-19 comparison.

Moving from eight to nine endoscalings per full Standard walk page in isolation exceeded the 4,095-gate budget at that candidate's recursive dimensions. The first native page needed 4,125 gates and the first nested page needed 4,146. Eliminating a circuit can shorten the opposite walk because both children contribute a trace commitment. Recompute both walks after changing a cut.

### 1. Record the full relation before emitting pages

The native and nested source entry points are [native/fold.rs](crates/ragu_pcd/src/internal/native/fold.rs) and [nested/fold.rs](crates/ragu_pcd/src/internal/nested/fold.rs). Each records the complete relation on one driver before page emission starts. Registration consumes checked replay programs. The constituent gadgets still supply the witness and the first cut still has one public target per provider. This refactor preserves the baseline layout.

### 2. Assign public outputs and merge compatible source intervals

The offline pass packs all native operations together and all nested operations together. It minimizes the page count over consecutive, whole-gadget intervals at the supplied recursive dimensions. A candidate must fit the gate and row budgets, authenticate every stage read, have one legal public target, and use witnesses available in the same proving round. Each generated circuit equates the repeated public columns of all its source operations. The checker re-records its gates, constraints, routine calls and public outputs before it enters a fresh registry.

| Physical Fuse pages at baseline child dimensions | Standard baseline | Standard packed | Aggregator baseline | Aggregator packed |
|---|---:|---:|---:|---:|
| Native | 19 | 14 | 47 | 44 |
| Nested | 13 | 12 | 42 | 42 |
| **Registered pages** | **32** | **26** | **89** | **86** |

These are measured stand-alone registries at rank 14, width 19 and three application steps. They contain only generated pages. The Standard cut joins both transcript halves with collapse, pairs two binders, joins the remaining binders with the child binding check, and combines nested collapse with batch evaluation. Aggregator merges the second transcript half with collapse and eliminates two more native slots in the binding chain. The input shapes still describe the baseline children. A recursively verified proof size requires the consuming claims, masks, witness and wire format to use the same physical pages.

At commit `6068bd56`, reproduce this row with `cargo test --profile fast-test --locked -p ragu_pcd --all-features --test fold_pager packed_fold_registry -- --ignored --nocapture`.

### 3. Feed the physical page count back into the proof

Each child carries one polynomial and one commitment per physical page. The fixed-point solver uses those counts to size both walks. Native final masks are registered only when a page uses their terminal. The compact five-page native scalar cut produced 13 native and 11 nested Standard Fuse pages at width 19. Its verified compressed Standard proof encoded to **5,920 bytes**, including the envelope. Aggregator at width 19 used 44 native and 41 nested Fuse pages and encoded to **17,600 bytes** after decompression, recompression and verification. These first recursive measurements used one registered application step. At width 4 a recursive wallet proof also passed compression, Aggregator decompression and uncompressed verification.

The same five-page cut exceeded the gate budget at width 195. The wide-header census found six native scalar pages. Since Standard uses one recursive proof shape across widths, the next iteration takes the six-page cut and rechecks the narrow widths.

### 4. Select the shared-width partition at the new recursive shape

Standard and Aggregator use the native and nested fold sources in iteration 1. Setup inserts the replay program for each selected page into the Fuse registry and checks the number of entries it added. The proof, child opening lists, compression and decompression all use those physical slots. The individual source operations add zero further Fuse circuits. Stage masks and application steps occupy separate registry entries. The Aggregator's decompression pages implement another relation.

The Standard profile selects the six native scalar groups from the width-195 census. Registration passed at width 195. At widths 4, 19 and 50 the resulting eight native and ten nested walk pages use eight endoscalings per full page. Moving to nine at its own recursive shape costs 4,123 native gates and 4,138 nested gates. The available budget is 4,095.

At width 19 the native scalar groups cost 1,165, 2,121, 2,842, 3,246, 2,514 and 780 gates in source order. The 780-gate group authenticates walk inputs in the points branch. The next operation uses the walk witness in a different proving round. The census currently combines consecutive whole gadgets, selects a terminal along the declared stage tree, and respects those witness rounds. This leaves capacity that a search over finer arithmetic boundaries or different stage parents could use.

Reproduce the production comparison with `cargo test --profile fast-test --locked -p ragu_pcd --all-features --test fold_pager benchmark_width_19 -- --ignored --nocapture`. It registers three application steps, seeds and rerandomizes a wallet proof, checks both proof forms, decompresses into an Aggregator proof, and checks both forms again. The reported byte lengths come from the encoded compressed proofs, including the 28-byte envelope.

| Width 19, three application steps | Standard baseline | Standard selected cut | Aggregator baseline | Aggregator selected cut |
|---|---:|---:|---:|---:|
| Native scalar pages | 10 | 6 | 10 | 7 |
| Native walk pages | 9 | 8 | 37 | 37 |
| Nested walk pages | 11 | 10 | 40 | 39 |
| Nested scalar pages | 2 | 1 | 2 | 2 |
| **Total Fuse** | **32** | **25** | **89** | **85** |
| Decompression pages | 0 | 0 | 111 | 111 |
| Fuse plus decompression | 32 | 25 | 200 | 196 |
| **Compressed proof bytes with envelope** | **6,176** | **5,952** | **17,728** | **17,600** |

Both profiles passed end-to-end at widths 4, 19 and 50. Against PR #1045 at width 19, Standard uses seven more Fuse pages and 192 more proof bytes. Aggregator uses nine more Fuse pages and 800 more proof bytes. Decompression also accounts for 18 more Aggregator pages in this branch than in #1045.

| Gates per registered Fuse page at width 19 | Standard | Aggregator |
|---|---|---|
| Native scalar pages, in order | 1,165 / 2,121 / 2,842 / 3,246 / 2,514 / 780 | 1,332 / 3,435 / 3,601 / 2,129 / 3,660 / 2,928 / 1,737 |
| Native walk, largest / last | 3,689 / 3,252 | 3,950 / 3,076 |
| Nested scalar pages, in order | 1,991 | 3,782 / 3,616 |
| Nested walk, largest / last | 3,704 / 1,519 | 3,970 / 3,970 |

### 5. Experiments aimed at beating #1045

**Width-19 decompression census.** At `6678bade`, `Aggregator::<19>::decompression_census::<Pasta, AggregatorRank>(ragu_pcd::pasta::baked(), true)` found checked cuts of **60 native and 38 nested pages** at the current wallet shape and carry capacities. The registered pins are 68 and 43. The narrow profile in #1045 uses 57 and 36. Feeding 60/38 into the current recursive shape equations, keeping the stage counts, scalar pages and eight-scaling walk capacity fixed, predicts 35 native and 37 nested standalone walk pages. That gives **81 Fuse + 98 decompression = 179**, down from 196. These proposed narrow pins still need end-to-end verification. [Census](crates/ragu_pcd/src/decompress/aggregator.rs) · [#1045 narrow pins](https://github.com/tachyon-zcash/ragu/commit/bdc205952be4881b5f21a22356a62e4b0e02fbf4)

**First Standard experiment.** Give the pager the packed endoscalar stage representation from #1045. Our 143 bits and 94 product wires reserve 119 gates. Encoding 47 compatible groups into four-wire gates and allocating the remaining 49 wires in pairs reserves 72. This saves 47 reserved gates with the same logical data. Applied to the measured nine-scaling pages (4,123 / 4,138 gates), the reservation change alone projects **4,076 / 4,091** against a limit of 4,095. The four-gate nested margin makes actual replay, row counts and verification the acceptance test. At nine per full page the current Standard scalar partition would still take 23 Fuse pages. [Current stage](crates/ragu_pcd/src/internal/shared/endoscalar.rs) · [#1045 packing implementation](https://github.com/tachyon-zcash/ragu/commit/2ad0df52d8b67ed627f8fa56c94d59673d319ecc)

**Search beyond #1045.** Expose individual endoscalings and generator additions to the census. Track when a value becomes available and when it must be committed. This lets the accumulator become binding on time while a later scalar page enforces the final walk equations. Use the actual per-operation input reads to try moving runs of points or binder partials between legal stage hosts. Charge the reserved path, public encodings, copy equalities and every new child commitment. Re-solve both walks for each candidate. #1045 absorbed the native tail in the endoscalar binder and the Standard nested tail in collapse; those are useful reference cuts for the search. [Native tail](https://github.com/tachyon-zcash/ragu/commit/8ad6cc21) · [Nested tail](https://github.com/tachyon-zcash/ragu/commit/7d621e664d8f012a71f2bbe6256cda34)

| Width-19 shape target | Native / nested scalar pages | Scalings per full walk page | Native / nested standalone walks | Fuse | Fuse + decompression |
|---|---:|---:|---:|---:|---:|
| Standard with packed digits alone | 6 / 1 | 9 | 7 / 9 | 23 | 23 |
| Standard candidate beating 18 | 3 / 1 | 9 | 6 / 7 | **17** | **17** |
| Aggregator with the 60/38 cut alone | 7 / 2 | 8 | 35 / 37 | 81 | 179 |
| Aggregator candidate beating 76 and 169 | 6 / 2 | 9 | 30 / 32 | **70** | **168** |

These are shape calculations. The 17-page Standard target puts three native and two nested endoscalings on scalar pages, with the original number of stage commitments. Its six current native scalar pages consume 12,668 gates; three pages have room for only 12,285 even before adding the tail. This experiment must eliminate repeated reservations or encoding work, or reduce arithmetic at the smaller shape. The 70-page Aggregator target assumes the 60/38 cut, one fewer native scalar page, and nine scalings on both fields without new stage commitments. The first gate census should establish how much of each walk page's reserved path it actually reads. A win requires smaller measured compressed proofs as well as fewer registered circuits.

### 6. Can stage placement fit ten complete endoscalings?

The rank-14 gate limit is **4,095** on both sides. With ten endoscalings per step on both fields and the Standard scalar partition, the census measured the first full step at the candidate's own recursive dimensions.

| Full ten-scaling step | Walk arithmetic | Reserved stage gates | SYSTEM gate | Total gates | Over budget |
|---|---:|---:|---:|---:|---:|
| Native | 4,371 | 185 | 1 | 4,557 | 462 |
| Nested | 4,371 | 200 | 1 | 4,572 | 477 |

Each hoisted scalar multiplication takes 433 gates. Adding the next input point takes three more, and folding its denominator into the shared nonzero check takes one. Discharging that check once gives `10 × (433 + 3 + 1) + 1 = 4,371` gates before any stage or SYSTEM gate. The digit products shared by all ten scalings are already hoisted. Each scaling operates on a new accumulator. Standard and Aggregator use the same arithmetic and rank, so even a free stage path would leave both profiles **277 gates over budget** once the SYSTEM gate is included. A replacement walk gadget would have to save at least that much for ten, or 462 native and 477 nested gates on the measured Standard paths. The production recipe and the verified numbers in iteration 4 still apply.

Reproduce with `cargo test --profile fast-test --locked -p ragu_pcd --all-features --test fold_pager ten_walk_budget -- --ignored --nocapture`. [Hoisted multiplication](crates/ragu_primitives/src/endoscalar.rs) · [Native walk](crates/ragu_pcd/src/internal/native/circuits/endoscaling_step.rs) · [Nested walk](crates/ragu_pcd/src/internal/shared/endoscalar.rs)

### 7. Page the arithmetic of one fold per field

The [native program](crates/ragu_pcd/src/internal/native/fold.rs) squeezes one transcript, checks the child claims, accumulates the challenge generators and walks the full commitment batch. The [nested program](crates/ragu_pcd/src/internal/nested/fold.rs) walks the bridge commitments themselves and exports its accumulator. Each program is recorded once per candidate layout. Registering either built-in profile inserts only the checked intermediate pages and one export page per field. The number of scalings in a former walk step and the old scalar groups supply no arithmetic boundaries.

| Rank 14, width 19, three application steps | Standard #1045 | Standard monolith | Aggregator #1045 | Aggregator monolith |
|---|---:|---:|---:|---:|
| Native Fuse pages | — | 13 | — | 70 |
| Nested Fuse pages | — | 11 | — | 68 |
| **Total Fuse** | **18** | **24** | **76** | **138** |
| Decompression pages | 0 | 0 | 93 | 111 |
| **Fuse plus decompression** | **18** | **24** | **169** | **249** |
| **Compressed proof bytes, including the envelope** | **5,760** | **5,920** | **16,800** | **19,296** |

The #1045 totals come from its [PR description](https://github.com/tachyon-zcash/ragu/pull/1045). The new columns count the registered cuts and encode the verified parent proofs. The run seeds and rerandomizes a Standard proof, decompresses it into Aggregator, and verifies both uncompressed and compressed forms on both fields' registries. Against iteration 4, Standard saved one page and 32 bytes. Aggregator added 53 pages and 1,696 bytes.

**Cuts tried.** A narrow Standard cut of 12 native and 11 nested pages verified at width 19 in 5,888 bytes. At width 195 the native source needed 39,654 arithmetic gates and twelve pages had room for 39,348, before accounting for indivisible calls. The 13/11 cut registered at width 195. On Aggregator the first fully verified 80/84 cut encoded to 20,128 bytes. Reusing the nested points reservation for generated carries allowed a smaller recursive shape. The 70/68 cut saved 26 pages and 832 bytes against that first cut.

**What the census chooses.** For a given profile and header width it compares synthesis order with two orders that move gates next to their uses. In each order it considers every boundary that preserves a routine invocation, minimizes the sum of the boundary carry costs, and then counts the distinct linear forms actually carried. It re-records the physical equations, routine calls and public outputs. Two cuts of the same width-19 Standard inputs, 16/15 and 17/16, both registered in empty registries. They covered the same 38,560 native and 33,803 nested source gates, including source reservations. The nested cuts used 27 and 28 different carry slots respectively.

**Why Aggregator grew.** Each page currently reserves the full chosen field path. The first 80/84 Aggregator census counted 1,215 native and 1,691 nested reserved source gates, including SYSTEM, against the 4,095-gate limit. The native appended carry bank used another 512 gates. The nested relocation recovers the 256 gates an appended bank would have occupied on every nested page. A large fraction of each page is still dedicated to stage addresses. More pages also mean more child commitments and therefore more arithmetic in the opposite field. The old constituent pages could end on a shorter branch. The remaining scheduling question is how much of that advantage a checked planner can recover by choosing a different terminal for each arithmetic page. The ten-complete-scaling lower bound in iteration 6 still applies.

Reproduce the width-19 comparison with `cargo test --profile fast-test --locked -p ragu_pcd --all-features --test fold_pager benchmark_width_19 -- --ignored --nocapture`. Reproduce the two cuts at fixed recursive dimensions with `cargo test --profile fast-test --locked -p ragu_pcd --all-features --test monolithic_fold two_cuts_of_the_monolithic_fold -- --nocapture`.

### 8. Let each nested page use the stages it reads

The census tried shorter terminals while keeping the 13/11 and 70/68 proof shapes from iteration 7. It selected four Standard pages and thirty Aggregator pages whose equations only need the prefix through the bridge preamble. The final export continued to use the full path. The recursive verifier checked both sets of pages with their respective stage commitments and final masks. Both compressed proofs verified at width 19.

| Rank 14, width 19 | Standard native | Standard nested | Aggregator native | Aggregator nested |
|---|---:|---:|---:|---:|
| Source arithmetic gates | 38,261 | 33,365 | 167,190 | 164,297 |
| Full physical reservation, including SYSTEM and carries | 555 | 438 | 1,651 | 1,589 |
| Short physical reservation | — | 275 | — | 963 |
| Pages on short / full path | 0 / 13 | 4 / 7 | 0 / 70 | 30 / 38 |
| Distinct carried linear forms | 435 | 27 | 913 | 224 |

At fixed dimensions, selecting the short path freed **652** gate positions across Standard and **18,780** across Aggregator. The proof byte lengths stayed at 5,920 and 19,296 because the proofs still carried the same number of page polynomials. The extra room mattered for the next cut. At those same Aggregator dimensions, 62 nested pages fit. The 65-page native proposal had 2,444 available arithmetic gates per page and needed at least 69 pages for its 167,190 gates with indivisible routines.

With the new **68/62** counts fed back into the children, the Aggregator needed 161,880 native arithmetic gates and 162,393 nested gates. It used 700 native and 216 nested carry slots. Thirty nested pages reserved 954 gates each and the other 32 reserved 1,555. The resulting Aggregator proof verified after decompression, saving eight page commitments and 256 bytes against iteration 7.

| Width 19, three application steps | Standard #1045 | Standard monolith | Aggregator #1045 | Aggregator monolith |
|---|---:|---:|---:|---:|
| Native / nested Fuse pages | — | 13 / 11 | — | 68 / 62 |
| **Total Fuse** | **18** | **24** | **76** | **130** |
| Decompression pages | 0 | 0 | 93 | 111 |
| **Fuse plus decompression** | **18** | **24** | **169** | **241** |
| **Compressed bytes, including envelope** | **5,760** | **5,920** | **16,800** | **19,040** |

**Header width.** The compact Standard dimensions fit width 195. At 647 its native source needs 43,285 arithmetic gates and the full physical prefix leaves 2,598 per page. Its shortest routine-preserving cut takes 18 pages at those child dimensions. A separate wallet-rank profile with 23 native and 14 nested pages registered the same fold at width 647, using 459 native and 33 nested carries. Its larger children increased the native arithmetic to 46,076 gates. The 5,920-byte Standard measurement above uses the compact profile.

At the measured child dimensions, even a hypothetical page with only SYSTEM and 4,094 arithmetic gates would take at least 10 native and 9 nested Standard pages. Aggregator's corresponding lower bound is 40 native and 40 nested. These are bounds on the measured sources. A smaller recursive proof also shortens the two source walks, so they are not bounds on a new fixed point.

The width-4 and width-50 endpoints also passed the recursive proof, compression and decompression benchmark. Standard used 13/11 pages and 5,920 bytes at both widths. Aggregator used 68/62 pages and 19,040 bytes at width 4, and 74/72 pages and 19,552 bytes at width 50. All three widths include the serialization envelope.

At width 647 the 23/14 wallet profile also verified its bootstrap and a rerandomized parent through the ordinary application API. The parent's compressed proof verified in 6,336 bytes. This measurement uses an empty application registry with the built-in steps.
