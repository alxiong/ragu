# Fuse pager benchmark and iteration log

At width 19 the current build verifies Standard with **25 Fuse pages and 5,952 compressed bytes**, and Aggregator with **85 Fuse pages and 17,600 compressed bytes**. [Registered page counts and gate costs](#4-select-the-shared-width-partition-at-the-new-recursive-shape)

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
