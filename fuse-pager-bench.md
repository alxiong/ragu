# Fuse pager benchmark and iteration log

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
