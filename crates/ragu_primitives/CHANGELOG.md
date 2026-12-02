# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Added

- Added `Point::alloc_unchecked`, which allocates a point's coordinates
  without the curve equation, for a stage that commits the gates it emits.
- Added `PackedEndoscalar`, an endoscalar laid out a digit to a gate,
  $(e_1 e_2, s, e_1 e_2 s, 1 - e_1)$, with its other bits two to a gate: 72
  gates where a `HoistedEndoscalar` packed two values to a gate takes 119.
  `unpack` gives the `HoistedEndoscalar` without a gate.
- `decompose_n` decomposes a field element into a caller-chosen number of bits.
- `enforce_le_bits` for inclusive constant bounds on little-endian bits.
- `Element::enforce_le` and `Element::enforce_lt` bound a field element by a
  constant through an `N`-bit decomposition.
- Added `FixedBase` for radix-8 scalar multiplication from `Boolean` bits.

## [0.0.0] - 2025-07-30

### Added

- Initial commit.

[unreleased]: https://github.com/tachyon-zcash/ragu/compare/ragu_primitives-0.0.0...HEAD
[0.0.0]: https://github.com/tachyon-zcash/ragu/releases/tag/ragu_primitives-0.0.0
