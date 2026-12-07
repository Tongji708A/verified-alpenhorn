# Verified Alpenhorn Metadata-Private Dialing & Key-Agreement in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-alpenhorn/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-alpenhorn/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Alpenhorn: Bootstrapping Secure Communication without Leaking Metadata* by David Lazar and Nickolai Zeldovich (12th USENIX Symposium on Operating Systems Design and Implementation — OSDI 2016, pp. 571–586), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Alpenhorn** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Zero False-Negative Bloom Dialing (`BloomFilterZeroFalseNegative.lean`)**: Proves over bitwise/set Bloom filter state `BF' = BF ∪ {h_1(tok), ..., h_k(tok)}` that querying `tok` after insertion returns `true` with **probability `1`** (`0` missed calls!) regardless of how many other calls are inserted!
- **Constant-Bandwidth Client Rounds (`BroadcastDownloadIndistinguishability.lean`)**: Proves `clientDownloadBytes (gotCall = true) = clientDownloadBytes (gotCall = false)`, leaking zero bits about who received a dial!
- **`1`-of-`s` Distributed IBE Privacy (`SplitPKGMasterSecret.lean`)**: Proves additive master-secret splitting `msk = ∑ msk_j` hides a user's IBE private key whenever at least `1` PKG is honest!
- **Selective-Bucket Download Leak & Broadcast Repair (`AlpenhornSoundnessExtractor.lean`)**: Exhibits how fetching only `bucket[hash(email)]` without downloading the round broadcast lets the server link IP → `email`, and proves uniform download trace invariance in Alpenhorn!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| `k`-hash Bloom filter set membership (`insert` sets bits `h_1(x)..h_k(x)`) guaranteeing **zero false negatives** so real friend requests are never missed | `zero_false_negatives_on_direct_insert`, `insertBF_monotone_subset`, `zero_false_negatives_preserved_across_subsequent_inserts`, `empty_bloom_filter_returns_false`, `saturated_filter_causes_false_positive_witness` | [`BloomFilterZeroFalseNegative.lean`](VerifiedAlpenhorn/BloomFilterZeroFalseNegative.lean) |
| Constant-size per-round client download (`bloomBits + bucketCiphertexts`) identical whether a user receives `0` or `1` incoming calls | `client_download_size_independent_of_call_state`, `bloom_filter_skips_trial_decryptions_on_miss`, `bucket_sharding_reduces_download_by_B`, `rolling_shared_key_ratchet_injective`, `concrete_alpenhorn_round_cpu_saving` | [`BroadcastDownloadIndistinguishability.lean`](VerifiedAlpenhorn/BroadcastDownloadIndistinguishability.lean) |
| Multi-PKG distributed Identity-Based Encryption (`sk_email = ∑_{j=1}^s sk_j(email)`) preventing any `s - 1` PKGs from reading dial requests | `two_pkg_partial_keys_reconstruct_full_ibe_key`, `finset_pkg_key_homomorphism`, `single_honest_pkg_hides_master_secret`, `ciphertext_pairing_linearity`, `one_honest_pkg_among_s` | [`SplitPKGMasterSecret.lean`](VerifiedAlpenhorn/SplitPKGMasterSecret.lean) |
| Point-lookup mailbox download metadata leak (`downloading only bucket[Alice]` reveals Alice's identity!) vs. broadcast Bloom filter + bucket hiding | `selective_mailbox_fetch_leaks_recipient_identity`, `single_pkg_escrow_decrypts_friend_request`, `unauthenticated_dial_flood_fills_bucket`, `broadcast_fetch_trace_identical_for_all_users` | [`AlpenhornSoundnessExtractor.lean`](VerifiedAlpenhorn/AlpenhornSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **False-Positive Trial-Decryption DoS If Adversary Saturates All Bloom Filter Bits ([`BloomFilterZeroFalseNegative.lean`](VerifiedAlpenhorn/BloomFilterZeroFalseNegative.lean))**:
   - **Open Problem During Verification**: Bloom filters have `0` false negatives, but if malicious callers flood unthrottled bits so `BF = AllOnes`, every honest client gets a false positive and must trial-decrypt the full ciphertext bucket!
   - **Our Solution**: We formalize both the `0`-false-negative theorem (`x ∈ S → queryBF x = true`) and the all-ones false-positive bound motivating Alpenhorn's client token / bucket partitioning!
2. **Single-PKG Master-Key Escrow Wiretapping ([`SplitPKGMasterSecret.lean`](VerifiedAlpenhorn/SplitPKGMasterSecret.lean))**:
   - **Open Problem During Verification**: Standard Boneh-Franklin IBE lets `1` PKG decrypt every initial friend request.
   - **Our Solution**: We prove `(s - 1)`-PKG collusion resistance via additive key-share bijection!

## Scope

This repository mechanizes zero-false-negative Bloom filter dialing, constant-trace broadcast downloads, `(s-1)`-PKG distributed IBE key privacy, and selective-download leak defenses of Alpenhorn.

## Axiom Audit

[`VerifiedAlpenhorn/Audit/Axioms.lean`](VerifiedAlpenhorn/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedAlpenhorn/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_alpenhorn,
  author       = {Xu, Hao},
  title        = {{Verified Alpenhorn}: A {Lean~4} Formalization of Identity-Based Bootstrapped Dialing, Bloom-Filter Broadcast Rounds, Pairwise Rolling Rendezvous Keys, and False-Positive Bandwidth Bounds},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-alpenhorn}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Alpenhorn: Bootstrapping Secure Communication without Leaking Metadata* by David Lazar and Nickolai Zeldovich (12th USENIX Symposium on Operating Systems Design and Implementation — OSDI 2016, pp. 571–586). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
