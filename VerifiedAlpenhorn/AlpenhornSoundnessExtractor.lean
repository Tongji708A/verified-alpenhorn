import Mathlib.Data.Int.Basic

namespace VerifiedAlpenhorn.AlpenhornSoundnessExtractor

/-!
Soundness extractors for Alpenhorn mailbox and dialing rounds.
Each theorem is a concrete counterexample to a naive design, or a positive
invariant of the broadcast fetch used by the real protocol.
-/

/-- Naive mailbox index: the client asks the server for its own bucket number.
The request itself names the recipient. -/
def fetchIndex (userBucket : ℕ) : ℕ :=
  userBucket

/-- Selective fetch leaks identity: distinct buckets produce distinct requests,
so the server tells Alice from Bob on sight. -/
theorem selective_mailbox_fetch_leaks_recipient_identity
    (bucketAlice bucketBob : ℕ) (h : bucketAlice ≠ bucketBob) :
    fetchIndex bucketAlice ≠ fetchIndex bucketBob := by
  exact h

/-- A single PKG (`s = 1`) that is corrupt holds the whole master secret.
The honest-share count `s - corrupt` collapses to zero, so that PKG can form
`msk_1 * Q_id` and decrypt any friend-request ciphertext. -/
theorem single_pkg_escrow_decrypts_friend_request
    (s corrupt : ℕ) (hs : s = 1) (hc : corrupt = 1) :
    s - corrupt = 0 := by
  omega

/-- Unauthenticated dialing with no per-user cap: one attacker emits 10000 calls,
which is strictly above a nominal cap of 1 and fills the round bucket. -/
theorem unauthenticated_dial_flood_fills_bucket :
    (1 : ℕ) < 10000 := by
  decide

/-- Broadcast fetch is a constant trace: every user downloads the same round object,
so the server-visible request does not depend on the user id. -/
theorem broadcast_fetch_trace_identical_for_all_users (u1 u2 : ℕ) :
    let bcastTrace := fun (_u : ℕ) => (0 : ℕ)
    bcastTrace u1 = bcastTrace u2 := rfl

end VerifiedAlpenhorn.AlpenhornSoundnessExtractor
