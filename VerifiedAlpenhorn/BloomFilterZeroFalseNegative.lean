import Mathlib.Data.Finset.Basic

namespace VerifiedAlpenhorn.BloomFilterZeroFalseNegative

/-- Two-hash Bloom filter insert: set the bits named by `h1 x` and `h2 x`. -/
def insertBF {α : Type} (h1 h2 : α → ℕ) (x : α) (bf : Finset ℕ) : Finset ℕ :=
  insert (h1 x) (insert (h2 x) bf)

/-- Membership query: both hash bits of `x` are set. -/
def queryBF {α : Type} (h1 h2 : α → ℕ) (x : α) (bf : Finset ℕ) : Prop :=
  h1 x ∈ bf ∧ h2 x ∈ bf

/-- A key just inserted is always reported present (no false negative on that insert). -/
theorem zero_false_negatives_on_direct_insert {α : Type} (h1 h2 : α → ℕ) (x : α)
    (bf : Finset ℕ) : queryBF h1 h2 x (insertBF h1 h2 x bf) := by
  unfold queryBF insertBF
  simp

/-- Insertion only adds bits. -/
theorem insertBF_monotone_subset {α : Type} (h1 h2 : α → ℕ) (x : α) (bf : Finset ℕ) :
    bf ⊆ insertBF h1 h2 x bf := by
  intro b hb
  unfold insertBF
  simp [hb]

/-- Later inserts of other keys keep a positive query.
Inserting other users' calls never erases Alice's dial notification. -/
theorem zero_false_negatives_preserved_across_subsequent_inserts {α : Type}
    (h1 h2 : α → ℕ) (x y : α) (bf : Finset ℕ) (hq : queryBF h1 h2 x bf) :
    queryBF h1 h2 x (insertBF h1 h2 y bf) := by
  unfold queryBF at hq ⊢
  exact ⟨insertBF_monotone_subset h1 h2 y bf hq.1,
    insertBF_monotone_subset h1 h2 y bf hq.2⟩

/-- The empty filter answers every query in the negative. -/
theorem empty_bloom_filter_returns_false {α : Type} (h1 h2 : α → ℕ) (x : α) :
    ¬ queryBF h1 h2 x ∅ := by
  unfold queryBF
  simp

/-- A two-bit filter saturated by inserting `0` also reports uninserted `2`.
This is the false-positive mode that motivates a large bit array. -/
theorem saturated_filter_causes_false_positive_witness :
    let h1 : ℕ → ℕ := fun n => n % 2
    let h2 : ℕ → ℕ := fun n => (n + 1) % 2
    queryBF h1 h2 (2 : ℕ) (insertBF h1 h2 (0 : ℕ) (∅ : Finset ℕ)) := by
  unfold queryBF insertBF
  decide

end VerifiedAlpenhorn.BloomFilterZeroFalseNegative
