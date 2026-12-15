-- SPDX-License-Identifier: Apache-2.0
module

/-!
# Omni50.Core — Zero-Mathlib Constructive Foundations for 50 Omni-Frontier Erdős #142 Discoveries

Provides choice-free, dependency-minimal Lean 4.35.0 primitives for:
- `k`-AP-freeness on `Nat`, intervals `[0..N-1]`, and cyclic groups `Z/MZ`
- Exact finite sums (`sumNat`, `sumInt`) and products (`prodNat`) with Fubini & splitting laws
- Discrete Cauchy–Schwarz (`Int` and `Nat`), exact Power-Mean / Hölder inequality (`Nat`)
- Integer Bernoulli inequality, exact unweighted & weighted AM-GM (`Nat`), driving exact Shannon submodularity
- Extended Euclidean modular inversion (`modInv`) for arbitrary coprime moduli

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA
-/

namespace Omni50
@[expose] public section

-- ============================================================================
-- Section 1: Core k-AP-Free & Extremal Definitions
-- ============================================================================

/-- A set `A : Nat → Prop` is `k`-AP-free if it contains no non-constant `k`-term arithmetic progression. -/
def IsKAPFree (k : Nat) (A : Nat → Prop) : Prop :=
  ∀ a d : Nat, 0 < d → (∀ j : Nat, j < k → A (a + j * d)) → False

/-- A set `A : Nat → Prop` is 3-AP-free if `x + z = 2 * y` forces `x = z`. -/
def Is3APFree (A : Nat → Prop) : Prop :=
  ∀ x y z : Nat, A x → A y → A z → x + z = 2 * y → x = z

/-- Equivalence between `IsKAPFree 3` and `Is3APFree` (choice-free). -/
theorem isKAPFree_three_iff_is3APFree (A : Nat → Prop) :
    IsKAPFree 3 A ↔ Is3APFree A := by
  constructor
  · intro h x y z hx hy hz hxz
    rcases Nat.lt_trichotomy x z with hlt | heq | hgt
    · exfalso
      have hd : 0 < y - x := by omega
      apply h x (y - x) hd
      intro j hj
      have hj012 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj012 with rfl | rfl | rfl
      · simpa using hx
      · have h1 : x + 1 * (y - x) = y := by omega
        rw [h1]; exact hy
      · have h2 : x + 2 * (y - x) = z := by omega
        rw [h2]; exact hz
    · exact heq
    · exfalso
      have hd : 0 < y - z := by omega
      apply h z (y - z) hd
      intro j hj
      have hj012 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj012 with rfl | rfl | rfl
      · simpa using hz
      · have h1 : z + 1 * (y - z) = y := by omega
        rw [h1]; exact hy
      · have h2 : z + 2 * (y - z) = x := by omega
        rw [h2]; exact hx
  · intro h a d hd hmem
    have h0 : A a := by simpa using hmem 0 (by omega)
    have h1 : A (a + d) := by simpa using hmem 1 (by omega)
    have h2 : A (a + 2 * d) := by simpa using hmem 2 (by omega)
    have heq := h a (a + d) (a + 2 * d) h0 h1 h2 (by omega)
    omega

/-- A subset `A : Nat → Prop` supported in `[0, N)` is bounded `k`-AP-free. -/
def BoundedKAPFree (N k : Nat) (A : Nat → Prop) : Prop :=
  (∀ x : Nat, A x → x < N) ∧ IsKAPFree k A

/-- Boolean indicator version of `k`-AP-freeness on `[0, N)`. -/
def IsKAPFreeB (N k : Nat) (A : Nat → Bool) : Prop :=
  (∀ x : Nat, A x = true → x < N) ∧
  (∀ a d : Nat, 0 < d → (∀ j : Nat, j < k → A (a + j * d) = true) → False)

/-- Cyclic `k`-AP-freeness in `Z/MZ`: forbids all non-constant `a + j*d mod M` (`0 < d < M`). -/
def IsCyclicKAPFree (M k : Nat) (A : Nat → Prop) : Prop :=
  (∀ x : Nat, A x → x < M) ∧
  (∀ a d : Nat, 0 < d → d < M → (∀ j : Nat, j < k → A ((a + j * d) % M)) → False)

-- ============================================================================
-- Section 2: Finite Sums and Products (`Nat` and `Int`)
-- ============================================================================

def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

def prodNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => prodNat n f * f n

/-- Cardinality of a boolean predicate `A` on `[0, N)`. -/
def cardOn (N : Nat) (A : Nat → Bool) : Nat :=
  sumNat N (fun i => if A i then 1 else 0)

/-- Relational specification of `r_k(N) = r`. -/
def IsRk (N k r : Nat) : Prop :=
  (∃ A : Nat → Bool, IsKAPFreeB N k A ∧ cardOn N A = r) ∧
  (∀ A : Nat → Bool, IsKAPFreeB N k A → cardOn N A ≤ r)

/-- Relational specification of cyclic `C_k(M) = r`. -/
def IsCyclicCk (M k r : Nat) : Prop :=
  (∃ A : Nat → Bool, IsCyclicKAPFree M k (fun x => A x = true) ∧ cardOn M A = r) ∧
  (∀ A : Nat → Bool, IsCyclicKAPFree M k (fun x => A x = true) → cardOn M A ≤ r)

theorem sumNat_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat, ih]
    omega

theorem sumNat_mul_left (n c : Nat) (f : Nat → Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    simp only [sumNat, ih, Nat.mul_add]

theorem sumNat_mul_right (n c : Nat) (f : Nat → Nat) :
    sumNat n (fun i => f i * c) = sumNat n f * c := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    simp only [sumNat, ih, Nat.add_mul]

theorem sumNat_const (n c : Nat) : sumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    simp only [sumNat, ih, Nat.succ_mul]

theorem sumNat_zero (n : Nat) : sumNat n (fun _ => 0) = 0 := by
  rw [sumNat_const, Nat.mul_zero]

theorem sumNat_le_sumNat (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumNat]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumNat_split (a b : Nat) (f : Nat → Nat) :
    sumNat (a + b) f = sumNat a f + sumNat b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumNat]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1]
    simp only [sumNat, ih]
    omega

theorem sumNat_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumNat m (fun i => sumNat n (fun j => f i j)) =
    sumNat n (fun j => sumNat m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumNat]
    exact (sumNat_zero n).symm
  | succ k ih =>
    simp only [sumNat, ih]
    rw [← sumNat_add]

theorem sumNat_term_le (n idx : Nat) (f : Nat → Nat) (h : idx < n) :
    f idx ≤ sumNat n f := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumNat]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | hlt
    · omega
    · have := ih hlt; omega

theorem sumNat_eq_zero_iff (n : Nat) (f : Nat → Nat) :
    sumNat n f = 0 ↔ ∀ i, i < n → f i = 0 := by
  induction n with
  | zero =>
    constructor
    · intro _ i hi; omega
    · intro _; rfl
  | succ k ih =>
    simp only [sumNat]
    constructor
    · intro h i hi
      have h1 : sumNat k f = 0 := by omega
      have h2 : f k = 0 := by omega
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact h2
      · exact ih.mp h1 i hlt
    · intro h
      have h1 : sumNat k f = 0 := ih.mpr (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have h2 : f k = 0 := h k (Nat.lt_succ_self k)
      omega

theorem sumNat_pigeonhole_max (n : Nat) (f : Nat → Nat) (hn : 0 < n) :
    ∃ i, i < n ∧ sumNat n f ≤ n * f i := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨0, by omega, ?_⟩
      simp [sumNat]
    · obtain ⟨j, hj, hle⟩ := ih hk
      rcases Nat.le_total (f j) (f k) with hjk | hkj
      · refine ⟨k, Nat.lt_succ_self k, ?_⟩
        simp only [sumNat]
        have h1 : k * f j ≤ k * f k := Nat.mul_le_mul_left k hjk
        have h2 : (k + 1) * f k = k * f k + f k := Nat.succ_mul k (f k)
        omega
      · refine ⟨j, Nat.lt_succ_of_lt hj, ?_⟩
        simp only [sumNat]
        have h2 : (k + 1) * f j = k * f j + f j := Nat.succ_mul k (f j)
        omega

theorem sumNat_delta (n idx : Nat) (val : Nat) :
    sumNat n (fun j => if idx = j then val else 0) = if idx < n then val else 0 := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih =>
    simp only [sumNat, ih]
    by_cases h1 : idx = k
    · subst h1
      have hlt : ¬ idx < idx := Nat.lt_irrefl idx
      have hlt2 : idx < idx + 1 := Nat.lt_succ_self idx
      simp [hlt, hlt2]
    · by_cases h2 : idx < k
      · have hlt2 : idx < k + 1 := Nat.lt_succ_of_lt h2
        simp [h1, h2, hlt2]
      · have hlt2 : ¬ idx < k + 1 := by omega
        simp [h1, h2, hlt2]

/-- Exact bijection reindexing for `sumNat` via an explicit inverse pair. -/
theorem sumNat_reindex (n : Nat) (f : Nat → Nat) (σ τ : Nat → Nat)
    (hσ : ∀ i, i < n → σ i < n)
    (hτ : ∀ j, j < n → τ j < n)
    (hστ : ∀ i, i < n → τ (σ i) = i)
    (hτσ : ∀ j, j < n → σ (τ j) = j) :
    sumNat n (fun i => f (σ i)) = sumNat n f := by
  have hL : sumNat n (fun i => f (σ i)) =
      sumNat n (fun i => sumNat n (fun j => if σ i = j then f j else 0)) := by
    apply sumNat_congr
    intro i hi
    have hc : sumNat n (fun j => if σ i = j then f j else 0) =
        sumNat n (fun j => if σ i = j then f (σ i) else 0) := by
      apply sumNat_congr; intro j _
      by_cases h : σ i = j
      · subst h; rfl
      · simp [h]
    rw [hc, sumNat_delta, ite_eq_left (hσ i hi)]
  have hR : sumNat n f =
      sumNat n (fun j => sumNat n (fun i => if σ i = j then f j else 0)) := by
    apply sumNat_congr
    intro j hj
    have hc : sumNat n (fun i => if σ i = j then f j else 0) =
        sumNat n (fun i => if τ j = i then f j else 0) := by
      apply sumNat_congr; intro i hi
      by_cases h : σ i = j
      · have hti : τ j = i := by rw [← h]; exact hστ i hi
        simp [h, hti]
      · have hti : τ j ≠ i := by
          intro heq; apply h; rw [← heq, hτσ j hj]
        simp [h, hti]
    rw [hc, sumNat_delta, ite_eq_left (hτ j hj)]
  rw [hL, sumNat_swap, ← hR]

theorem cardOn_le (N : Nat) (A : Nat → Bool) : cardOn N A ≤ N := by
  unfold cardOn
  have h := sumNat_le_sumNat N (fun i => if A i then 1 else 0) (fun _ => 1) (by
    intro i _; cases A i <;> decide)
  rw [sumNat_const, Nat.mul_one] at h
  exact h

-- Integer sums

theorem sumInt_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt, ih]
    omega

theorem sumInt_sub (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i - g i) = sumInt n f - sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt, ih]
    omega

theorem sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt, ih, Int.mul_add]

theorem sumInt_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => f i * c) = sumInt n f * c := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt, ih, Int.add_mul]

theorem sumInt_const (n : Nat) (c : Int) : sumInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt, ih]
    have h : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h, Int.add_mul, Int.one_mul]

theorem sumInt_zero (n : Nat) : sumInt n (fun _ => 0) = 0 := by
  rw [sumInt_const, Int.mul_zero]

theorem sumInt_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumInt n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumInt]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumInt_le_sumInt (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i ≤ g i) :
    sumInt n f ≤ sumInt n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumInt]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumInt_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumInt m (fun i => sumInt n (fun j => f i j)) =
    sumInt n (fun j => sumInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumInt]
    exact (sumInt_zero n).symm
  | succ k ih =>
    simp only [sumInt, ih]
    rw [← sumInt_add]

theorem sumInt_delta (n idx : Nat) (val : Int) :
    sumInt n (fun j => if idx = j then val else 0) = if idx < n then val else 0 := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    simp only [sumInt, ih]
    by_cases h1 : idx = k
    · subst h1
      have hlt : ¬ idx < idx := Nat.lt_irrefl idx
      have hlt2 : idx < idx + 1 := Nat.lt_succ_self idx
      simp [hlt, hlt2]
    · by_cases h2 : idx < k
      · have hlt2 : idx < k + 1 := Nat.lt_succ_of_lt h2
        simp [h1, h2, hlt2]
      · have hlt2 : ¬ idx < k + 1 := by omega
        simp [h1, h2, hlt2]

theorem sumInt_reindex (n : Nat) (f : Nat → Int) (σ τ : Nat → Nat)
    (hσ : ∀ i, i < n → σ i < n)
    (hτ : ∀ j, j < n → τ j < n)
    (hστ : ∀ i, i < n → τ (σ i) = i)
    (hτσ : ∀ j, j < n → σ (τ j) = j) :
    sumInt n (fun i => f (σ i)) = sumInt n f := by
  have hL : sumInt n (fun i => f (σ i)) =
      sumInt n (fun i => sumInt n (fun j => if σ i = j then f j else 0)) := by
    apply sumInt_congr
    intro i hi
    have hc : sumInt n (fun j => if σ i = j then f j else 0) =
        sumInt n (fun j => if σ i = j then f (σ i) else 0) := by
      apply sumInt_congr; intro j _
      by_cases h : σ i = j
      · subst h; rfl
      · simp [h]
    rw [hc, sumInt_delta, ite_eq_left (hσ i hi)]
  have hR : sumInt n f =
      sumInt n (fun j => sumInt n (fun i => if σ i = j then f j else 0)) := by
    apply sumInt_congr
    intro j hj
    have hc : sumInt n (fun i => if σ i = j then f j else 0) =
        sumInt n (fun i => if τ j = i then f j else 0) := by
      apply sumInt_congr; intro i hi
      by_cases h : σ i = j
      · have hti : τ j = i := by rw [← h]; exact hστ i hi
        simp [h, hti]
      · have hti : τ j ≠ i := by
          intro heq; apply h; rw [← heq, hτσ j hj]
        simp [h, hti]
    rw [hc, sumInt_delta, ite_eq_left (hτ j hj)]
  rw [hL, sumInt_swap, ← hR]

-- Products

theorem prodNat_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    prodNat n f = prodNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [prodNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem prodNat_mul (n : Nat) (f g : Nat → Nat) :
    prodNat n (fun i => f i * g i) = prodNat n f * prodNat n g := by
  induction n with
  | zero => simp [prodNat]
  | succ k ih =>
    simp only [prodNat, ih]
    have : ∀ a b c d : Nat, (a * b) * (c * d) = (a * c) * (b * d) := fun a b c d => by
      rw [Nat.mul_assoc, ← Nat.mul_assoc b c d, Nat.mul_comm b c, Nat.mul_assoc c b d, ← Nat.mul_assoc]
    exact this _ _ _ _

theorem prodNat_const (n c : Nat) : prodNat n (fun _ => c) = c ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [prodNat, ih, Nat.pow_succ]

theorem prodNat_le_prodNat (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i ≤ g i) :
    prodNat n f ≤ prodNat n g := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    simp only [prodNat]
    exact Nat.mul_le_mul (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

-- ============================================================================
-- Section 3: Exact Discrete Inequalities (Cauchy–Schwarz, Power-Mean, Bernoulli, AM-GM)
-- ============================================================================

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← heq]
    exact Int.mul_nonneg h' h'

/-- Exact discrete Cauchy–Schwarz inequality in `Int` (choice-free). -/
theorem cauchy_schwarz_int (n : Nat) (f g : Nat → Int) :
    (sumInt n (fun i => f i * g i)) * (sumInt n (fun i => f i * g i)) ≤
    sumInt n (fun i => f i * f i) * sumInt n (fun i => g i * g i) := by
  have hnn : 0 ≤ sumInt n (fun i => sumInt n (fun j =>
      (f i * g j - f j * g i) * (f i * g j - f j * g i))) := by
    apply sumInt_nonneg; intro i _
    apply sumInt_nonneg; intro j _
    exact int_sq_nonneg _
  have hexp : ∀ i j : Nat,
      (f i * g j - f j * g i) * (f i * g j - f j * g i) =
      (f i * f i) * (g j * g j) + (f j * f j) * (g i * g i) - 2 * ((f i * g i) * (f j * g j)) := by
    intro i j
    have h1 : (f i * g j - f j * g i) * (f i * g j - f j * g i) =
        (f i * g j) * (f i * g j) - (f i * g j) * (f j * g i) -
        ((f j * g i) * (f i * g j) - (f j * g i) * (f j * g i)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have ha : (f i * g j) * (f i * g j) = (f i * f i) * (g j * g j) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (g j) (f i), Int.mul_comm (g j) (f i),
          Int.mul_assoc (f i), ← Int.mul_assoc]
    have hb : (f j * g i) * (f j * g i) = (f j * f j) * (g i * g i) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (g i) (f j), Int.mul_comm (g i) (f j),
          Int.mul_assoc (f j), ← Int.mul_assoc]
    have hc : (f i * g j) * (f j * g i) = (f i * g i) * (f j * g j) := by
      have hsub : f i * g j * (f j * g i) = f i * (g j * (f j * g i)) := Int.mul_assoc _ _ _
      rw [hsub, ← Int.mul_assoc (g j) (f j), Int.mul_comm (g j) (f j), Int.mul_assoc (f j),
          Int.mul_comm (g j) (g i), ← Int.mul_assoc (f j) (g i), Int.mul_comm (f j) (g i),
          Int.mul_assoc (g i), ← Int.mul_assoc]
    have hd : (f j * g i) * (f i * g j) = (f i * g i) * (f j * g j) := by
      rw [Int.mul_comm (f j * g i), hc]
    rw [h1, ha, hb, hc, hd]
    omega
  have hsum : sumInt n (fun i => sumInt n (fun j =>
      (f i * g j - f j * g i) * (f i * g j - f j * g i))) =
      2 * (sumInt n (fun i => f i * f i) * sumInt n (fun j => g j * g j) -
           sumInt n (fun i => f i * g i) * sumInt n (fun j => f j * g j)) := by
    have hcongr : sumInt n (fun i => sumInt n (fun j =>
        (f i * g j - f j * g i) * (f i * g j - f j * g i))) =
        sumInt n (fun i => sumInt n (fun j =>
        (f i * f i) * (g j * g j) + (f j * f j) * (g i * g i) - 2 * ((f i * g i) * (f j * g j)))) := by
      apply sumInt_congr; intro i _
      apply sumInt_congr; intro j _
      exact hexp i j
    rw [hcongr]
    simp only [sumInt_sub, sumInt_add, sumInt_mul_left, sumInt_mul_right]
    omega
  rw [hsum] at hnn
  omega

/-- Exact discrete Cauchy–Schwarz inequality in `Nat`. -/
theorem cauchy_schwarz_nat (n : Nat) (f g : Nat → Nat) :
    (sumNat n (fun i => f i * g i)) ^ 2 ≤
    sumNat n (fun i => f i * f i) * sumNat n (fun i => g i * g i) := by
  have hcast : ∀ h : Nat → Nat, (sumNat n h : Int) = sumInt n (fun i => (h i : Int)) := by
    intro h
    induction n with
    | zero => rfl
    | succ k ih => simp only [sumNat, sumInt, Int.natCast_add, ih]
  have hcs := cauchy_schwarz_int n (fun i => (f i : Int)) (fun i => (g i : Int))
  have h1 : sumInt n (fun i => (f i : Int) * (g i : Int)) = (sumNat n (fun i => f i * g i) : Int) := by
    rw [hcast]; apply sumInt_congr; intro i _; simp [Int.natCast_mul]
  have h2 : sumInt n (fun i => (f i : Int) * (f i : Int)) = (sumNat n (fun i => f i * f i) : Int) := by
    rw [hcast]; apply sumInt_congr; intro i _; simp [Int.natCast_mul]
  have h3 : sumInt n (fun i => (g i : Int) * (g i : Int)) = (sumNat n (fun i => g i * g i) : Int) := by
    rw [hcast]; apply sumInt_congr; intro i _; simp [Int.natCast_mul]
  rw [h1, h2, h3] at hcs
  have hpow : (sumNat n (fun i => f i * g i)) ^ 2 =
      sumNat n (fun i => f i * g i) * sumNat n (fun i => f i * g i) := Nat.pow_two _
  rw [hpow]
  omega

/-- Key two-term convexity lemma: `(n * a + b) ^ p ≤ (n + 1) ^ (p - 1) * (n * a ^ p + b ^ p)`. -/
theorem two_term_power_convex (n a b p : Nat) (hp : 1 ≤ p) :
    (n * a + b) ^ p ≤ (n + 1) ^ (p - 1) * (n * a ^ p + b ^ p) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep : (n * a + b) ^ (m + 1 + 1) = (n * a + b) ^ (m + 1) * (n * a + b) :=
      Nat.pow_succ _ _
    rw [hstep]
    have hmul : (n * a + b) ^ (m + 1) * (n * a + b) ≤
        ((n + 1) ^ m * (n * a ^ (m + 1) + b ^ (m + 1))) * (n * a + b) := by
      have ih' : (n * a + b) ^ (m + 1) ≤ (n + 1) ^ m * (n * a ^ (m + 1) + b ^ (m + 1)) := by
        simpa using ih
      exact Nat.mul_le_mul_right (n * a + b) ih'
    have hcheb : (n * a ^ (m + 1) + b ^ (m + 1)) * (n * a + b) ≤
        (n + 1) * (n * a ^ (m + 1 + 1) + b ^ (m + 1 + 1)) := by
      have hdiff : a ^ (m + 1) * b + a * b ^ (m + 1) ≤ a ^ (m + 1) * a + b ^ (m + 1) * b := by
        rcases Nat.le_total a b with hab | hba
        · have hpow : a ^ (m + 1) ≤ b ^ (m + 1) := Nat.pow_le_pow_left hab (m + 1)
          have h1 : (b ^ (m + 1) - a ^ (m + 1)) * a ≤ (b ^ (m + 1) - a ^ (m + 1)) * b :=
            Nat.mul_le_mul_left _ hab
          have h2 : (b ^ (m + 1) - a ^ (m + 1)) * a + a ^ (m + 1) * a = b ^ (m + 1) * a := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hpow]
          have h3 : (b ^ (m + 1) - a ^ (m + 1)) * b + a ^ (m + 1) * b = b ^ (m + 1) * b := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hpow]
          have h4 : b ^ (m + 1) * a = a * b ^ (m + 1) := Nat.mul_comm _ _
          omega
        · have hpow : b ^ (m + 1) ≤ a ^ (m + 1) := Nat.pow_le_pow_left hba (m + 1)
          have h1 : (a ^ (m + 1) - b ^ (m + 1)) * b ≤ (a ^ (m + 1) - b ^ (m + 1)) * a :=
            Nat.mul_le_mul_left _ hba
          have h2 : (a ^ (m + 1) - b ^ (m + 1)) * b + b ^ (m + 1) * b = a ^ (m + 1) * b := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hpow]
          have h3 : (a ^ (m + 1) - b ^ (m + 1)) * a + b ^ (m + 1) * a = a ^ (m + 1) * a := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hpow]
          have h4 : b ^ (m + 1) * a = a * b ^ (m + 1) := Nat.mul_comm _ _
          omega
      have hpow_a : a ^ (m + 1 + 1) = a ^ (m + 1) * a := Nat.pow_succ a (m + 1)
      have hpow_b : b ^ (m + 1 + 1) = b ^ (m + 1) * b := Nat.pow_succ b (m + 1)
      rw [hpow_a, hpow_b]
      have hL : (n * a ^ (m + 1) + b ^ (m + 1)) * (n * a + b) =
          n * n * (a ^ (m + 1) * a) + n * (a ^ (m + 1) * b + a * b ^ (m + 1)) + b ^ (m + 1) * b := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have t1 : n * a ^ (m + 1) * (n * a) = n * n * (a ^ (m + 1) * a) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc (a ^ (m + 1)) n a, Nat.mul_comm (a ^ (m + 1)) n,
              Nat.mul_assoc n, ← Nat.mul_assoc]
        have t2 : n * a ^ (m + 1) * b = n * (a ^ (m + 1) * b) := Nat.mul_assoc _ _ _
        have t3 : b ^ (m + 1) * (n * a) = n * (a * b ^ (m + 1)) := by
          rw [Nat.mul_comm (b ^ (m + 1)) (n * a), Nat.mul_assoc]
        rw [t1, t2, t3, Nat.mul_add]
        omega
      have hR : (n + 1) * (n * (a ^ (m + 1) * a) + b ^ (m + 1) * b) =
          n * n * (a ^ (m + 1) * a) + n * (a ^ (m + 1) * a + b ^ (m + 1) * b) + b ^ (m + 1) * b := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc]
        omega
      rw [hL, hR]
      have hnd := Nat.mul_le_mul_left n hdiff
      omega
    have hcomb : ((n + 1) ^ m * (n * a ^ (m + 1) + b ^ (m + 1))) * (n * a + b) ≤
        (n + 1) ^ (m + 1) * (n * a ^ (m + 1 + 1) + b ^ (m + 1 + 1)) := by
      rw [Nat.mul_assoc]
      have h1 := Nat.mul_le_mul_left ((n + 1) ^ m) hcheb
      have h2 : (n + 1) ^ m * ((n + 1) * (n * a ^ (m + 1 + 1) + b ^ (m + 1 + 1))) =
          (n + 1) ^ (m + 1) * (n * a ^ (m + 1 + 1) + b ^ (m + 1 + 1)) := by
        rw [← Nat.mul_assoc, ← Nat.pow_succ]
      omega
    have hsub : m + 1 + 1 - 1 = m + 1 := by omega
    rw [hsub]
    exact Nat.le_trans hmul hcomb

/-- Exact discrete Power-Mean / Hölder inequality in `Nat`: `(∑ f)^p ≤ n^(p-1) * ∑ f^p`. -/
theorem power_mean_nat (n p : Nat) (f : Nat → Nat) (hp : 1 ≤ p) :
    (sumNat n f) ^ p ≤ n ^ (p - 1) * sumNat n (fun i => (f i) ^ p) := by
  induction n with
  | zero =>
    simp only [sumNat]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
    simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [sumNat]
    · simp only [sumNat]
      let S := sumNat k f
      let P := sumNat k (fun i => (f i) ^ p)
      let x := f k
      change (S + x) ^ p ≤ (k + 1) ^ (p - 1) * (P + x ^ p)
      have hconv := two_term_power_convex k S (k * x) p hp
      have hL : (k * S + k * x) ^ p = k ^ p * (S + x) ^ p := by
        rw [← Nat.mul_add, Nat.mul_pow]
      have hkp : k * k ^ (p - 1) = k ^ p := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
        simp [Nat.pow_succ, Nat.mul_comm]
      have h1 : k * S ^ p ≤ k ^ p * P := by
        calc k * S ^ p ≤ k * (k ^ (p - 1) * P) := Nat.mul_le_mul_left k ih
          _ = (k * k ^ (p - 1)) * P := by rw [Nat.mul_assoc]
          _ = k ^ p * P := by rw [hkp]
      have h2 : k * S ^ p + (k * x) ^ p ≤ k ^ p * (P + x ^ p) := by
        rw [Nat.mul_pow, Nat.mul_add]
        exact Nat.add_le_add_right h1 (k ^ p * x ^ p)
      have h3 : k ^ p * (S + x) ^ p ≤ k ^ p * ((k + 1) ^ (p - 1) * (P + x ^ p)) := by
        calc k ^ p * (S + x) ^ p = (k * S + k * x) ^ p := hL.symm
          _ ≤ (k + 1) ^ (p - 1) * (k * S ^ p + (k * x) ^ p) := hconv
          _ ≤ (k + 1) ^ (p - 1) * (k ^ p * (P + x ^ p)) := Nat.mul_le_mul_left _ h2
          _ = k ^ p * ((k + 1) ^ (p - 1) * (P + x ^ p)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm ((k + 1) ^ (p - 1)) (k ^ p), Nat.mul_assoc]
      exact Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos hk)

/-- Exact integer Bernoulli inequality: for `0 ≤ X` and `0 ≤ X + Y`, `X^(k+1) + (k+1)*X^k*Y ≤ (X + Y)^(k+1)`. -/
theorem int_bernoulli (X Y : Int) (k : Nat) (hX : 0 ≤ X) (hXY : 0 ≤ X + Y) :
    X ^ (k + 1) + ((k + 1 : Nat) : Int) * X ^ k * Y ≤ (X + Y) ^ (k + 1) := by
  induction k with
  | zero =>
    simp only [Int.pow_zero, Int.pow_succ, Int.one_mul]
    omega
  | succ m ih =>
    have hpow : (X + Y) ^ (m + 1 + 1) = (X + Y) ^ (m + 1) * (X + Y) := Int.pow_succ (X + Y) (m + 1)
    rw [hpow]
    have h1 : (X ^ (m + 1) + ((m + 1 : Nat) : Int) * X ^ m * Y) * (X + Y) ≤
        (X + Y) ^ (m + 1) * (X + Y) := Int.mul_le_mul_of_nonneg_right ih hXY
    have hXm : 0 ≤ X ^ m := Int.pow_nonneg hX
    have hY2 : 0 ≤ Y * Y := int_sq_nonneg Y
    have hrem : 0 ≤ ((m + 1 : Nat) : Int) * X ^ m * (Y * Y) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) hXm) hY2
    have hpowX : X ^ (m + 1 + 1) = X ^ (m + 1) * X := Int.pow_succ X (m + 1)
    have hpowX1 : X ^ (m + 1) = X ^ m * X := Int.pow_succ X m
    have hexp : (X ^ (m + 1) + ((m + 1 : Nat) : Int) * X ^ m * Y) * (X + Y) =
        X ^ (m + 1 + 1) + ((m + 1 + 1 : Nat) : Int) * X ^ (m + 1) * Y +
        ((m + 1 : Nat) : Int) * X ^ m * (Y * Y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, hpowX]
      have ha : ((m + 1 : Nat) : Int) * X ^ m * Y * X = ((m + 1 : Nat) : Int) * X ^ (m + 1) * Y := by
        rw [hpowX1, Int.mul_assoc (((m + 1 : Nat) : Int) * X ^ m) Y X, Int.mul_comm Y X,
            ← Int.mul_assoc, Int.mul_assoc ((m + 1 : Nat) : Int) (X ^ m) X]
      have hb : ((m + 1 : Nat) : Int) * X ^ m * Y * Y = ((m + 1 : Nat) : Int) * X ^ m * (Y * Y) := by
        rw [Int.mul_assoc]
      have hc : ((m + 1 + 1 : Nat) : Int) * X ^ (m + 1) * Y =
          X ^ (m + 1) * Y + ((m + 1 : Nat) : Int) * X ^ (m + 1) * Y := by
        have hcast : ((m + 1 + 1 : Nat) : Int) = 1 + ((m + 1 : Nat) : Int) := by omega
        rw [hcast, Int.add_mul, Int.one_mul, Int.add_mul]
      rw [ha, hb, hc]
      omega
    rw [hexp] at h1
    omega

/-- Exact unweighted AM-GM inequality in `Nat`: `n^n * prodNat n f ≤ (sumNat n f)^n`. -/
theorem am_gm_nat (n : Nat) (f : Nat → Nat) :
    n ^ n * prodNat n f ≤ (sumNat n f) ^ n := by
  induction n with
  | zero => simp [prodNat, sumNat]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [prodNat, sumNat]
    · simp only [prodNat, sumNat]
      let S := sumNat k f
      let P := prodNat k f
      let x := f k
      change (k + 1) ^ (k + 1) * (P * x) ≤ (S + x) ^ (k + 1)
      have hX : (0 : Int) ≤ ((k + 1 : Nat) : Int) * (S : Int) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      have hXYeq : ((k + 1 : Nat) : Int) * (S : Int) + ((k : Int) * (x : Int) - (S : Int)) =
          (k : Int) * ((S : Int) + (x : Int)) := by
        have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
        rw [h1, Int.add_mul, Int.one_mul, Int.mul_add]; omega
      have hXY : (0 : Int) ≤ ((k + 1 : Nat) : Int) * (S : Int) + ((k : Int) * (x : Int) - (S : Int)) := by
        rw [hXYeq]
        exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      have hbern := int_bernoulli (((k + 1 : Nat) : Int) * (S : Int)) ((k : Int) * (x : Int) - (S : Int)) k hX hXY
      rw [hXYeq] at hbern
      have hLsimp : (((k + 1 : Nat) : Int) * (S : Int)) ^ (k + 1) +
          ((k + 1 : Nat) : Int) * (((k + 1 : Nat) : Int) * (S : Int)) ^ k * ((k : Int) * (x : Int) - (S : Int)) =
          ((k : Int) * (((k + 1 : Nat) : Int) ^ (k + 1) * (S : Int) ^ k * (x : Int))) := by
        have hp1 : (((k + 1 : Nat) : Int) * (S : Int)) ^ (k + 1) =
            (((k + 1 : Nat) : Int) * (S : Int)) ^ k * (((k + 1 : Nat) : Int) * (S : Int)) := Int.pow_succ _ k
        rw [hp1]
        have hf : (((k + 1 : Nat) : Int) * (S : Int)) ^ k * (((k + 1 : Nat) : Int) * (S : Int)) +
            ((k + 1 : Nat) : Int) * (((k + 1 : Nat) : Int) * (S : Int)) ^ k * ((k : Int) * (x : Int) - (S : Int)) =
            (((k + 1 : Nat) : Int) * (S : Int)) ^ k *
            (((k + 1 : Nat) : Int) * (S : Int) + ((k + 1 : Nat) : Int) * ((k : Int) * (x : Int) - (S : Int))) := by
          rw [Int.mul_add, Int.mul_comm ((k + 1 : Nat) : Int) ((((k + 1 : Nat) : Int) * (S : Int)) ^ k),
              Int.mul_assoc]
        rw [hf]
        have hin : ((k + 1 : Nat) : Int) * (S : Int) + ((k + 1 : Nat) : Int) * ((k : Int) * (x : Int) - (S : Int)) =
            ((k + 1 : Nat) : Int) * ((k : Int) * (x : Int)) := by
          rw [← Int.mul_add]; congr 1; omega
        rw [hin, Int.mul_pow]
        have hkp : ((k + 1 : Nat) : Int) ^ (k + 1) = ((k + 1 : Nat) : Int) ^ k * ((k + 1 : Nat) : Int) :=
          Int.pow_succ _ k
        rw [hkp]
        calc ((k + 1 : Nat) : Int) ^ k * (S : Int) ^ k * (((k + 1 : Nat) : Int) * ((k : Int) * (x : Int)))
            = ((k + 1 : Nat) : Int) ^ k * ((k + 1 : Nat) : Int) * (S : Int) ^ k * ((k : Int) * (x : Int)) := by
              rw [Int.mul_assoc (((k + 1 : Nat) : Int) ^ k), Int.mul_comm ((S : Int) ^ k),
                  Int.mul_assoc ((k + 1 : Nat) : Int), ← Int.mul_assoc,
                  Int.mul_assoc (((k + 1 : Nat) : Int) ^ k * ((k + 1 : Nat) : Int)),
                  Int.mul_comm ((k : Int) * (x : Int)) ((S : Int) ^ k), ← Int.mul_assoc]
          _ = (k : Int) * (((k + 1 : Nat) : Int) ^ k * ((k + 1 : Nat) : Int) * (S : Int) ^ k * (x : Int)) := by
              rw [Int.mul_comm (k : Int) (x : Int), ← Int.mul_assoc, Int.mul_comm _ (k : Int)]
      rw [hLsimp, Int.mul_pow] at hbern
      have hRsimp : (k : Int) ^ (k + 1) * ((S : Int) + (x : Int)) ^ (k + 1) =
          (k : Int) * ((k : Int) ^ k * ((S : Int) + (x : Int)) ^ (k + 1)) := by
        rw [Int.pow_succ, Int.mul_comm ((k : Int) ^ k) (k : Int), Int.mul_assoc]
      rw [hRsimp] at hbern
      have hkpos_int : (0 : Int) < (k : Int) := by omega
      have hdiv : ((k + 1 : Nat) : Int) ^ (k + 1) * (S : Int) ^ k * (x : Int) ≤
          (k : Int) ^ k * ((S : Int) + (x : Int)) ^ (k + 1) :=
        Int.le_of_mul_le_mul_left hbern hkpos_int
      have hnat : (k + 1) ^ (k + 1) * S ^ k * x ≤ k ^ k * (S + x) ^ (k + 1) := by
        have hLnat : (((k + 1) ^ (k + 1) * S ^ k * x : Nat) : Int) =
            ((k + 1 : Nat) : Int) ^ (k + 1) * (S : Int) ^ k * (x : Int) := by
          simp [Int.natCast_mul, Int.natCast_pow]
        have hRnat : ((k ^ k * (S + x) ^ (k + 1) : Nat) : Int) =
            (k : Int) ^ k * ((S : Int) + (x : Int)) ^ (k + 1) := by
          simp [Int.natCast_mul, Int.natCast_pow, Int.natCast_add]
        omega
      have hcomb : k ^ k * ((k + 1) ^ (k + 1) * (P * x)) ≤ k ^ k * (S + x) ^ (k + 1) := by
        calc k ^ k * ((k + 1) ^ (k + 1) * (P * x))
            = (k + 1) ^ (k + 1) * (k ^ k * P) * x := by
              rw [← Nat.mul_assoc, Nat.mul_comm (k ^ k) ((k + 1) ^ (k + 1)),
                  Nat.mul_assoc ((k + 1) ^ (k + 1)), ← Nat.mul_assoc (k ^ k) P x,
                  ← Nat.mul_assoc]
          _ ≤ (k + 1) ^ (k + 1) * S ^ k * x :=
              Nat.mul_le_mul_right x (Nat.mul_le_mul_left _ ih)
          _ ≤ k ^ k * (S + x) ^ (k + 1) := hnat
      exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos hk)

/-- Two-term weighted AM-GM in `Nat`: `(u + v)^(u + v) * (a^u * b^v) ≤ (u*a + v*b)^(u + v)`. -/
theorem weighted_am_gm_two (u v a b : Nat) :
    (u + v) ^ (u + v) * (a ^ u * b ^ v) ≤ (u * a + v * b) ^ (u + v) := by
  let f : Nat → Nat := fun i => if i < u then a else b
  have hsum : sumNat (u + v) f = u * a + v * b := by
    rw [sumNat_split]
    have h1 : sumNat u f = u * a := by
      rw [sumNat_congr u f (fun _ => a) (fun i hi => by simp [f, hi]), sumNat_const]
    have h2 : sumNat v (fun i => f (u + i)) = v * b := by
      rw [sumNat_congr v (fun i => f (u + i)) (fun _ => b) (fun i _ => by
        have hn : ¬ u + i < u := by omega
        simp [f, hn]), sumNat_const]
    rw [h1, h2]
  have hprod : prodNat (u + v) f = a ^ u * b ^ v := by
    have hsplit : ∀ m k, prodNat (m + k) f = prodNat m f * prodNat k (fun i => f (m + i)) := by
      intro m k
      induction k with
      | zero => simp [prodNat]
      | succ j ih =>
        have : m + (j + 1) = (m + j) + 1 := by omega
        rw [this]; simp only [prodNat, ih, Nat.mul_assoc]
    rw [hsplit]
    have h1 : prodNat u f = a ^ u := by
      rw [prodNat_congr u f (fun _ => a) (fun i hi => by simp [f, hi]), prodNat_const]
    have h2 : prodNat v (fun i => f (u + i)) = b ^ v := by
      rw [prodNat_congr v (fun i => f (u + i)) (fun _ => b) (fun i _ => by
        have hn : ¬ u + i < u := by omega
        simp [f, hn]), prodNat_const]
    rw [h1, h2]
  have ham := am_gm_nat (u + v) f
  rw [hsum, hprod] at ham
  exact ham

/-- Exact general weighted AM-GM in `Nat`:
`W^W * prodNat n (fun i => (a i)^(w i)) ≤ (sumNat n (fun i => w i * a i))^W` where `W = sumNat n w`. -/
theorem weighted_am_gm_nat (n : Nat) (w a : Nat → Nat) :
    (sumNat n w) ^ (sumNat n w) * prodNat n (fun i => (a i) ^ (w i)) ≤
    (sumNat n (fun i => w i * a i)) ^ (sumNat n w) := by
  induction n with
  | zero => simp [sumNat, prodNat]
  | succ k ih =>
    simp only [sumNat, prodNat]
    let U := sumNat k w
    let V := w k
    let SA := sumNat k (fun i => w i * a i)
    let PA := prodNat k (fun i => (a i) ^ (w i))
    let b := a k
    change (U + V) ^ (U + V) * (PA * b ^ V) ≤ (SA + V * b) ^ (U + V)
    rcases Nat.eq_zero_or_pos U with hU0 | hUpos
    · rw [hU0, Nat.zero_add]
      have hw0 : ∀ i, i < k → w i = 0 := (sumNat_eq_zero_iff k w).mp hU0
      have hPA1 : PA = 1 := by
        have hcongr : PA = prodNat k (fun _ => 1) := by
          apply prodNat_congr; intro i hi; rw [hw0 i hi]; rfl
        rw [hcongr, prodNat_const, Nat.one_pow]
      have hSA0 : SA = 0 := by
        apply (sumNat_eq_zero_iff k _).mpr; intro i hi; rw [hw0 i hi]; simp
      rw [hPA1, hSA0, Nat.zero_add, Nat.one_mul, Nat.mul_pow]
      exact Nat.le_refl _
    · have h2 := weighted_am_gm_two U V SA (U * b)
      have hR : (U * SA + V * (U * b)) ^ (U + V) = U ^ (U + V) * (SA + V * b) ^ (U + V) := by
        have hf : U * SA + V * (U * b) = U * (SA + V * b) := by
          rw [Nat.mul_add, ← Nat.mul_assoc V U b, Nat.mul_comm V U, Nat.mul_assoc U V b]
        rw [hf, Nat.mul_pow]
      rw [hR, Nat.mul_pow] at h2
      have hL : U ^ (U + V) * ((U + V) ^ (U + V) * (PA * b ^ V)) ≤
          (U + V) ^ (U + V) * (SA ^ U * (U ^ V * b ^ V)) := by
        have hstep : U ^ (U + V) * (PA * b ^ V) ≤ SA ^ U * (U ^ V * b ^ V) := by
          rw [Nat.pow_add]
          calc U ^ U * U ^ V * (PA * b ^ V)
              = (U ^ U * PA) * (U ^ V * b ^ V) := by
                rw [Nat.mul_assoc, ← Nat.mul_assoc (U ^ V) PA, Nat.mul_comm (U ^ V) PA,
                    Nat.mul_assoc PA, ← Nat.mul_assoc]
            _ ≤ SA ^ U * (U ^ V * b ^ V) := Nat.mul_le_mul_right _ ih
        calc U ^ (U + V) * ((U + V) ^ (U + V) * (PA * b ^ V))
            = (U + V) ^ (U + V) * (U ^ (U + V) * (PA * b ^ V)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (U ^ (U + V)), Nat.mul_assoc]
          _ ≤ (U + V) ^ (U + V) * (SA ^ U * (U ^ V * b ^ V)) := Nat.mul_le_mul_left _ hstep
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans hL h2) (Nat.pow_pos hUpos)

-- ============================================================================
-- Section 4: Coprime Modular Inversion (Extended Euclidean, Choice-Free)
-- ============================================================================

/-- Binary modular exponentiation `a^e mod m`. -/
def modPow (a e m : Nat) : Nat :=
  match e with
  | 0 => 1 % m
  | k + 1 => (a * modPow a k m) % m

/-- Extended Euclidean Bezout coefficients `(g, s, t)` with `a * s + b * t = g` (in `Int`). -/
def extGcd : Nat → Nat → Nat × Int × Int
  | a, 0 => (a, 1, 0)
  | a, b + 1 =>
    let q : Int := ((a / (b + 1) : Nat) : Int)
    let r := extGcd (b + 1) (a % (b + 1))
    (r.1, r.2.2, r.2.1 - q * r.2.2)
termination_by _ b => b
decreasing_by exact Nat.mod_lt a (Nat.succ_pos b)

theorem extGcd_spec (a b : Nat) :
    (extGcd a b).1 = Nat.gcd a b ∧
    (a : Int) * (extGcd a b).2.1 + (b : Int) * (extGcd a b).2.2 = ((extGcd a b).1 : Int) := by
  induction a, b using extGcd.induct with
  | case1 a =>
    simp [extGcd]
  | case2 a b ih =>
    unfold extGcd
    dsimp only
    rcases ih with ⟨hg, hbez⟩
    constructor
    · rw [hg, Nat.gcd_comm (b + 1), ← Nat.gcd_rec, Nat.gcd_comm]
    · have hdiv : (a : Int) = ((a / (b + 1) : Nat) : Int) * ((b + 1 : Nat) : Int) + ((a % (b + 1) : Nat) : Int) := by
        have hnat := Nat.div_add_mod a (b + 1)
        have hcast : (((b + 1) * (a / (b + 1)) + a % (b + 1) : Nat) : Int) = (a : Int) := by
          rw [hnat]
        simp only [Int.natCast_add, Int.natCast_mul] at hcast
        rw [Int.mul_comm ((a / (b + 1) : Nat) : Int)]
        omega
      let s := (extGcd (b + 1) (a % (b + 1))).2.1
      let t := (extGcd (b + 1) (a % (b + 1))).2.2
      let q : Int := ((a / (b + 1) : Nat) : Int)
      have hlin : (a : Int) * t + ((b + 1 : Nat) : Int) * (s - q * t) =
          ((b + 1 : Nat) : Int) * s + ((a % (b + 1) : Nat) : Int) * t := by
        rw [hdiv, Int.add_mul, Int.mul_sub]
        have hq : q * ((b + 1 : Nat) : Int) * t = ((b + 1 : Nat) : Int) * (q * t) := by
          rw [Int.mul_comm q, Int.mul_assoc]
        rw [hq]
        omega
      change (a : Int) * t + ((b + 1 : Nat) : Int) * (s - q * t) = ((extGcd (b + 1) (a % (b + 1))).1 : Int)
      rw [hlin]
      exact hbez

/-- Modular inverse of `a` modulo `m` (exact when `Nat.gcd a m = 1` and `m > 0`). -/
def modInv (a m : Nat) : Nat :=
  (((extGcd a m).2.1 % (m : Int) + (m : Int)) % (m : Int)).toNat

theorem modInv_lt (a m : Nat) (hm : 0 < m) : modInv a m < m := by
  unfold modInv
  have hm_int : (0 : Int) < (m : Int) := by omega
  have h1 : 0 ≤ ((extGcd a m).2.1 % (m : Int) + (m : Int)) % (m : Int) := Int.emod_nonneg _ (by omega)
  have h2 : ((extGcd a m).2.1 % (m : Int) + (m : Int)) % (m : Int) < (m : Int) := Int.emod_lt_of_pos _ hm_int
  have h3 : ((((extGcd a m).2.1 % (m : Int) + (m : Int)) % (m : Int)).toNat : Int) =
      ((extGcd a m).2.1 % (m : Int) + (m : Int)) % (m : Int) := Int.toNat_of_nonneg h1
  omega

theorem mul_modInv_eq_one (a m : Nat) (hm : 1 < m) (hcop : Nat.gcd a m = 1) :
    (a * modInv a m) % m = 1 := by
  have hspec := extGcd_spec a m
  rcases hspec with ⟨hg, hbez⟩
  rw [hcop] at hg
  rw [hg] at hbez
  unfold modInv
  let s := (extGcd a m).2.1
  let t := (extGcd a m).2.2
  let invI : Int := (s % (m : Int) + (m : Int)) % (m : Int)
  change (a * invI.toNat) % m = 1
  have hinv_nn : 0 ≤ invI := Int.emod_nonneg _ (by omega)
  have hinv_cast : (invI.toNat : Int) = invI := Int.toNat_of_nonneg hinv_nn
  have hcong : invI % (m : Int) = s % (m : Int) := by
    simp [invI]
  have hmul : ((a : Int) * (invI.toNat : Int)) % (m : Int) = ((a : Int) * s) % (m : Int) := by
    rw [hinv_cast, Int.mul_emod, hcong, ← Int.mul_emod]
  have has1 : ((a : Int) * s) % (m : Int) = (1 : Int) % (m : Int) := by
    have hEq : (a : Int) * s = 1 - (m : Int) * t := by
      have hb' : (a : Int) * s + (m : Int) * t = 1 := hbez
      omega
    rw [hEq]
    have : (1 - (m : Int) * t) % (m : Int) = (1 + (m : Int) * (-t)) % (m : Int) := by
      congr 1; rw [Int.mul_neg]; omega
    rw [this, Int.add_mul_emod_self_left]
  have h1mod : (1 : Int) % (m : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [has1, h1mod] at hmul
  have hnatcast : (((a * invI.toNat) % m : Nat) : Int) = ((a : Int) * (invI.toNat : Int)) % (m : Int) := by
    simp [Int.natCast_emod, Int.natCast_mul]
  omega

end
end Omni50
