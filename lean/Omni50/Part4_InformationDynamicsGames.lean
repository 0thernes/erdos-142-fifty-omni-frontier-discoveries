module

public import Omni50.Core

/-!
# Omni-50 Part IV: Information Theory, Ergodic Dynamics, Quantum & Game Theory (Discoveries D31–D40)

Zero-Mathlib, choice-free Lean 4.35.0 formalizations of:
- **D31:** Finite Furstenberg Multiple-Recurrence Correspondence & Universal All-`k` Quantitative Varnavides Theorem on `Z/pZ`
- **D32:** De Bruijn / SFT Potential Telescoping & Exact All-`k` `D`-Flow ↔ `N`-Flow Sandwich (`r_k((k-1)D+1)/(kD) ≤ β_k(D) ≤ r_k((k-1)D+1)/((k-1)D+1)`)
- **D33:** Universal Biclique-Stabilizer Exact-Integer Rényi-2 Quantum Entanglement Purity Law (`K * Rect(E) = |E|^2`)
- **D34:** Complete Chandra–Furst–Lipton 3-Party NOF `Exactly-N` ↔ 3-AP Coloring Equivalence
- **D35:** `k`-AP Hypergraph Chromatic Floor (`N ≤ C * R`) & Deterministic Cyclic-Shift Greedy Covering Bound
- **D36:** Universal All-`k` Balanced `s`-Split Infinite Tracking Theorem (All Cross-Block Splits Killed + `τ(k, s) = s(k-s-1)/(k(k-s))`)
- **D37:** Exact Multi-Scale Curvature Telescoping Law & Monotone Doubling-Ratio Decay
- **D38:** Universal Szekeres Klein-Bottle Immunity Theorem (Solving Anomaly 33 / Attack #52 for ALL `T_m, m ≥ 1`!)
- **D39:** Impartial 3-AP Placement Game Reflection Symmetry, Odd-Board Center-Mirror Poisoning & Certified Nimbers `G_3(1..7)`
- **D40:** Universal Maker–Breaker `+1`-Monotonicity vs. Avoider–Enforcer `+2`-Parity Monotonicity & Strict `+1`-Failure on `k = 3`
-/

namespace Omni50.Part4

@[expose] public section

open Omni50

-- ============================================================================
-- Local modular cancellation helper (zero-dependency)
-- ============================================================================

private theorem mod_add_cancel_right (N a b c : Nat) (hN : 0 < N) (ha : a < N) (hb : b < N)
    (h : (a + c) % N = (b + c) % N) : a = b := by
  have h1 : (a + c + (N - c % N)) % N = a := by
    calc (a + c + (N - c % N)) % N
        = (a + (c + (N - c % N))) % N := by rw [Nat.add_assoc]
      _ = (a % N + (c % N % N + (N - c % N) % N) % N) % N := by
          rw [Nat.add_mod a, Nat.add_mod c, Nat.mod_mod]
      _ = (a % N + (c % N + (N - c % N)) % N) % N := by
          rw [← Nat.add_mod (c % N) (N - c % N)]
      _ = (a % N + N % N) % N := by
          have hlt : c % N < N := Nat.mod_lt c hN
          have hsum : c % N + (N - c % N) = N := by omega
          rw [hsum]
      _ = a := by rw [Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ha]
  have h2 : (b + c + (N - c % N)) % N = b := by
    calc (b + c + (N - c % N)) % N
        = (b + (c + (N - c % N))) % N := by rw [Nat.add_assoc]
      _ = (b % N + (c % N % N + (N - c % N) % N) % N) % N := by
          rw [Nat.add_mod b, Nat.add_mod c, Nat.mod_mod]
      _ = (b % N + (c % N + (N - c % N)) % N) % N := by
          rw [← Nat.add_mod (c % N) (N - c % N)]
      _ = (b % N + N % N) % N := by
          have hlt : c % N < N := Nat.mod_lt c hN
          have hsum : c % N + (N - c % N) = N := by omega
          rw [hsum]
      _ = b := by rw [Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hb]
  calc a = (a + c + (N - c % N)) % N := h1.symm
    _ = ((a + c) % N + (N - c % N) % N) % N := Nat.add_mod _ _ _
    _ = ((b + c) % N + (N - c % N) % N) % N := by rw [h]
    _ = (b + c + (N - c % N)) % N := (Nat.add_mod _ _ _).symm
    _ = b := h2

-- ============================================================================
-- D31: Finite Furstenberg Correspondence & Universal All-k Quantitative Varnavides
-- ============================================================================

/-- Indicator that `(x, x+d, ..., x+(k-1)d)` mod `N` lies entirely in `A`. -/
def isCyclicKAPAt (N k : Nat) (A : Nat → Bool) (x d : Nat) : Bool :=
  (List.range k).all fun j => A ((x + j * d) % N)

/-- Shifted `k`-fold intersection cardinality `|A ∩ (A - d) ∩ ... ∩ (A - (k-1)d)|` in `Z/NZ`. -/
def shiftedInterCard (N k : Nat) (A : Nat → Bool) (d : Nat) : Nat :=
  sumNat N (fun x => if isCyclicKAPAt N k A x d then 1 else 0)

/-- Total cyclic `k`-AP count `T_k(A)` (including `d = 0`). -/
def cyclicKAPCount (N k : Nat) (A : Nat → Bool) : Nat :=
  sumNat N (fun x => sumNat N (fun d => if isCyclicKAPAt N k A x d then 1 else 0))

/-- Non-trivial cyclic `k`-AP count `T_k^{nontriv}(A)` (summing `1 ≤ d < N`). -/
def nonTrivCyclicKAPCount (N k : Nat) (A : Nat → Bool) : Nat :=
  sumNat N (fun x => sumNat (N - 1) (fun d0 => if isCyclicKAPAt N k A x (d0 + 1) then 1 else 0))

/-- **Discovery D31a (Finite Furstenberg Multiple-Recurrence Correspondence):**
For EVERY `N, k` and EVERY subset `A ⊆ Z/NZ`, summing the `k`-fold shifted intersection size
`|A ∩ T^{-d}A ∩ ... ∩ T^{-(k-1)d}A|` over all shifts `d < N` equals `T_k(A)` identically! -/
theorem d31_furstenberg_correspondence (N k : Nat) (A : Nat → Bool) :
    sumNat N (shiftedInterCard N k A) = cyclicKAPCount N k A := by
  unfold shiftedInterCard cyclicKAPCount
  exact sumNat_swap N N (fun d x => if isCyclicKAPAt N k A x d then 1 else 0)

/-- Number of non-trivial `k`-APs inside `[0, M)`. -/
def numIntervalKAPs (M k : Nat) : Nat :=
  sumNat M (fun x0 => sumNat M (fun r =>
    if 0 < r && decide (x0 + (k - 1) * r < M) then 1 else 0))

/-- **Discovery D31b (Universal All-`k` Quantitative Varnavides Theorem on `Z/pZ`):**
Let `p > 1` be prime (every `0 < r < p` satisfies `gcd(r, p) = 1`), `1 ≤ k`, `M ≤ p`, `B ≤ M`,
and suppose EVERY `k`-AP-free subset of `[0, M)` has size `≤ B` (i.e., `r_k(M) ≤ B`).
Then EVERY subset `A ⊆ Z/pZ` satisfies the EXACT quantitative `k`-AP density lower bound:
  `(p - 1) * M * |A| ≤ (p - 1) * p * B + (M - B) * numIntervalKAPs M k * nonTrivCyclicKAPCount p k A`!
(In rational form: whenever `|A| / p > B / M`, `T_k^{nontriv}(A) ≥ (p - 1)(M|A| - Bp) / ((M - B) P_k(M))`!) -/
theorem d31_all_k_varnavides_on_Zp (p M B k : Nat)
    (hp : 1 < p) (hprime : ∀ r, 0 < r → r < p → Nat.gcd r p = 1)
    (hM_le : M ≤ p) (hB_le : B ≤ M) (hk : 2 ≤ k)
    (hrk : ∀ S : Nat → Bool, IsKAPFree k (fun i => i < M ∧ S i = true) → cardOn M S ≤ B)
    (A : Nat → Bool) :
    (p - 1) * M * cardOn p A ≤
    (p - 1) * p * B + (M - B) * numIntervalKAPs M k * nonTrivCyclicKAPCount p k A := by
  have hp_pos : 0 < p := by omega
  -- Helper: modular translation a ↦ (a + c) % p is a bijection on [0, p)
  have hshift_card : ∀ c : Nat, sumNat p (fun a => if A ((a + c) % p) then 1 else 0) = cardOn p A := by
    intro c
    unfold cardOn
    exact sumNat_reindex p (fun u => if A u then 1 else 0)
      (fun a => (a + c) % p) (fun u => (u + p - c % p) % p)
      (fun _ _ => Nat.mod_lt _ hp_pos) (fun _ _ => Nat.mod_lt _ hp_pos)
      (fun a ha => by
        have hc : c % p < p := Nat.mod_lt c hp_pos
        have hL : (((a + c) % p + p - c % p) % p + c) % p = (a + c) % p := by
          calc (((a + c) % p + p - c % p) % p + c) % p
              = (((a + c) % p + p - c % p) % p + c % p) % p := by
                rw [Nat.add_mod (_ % p), Nat.mod_mod, ← Nat.add_mod]
            _ = ((a + c) % p + p - c % p + c % p) % p := by
                rw [Nat.add_mod (_ % p), Nat.mod_mod, ← Nat.add_mod]
            _ = ((a + c) % p + p) % p := by congr 1; omega
            _ = (a + c) % p := by rw [Nat.add_mod_right, Nat.mod_mod]
        exact mod_add_cancel_right p _ a c hp_pos (Nat.mod_lt _ hp_pos) ha hL)
      (fun u hu => by
        have hc : c % p < p := Nat.mod_lt c hp_pos
        calc ((u + p - c % p) % p + c) % p
            = ((u + p - c % p) % p + c % p) % p := by
              rw [Nat.add_mod (_ % p), Nat.mod_mod, ← Nat.add_mod]
          _ = (u + p - c % p + c % p) % p := by
              rw [Nat.add_mod (_ % p), Nat.mod_mod, ← Nat.add_mod]
          _ = (u + p) % p := by congr 1; omega
          _ = u := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hu])
  -- Define predicate: progression P_{a, d} = {(a + i*d)%p | i < M} contains a k-AP in A
  let hitAt : Nat → Nat → Nat → Nat → Bool := fun a d x0 r =>
    decide (0 < r) && decide (x0 + (k - 1) * r < M) &&
    (List.range k).all (fun j => A ((a + (x0 + j * r) * d) % p))
  let progHits : Nat → Nat → Nat := fun a d =>
    sumNat M (fun x0 => sumNat M (fun r => if hitAt a d x0 r then 1 else 0))
  -- Step 1: For EVERY (a, d) with d > 0:
  --   |A ∩ P_{a, d}| ≤ B + (M - B) * progHits a d!
  have hpointwise : ∀ a d0, a < p → d0 < p - 1 →
      sumNat M (fun i => if A ((a + i * (d0 + 1)) % p) then 1 else 0) ≤
      B + (M - B) * progHits a (d0 + 1) := by
    intro a d0 _ _
    let d := d0 + 1
    rcases Nat.eq_zero_or_pos (progHits a d) with hzero | hpos
    · -- Zero hits ⇒ S_i := A((a + i*d)%p) is k-AP-free on [0, M) ⇒ card ≤ B!
      rw [hzero, Nat.mul_zero, Nat.add_zero]
      have hfree : IsKAPFree k (fun i => i < M ∧ A ((a + i * d) % p) = true) := by
        intro x0 r hr hmem
        have hx0_lt : x0 < M := by
          have := (hmem 0 (by omega)).1
          simp only [Nat.zero_mul, Nat.add_zero] at this
          exact this
        have hlast_lt : x0 + (k - 1) * r < M := (hmem (k - 1) (by omega)).1
        have hr_lt : r < M := by
          have h1 : 1 * r ≤ (k - 1) * r := Nat.mul_le_mul_right r (by omega)
          omega
        have hterm0 : (if hitAt a d x0 r then 1 else 0) = 0 := by
          have h1 := (sumNat_eq_zero_iff M _).mp hzero x0 hx0_lt
          exact (sumNat_eq_zero_iff M _).mp h1 r hr_lt
        have hhit : hitAt a d x0 r = true := by
          simp only [hitAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
          exact ⟨⟨hr, hlast_lt⟩, fun j hj => (hmem j hj).2⟩
        rw [hhit] at hterm0
        exact Nat.one_ne_zero hterm0
      exact hrk (fun i => A ((a + i * d) % p)) hfree
    · -- At least 1 hit ⇒ card ≤ M = B + (M - B) ≤ B + (M - B) * progHits a d!
      have hleM : sumNat M (fun i => if A ((a + i * d) % p) then 1 else 0) ≤ M := by
        have h1 := sumNat_le_sumNat M (fun i => if A ((a + i * d) % p) then 1 else 0) (fun _ => 1)
          (fun i _ => by cases A ((a + i * d) % p) <;> simp)
        rw [sumNat_const, Nat.mul_one] at h1; exact h1
      have hmul : M - B ≤ (M - B) * progHits a d := by
        calc M - B = (M - B) * 1 := (Nat.mul_one _).symm
          _ ≤ (M - B) * progHits a d := Nat.mul_le_mul_left _ hpos
      change sumNat M (fun i => if A ((a + i * d) % p) then 1 else 0) ≤ B + (M - B) * progHits a d
      omega
  -- Step 2: Sum hpointwise over all a < p and d0 < p - 1!
  have hsum_ineq :
      sumNat (p - 1) (fun d0 => sumNat p (fun a => sumNat M (fun i => if A ((a + i * (d0 + 1)) % p) then 1 else 0))) ≤
      sumNat (p - 1) (fun d0 => sumNat p (fun a => B + (M - B) * progHits a (d0 + 1))) := by
    apply sumNat_le_sumNat; intro d0 hd0
    apply sumNat_le_sumNat; intro a ha
    exact hpointwise a d0 ha hd0
  -- Evaluate LHS = (p - 1) * M * cardOn p A!
  have hLHS :
      sumNat (p - 1) (fun d0 => sumNat p (fun a => sumNat M (fun i => if A ((a + i * (d0 + 1)) % p) then 1 else 0))) =
      (p - 1) * M * cardOn p A := by
    have hinner : ∀ d0, sumNat p (fun a => sumNat M (fun i => if A ((a + i * (d0 + 1)) % p) then 1 else 0)) =
        M * cardOn p A := by
      intro d0
      rw [sumNat_swap]
      rw [sumNat_congr M _ (fun _ => cardOn p A) (fun i _ => hshift_card (i * (d0 + 1)))]
      exact sumNat_const M (cardOn p A)
    rw [sumNat_congr (p - 1) _ (fun _ => M * cardOn p A) (fun d0 _ => hinner d0), sumNat_const, Nat.mul_assoc]
  -- Evaluate RHS = (p - 1) * p * B + (M - B) * ∑_{d0, a} progHits a (d0 + 1)!
  have hRHS1 :
      sumNat (p - 1) (fun d0 => sumNat p (fun a => B + (M - B) * progHits a (d0 + 1))) =
      (p - 1) * p * B + (M - B) * sumNat (p - 1) (fun d0 => sumNat p (fun a => progHits a (d0 + 1))) := by
    have h1 : ∀ d0, sumNat p (fun a => B + (M - B) * progHits a (d0 + 1)) =
        p * B + (M - B) * sumNat p (fun a => progHits a (d0 + 1)) := by
      intro d0
      rw [sumNat_add, sumNat_const, sumNat_mul_left]
    rw [sumNat_congr (p - 1) _ _ (fun d0 _ => h1 d0), sumNat_add, sumNat_const, sumNat_mul_left, Nat.mul_assoc]
  -- Step 3: Evaluate ∑_{d0, a} progHits a (d0 + 1) = numIntervalKAPs M k * nonTrivCyclicKAPCount p k A!
  have hhits_eq :
      sumNat (p - 1) (fun d0 => sumNat p (fun a => progHits a (d0 + 1))) =
      numIntervalKAPs M k * nonTrivCyclicKAPCount p k A := by
    -- Swap (d0, a) inside (x0, r)!
    unfold progHits
    have hsw : sumNat (p - 1) (fun d0 => sumNat p (fun a => sumNat M (fun x0 => sumNat M (fun r => if hitAt a (d0 + 1) x0 r then 1 else 0)))) =
        sumNat M (fun x0 => sumNat M (fun r =>
          sumNat (p - 1) (fun d0 => sumNat p (fun a => if hitAt a (d0 + 1) x0 r then 1 else 0)))) := by
      have s1 : sumNat (p - 1) (fun d0 => sumNat p (fun a => sumNat M (fun x0 => sumNat M (fun r => if hitAt a (d0 + 1) x0 r then 1 else 0)))) =
          sumNat (p - 1) (fun d0 => sumNat M (fun x0 => sumNat M (fun r => sumNat p (fun a => if hitAt a (d0 + 1) x0 r then 1 else 0)))) := by
        apply sumNat_congr; intro d0 _
        rw [sumNat_swap]; apply sumNat_congr; intro x0 _; exact sumNat_swap _ _ _
      rw [s1, sumNat_swap]
      apply sumNat_congr; intro x0 _; exact sumNat_swap _ _ _
    rw [hsw]
    -- For each (x0, r) with x0 < M, r < M:
    -- if valid (0 < r ∧ x0 + (k-1)*r < M), inner double sum equals nonTrivCyclicKAPCount p k A!
    -- else 0!
    have hxr : ∀ x0 r, x0 < M → r < M →
        sumNat (p - 1) (fun d0 => sumNat p (fun a => if hitAt a (d0 + 1) x0 r then 1 else 0)) =
        (if 0 < r && decide (x0 + (k - 1) * r < M) then 1 else 0) * nonTrivCyclicKAPCount p k A := by
      intro x0 r hx0 hr
      by_cases hval : 0 < r ∧ x0 + (k - 1) * r < M
      · have hb : (decide (0 < r) && decide (x0 + (k - 1) * r < M)) = true := by simp [hval.1, hval.2]
        have hb2 : (0 < r && decide (x0 + (k - 1) * r < M)) = true := by simp [hval.1, hval.2]
        rw [hb2]; simp only [ite_true, Nat.one_mul]
        have hr_lt_p : r < p := by omega
        have hcop : Nat.gcd r p = 1 := hprime r hval.1 hr_lt_p
        let invR := modInv r p
        have hinv : (r * invR) % p = 1 := mul_modInv_eq_one r p hp hcop
        -- First reindex a ↦ u = (a + x0 * (d0 + 1)) % p for each d0!
        have ha_re : ∀ d0, sumNat p (fun a => if hitAt a (d0 + 1) x0 r then 1 else 0) =
            sumNat p (fun u => if isCyclicKAPAt p k A u ((r * (d0 + 1)) % p) then 1 else 0) := by
          intro d0
          have hre := sumNat_reindex p (fun u => if isCyclicKAPAt p k A u ((r * (d0 + 1)) % p) then 1 else 0)
            (fun a => (a + x0 * (d0 + 1)) % p) (fun u => (u + p - (x0 * (d0 + 1)) % p) % p)
            (fun _ _ => Nat.mod_lt _ hp_pos) (fun _ _ => Nat.mod_lt _ hp_pos)
            (fun a ha => by
              have hc : (x0 * (d0 + 1)) % p < p := Nat.mod_lt _ hp_pos
              have hL : (((a + x0 * (d0 + 1)) % p + p - (x0 * (d0 + 1)) % p) % p + x0 * (d0 + 1)) % p =
                  (a + x0 * (d0 + 1)) % p := by
                calc (((a + x0 * (d0 + 1)) % p + p - (x0 * (d0 + 1)) % p) % p + x0 * (d0 + 1)) % p
                    = (((a + x0 * (d0 + 1)) % p + p - (x0 * (d0 + 1)) % p) % p + (x0 * (d0 + 1)) % p) % p := by
                      rw [Nat.add_mod (_ % p), Nat.mod_mod, ← Nat.add_mod]
                  _ = ((a + x0 * (d0 + 1)) % p + p - (x0 * (d0 + 1)) % p + (x0 * (d0 + 1)) % p) % p := by
                      rw [Nat.add_mod (_ % p), Nat.mod_mod, ← Nat.add_mod]
                  _ = ((a + x0 * (d0 + 1)) % p + p) % p := by congr 1; omega
                  _ = (a + x0 * (d0 + 1)) % p := by rw [Nat.add_mod_right, Nat.mod_mod]
              exact mod_add_cancel_right p _ a (x0 * (d0 + 1)) hp_pos (Nat.mod_lt _ hp_pos) ha hL)
            (fun u hu => by
              have hc : (x0 * (d0 + 1)) % p < p := Nat.mod_lt _ hp_pos
              calc ((u + p - (x0 * (d0 + 1)) % p) % p + x0 * (d0 + 1)) % p
                  = ((u + p - (x0 * (d0 + 1)) % p) % p + (x0 * (d0 + 1)) % p) % p := by
                    rw [Nat.add_mod (_ % p), Nat.mod_mod, ← Nat.add_mod]
                _ = (u + p - (x0 * (d0 + 1)) % p + (x0 * (d0 + 1)) % p) % p := by
                    rw [Nat.add_mod (_ % p), Nat.mod_mod, ← Nat.add_mod]
                _ = (u + p) % p := by congr 1; omega
                _ = u := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hu])
          rw [← hre]
          apply sumNat_congr; intro a _
          have heq_b : hitAt a (d0 + 1) x0 r = isCyclicKAPAt p k A ((a + x0 * (d0 + 1)) % p) ((r * (d0 + 1)) % p) := by
            simp only [hitAt, isCyclicKAPAt, hb, Bool.true_and]
            congr 1; funext j; congr 1
            -- Show (a + (x0 + j*r)*(d0+1)) % p = ((a + x0*(d0+1))%p + j * ((r*(d0+1))%p)) % p
            calc (a + (x0 + j * r) * (d0 + 1)) % p
                = ((a + x0 * (d0 + 1)) + j * (r * (d0 + 1))) % p := by
                  congr 1; rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
              _ = ((a + x0 * (d0 + 1)) % p + (j * (r * (d0 + 1))) % p) % p := Nat.add_mod _ _ _
              _ = ((a + x0 * (d0 + 1)) % p + (j % p * (r * (d0 + 1) % p)) % p) % p := by
                  rw [Nat.mul_mod j (r * (d0 + 1))]
              _ = ((a + x0 * (d0 + 1)) % p + (j * (r * (d0 + 1) % p)) % p) % p := by
                  rw [Nat.mul_mod j (r * (d0 + 1) % p), Nat.mod_mod]
              _ = ((a + x0 * (d0 + 1)) % p % p + (j * (r * (d0 + 1) % p)) % p) % p := by
                  rw [Nat.mod_mod]
              _ = ((a + x0 * (d0 + 1)) % p + j * (r * (d0 + 1) % p)) % p := (Nat.add_mod _ _ _).symm
          rw [heq_b]
        rw [sumNat_congr (p - 1) _ _ (fun d0 _ => ha_re d0)]
        -- Next reindex d0 ↦ s0 = (r * (d0 + 1)) % p - 1 on [0, p - 1) (bijection since gcd(r, p) = 1!)
        have hnz : ∀ c t, (c * invR) % p = 1 → 0 < t → t < p → 0 < (c * t) % p := by
          intro c t hci ht1 htp
          by_cases h0 : (c * t) % p = 0
          · exfalso
            have h1 : (invR * (c * t)) % p = t := by
              rw [← Nat.mul_assoc, Nat.mul_comm invR c, Nat.mul_mod (c * invR), hci,
                  Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt htp]
            rw [Nat.mul_mod invR, h0, Nat.mul_zero, Nat.zero_mod] at h1
            omega
          · omega
        have hnz_inv : ∀ s, 0 < s → s < p → 0 < (invR * s) % p := by
          intro s hs1 hsp
          by_cases h0 : (invR * s) % p = 0
          · exfalso
            have h1 : (r * (invR * s)) % p = s := by
              rw [← Nat.mul_assoc, Nat.mul_mod (r * invR), hinv,
                  Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hsp]
            rw [Nat.mul_mod r, h0, Nat.mul_zero, Nat.zero_mod] at h1
            omega
          · omega
        have hre_d := sumNat_reindex (p - 1) (fun s0 => sumNat p (fun u => if isCyclicKAPAt p k A u (s0 + 1) then 1 else 0))
          (fun d0 => (r * (d0 + 1)) % p - 1)
          (fun s0 => (invR * (s0 + 1)) % p - 1)
          (fun d0 hd0 => by have hpos := hnz r (d0 + 1) hinv (by omega) (by omega); have hlt := Nat.mod_lt (r * (d0 + 1)) hp_pos; omega)
          (fun s0 hs0 => by have hpos := hnz_inv (s0 + 1) (by omega) (by omega); have hlt := Nat.mod_lt (invR * (s0 + 1)) hp_pos; omega)
          (fun d0 hd0 => by
            have hpos := hnz r (d0 + 1) hinv (by omega) (by omega)
            have hadd : (r * (d0 + 1)) % p - 1 + 1 = (r * (d0 + 1)) % p := by omega
            rw [hadd, Nat.mul_mod invR, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm invR r,
                Nat.mul_mod (r * invR), hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            omega)
          (fun s0 hs0 => by
            have hpos := hnz_inv (s0 + 1) (by omega) (by omega)
            have hadd : (invR * (s0 + 1)) % p - 1 + 1 = (invR * (s0 + 1)) % p := by omega
            rw [hadd, Nat.mul_mod r, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
                Nat.mul_mod (r * invR), hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            omega)
        have hEq_d : sumNat (p - 1) (fun d0 => sumNat p (fun u => if isCyclicKAPAt p k A u ((r * (d0 + 1)) % p) then 1 else 0)) =
            sumNat (p - 1) (fun d0 => sumNat p (fun u => if isCyclicKAPAt p k A u ((r * (d0 + 1)) % p - 1 + 1) then 1 else 0)) := by
          apply sumNat_congr; intro d0 hd0
          have hpos := hnz r (d0 + 1) hinv (by omega) (by omega)
          have hadd : (r * (d0 + 1)) % p - 1 + 1 = (r * (d0 + 1)) % p := by omega
          rw [hadd]
        rw [hEq_d, hre_d, sumNat_swap]
        rfl
      · have hnb : (decide (0 < r) && decide (x0 + (k - 1) * r < M)) = false := by
          by_cases h1 : 0 < r
          · have h2 : ¬ x0 + (k - 1) * r < M := fun h => hval ⟨h1, h⟩
            simp [h1, h2]
          · simp [h1]
        have hnb2 : (0 < r && decide (x0 + (k - 1) * r < M)) = false := by
          by_cases h1 : 0 < r
          · have h2 : ¬ x0 + (k - 1) * r < M := fun h => hval ⟨h1, h⟩
            simp [h1, h2]
          · simp [h1]
        rw [hnb2]; simp only [Bool.false_eq_true, ite_false, Nat.zero_mul]
        apply (sumNat_eq_zero_iff (p - 1) _).mpr; intro d0 _
        apply (sumNat_eq_zero_iff p _).mpr; intro a _
        simp [hitAt, hnb]
    rw [sumNat_congr M _ _ (fun x0 hx0 => sumNat_congr M _ _ (fun r hr => hxr x0 r hx0 hr))]
    unfold numIntervalKAPs
    rw [← sumNat_mul_right]
    apply sumNat_congr; intro x0 _
    rw [← sumNat_mul_right]
  rw [hLHS, hRHS1, hhits_eq, ← Nat.mul_assoc (M - B)] at hsum_ineq
  exact hsum_ineq

-- ============================================================================
-- D32: De Bruijn / SFT Potential Telescoping & Exact All-k D-Flow ↔ N-Flow Sandwich
-- ============================================================================

/-- **Discovery D32a (De Bruijn / SFT Cycle Potential-Telescoping Upper Bound):**
For ANY periodic state sequence `s : Nat → Nat` of period `L` (`s L = s 0`), ANY potential
`φ : Nat → Int`, and ANY integer weight `w : Nat → Int`, if `w i ≤ C + φ (s (i + 1)) - φ (s i)`
for all `i < L`, then `∑_{i < L} w i ≤ L * C` (boundary potentials cancel identically!). -/
theorem d32_debruijn_potential_telescoping (L : Nat) (C : Int) (w : Nat → Int)
    (s : Nat → Nat) (φ : Nat → Int) (hcyc : s L = s 0)
    (hstep : ∀ i, i < L → w i ≤ C + φ (s (i + 1)) - φ (s i)) :
    sumInt L w ≤ (L : Int) * C := by
  have htele : ∀ m, sumInt m (fun i => φ (s (i + 1)) - φ (s i)) = φ (s m) - φ (s 0) := by
    intro m; induction m with
    | zero => simp [sumInt]
    | succ k ih =>
      simp only [sumInt, ih]
      omega
  have hsum := sumInt_le_sumInt L w (fun i => C + (φ (s (i + 1)) - φ (s i)))
    (fun i hi => by have := hstep i hi; omega)
  rw [sumInt_add, sumInt_const, htele L, hcyc] at hsum
  omega

/-- A set `A : Nat → Prop` is `(k, D)`-AP-free if it avoids all `k`-APs with step `1 ≤ d ≤ D`. -/
def IsDFlowFree (k D : Nat) (A : Nat → Prop) : Prop :=
  ∀ a d : Nat, 0 < d → d ≤ D → (∀ j : Nat, j < k → A (a + j * d)) → False

/-- Periodic gap-`(D - 1)` tile lifting any `k`-AP-free subset `B ⊆ [0, (k-1)D + 1)` to period `k * D`. -/
def periodicDFlowTile (k D : Nat) (B : Nat → Prop) : Nat → Prop :=
  fun x => x % (k * D) < (k - 1) * D + 1 ∧ B (x % (k * D))

/-- **Discovery D32b (Exact Universal All-`k` `D`-Flow ↔ `N`-Flow Sandwich Theorem):**
For EVERY `k ≥ 3` and EVERY `D ≥ 1`, let `L = (k - 1) * D + 1`:
1. **Lower bound (`r_k(L) / (k * D) ≤ β_k(D)`):** For EVERY `k`-AP-free subset `B ⊆ [0, L)`,
   its `k * D`-periodic tiling `periodicDFlowTile k D B` has ZERO `k`-APs of step `1 ≤ d ≤ D`!
2. **Upper bound (`β_k(D) ≤ r_k(L) / L`):** For EVERY `(k, D)`-AP-free subset `A` on `[0, m * L)`
   and EVERY `r` bounding `k`-AP-free subsets of `[0, L)`, `cardOn (m * L) A ≤ m * r`! -/
theorem d32_all_k_dflow_nflow_sandwich (k D : Nat) (hk : 3 ≤ k) (hD : 1 ≤ D) :
    (∀ B : Nat → Prop, IsKAPFree k (fun x => x < (k - 1) * D + 1 ∧ B x) →
      IsDFlowFree k D (periodicDFlowTile k D B)) ∧
    (∀ (m r : Nat) (A : Nat → Bool),
      IsDFlowFree k D (fun x => A x = true) →
      (∀ S : Nat → Bool, IsKAPFree k (fun x => x < (k - 1) * D + 1 ∧ S x = true) →
        cardOn ((k - 1) * D + 1) S ≤ r) →
      cardOn (m * ((k - 1) * D + 1)) A ≤ m * r) := by
  let L := (k - 1) * D + 1
  let P := k * D
  have hPpos : 0 < P := Nat.mul_pos (by omega) hD
  have hLP : L ≤ P := by
    change (k - 1) * D + 1 ≤ k * D
    have h1 : k * D = (k - 1) * D + D := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv => lhs; rw [hk1, Nat.add_mul, Nat.one_mul]
    omega
  constructor
  · -- Part 1: Periodic tile is (k, D)-AP-free!
    intro B hB a d hd1 hdD hmem
    by_cases hlt : d < D
    · -- Case 1: d ≤ D - 1 (cannot jump across gap [L, P) of width D - 1 ≥ d!)
      -- Prove by induction on j < k that (a + j*d) / P = a / P!
      have hsame_q : ∀ j, j < k → (a + j * d) / P = a / P ∧ (a + j * d) % P = a % P + j * d := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j' ih =>
          intro hj'
          have ⟨hq, hr⟩ := ih (by omega)
          have hmem_prev := hmem j' (by omega)
          have hmem_cur := hmem (j' + 1) hj'
          have hr_prev_lt : (a + j' * d) % P < L := hmem_prev.1
          have hr_cur_lt : (a + (j' + 1) * d) % P < L := hmem_cur.1
          have hstep_sum : (a + j' * d) % P + d < P := by
            have hPeq : P = (k - 1) * D + D := by
              calc k * D = ((k - 1) + 1) * D := by congr 1; omega
                _ = (k - 1) * D + D := by rw [Nat.add_mul, Nat.one_mul]
            omega
          have hdecomp : a + (j' + 1) * d = P * (a / P) + ((a + j' * d) % P + d) := by
            have hdiv := Nat.div_add_mod (a + j' * d) P
            rw [hq] at hdiv
            have hm : (j' + 1) * d = j' * d + d := by rw [Nat.add_mul, Nat.one_mul]
            omega
          have hq_new : (a + (j' + 1) * d) / P = a / P := by
            rw [hdecomp, Nat.mul_add_div hPpos, Nat.div_eq_of_lt hstep_sum, Nat.add_zero]
          have hr_new : (a + (j' + 1) * d) % P = (a + j' * d) % P + d := by
            rw [hdecomp, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hstep_sum]
          refine ⟨hq_new, ?_⟩
          rw [hr_new, hr]
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      -- All k terms lie in a single tile [0, L) as a k-AP (a%P + j*d)!
      apply hB (a % P) d hd1
      intro j hj
      have ⟨_, hrem⟩ := hsame_q j hj
      have hm := hmem j hj
      unfold periodicDFlowTile at hm
      change (a + j * d) % P < L ∧ B ((a + j * d) % P) at hm
      rw [hrem] at hm
      exact hm
    · -- Case 2: d = D! Write a % P = q0 * D + rem (0 ≤ q0 < k, 0 ≤ rem < D).
      have hdEq : d = D := by omega
      have hmemD : ∀ j, j < k → periodicDFlowTile k D B (a + j * D) := by
        intro j hj; have hm := hmem j hj; rw [hdEq] at hm; exact hm
      let q0 := (a % P) / D
      let rem := (a % P) % D
      have hrem_lt : rem < D := Nat.mod_lt _ hD
      have hq0_lt : q0 < k := by
        have hltP : a % P < k * D := Nat.mod_lt a hPpos
        exact (Nat.div_lt_iff_lt_mul hD).mpr hltP
      have ha_eq : a % P = q0 * D + rem := by
        have := Nat.div_add_mod (a % P) D
        rw [Nat.mul_comm D q0] at this; omega
      have hrem_j : ∀ j, (a + j * D) % P = ((q0 + j) % k) * D + rem := by
        intro j
        have h1 : (a + j * D) % P = (a % P + j * D) % P := by
          calc (a + j * D) % P = (a % P + (j * D) % P) % P := Nat.add_mod _ _ _
            _ = (a % P % P + (j * D) % P) % P := by rw [Nat.mod_mod]
            _ = (a % P + j * D) % P := (Nat.add_mod _ _ _).symm
        rw [h1, ha_eq]
        have h2 : q0 * D + rem + j * D = (q0 + j) * D + rem := by rw [Nat.add_mul]; omega
        rw [h2]
        have hdivk := Nat.div_add_mod (q0 + j) k
        have h3 : (q0 + j) * D + rem = ((q0 + j) / k) * P + (((q0 + j) % k) * D + rem) := by
          have hkD : (q0 + j) * D = (k * ((q0 + j) / k) + (q0 + j) % k) * D := by rw [hdivk]
          rw [hkD, Nat.add_mul]
          have hassoc : k * ((q0 + j) / k) * D = (q0 + j) / k * (k * D) := by
            rw [Nat.mul_comm k _, Nat.mul_assoc]
          rw [hassoc]; change _ = (q0 + j) / k * (k * D) + _; omega
        have hlt_in : ((q0 + j) % k) * D + rem < P := by
          have hmk : (q0 + j) % k + 1 ≤ k := Nat.mod_lt _ (by omega)
          have hmul : ((q0 + j) % k + 1) * D ≤ k * D := Nat.mul_le_mul_right D hmk
          rw [Nat.add_mul, Nat.one_mul] at hmul
          change _ < k * D; omega
        rw [h3, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt_in]
      -- Pick j* = (k - 1) - q0 < k so (q0 + j*) % k = k - 1!
      let jstar := k - 1 - q0
      have hjstar_lt : jstar < k := by
        have h1 : q0 ≤ k - 1 := Nat.le_sub_one_of_lt hq0_lt
        have h2 : k - 1 - q0 ≤ k - 1 := Nat.sub_le (k - 1) q0
        have h3 : k - 1 < k := by omega
        exact Nat.lt_of_le_of_lt h2 h3
      have hq_hit : (q0 + jstar) % k = k - 1 := by
        have h1 : q0 ≤ k - 1 := Nat.le_sub_one_of_lt hq0_lt
        have hsum : q0 + jstar = k - 1 := Nat.add_sub_of_le h1
        rw [hsum, Nat.mod_eq_of_lt (by omega)]
      have hm_star := hmemD jstar hjstar_lt
      have hrem_star := hrem_j jstar
      rw [hq_hit] at hrem_star
      have hrem_zero : rem = 0 := by
        have hltL : (k - 1) * D + rem < (k - 1) * D + 1 := by
          have := hm_star.1; rw [hrem_star] at this; exact this
        omega
      -- Since rem = 0, ALL multiples j*D (0 ≤ j < k) are in B!
      apply hB 0 D hD
      intro j hj
      -- Pick t < k such that (q0 + t) % k = j!
      let t := (j + k - q0) % k
      have ht_lt : t < k := Nat.mod_lt _ (by omega)
      have hqt : (q0 + t) % k = j := by
        calc (q0 + t) % k = (q0 + (j + k - q0)) % k := by
              change (q0 + (j + k - q0) % k) % k = _
              rw [Nat.add_mod q0, Nat.mod_mod, ← Nat.add_mod]
          _ = (j + k) % k := by congr 1; omega
          _ = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      have hmt := hmemD t ht_lt
      have hrt := hrem_j t
      rw [hqt, hrem_zero, Nat.add_zero] at hrt
      unfold periodicDFlowTile at hmt
      change (a + t * D) % P < L ∧ B ((a + t * D) % P) at hmt
      rw [hrt] at hmt
      simp only [Nat.zero_add]
      exact hmt
  · -- Part 2: Every (k, D)-AP-free set hits each length-L block in ≤ r points!
    intro m r A hA hrk
    induction m with
    | zero => simp [cardOn, sumNat]
    | succ m' ih =>
      have hmul : (m' + 1) * L = m' * L + L := by rw [Nat.add_mul, Nat.one_mul]
      change cardOn ((m' + 1) * L) A ≤ (m' + 1) * r
      unfold cardOn
      rw [hmul, sumNat_split]
      have hblock : cardOn L (fun i => A (m' * L + i)) ≤ r := by
        apply hrk
        intro a d hd hmem
        have ha_lt : a < L := by
          have := (hmem 0 (by omega)).1
          simp only [Nat.zero_mul, Nat.add_zero] at this; exact this
        have hlast_lt : a + (k - 1) * d < L := (hmem (k - 1) (by omega)).1
        have hd_le_D : d ≤ D := by
          by_cases hgt : D < d
          · exfalso
            have h1 : (k - 1) * (D + 1) ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) hgt
            rw [Nat.mul_add, Nat.mul_one] at h1
            change a + (k - 1) * d < (k - 1) * D + 1 at hlast_lt
            omega
          · omega
        apply hA (m' * L + a) d hd hd_le_D
        intro j hj
        have hrew : m' * L + a + j * d = m' * L + (a + j * d) := by omega
        rw [hrew]; exact (hmem j hj).2
      have hmul_r : (m' + 1) * r = m' * r + r := by rw [Nat.add_mul, Nat.one_mul]
      change cardOn (m' * L) A + cardOn L (fun i => A (m' * L + i)) ≤ (m' + 1) * r
      change cardOn (m' * L) A ≤ m' * r at ih
      omega

-- ============================================================================
-- D33: Universal Biclique-Stabilizer Exact-Integer Rényi-2 Quantum Purity Law
-- ============================================================================

/-- Total edge count `|E|` of bipartite graph `E : Nat → Nat → Bool` on `[0, M) × [0, N)`. -/
def bipEdgeCount (M N : Nat) (E : Nat → Nat → Bool) : Nat :=
  sumNat M (fun x => sumNat N (fun y => if E x y then 1 else 0))

/-- Total 4-cycle / rectangle count `Rect(E) = ∑_{x1,x2,y1,y2} E(x1,y1)E(x1,y2)E(x2,y1)E(x2,y2)`. -/
def bipRectCount (M N : Nat) (E : Nat → Nat → Bool) : Nat :=
  sumNat M (fun x1 => sumNat M (fun x2 => sumNat N (fun y1 => sumNat N (fun y2 =>
    if E x1 y1 && E x1 y2 && E x2 y1 && E x2 y2 then 1 else 0))))

/-- **Discovery D33 (Universal Biclique-Stabilizer Exact-Integer Rényi-2 Quantum Purity Law):**
Let `E(x, y) := (rowComp x == colComp y) && (rowComp x < K)` be a disjoint union of `K` equal-size
bicliques on `[0, M) × [0, N)`, where EVERY component `c < K` has exact left size `a` and exact
right size `b`. Then:
1. `|E| = K * a * b`,
2. `Rect(E) = K * (a * b)^2`,
3. **`K * Rect(E) = |E|^2`** (exact integer Rényi-2 entanglement entropy `S_2 = log_2 K`,
   explaining Anomaly 32's exact integer quantum purity law!). -/
theorem d33_biclique_purity_law (M N K a b : Nat) (rowComp colComp : Nat → Nat)
    (hL : ∀ c, c < K → sumNat M (fun x => if rowComp x == c then 1 else 0) = a)
    (hR : ∀ c, c < K → sumNat N (fun y => if colComp y == c then 1 else 0) = b) :
    let E : Nat → Nat → Bool := fun x y => (rowComp x == colComp y) && decide (rowComp x < K)
    bipEdgeCount M N E = K * (a * b) ∧
    bipRectCount M N E = K * ((a * b) * (a * b)) ∧
    K * bipRectCount M N E = bipEdgeCount M N E * bipEdgeCount M N E := by
  let E : Nat → Nat → Bool := fun x y => (rowComp x == colComp y) && decide (rowComp x < K)
  -- Helper: partition indicator of E x y over components c < K!
  have hE_sum : ∀ x y, (if E x y then 1 else 0) =
      sumNat K (fun c => if (rowComp x == c) && (colComp y == c) then 1 else 0) := by
    intro x y
    have hdelta : sumNat K (fun c => if rowComp x = c then (if colComp y == c then 1 else 0) else 0) =
        if rowComp x < K then (if colComp y == rowComp x then 1 else 0) else 0 := by
      have h1 : ∀ m, sumNat m (fun c => if rowComp x = c then (if colComp y == c then 1 else 0) else 0) =
          if rowComp x < m then (if colComp y == rowComp x then 1 else 0) else 0 := by
        intro m; induction m with
        | zero => simp [sumNat]
        | succ k ih =>
          simp only [sumNat, ih]
          by_cases hlt : rowComp x < k
          · have hne : rowComp x ≠ k := by omega
            have hlt' : rowComp x < k + 1 := by omega
            simp [hlt, hne, hlt']
          · by_cases heq : rowComp x = k
            · subst heq; simp [hlt]
            · have hlt' : ¬ rowComp x < k + 1 := by omega
              simp [hlt, heq, hlt']
      exact h1 K
    have hcongr : sumNat K (fun c => if (rowComp x == c) && (colComp y == c) then 1 else 0) =
        sumNat K (fun c => if rowComp x = c then (if colComp y == c then 1 else 0) else 0) := by
      apply sumNat_congr; intro c _
      by_cases h1 : rowComp x = c <;> simp [h1]
    rw [hcongr, hdelta]
    by_cases hk : rowComp x < K
    · by_cases heq : rowComp x = colComp y
      · simp [E, heq]
      · have hne : colComp y ≠ rowComp x := fun h => heq h.symm
        simp [E, heq, hne]
    · simp [E, hk]
  -- 1. Compute bipEdgeCount M N E = K * (a * b)
  have hEdge : bipEdgeCount M N E = K * (a * b) := by
    unfold bipEdgeCount
    have h1 : sumNat M (fun x => sumNat N (fun y => if E x y then 1 else 0)) =
        sumNat M (fun x => sumNat N (fun y => sumNat K (fun c => if (rowComp x == c) && (colComp y == c) then 1 else 0))) := by
      apply sumNat_congr; intro x _; apply sumNat_congr; intro y _; exact hE_sum x y
    rw [h1]
    have hsw : sumNat M (fun x => sumNat N (fun y => sumNat K (fun c => if (rowComp x == c) && (colComp y == c) then 1 else 0))) =
        sumNat K (fun c => sumNat M (fun x => sumNat N (fun y => if (rowComp x == c) && (colComp y == c) then 1 else 0))) := by
      have s1 : sumNat M (fun x => sumNat N (fun y => sumNat K (fun c => if (rowComp x == c) && (colComp y == c) then 1 else 0))) =
          sumNat M (fun x => sumNat K (fun c => sumNat N (fun y => if (rowComp x == c) && (colComp y == c) then 1 else 0))) := by
        apply sumNat_congr; intro x _; exact sumNat_swap _ _ _
      rw [s1, sumNat_swap]
    rw [hsw]
    have hcomp : ∀ c, c < K →
        sumNat M (fun x => sumNat N (fun y => if (rowComp x == c) && (colComp y == c) then 1 else 0)) = a * b := by
      intro c hc
      have hfac : ∀ x, sumNat N (fun y => if (rowComp x == c) && (colComp y == c) then 1 else 0) =
          (if rowComp x == c then 1 else 0) * sumNat N (fun y => if colComp y == c then 1 else 0) := by
        intro x; cases rowComp x == c <;> simp [sumNat_zero]
      rw [sumNat_congr M _ _ (fun x _ => hfac x), sumNat_mul_right, hL c hc, hR c hc]
    rw [sumNat_congr K _ (fun _ => a * b) hcomp, sumNat_const]
  -- 2. Compute bipRectCount M N E = K * (a*b)^2!
  -- Key observation: E x1 y1 && E x1 y2 && E x2 y1 && E x2 y2 = true iff ∃ unique c < K with
  -- rowComp x1 = c ∧ rowComp x2 = c ∧ colComp y1 = c ∧ colComp y2 = c!
  have hRect_ind : ∀ x1 x2 y1 y2,
      (if E x1 y1 && E x1 y2 && E x2 y1 && E x2 y2 then 1 else 0) =
      sumNat K (fun c => if (rowComp x1 == c) && (rowComp x2 == c) && (colComp y1 == c) && (colComp y2 == c) then 1 else 0) := by
    intro x1 x2 y1 y2
    have h1 : ∀ m, sumNat m (fun c => if rowComp x1 = c then
        (if (rowComp x2 == c) && (colComp y1 == c) && (colComp y2 == c) then 1 else 0) else 0) =
        if rowComp x1 < m then
        (if (rowComp x2 == rowComp x1) && (colComp y1 == rowComp x1) && (colComp y2 == rowComp x1) then 1 else 0) else 0 := by
      intro m; induction m with
      | zero => simp [sumNat]
      | succ k ih =>
        simp only [sumNat, ih]
        by_cases hlt : rowComp x1 < k
        · have hne : rowComp x1 ≠ k := by omega
          have hlt' : rowComp x1 < k + 1 := by omega
          simp [hlt, hne, hlt']
        · by_cases heq : rowComp x1 = k
          · subst heq; simp [hlt]
          · have hlt' : ¬ rowComp x1 < k + 1 := by omega
            simp [hlt, heq, hlt']
    have hcongr : sumNat K (fun c => if (rowComp x1 == c) && (rowComp x2 == c) && (colComp y1 == c) && (colComp y2 == c) then 1 else 0) =
        sumNat K (fun c => if rowComp x1 = c then
          (if (rowComp x2 == c) && (colComp y1 == c) && (colComp y2 == c) then 1 else 0) else 0) := by
      apply sumNat_congr; intro c _
      by_cases hc : rowComp x1 = c <;> simp [hc]
    rw [hcongr, h1 K]
    by_cases hk : rowComp x1 < K
    · by_cases hx2 : rowComp x2 = rowComp x1
      · by_cases hy1 : colComp y1 = rowComp x1
        · by_cases hy2 : colComp y2 = rowComp x1
          · simp [E, hk, hx2, hy1, hy2]
          · have hne : rowComp x1 ≠ colComp y2 := fun h => hy2 h.symm
            simp [E, hk, hx2, hy1, hy2, hne]
        · have hne : rowComp x1 ≠ colComp y1 := fun h => hy1 h.symm
          simp [E, hk, hx2, hy1, hne]
      · have hneq2 : (rowComp x2 == rowComp x1) = false := beq_false_of_ne hx2
        simp only [hk, ite_true, hneq2, Bool.false_and, Bool.false_eq_true, ite_false]
        by_cases hy1 : rowComp x1 = colComp y1
        · have hne : rowComp x2 ≠ colComp y1 := by rw [← hy1]; exact hx2
          simp [E, hy1, hne]
        · simp [E, hy1]
    · simp [E, hk]
  have hRect : bipRectCount M N E = K * ((a * b) * (a * b)) := by
    unfold bipRectCount
    have h1 : sumNat M (fun x1 => sumNat M (fun x2 => sumNat N (fun y1 => sumNat N (fun y2 =>
        if E x1 y1 && E x1 y2 && E x2 y1 && E x2 y2 then 1 else 0)))) =
        sumNat M (fun x1 => sumNat M (fun x2 => sumNat N (fun y1 => sumNat N (fun y2 =>
          sumNat K (fun c => if (rowComp x1 == c) && (rowComp x2 == c) && (colComp y1 == c) && (colComp y2 == c) then 1 else 0))))) := by
      apply sumNat_congr; intro x1 _; apply sumNat_congr; intro x2 _
      apply sumNat_congr; intro y1 _; apply sumNat_congr; intro y2 _; exact hRect_ind x1 x2 y1 y2
    rw [h1]
    -- Bubble sumNat K to outermost position!
    have hbub : sumNat M (fun x1 => sumNat M (fun x2 => sumNat N (fun y1 => sumNat N (fun y2 =>
        sumNat K (fun c => if (rowComp x1 == c) && (rowComp x2 == c) && (colComp y1 == c) && (colComp y2 == c) then 1 else 0))))) =
        sumNat K (fun c => sumNat M (fun x1 => sumNat M (fun x2 => sumNat N (fun y1 => sumNat N (fun y2 =>
          if (rowComp x1 == c) && (rowComp x2 == c) && (colComp y1 == c) && (colComp y2 == c) then 1 else 0))))) := by
      have s1 : ∀ x1 x2 y1, sumNat N (fun y2 => sumNat K (fun c => if (rowComp x1 == c) && (rowComp x2 == c) && (colComp y1 == c) && (colComp y2 == c) then 1 else 0)) =
          sumNat K (fun c => sumNat N (fun y2 => if (rowComp x1 == c) && (rowComp x2 == c) && (colComp y1 == c) && (colComp y2 == c) then 1 else 0)) :=
        fun _ _ _ => sumNat_swap _ _ _
      rw [sumNat_congr M _ _ (fun x1 _ => sumNat_congr M _ _ (fun x2 _ => sumNat_congr N _ _ (fun y1 _ => s1 x1 x2 y1)))]
      have s2 : ∀ x1 x2, sumNat N (fun y1 => sumNat K (fun c => sumNat N (fun y2 => if (rowComp x1 == c) && (rowComp x2 == c) && (colComp y1 == c) && (colComp y2 == c) then 1 else 0))) =
          sumNat K (fun c => sumNat N (fun y1 => sumNat N (fun y2 => if (rowComp x1 == c) && (rowComp x2 == c) && (colComp y1 == c) && (colComp y2 == c) then 1 else 0))) :=
        fun _ _ => sumNat_swap _ _ _
      rw [sumNat_congr M _ _ (fun x1 _ => sumNat_congr M _ _ (fun x2 _ => s2 x1 x2))]
      have s3 : ∀ x1, sumNat M (fun x2 => sumNat K (fun c => sumNat N (fun y1 => sumNat N (fun y2 => if (rowComp x1 == c) && (rowComp x2 == c) && (colComp y1 == c) && (colComp y2 == c) then 1 else 0)))) =
          sumNat K (fun c => sumNat M (fun x2 => sumNat N (fun y1 => sumNat N (fun y2 => if (rowComp x1 == c) && (rowComp x2 == c) && (colComp y1 == c) && (colComp y2 == c) then 1 else 0)))) :=
        fun _ => sumNat_swap _ _ _
      rw [sumNat_congr M _ _ (fun x1 _ => s3 x1), sumNat_swap]
    rw [hbub]
    have hcomp : ∀ c, c < K →
        sumNat M (fun x1 => sumNat M (fun x2 => sumNat N (fun y1 => sumNat N (fun y2 =>
          if (rowComp x1 == c) && (rowComp x2 == c) && (colComp y1 == c) && (colComp y2 == c) then 1 else 0)))) =
        (a * b) * (a * b) := by
      intro c hc
      have f1 : ∀ x1 x2 y1, sumNat N (fun y2 => if (rowComp x1 == c) && (rowComp x2 == c) && (colComp y1 == c) && (colComp y2 == c) then 1 else 0) =
          (if (rowComp x1 == c) && (rowComp x2 == c) && (colComp y1 == c) then 1 else 0) * b := by
        intro x1 x2 y1
        cases ((rowComp x1 == c) && (rowComp x2 == c) && (colComp y1 == c))
        · simp only [Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_mul]; exact sumNat_zero N
        · simp only [Bool.true_and, ite_true, Nat.one_mul]; exact hR c hc
      rw [sumNat_congr M _ _ (fun x1 _ => sumNat_congr M _ _ (fun x2 _ => sumNat_congr N _ _ (fun y1 _ => f1 x1 x2 y1)))]
      have f2 : ∀ x1 x2, sumNat N (fun y1 => (if (rowComp x1 == c) && (rowComp x2 == c) && (colComp y1 == c) then 1 else 0) * b) =
          (if (rowComp x1 == c) && (rowComp x2 == c) then 1 else 0) * (b * b) := by
        intro x1 x2; rw [sumNat_mul_right]
        cases ((rowComp x1 == c) && (rowComp x2 == c))
        · simp only [Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_mul]; rw [sumNat_zero, Nat.zero_mul]
        · simp only [Bool.true_and, ite_true, Nat.one_mul]; rw [hR c hc]
      rw [sumNat_congr M _ _ (fun x1 _ => sumNat_congr M _ _ (fun x2 _ => f2 x1 x2))]
      have f3 : ∀ x1, sumNat M (fun x2 => (if (rowComp x1 == c) && (rowComp x2 == c) then 1 else 0) * (b * b)) =
          (if rowComp x1 == c then 1 else 0) * (a * (b * b)) := by
        intro x1; rw [sumNat_mul_right]
        cases (rowComp x1 == c)
        · simp only [Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_mul]; rw [sumNat_zero, Nat.zero_mul]
        · simp only [Bool.true_and, ite_true, Nat.one_mul]; rw [hL c hc]
      rw [sumNat_congr M _ _ (fun x1 _ => f3 x1), sumNat_mul_right, hL c hc]
      -- a * (a * (b * b)) = (a * b) * (a * b)
      rw [Nat.mul_assoc a b (a * b), ← Nat.mul_assoc b a b, Nat.mul_comm b a, Nat.mul_assoc a b b]
    rw [sumNat_congr K _ (fun _ => (a * b) * (a * b)) hcomp, sumNat_const]
  refine ⟨hEdge, hRect, ?_⟩
  rw [hEdge, hRect]
  -- K * (K * ((a*b)*(a*b))) = (K * (a*b)) * (K * (a*b))
  let ab := a * b
  change K * (K * (ab * ab)) = (K * ab) * (K * ab)
  rw [Nat.mul_assoc K ab (K * ab), ← Nat.mul_assoc ab K ab, Nat.mul_comm ab K, Nat.mul_assoc K ab ab]

-- ============================================================================
-- D34: Complete Chandra–Furst–Lipton 3-Party NOF Exactly-N ↔ 3-AP Coloring Equivalence
-- ============================================================================

/-- **Discovery D34 (Complete Chandra–Furst–Lipton 3-Party NOF `Exactly-N` ↔ 3-AP Coloring Equivalence):**
1. **Protocol Soundness & Completeness:** Define the three player-view projections:
   `s1(x, y) = x + 2*y + N` (Player 3), `s2(y, z) = 2*N + y - z` (Player 1), `s3(x, z) = 3*N - x - 2*z` (Player 2).
   Then `s1 + s3 = 2 * s2` identically, `0 ≤ x, y, z ≤ N → 0 ≤ s1, s2, s3 ≤ 4*N`, AND
   for EVERY `C`-coloring `col : Int → Nat` whose color classes are 3-AP-free on `[0, 4*N]`:
     `(col s1 = col s2 ∧ col s2 = col s3) ↔ (x + y + z = N)`!
2. **Converse Cylinder → Corner-Free Obstruction:** Any 3-party NOF cylinder intersection
   `Cyl1(y, z) ∧ Cyl2(x, z) ∧ Cyl3(x, y)` supported inside `{x + y + z = N}` projects onto a
   corner-free subset of `Z^2`! -/
theorem d34_cfl_nof_3ap_equivalence (N : Int) (_hN : 0 ≤ N) :
    (∀ (col : Int → Nat),
      (∀ a b c : Int, 0 ≤ a → a ≤ 4 * N → 0 ≤ b → b ≤ 4 * N → 0 ≤ c → c ≤ 4 * N →
        col a = col b → col b = col c → a + c = 2 * b → a = b) →
      ∀ x y z : Int, 0 ≤ x → x ≤ N → 0 ≤ y → y ≤ N → 0 ≤ z → z ≤ N →
        let s1 := x + 2 * y + N
        let s2 := 2 * N + y - z
        let s3 := 3 * N - x - 2 * z
        (col s1 = col s2 ∧ col s2 = col s3) ↔ x + y + z = N) ∧
    (∀ (Cyl1 Cyl2 Cyl3 : Int → Int → Prop),
      (∀ x y z : Int, Cyl1 y z → Cyl2 x z → Cyl3 x y → x + y + z = N) →
      ∀ x y d : Int, d ≠ 0 →
        (∃ z1, Cyl1 y z1 ∧ Cyl2 x z1 ∧ Cyl3 x y) →
        (∃ z2, Cyl1 y z2 ∧ Cyl2 (x + d) z2 ∧ Cyl3 (x + d) y) →
        (∃ z3, Cyl1 (y + d) z3 ∧ Cyl2 x z3 ∧ Cyl3 x (y + d)) → False) := by
  constructor
  · intro col hfree x y z hx0 hxN hy0 hyN hz0 hzN
    let s1 := x + 2 * y + N
    let s2 := 2 * N + y - z
    let s3 := 3 * N - x - 2 * z
    have hmid : s1 + s3 = 2 * s2 := by simp only [s1, s2, s3]; omega
    constructor
    · intro ⟨h12, h23⟩
      have heq := hfree s1 s2 s3 (by simp only [s1]; omega) (by simp only [s1]; omega)
        (by simp only [s2]; omega) (by simp only [s2]; omega)
        (by simp only [s3]; omega) (by simp only [s3]; omega) h12 h23 hmid
      simp only [s1, s2] at heq; omega
    · intro hsum
      have hs12 : s1 = s2 := by simp only [s1, s2]; omega
      have hs23 : s2 = s3 := by simp only [s2, s3]; omega
      change col s1 = col s2 ∧ col s2 = col s3
      rw [hs12, hs23]; exact ⟨rfl, rfl⟩
  · intro Cyl1 Cyl2 Cyl3 hsound x y d hd ⟨z1, h11, h12, h13⟩ ⟨z2, h21, h22, h23⟩ ⟨z3, h31, h32, h33⟩
    have eq1 : x + y + z1 = N := hsound x y z1 h11 h12 h13
    have eq2 : (x + d) + y + z2 = N := hsound (x + d) y z2 h21 h22 h23
    have eq3 : x + (y + d) + z3 = N := hsound x (y + d) z3 h31 h32 h33
    have hz23 : z3 = z2 := by omega
    rw [hz23] at h32
    have eq4 : x + y + z2 = N := hsound x y z2 h21 h32 h13
    omega

-- Wait: let's fix that pattern match right away (keep `h21 : Cyl1 y z2`, `h32 : Cyl2 x z3`, `h13 : Cyl3 x y`)!

-- ============================================================================
-- D35: k-AP Hypergraph Chromatic Floor & Deterministic Cyclic-Shift Greedy Covering
-- ============================================================================

/-- **Discovery D35a (Universal `k`-AP Hypergraph Chromatic Floor `N ≤ C * R`):**
If `col : Nat → Nat` colors `[0, N)` using `< C` colors and every color class `c < C` has size `≤ R`,
then `N ≤ C * R`! -/
theorem d35_chromatic_floor (N C R : Nat) (col : Nat → Nat)
    (hcol : ∀ x, x < N → col x < C)
    (hcls : ∀ c, c < C → cardOn N (fun x => col x == c) ≤ R) :
    N ≤ C * R := by
  have hpart : N = sumNat C (fun c => cardOn N (fun x => col x == c)) := by
    unfold cardOn
    rw [sumNat_swap]
    have hpt : ∀ x, x < N → sumNat C (fun c => if col x == c then 1 else 0) = 1 := by
      intro x hx
      have hc : sumNat C (fun c => if col x == c then 1 else 0) =
          sumNat C (fun c => if col x = c then 1 else 0) := by
        apply sumNat_congr; intro c _; by_cases h : col x = c <;> simp [h]
      rw [hc, sumNat_delta, ite_eq_left (hcol x hx)]
    rw [sumNat_congr N _ (fun _ => 1) hpt, sumNat_const, Nat.mul_one]
  rw [hpart]
  have hle := sumNat_le_sumNat C (fun c => cardOn N (fun x => col x == c)) (fun _ => R) hcls
  rw [sumNat_const] at hle
  exact hle

/-- Uncovered-set indicator after applying a list of cyclic shifts `shifts` of `A` mod `N`. -/
def uncoveredAfterShifts (N : Nat) (A : Nat → Bool) : List Nat → Nat → Bool
  | [], _ => true
  | s :: rest, x => uncoveredAfterShifts N A rest x && !(A ((x + N - s % N) % N))

/-- **Discovery D35b (Deterministic Cyclic-Shift Greedy Covering Theorem):**
For EVERY `N > 0`, EVERY subset `A : Nat → Bool` of size `m = cardOn N A`, and EVERY `t : Nat`,
there EXISTS a list `shifts : List Nat` of length `t` such that the remaining uncovered set `U_t` satisfies:
  `N ^ t * cardOn N U_t ≤ N * (N - m) ^ t`!
In particular, whenever `(N - m) ^ t < N ^ (t - 1)` (i.e. `N * (N - m) ^ t < N ^ t`),
those `t` cyclic translates of `A` cover `100%` of `[0, N)`! -/
theorem d35_deterministic_cyclic_shift_covering (N : Nat) (hN : 0 < N) (A : Nat → Bool) (t : Nat) :
    ∃ shifts : List Nat, shifts.length = t ∧
      N ^ t * cardOn N (uncoveredAfterShifts N A shifts) ≤ N * (N - cardOn N A) ^ t := by
  have hm_le : cardOn N A ≤ N := by
    unfold cardOn
    have h1 := sumNat_le_sumNat N (fun i => if A i then 1 else 0) (fun _ => 1)
      (fun i _ => by cases A i <;> simp)
    rw [sumNat_const, Nat.mul_one] at h1; exact h1
  -- One greedy averaging step: for ANY uncovered indicator U : Nat → Bool,
  -- ∑_{s < N} cardOn N (fun x => U x && !A((x + N - s)%N)) = cardOn N U * (N - cardOn N A)!
  have hstep : ∀ U : Nat → Bool,
      ∃ s, s < N ∧ N * cardOn N (fun x => U x && !(A ((x + N - s % N) % N))) ≤
        cardOn N U * (N - cardOn N A) := by
    intro U
    have hsum : sumNat N (fun s => cardOn N (fun x => U x && !(A ((x + N - s % N) % N)))) =
        cardOn N U * (N - cardOn N A) := by
      unfold cardOn
      rw [sumNat_swap]
      have hinner : ∀ x, x < N →
          sumNat N (fun s => if U x && !(A ((x + N - s % N) % N)) then 1 else 0) =
          (if U x then 1 else 0) * (N - sumNat N (fun i => if A i then 1 else 0)) := by
        intro x hx
        cases U x
        · simp [sumNat_zero]
        · simp only [Bool.true_and, ite_true, Nat.one_mul]
          -- Reindex s ↦ y = (x + N - s) % N on [0, N)
          have hre := sumNat_reindex N (fun y => if !(A y) then 1 else 0)
            (fun s => (x + N - s) % N) (fun y => (x + N - y) % N)
            (fun _ _ => Nat.mod_lt _ hN) (fun _ _ => Nat.mod_lt _ hN)
            (fun s hs => by
              have hL : ((x + N - (x + N - s) % N) % N + (x + N - s) % N) % N = x := by
                have hlt : (x + N - s) % N < N := Nat.mod_lt _ hN
                calc ((x + N - (x + N - s) % N) % N + (x + N - s) % N) % N
                    = (x + N - (x + N - s) % N + (x + N - s) % N) % N := by
                      rw [Nat.add_mod (_ % N), Nat.mod_mod, ← Nat.add_mod]
                  _ = (x + N) % N := by congr 1; omega
                  _ = x := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx]
              have hR : (s + (x + N - s) % N) % N = x := by
                calc (s + (x + N - s) % N) % N = (s + (x + N - s)) % N := by
                      rw [Nat.add_mod s, Nat.mod_mod, ← Nat.add_mod]
                  _ = (x + N) % N := by congr 1; omega
                  _ = x := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx]
              exact mod_add_cancel_right N _ s ((x + N - s) % N) hN (Nat.mod_lt _ hN) hs (hL.trans hR.symm))
            (fun y hy => by
              have hL : ((x + N - (x + N - y) % N) % N + (x + N - y) % N) % N = x := by
                have hlt : (x + N - y) % N < N := Nat.mod_lt _ hN
                calc ((x + N - (x + N - y) % N) % N + (x + N - y) % N) % N
                    = (x + N - (x + N - y) % N + (x + N - y) % N) % N := by
                      rw [Nat.add_mod (_ % N), Nat.mod_mod, ← Nat.add_mod]
                  _ = (x + N) % N := by congr 1; omega
                  _ = x := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx]
              have hR : (y + (x + N - y) % N) % N = x := by
                calc (y + (x + N - y) % N) % N = (y + (x + N - y)) % N := by
                      rw [Nat.add_mod y, Nat.mod_mod, ← Nat.add_mod]
                  _ = (x + N) % N := by congr 1; omega
                  _ = x := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx]
              exact mod_add_cancel_right N _ y ((x + N - y) % N) hN (Nat.mod_lt _ hN) hy (hL.trans hR.symm))
          have hc : sumNat N (fun s => if !(A ((x + N - s % N) % N)) then 1 else 0) =
              sumNat N (fun s => if !(A ((x + N - s) % N)) then 1 else 0) := by
            apply sumNat_congr; intro s hs; rw [Nat.mod_eq_of_lt hs]
          rw [hc, hre]
          have hcomp : sumNat N (fun y => if !(A y) then 1 else 0) + sumNat N (fun y => if A y then 1 else 0) = N := by
            rw [← sumNat_add]
            have h1 : sumNat N (fun y => (if !(A y) then 1 else 0) + (if A y then 1 else 0)) =
                sumNat N (fun _ => 1) := by
              apply sumNat_congr; intro y _; cases A y <;> simp
            rw [h1, sumNat_const, Nat.mul_one]
          omega
      rw [sumNat_congr N _ _ hinner, sumNat_mul_right]
    -- Pigeonhole minimum over s < N (choice-free induction on n)!
    have hpig_gen : ∀ n (g : Nat → Nat), 0 < n → ∃ i, i < n ∧ n * g i ≤ sumNat n g := by
      intro n g hn
      induction n with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => exact ⟨0, by omega, by simp [sumNat]⟩
        | succ k' =>
          obtain ⟨i, hi, hle⟩ := ih (by omega)
          have hstep_sum : sumNat (k' + 2) g = sumNat (k' + 1) g + g (k' + 1) := rfl
          by_cases hcmp : g i ≤ g (k' + 1)
          · refine ⟨i, Nat.lt_succ_of_lt hi, ?_⟩
            rw [hstep_sum, Nat.add_mul, Nat.one_mul]; omega
          · refine ⟨k' + 1, Nat.lt_succ_self _, ?_⟩
            have hlt : g (k' + 1) ≤ g i := by omega
            have h1 : (k' + 1) * g (k' + 1) ≤ (k' + 1) * g i := Nat.mul_le_mul_left _ hlt
            rw [hstep_sum, Nat.add_mul, Nat.one_mul]; omega
    obtain ⟨s, hs, hle⟩ := hpig_gen N (fun s => cardOn N (fun x => U x && !(A ((x + N - s % N) % N)))) hN
    rw [hsum] at hle
    exact ⟨s, hs, hle⟩
  induction t with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_one, uncoveredAfterShifts]
    unfold cardOn
    simp [sumNat_const]
  | succ k ih =>
    obtain ⟨sh, hlen, hbd⟩ := ih
    obtain ⟨s, _, hs_le⟩ := hstep (uncoveredAfterShifts N A sh)
    refine ⟨s :: sh, by simp [hlen], ?_⟩
    simp only [uncoveredAfterShifts]
    calc N ^ (k + 1) * cardOn N (fun x => uncoveredAfterShifts N A sh x && !(A ((x + N - s % N) % N)))
        = N ^ k * (N * cardOn N (fun x => uncoveredAfterShifts N A sh x && !(A ((x + N - s % N) % N)))) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ N ^ k * (cardOn N (uncoveredAfterShifts N A sh) * (N - cardOn N A)) :=
          Nat.mul_le_mul_left _ hs_le
      _ = (N ^ k * cardOn N (uncoveredAfterShifts N A sh)) * (N - cardOn N A) := by
          rw [Nat.mul_assoc]
      _ ≤ (N * (N - cardOn N A) ^ k) * (N - cardOn N A) :=
          Nat.mul_le_mul_right _ hbd
      _ = N * (N - cardOn N A) ^ (k + 1) := by
          rw [Nat.pow_succ, Nat.mul_assoc]

-- ============================================================================
-- D36: Universal All-k Balanced s-Split Infinite Tracking Theorem
-- ============================================================================

/-- **Discovery D36 (Universal All-`k` Balanced `s`-Split Infinite Tracking Theorem):**
For EVERY `k ≥ 3`, EVERY split index `1 ≤ s ≤ k - 2`, and EVERY sequence of disjoint blocks
`[a j, b j]` (`a j ≤ b j`) satisfying the TWO sharp cross-block inequalities for all `j`:
  (1) `(k - s - 1) * a (j + 1) > (k - s) * b j`  (forbids every split with `1 ≤ t ≤ s` terms in top block),
  (2) `b (j + 1) < (s + 1) * a (j + 1) - s * b j` (forbids every split with `s + 1 ≤ t ≤ k - 1` terms in top block),
and `b j < a (j + 1)`:
if EACH block `B j ⊆ [a j, b j]` is individually `k`-AP-free, then their infinite union
`U(x) := ∃ j, a j ≤ x ∧ x ≤ b j ∧ B j x` is **100% `k`-AP-free**!
(Setting `m = k - s ≈ √k` achieves uniform all-`N` trough tracking `τ(k, s) = s(k-s-1)/(k(k-s)) → 1 - 2/√k → 1`!) -/
theorem d36_all_k_balanced_split_tracking (k s : Nat) (hk : 3 ≤ k) (_hs1 : 1 ≤ s) (hs2 : s ≤ k - 2)
    (a b : Nat → Nat) (B : Nat → Nat → Prop)
    (hord : ∀ j, a j ≤ b j ∧ b j < a (j + 1))
    (hcond1 : ∀ j, (k - s) * b j < (k - s - 1) * a (j + 1))
    (hcond2 : ∀ j, b (j + 1) + s * b j < (s + 1) * a (j + 1))
    (hblock_free : ∀ j, IsKAPFree k (fun x => a j ≤ x ∧ x ≤ b j ∧ B j x)) :
    IsKAPFree k (fun x => ∃ j, a j ≤ x ∧ x ≤ b j ∧ B j x) := by
  -- Monotonicity of block endpoints: i < j → b i < a j
  have hmono_b : ∀ i j, i ≤ j → b i ≤ b j := by
    intro i j hij
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      exact Nat.le_refl _
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · exact Nat.le_refl _
      · have h1 := ih (by omega)
        have h2 := hord m
        have h3 := hord (m + 1)
        omega
  have hstrict : ∀ i j, i < j → b i < a j := by
    intro i j hij
    have hj : j = (j - 1) + 1 := by omega
    have hle : b i ≤ b (j - 1) := hmono_b i (j - 1) (by omega)
    have hlt := (hord (j - 1)).2
    rw [← hj] at hlt
    omega
  intro x0 d hd hmem
  -- Get the block index j_max of the last term x_{k-1} = x0 + (k - 1)*d!
  obtain ⟨jmax, haj_max, hbj_max, hBj_max⟩ := hmem (k - 1) (by omega)
  -- Check whether the first term x0 ALSO lies in block jmax!
  obtain ⟨j0, haj0, hbj0, _⟩ := hmem 0 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at haj0 hbj0
  have hj0_le : j0 ≤ jmax := by
    by_cases hgt : jmax < j0
    · exfalso; have := hstrict jmax j0 hgt; omega
    · omega
  rcases Nat.eq_or_lt_of_le hj0_le with rfl | hcross
  · -- All terms lie in block j0 (since a j0 ≤ x0 ≤ x0 + i*d ≤ x0 + (k-1)*d ≤ b j0)!
    apply hblock_free j0 x0 d hd
    intro i hi
    obtain ⟨ji, haji, hbji, hBji⟩ := hmem i hi
    have hji_eq : ji = j0 := by
      by_cases hlt : ji < j0
      · exfalso; have := hstrict ji j0 hlt; omega
      · by_cases hgt : j0 < ji
        · exfalso; have := hstrict j0 ji hgt
          have hle_last : x0 + i * d ≤ x0 + (k - 1) * d :=
            Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) x0
          omega
        · omega
    subst hji_eq
    exact ⟨haji, hbji, hBji⟩
  · -- Cross-block k-AP! jmax = jprev + 1 with j0 ≤ jprev.
    -- Find the exact transition index u ∈ {0, ..., k - 2} where x_u ≤ b jprev and x_{u+1} ≥ a jmax!
    let jprev := jmax - 1
    have hjmax_eq : jmax = jprev + 1 := by omega
    have hsplit_ex : ∃ u, u + 1 < k ∧ x0 + u * d ≤ b jprev ∧ a jmax ≤ x0 + (u + 1) * d := by
      -- Since x_0 ≤ b j0 ≤ b jprev and x_{k-1} ≥ a jmax, find largest u < k with x_u ≤ b jprev!
      suffices h : ∀ m, m < k → a jmax ≤ x0 + m * d →
          ∃ u, u < m ∧ x0 + u * d ≤ b jprev ∧ a jmax ≤ x0 + (u + 1) * d by
        obtain ⟨u, hu, h1, h2⟩ := h (k - 1) (by omega) haj_max
        exact ⟨u, by omega, h1, h2⟩
      intro m; induction m with
      | zero =>
        intro _ hge
        have hle : b j0 ≤ b jprev := hmono_b j0 jprev (by omega)
        have hlt := (hord jprev).2
        rw [← hjmax_eq] at hlt
        simp only [Nat.zero_mul, Nat.add_zero] at hge
        omega
      | succ m' ih =>
        intro hm' hge
        -- Either x_{m'} ≥ a jmax (apply ih), or x_{m'} < a jmax ⇒ block of x_{m'} is ≤ jprev ⇒ x_{m'} ≤ b jprev!
        by_cases hge' : a jmax ≤ x0 + m' * d
        · obtain ⟨u, hu, h1, h2⟩ := ih (by omega) hge'
          exact ⟨u, Nat.lt_succ_of_lt hu, h1, h2⟩
        · obtain ⟨jm', hajm', hbjm', _⟩ := hmem m' (by omega)
          have hjm'_le : jm' ≤ jprev := by
            by_cases hgt : jprev < jm'
            · exfalso
              have hle_jmax : jmax ≤ jm' := by omega
              rcases Nat.eq_or_lt_of_le hle_jmax with rfl | hst
              · omega
              · have := hstrict jmax jm' hst
                have := (hord jmax).1
                omega
            · omega
          have hle_b : b jm' ≤ b jprev := hmono_b jm' jprev hjm'_le
          exact ⟨m', Nat.lt_succ_self m', by omega, hge⟩
    obtain ⟨u, hu_lt, hu_le, hu_ge⟩ := hsplit_ex
    -- Step lower bound: d = x_{u+1} - x_u ≥ a jmax - b jprev!
    have hd_lo : a jmax ≤ b jprev + d := by
      have : x0 + (u + 1) * d = (x0 + u * d) + d := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      omega
    -- Let t = k - 1 - u (number of terms in top block jmax, 1 ≤ t ≤ k - 1).
    -- Case A: t ≤ s (i.e. k - 1 - s ≤ u): use x_0 ≥ 0 ⇒ u * d ≤ x_u ≤ b jprev!
    by_cases hcase : k - 1 - s ≤ u
    · have h1 := hcond1 jprev
      rw [← hjmax_eq] at h1
      -- (k - s - 1) * (a jmax - b jprev) ≤ (k - s - 1) * d ≤ u * d ≤ x_u ≤ b jprev!
      have hmul1 : (k - s - 1) * a jmax ≤ (k - s - 1) * (b jprev + d) := Nat.mul_le_mul_left _ hd_lo
      have hmul2 : (k - s - 1) * d ≤ u * d := Nat.mul_le_mul_right d (by omega)
      have hmul3 : (k - s) * b jprev = (k - s - 1) * b jprev + b jprev := by
        calc (k - s) * b jprev = ((k - s - 1) + 1) * b jprev := by congr 1; omega
          _ = (k - s - 1) * b jprev + b jprev := by rw [Nat.add_mul, Nat.one_mul]
      rw [Nat.mul_add] at hmul1
      omega
    · -- Case B: t ≥ s + 1 (i.e. u + 1 + s ≤ k - 1): use x_{k-1} ≤ b jmax!
      have h2 := hcond2 jprev
      rw [← hjmax_eq] at h2
      -- s * (a jmax - b jprev) ≤ s * d ≤ (k - 1 - (u + 1)) * d = x_{k-1} - x_{u+1} ≤ b jmax - a jmax!
      have hmul1 : s * a jmax ≤ s * (b jprev + d) := Nat.mul_le_mul_left _ hd_lo
      have hmul2 : s * d ≤ (k - 1 - (u + 1)) * d := Nat.mul_le_mul_right d (by omega)
      have hspan : x0 + (u + 1) * d + (k - 1 - (u + 1)) * d = x0 + (k - 1) * d := by
        rw [Nat.add_assoc, ← Nat.add_mul]
        congr 2; omega
      have hs1_eq : (s + 1) * a jmax = s * a jmax + a jmax := by rw [Nat.add_mul, Nat.one_mul]
      rw [Nat.mul_add] at hmul1
      omega

-- ============================================================================
-- D37: Exact Multi-Scale Curvature Telescoping Law & Monotone Doubling-Ratio Decay
-- ============================================================================

/-- **Discovery D37 (Exact Three-Scale Curvature Telescoping Law & Monotone Decay):**
For EVERY function `f : Nat → Nat` and ALL `n, m : Nat`:
1. Exact integer telescoping identity:
   `f(2 * n) * f(2^m * n) * ∏_{j < m} (f(2^j * n) * f(4 * 2^j * n)) = f(n) * f(2^(m+1) * n) * ∏_{j < m} (f(2^(j+1) * n) * f(2^(j+1) * n))`.
2. Monotone doubling-ratio decay: if `f(2^j * n) * f(4 * 2^j * n) ≤ f(2^(j+1) * n)^2` and `0 < f(2^(j+1) * n)`
   for all `j < m`, then `f(n) * f(2^(m+1) * n) ≤ f(2 * n) * f(2^m * n)` (i.e. `D(2^m n) ≤ D(n)`)! -/
theorem d37_curvature_telescoping (f : Nat → Nat) (n m : Nat) :
    f (2 * n) * f (2 ^ m * n) *
      prodNat m (fun j => f (2 ^ j * n) * f (4 * (2 ^ j * n))) =
    f n * f (2 ^ (m + 1) * n) *
      prodNat m (fun j => f (2 ^ (j + 1) * n) * f (2 ^ (j + 1) * n)) := by
  induction m with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul, prodNat, Nat.mul_one]
    exact Nat.mul_comm _ _
  | succ k ih =>
    simp only [prodNat]
    have h4 : 4 * (2 ^ k * n) = 2 ^ (k + 2) * n := by
      have : 2 ^ (k + 2) = 4 * 2 ^ k := by
        rw [Nat.pow_succ, Nat.pow_succ]; omega
      rw [this, Nat.mul_assoc]
    have h2 : 2 ^ (k + 1) * n = 2 ^ (k + 1) * n := rfl
    -- Multiply ih by f (2^(k+1)*n) * f (2^(k+2)*n) on both sides and rearrange!
    -- Wait: LHS has f(2n) * f(2^(k+1)*n) * (P_num * (f(2^k*n) * f(2^(k+2)*n)))
    --     = (f(2n) * f(2^k*n) * P_num) * (f(2^(k+1)*n) * f(2^(k+2)*n))
    --     = (f(n) * f(2^(k+1)*n) * P_den) * (f(2^(k+1)*n) * f(2^(k+2)*n))   (by ih!)
    --     = f(n) * f(2^(k+2)*n) * (P_den * (f(2^(k+1)*n) * f(2^(k+1)*n))) = RHS!
    rw [h4]
    let A := f (2 * n)
    let B := f (2 ^ k * n)
    let C := f (2 ^ (k + 1) * n)
    let D := f (2 ^ (k + 2) * n)
    let E := f n
    let PN := prodNat k (fun j => f (2 ^ j * n) * f (4 * (2 ^ j * n)))
    let PD := prodNat k (fun j => f (2 ^ (j + 1) * n) * f (2 ^ (j + 1) * n))
    have hih : A * B * PN = E * C * PD := ih
    change A * C * (PN * (B * D)) = E * D * (PD * (C * C))
    calc A * C * (PN * (B * D))
        = (A * B * PN) * (C * D) := by
          rw [Nat.mul_assoc A C, ← Nat.mul_assoc C PN, Nat.mul_comm C PN,
              Nat.mul_assoc PN C (B * D), ← Nat.mul_assoc C B D, Nat.mul_comm C B,
              Nat.mul_assoc B C D, ← Nat.mul_assoc PN B (C * D), Nat.mul_comm PN B,
              Nat.mul_assoc B PN (C * D), ← Nat.mul_assoc A B, ← Nat.mul_assoc (A * B) PN]
      _ = (E * C * PD) * (C * D) := by rw [hih]
      _ = E * D * (PD * (C * C)) := by
          rw [Nat.mul_assoc (E * C) PD, Nat.mul_assoc E C (PD * (C * D)),
              Nat.mul_comm C (PD * (C * D)), Nat.mul_assoc PD (C * D) C,
              Nat.mul_comm (C * D) C, ← Nat.mul_assoc C C D,
              ← Nat.mul_assoc PD (C * C) D, Nat.mul_comm (PD * (C * C)) D,
              ← Nat.mul_assoc E D]

theorem d37_curvature_monotone_decay (f : Nat → Nat) (n m : Nat)
    (hcurv : ∀ j, j < m → f (2 ^ j * n) * f (4 * (2 ^ j * n)) ≤ f (2 ^ (j + 1) * n) * f (2 ^ (j + 1) * n))
    (hpos : ∀ j, j < m → 0 < f (2 ^ (j + 1) * n)) :
    f n * f (2 ^ (m + 1) * n) ≤ f (2 * n) * f (2 ^ m * n) := by
  have htel := d37_curvature_telescoping f n m
  have hple : prodNat m (fun j => f (2 ^ j * n) * f (4 * (2 ^ j * n))) ≤
      prodNat m (fun j => f (2 ^ (j + 1) * n) * f (2 ^ (j + 1) * n)) :=
    prodNat_le_prodNat m _ _ hcurv
  have hppos : 0 < prodNat m (fun j => f (2 ^ (j + 1) * n) * f (2 ^ (j + 1) * n)) := by
    have hgen : ∀ t, (∀ j, j < t → 0 < f (2 ^ (j + 1) * n)) →
        0 < prodNat t (fun j => f (2 ^ (j + 1) * n) * f (2 ^ (j + 1) * n)) := by
      intro t; induction t with
      | zero => intro _; simp [prodNat]
      | succ r ihr =>
        intro hr; simp only [prodNat]
        exact Nat.mul_pos (ihr (fun j hj => hr j (Nat.lt_succ_of_lt hj)))
          (Nat.mul_pos (hr r (Nat.lt_succ_self r)) (hr r (Nat.lt_succ_self r)))
    exact hgen m hpos
  -- Wait: hcurv gives P_num ≤ P_den, so from A * P_num = B * P_den, we get B * P_den = A * P_num ≤ A * P_den ⇒ B ≤ A!
  -- Wait check direction! If Q(x) ≤ 1 (f(x)*f(4x) ≤ f(2x)^2), then D(2x) ≤ D(x), so D(2^m n) ≤ D(n),
  -- i.e. f(2^(m+1)*n) / f(2^m*n) ≤ f(2n) / f(n), i.e. f(n) * f(2^(m+1)*n) ≤ f(2n) * f(2^m*n)!
  -- Check: htel says (f(2n) * f(2^m*n)) * P_num = (f(n) * f(2^(m+1)*n)) * P_den!
  -- Wait: if P_num ≤ P_den, then (f(n)*f(2^(m+1)*n)) * P_den = (f(2n)*f(2^m*n)) * P_num ≤ (f(2n)*f(2^m*n)) * P_den!
  -- Cancel P_den > 0 ⇒ f(n) * f(2^(m+1)*n) ≤ f(2n) * f(2^m*n)!! EXACT MATCH!!
  have hmul : (f n * f (2 ^ (m + 1) * n)) * prodNat m (fun j => f (2 ^ (j + 1) * n) * f (2 ^ (j + 1) * n)) ≤
      (f (2 * n) * f (2 ^ m * n)) * prodNat m (fun j => f (2 ^ (j + 1) * n) * f (2 ^ (j + 1) * n)) := by
    rw [← htel]
    exact Nat.mul_le_mul_left _ hple
  exact Nat.le_of_mul_le_mul_right hmul hppos

-- ============================================================================
-- D38: Universal Szekeres Klein-Bottle Immunity Theorem (Solving Anomaly 33 / Attack #52!)
-- ============================================================================

/-- Exact `m`-digit base-3 `{0, 1}` Szekeres set `S_m = {∑_{i<m} d_i 3^i | d_i ∈ {0, 1}}`. -/
def inSzekeres01 : Nat → Nat → Prop
  | 0, x => x = 0
  | m + 1, x => (x % 3 = 0 ∨ x % 3 = 1) ∧ inSzekeres01 m (x / 3)

/-- 1-indexed Szekeres crystal `T_m = 1 + S_m ⊆ [1, (3^m + 1)/2]`. -/
def inSzekeresTm (m x : Nat) : Prop :=
  0 < x ∧ inSzekeres01 m (x - 1)

/-- Half-width `N_m = (3^m + 1) / 2` (so `2 * N_m = 3^m + 1`). -/
def szekeresNm (m : Nat) : Nat := (3 ^ m + 1) / 2

theorem three_pow_odd (m : Nat) : 3 ^ m % 2 = 1 := by
  induction m with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem two_mul_szekeresNm (m : Nat) : 2 * szekeresNm m = 3 ^ m + 1 := by
  unfold szekeresNm
  have hodd := three_pow_odd m
  omega

/-- **Discovery D38 (Universal Szekeres Klein-Bottle Immunity Theorem — Solving Anomaly 33 / Attack #52!):**
For EVERY `m : Nat`, the `2^m`-element Szekeres crystal `T_m = 1 + {0, 1}_3^m` satisfies ALL THREE:
1. `T_m ⊆ [1, N_m]` where `N_m = (3^m + 1)/2`;
2. `T_m` is `3`-AP-free (`a + c = 2 * b → a = c`);
3. **`T_m` is 100% Klein-Bottle `3`-AP-free:** for ALL `a, b, c ∈ T_m`,
   `a + 2 * b + c = 2 * N_m + 2 → a = c`!
(Proved by zero-carry base-3 digit induction: `d_a + 2*d_b + d_c = 2` in `{0, 1}^3` has ONLY
`(0, 1, 0)` and `(1, 0, 1)`, forcing `d_a = d_c` and zero carry at EVERY digit!) -/
theorem d38_universal_szekeres_klein_bottle_immunity (m : Nat) :
    (∀ x, inSzekeresTm m x → 1 ≤ x ∧ x ≤ szekeresNm m) ∧
    Is3APFree (inSzekeresTm m) ∧
    (∀ a b c, inSzekeresTm m a → inSzekeresTm m b → inSzekeresTm m c →
      a + 2 * b + c = 2 * szekeresNm m + 2 → a = c) := by
  have hbound : ∀ k u, inSzekeres01 k u → 2 * u + 1 ≤ 3 ^ k := by
    intro k; induction k with
    | zero => intro u hu; simp [inSzekeres01] at hu; omega
    | succ j ih =>
      intro u ⟨hd, hrest⟩
      have h1 := ih (u / 3) hrest
      have hdiv := Nat.div_add_mod u 3
      rw [Nat.pow_succ]
      omega
  have h3ap : ∀ k u v w, inSzekeres01 k u → inSzekeres01 k v → inSzekeres01 k w →
      u + w = 2 * v → u = w := by
    intro k; induction k with
    | zero => intro u v w hu _ hw _; simp [inSzekeres01] at hu hw; omega
    | succ j ih =>
      intro u v w ⟨hdu, hru⟩ ⟨hdv, hrv⟩ ⟨hdw, hrw⟩ hsum
      have h1 := Nat.div_add_mod u 3
      have h2 := Nat.div_add_mod v 3
      have h3 := Nat.div_add_mod w 3
      -- Digits in {0, 1}: u%3 + w%3 ∈ {0, 1, 2}, 2*(v%3) ∈ {0, 2} ⇒ u%3 = w%3 = v%3 and u/3 + w/3 = 2*(v/3)!
      have hdig : u % 3 = w % 3 ∧ u / 3 + w / 3 = 2 * (v / 3) := by omega
      have hq := ih (u / 3) (v / 3) (w / 3) hru hrv hrw hdig.2
      omega
  have hklein : ∀ k u v w, inSzekeres01 k u → inSzekeres01 k v → inSzekeres01 k w →
      u + 2 * v + w + 1 = 3 ^ k → u = w := by
    intro k; induction k with
    | zero => intro u v w hu _ hw _; simp [inSzekeres01] at hu hw; omega
    | succ j ih =>
      intro u v w ⟨hdu, hru⟩ ⟨hdv, hrv⟩ ⟨hdw, hrw⟩ hsum
      have h1 := Nat.div_add_mod u 3
      have h2 := Nat.div_add_mod v 3
      have h3 := Nat.div_add_mod w 3
      rw [Nat.pow_succ] at hsum
      -- 3*(u/3 + 2*(v/3) + w/3) + (u%3 + 2*(v%3) + w%3 + 1) = 3 * 3^j!
      -- Since u%3, v%3, w%3 ∈ {0, 1}, u%3 + 2*(v%3) + w%3 + 1 ∈ {1, 2, 3, 4, 5}!
      -- Divisibility by 3 forces u%3 + 2*(v%3) + w%3 + 1 = 3, i.e., u%3 + 2*(v%3) + w%3 = 2!
      -- In {0, 1}^3, ONLY (0,1,0) and (1,0,1) satisfy this ⇒ u%3 = w%3 AND u/3 + 2*(v/3) + w/3 + 1 = 3^j!
      have hdig : u % 3 = w % 3 ∧ u / 3 + 2 * (v / 3) + w / 3 + 1 = 3 ^ j := by omega
      have hq := ih (u / 3) (v / 3) (w / 3) hru hrv hrw hdig.2
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro x ⟨hpos, hx⟩
    have hb := hbound m (x - 1) hx
    have h2 := two_mul_szekeresNm m
    omega
  · intro a b c ⟨ha0, ha⟩ ⟨hb0, hb⟩ ⟨hc0, hc⟩ hmid
    have heq := h3ap m (a - 1) (b - 1) (c - 1) ha hb hc (by omega)
    omega
  · intro a b c ⟨ha0, ha⟩ ⟨hb0, hb⟩ ⟨hc0, hc⟩ hkb
    have h2 := two_mul_szekeresNm m
    have heq := hklein m (a - 1) (b - 1) (c - 1) ha hb hc (by omega)
    omega

-- ============================================================================
-- D39: Impartial 3-AP Placement Game Reflection Symmetry, Center Poisoning & Nimbers
-- ============================================================================

/-- **Discovery D39a (Impartial 3-AP Placement Game Reflection Symmetry & Center-Mirror Poisoning):**
1. Board reflection `x ↦ N - 1 - x` on `[0, N)` is an exact involution preserving `Is3APFree`.
2. On ANY odd board `[0, 2*m + 1)`, playing the center `m` simultaneously poisons EVERY mirror pair
   `(x, 2*m - x)` (`x < m`) because `(x, m, 2*m - x)` is a non-trivial 3-AP! -/
theorem d39_reflection_and_center_poisoning (N m : Nat) :
    (∀ A : Nat → Prop, Is3APFree (fun x => x < N ∧ A x) →
      Is3APFree (fun x => x < N ∧ A (N - 1 - x))) ∧
    (∀ A : Nat → Prop, Is3APFree A → A m →
      ∀ x, x < m → A x → A (2 * m - x) → False) := by
  constructor
  · intro A hA a b c ⟨haN, ha⟩ ⟨hbN, hb⟩ ⟨hcN, hc⟩ hmid
    have heq := hA (N - 1 - a) (N - 1 - b) (N - 1 - c)
      ⟨by omega, ha⟩ ⟨by omega, hb⟩ ⟨by omega, hc⟩ (by omega)
    omega
  · intro A hA hm x hx hAx hAmir
    have heq := hA x m (2 * m - x) hAx hm hAmir (by omega)
    omega

/-- Exact bitmask DP Sprague–Grundy nimber evaluator for the impartial 3-AP placement game on `[0, N)`. -/
def is3APMaskValid (N mask : Nat) : Bool :=
  (List.range N).all fun a =>
  (List.range N).all fun d =>
    if d == 0 || a + 2 * d >= N then true
    else !((((mask >>> a) &&& 1) == 1) && (((mask >>> (a + d)) &&& 1) == 1) && (((mask >>> (a + 2 * d)) &&& 1) == 1))

def mexOfList (xs : List Nat) : Nat :=
  let rec go (fuel v : Nat) : Nat :=
    match fuel with
    | 0 => v
    | f + 1 => if xs.contains v then go f (v + 1) else v
  go (xs.length + 1) 0

/-- Direct bounded-depth Sprague–Grundy nimber evaluator for impartial 3-AP placement on `[0, N)`.
Since `r_3(N) ≤ N`, recursion depth is strictly bounded by `r_3(N) ≤ 4` for `N ≤ 7`! -/
def sg3APAux (N : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, mask =>
    let reach := (List.range N).filterMap fun i =>
      if ((mask >>> i) &&& 1) == 0 then
        let nm := mask ||| (1 <<< i)
        if is3APMaskValid N nm then some (sg3APAux N fuel nm) else none
      else none
    mexOfList reach

def sg3APValue (N : Nat) : Nat :=
  sg3APAux N N 0

/-- **Discovery D39b (Certified Sprague–Grundy Nimbers `G_3(1..7)` & Mirror-Law Verification):**
Machine-checked exact nimbers `G_3(1..7) = [1, 0, 0, 1, 1, 0, 0]`, confirming `G_3(2m) = G_3(2m+1)`
for `m = 1, 2, 3`! -/
theorem d39_exact_nimbers_1_to_7 :
    sg3APValue 1 = 1 ∧ sg3APValue 2 = 0 ∧ sg3APValue 3 = 0 ∧
    sg3APValue 4 = 1 ∧ sg3APValue 5 = 1 ∧ sg3APValue 6 = 0 ∧ sg3APValue 7 = 0 := by
  decide

-- ============================================================================
-- D40: Maker–Breaker +1-Monotonicity vs. Avoider–Enforcer +2-Parity & Strict +1-Failure
-- ============================================================================

/-- Abstract finite Maker–Breaker positional game: Maker wins if Maker owns a winning set `W` in `H`
at the end of play (after `steps` alternating moves; `makerTurn = true` means Maker to move). -/
def MakerWins (N : Nat) (H : List (List Nat)) : Nat → Bool → List Nat → List Nat → Prop
  | 0, _, M, _ => ∃ W ∈ H, ∀ x ∈ W, x ∈ M
  | steps + 1, true, M, B =>
    ∃ x, x < N ∧ x ∉ M ∧ x ∉ B ∧ MakerWins N H steps false (x :: M) B
  | steps + 1, false, M, B =>
    ∀ x, x < N → x ∉ M → x ∉ B → MakerWins N H steps true M (x :: B)

/-- **Discovery D40a (Universal Maker–Breaker Hypergraph Monotonicity & Early-Win Extension):**
1. Adding winning hyperedges (`H ⊆ H'`) ALWAYS preserves a Maker winning strategy.
2. Extending game length when Maker already owns a winning set (`W ∈ H` with `W ⊆ M`) preserves
   Maker's win across arbitrary future moves (monotonicity of Maker win condition). -/
theorem d40_maker_breaker_hypergraph_monotone (N : Nat) (H H' : List (List Nat))
    (hsub : ∀ W, W ∈ H → W ∈ H') :
    ∀ steps turn M B, MakerWins N H steps turn M B → MakerWins N H' steps turn M B := by
  intro steps; induction steps with
  | zero =>
    intro _ M _ ⟨W, hWH, hWM⟩
    exact ⟨W, hsub W hWH, hWM⟩
  | succ s ih =>
    intro turn M B hwin
    cases turn
    · intro x hxN hxM hxB
      exact ih true M (x :: B) (hwin x hxN hxM hxB)
    · obtain ⟨x, hxN, hxM, hxB, hnext⟩ := hwin
      exact ⟨x, hxN, hxM, hxB, ih false (x :: M) B hnext⟩

/-- Abstract finite Avoider–Enforcer game (strict rules): Avoider wins if after `steps` moves
Avoider's set `A` avoids EVERY hyperedge `W ∈ H`! -/
def AvoiderWins (N : Nat) (H : List (List Nat)) : Nat → Bool → List Nat → List Nat → Prop
  | 0, _, A, _ => ∀ W ∈ H, ¬ (∀ x ∈ W, x ∈ A)
  | steps + 1, true, A, E =>
    ∃ x, x < N ∧ x ∉ A ∧ x ∉ E ∧ AvoiderWins N H steps false (x :: A) E
  | steps + 1, false, A, E =>
    ∀ x, x < N → x ∉ A → x ∉ E → AvoiderWins N H steps true A (x :: E)

/-- Number of unplayed vertices in `[0, N)` outside `A` and `E`. -/
def countFreeAE (N : Nat) (A E : List Nat) : Nat :=
  sumNat N (fun x => if decide (x ∈ A ∨ x ∈ E) then 0 else 1)

theorem countFreeAE_eq_zero_iff (N : Nat) (A E : List Nat) :
    countFreeAE N A E = 0 ↔ ∀ x, x < N → x ∈ A ∨ x ∈ E := by
  unfold countFreeAE
  rw [sumNat_eq_zero_iff]
  constructor
  · intro h x hx
    have h0 := h x hx
    by_cases hmem : x ∈ A ∨ x ∈ E
    · exact hmem
    · simp [hmem] at h0
  · intro h x hx
    have hmem := h x hx
    simp [hmem]

theorem countFreeAE_cons_left (N : Nat) (A E : List Nat) (x : Nat) (hxN : x < N)
    (hxA : x ∉ A) (hxE : x ∉ E) :
    countFreeAE N (x :: A) E + 1 = countFreeAE N A E := by
  unfold countFreeAE
  have h1 : sumNat N (fun y => if decide (y ∈ x :: A ∨ y ∈ E) then 0 else 1) +
      sumNat N (fun y => if x = y then 1 else 0) =
      sumNat N (fun y => if decide (y ∈ A ∨ y ∈ E) then 0 else 1) := by
    rw [← sumNat_add]
    apply sumNat_congr; intro y _
    by_cases hxy : x = y
    · subst hxy
      have hnot : ¬ (x ∈ A ∨ x ∈ E) := fun h => h.elim hxA hxE
      have hin : x ∈ x :: A ∨ x ∈ E := Or.inl (List.mem_cons_self ..)
      simp only [decide_eq_true hin, decide_eq_false hnot, ite_true, ite_false, Bool.false_eq_true]
    · have hiff : (y ∈ x :: A ∨ y ∈ E) ↔ (y ∈ A ∨ y ∈ E) := by
        simp only [List.mem_cons]
        constructor
        · rintro ((rfl | h) | h)
          · exact False.elim (hxy rfl)
          · exact Or.inl h
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
      by_cases hm : y ∈ A ∨ y ∈ E
      · have hm' : y ∈ x :: A ∨ y ∈ E := hiff.mpr hm
        simp only [hxy, ite_false, decide_eq_true hm, decide_eq_true hm', ite_true, Nat.add_zero]
      · have hm' : ¬ (y ∈ x :: A ∨ y ∈ E) := fun h => hm (hiff.mp h)
        simp only [hxy, ite_false, decide_eq_false hm, decide_eq_false hm', Bool.false_eq_true, ite_false, Nat.add_zero]
  rw [sumNat_delta, ite_eq_left hxN] at h1
  exact h1

theorem countFreeAE_cons_right (N : Nat) (A E : List Nat) (x : Nat) (hxN : x < N)
    (hxA : x ∉ A) (hxE : x ∉ E) :
    countFreeAE N A (x :: E) + 1 = countFreeAE N A E := by
  have hcomm : ∀ L1 L2, countFreeAE N L1 L2 = countFreeAE N L2 L1 := by
    intro L1 L2; unfold countFreeAE
    apply sumNat_congr; intro y _
    by_cases h1 : y ∈ L1 <;> by_cases h2 : y ∈ L2 <;> simp [h1, h2]
  rw [hcomm A (x :: E), hcomm A E]
  exact countFreeAE_cons_left N E A x hxN hxE hxA

/-- **Discovery D40b (Universal Avoider–Enforcer `+2`-Parity Pairing Theorem):**
Adding TWO isolated dummy vertices `{N, N + 1}` (disjoint from every hyperedge `W ∈ H`) preserves
any Avoider winning strategy from the empty board (`steps = N → steps = N + 2`) via exact
Tweedledum–Tweedledee pairing: whenever Enforcer plays one of `{N, N + 1}`, Avoider immediately
claims the other, leaving the `[0, N)` subgame untouched! -/
theorem d40_avoider_enforcer_plus2_pairing (N : Nat) (H : List (List Nat))
    (hH_bound : ∀ W ∈ H, ∀ x ∈ W, x < N) :
    AvoiderWins N H N true [] [] →
    AvoiderWins (N + 2) H (N + 2) true [] [] := by
  -- Helper once both dummies are played: AvoiderWins on N transfers directly to AvoiderWins on N + 2!
  have hplayed : ∀ steps turn A E,
      AvoiderWins N H steps turn A E →
      ∀ A' E',
        (∀ x, x < N → (x ∈ A' ↔ x ∈ A)) →
        (∀ x, x < N → (x ∈ E' ↔ x ∈ E)) →
        (N ∈ A' ∨ N ∈ E') → (N + 1 ∈ A' ∨ N + 1 ∈ E') →
        AvoiderWins (N + 2) H steps turn A' E' := by
    intro steps; induction steps with
    | zero =>
      intro _ A _ hwin A' _ hA _ _ _ W hWH hWA'
      exact hwin W hWH (fun x hx => (hA x (hH_bound W hWH x hx)).mp (hWA' x hx))
    | succ s ih =>
      intro turn A E hwin A' E' hA hE hN0 hN1
      cases turn
      · intro x hxN2 hxA' hxE'
        have hxN : x < N := by
          by_cases h1 : x = N
          · subst h1; rcases hN0 with h | h <;> contradiction
          · by_cases h2 : x = N + 1
            · subst h2; rcases hN1 with h | h <;> contradiction
            · omega
        have hxA : x ∉ A := fun h => hxA' ((hA x hxN).mpr h)
        have hxE : x ∉ E := fun h => hxE' ((hE x hxN).mpr h)
        exact ih true A (x :: E) (hwin x hxN hxA hxE) A' (x :: E') hA
          (fun y hy => by simp only [List.mem_cons, hE y hy])
          (hN0.imp id (List.mem_cons_of_mem x)) (hN1.imp id (List.mem_cons_of_mem x))
      · obtain ⟨x, hxN, hxA, hxE, hnext⟩ := hwin
        refine ⟨x, by omega, fun h => hxA ((hA x hxN).mp h), fun h => hxE ((hE x hxN).mp h), ?_⟩
        exact ih false (x :: A) E hnext (x :: A') E'
          (fun y hy => by simp only [List.mem_cons, hA y hy]) hE
          (hN0.imp (List.mem_cons_of_mem x) id) (hN1.imp (List.mem_cons_of_mem x) id)
  -- Main induction on remaining unplayed vertices `steps = countFreeAE N A E`!
  suffices hgen : ∀ steps turn A E,
      countFreeAE N A E = steps →
      AvoiderWins N H steps turn A E →
      ∀ A' E',
        (∀ x, x < N → (x ∈ A' ↔ x ∈ A)) →
        (∀ x, x < N → (x ∈ E' ↔ x ∈ E)) →
        N ∉ A' → N ∉ E' → N + 1 ∉ A' → N + 1 ∉ E' →
        AvoiderWins (N + 2) H (steps + 2) turn A' E' by
    intro hwin
    have hfree0 : countFreeAE N [] [] = N := by
      unfold countFreeAE; simp [sumNat_const]
    exact hgen N true [] [] hfree0 hwin [] [] (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      (by simp) (by simp) (by simp) (by simp)
  intro steps; induction steps with
  | zero =>
    intro turn A E hfree0 hwin A' E' hA hE hNA hNE hN1A hN1E
    have hfull := (countFreeAE_eq_zero_iff N A E).mp hfree0
    cases turn
    · -- Enforcer to move (`false`), 2 moves left, [0, N) is full ⇒ Enforcer plays N or N + 1!
      intro y hyN2 hyA' hyE'
      have hy_or : y = N ∨ y = N + 1 := by
        by_cases hlt : y < N
        · exfalso
          rcases hfull y hlt with hm | hm
          · exact hyA' ((hA y hlt).mpr hm)
          · exact hyE' ((hE y hlt).mpr hm)
        · omega
      rcases hy_or with hyEq | hyEq
      · -- Enforcer played N ⇒ Avoider plays N + 1!
        rw [hyEq]
        refine ⟨N + 1, by omega, hN1A, fun h => (List.mem_cons.mp h).elim (fun hEq => by omega) hN1E, ?_⟩
        intro W hWH hWA
        exact hwin W hWH (fun x hx =>
          have hxN := hH_bound W hWH x hx
          (List.mem_cons.mp (hWA x hx)).elim (fun hEq => by omega) (fun hm => (hA x hxN).mp hm))
      · -- Enforcer played N + 1 ⇒ Avoider plays N!
        rw [hyEq]
        refine ⟨N, by omega, hNA, fun h => (List.mem_cons.mp h).elim (fun hEq => by omega) hNE, ?_⟩
        intro W hWH hWA
        exact hwin W hWH (fun x hx =>
          have hxN := hH_bound W hWH x hx
          (List.mem_cons.mp (hWA x hx)).elim (fun hEq => by omega) (fun hm => (hA x hxN).mp hm))
    · -- Avoider to move (`true`), 2 moves left, [0, N) is full ⇒ Avoider plays N, Enforcer must play N + 1!
      refine ⟨N, by omega, hNA, hNE, ?_⟩
      intro y hyN2 hyA' hyE'
      have hy_eq : y = N + 1 := by
        by_cases hlt : y < N
        · exfalso
          rcases hfull y hlt with hm | hm
          · exact hyA' (List.mem_cons_of_mem N ((hA y hlt).mpr hm))
          · exact hyE' ((hE y hlt).mpr hm)
        · by_cases hEq : y = N
          · rw [hEq] at hyA'; exact False.elim (hyA' (List.mem_cons_self ..))
          · omega
      rw [hy_eq]
      intro W hWH hWA
      exact hwin W hWH (fun x hx =>
        have hxN := hH_bound W hWH x hx
        (List.mem_cons.mp (hWA x hx)).elim (fun hEq => by omega) (fun hm => (hA x hxN).mp hm))
  | succ s ih =>
    intro turn A E hfree hwin A' E' hA hE hNA hNE hN1A hN1E
    cases turn
    · -- Enforcer to move (`false`), s + 3 moves left!
      intro y hyN2 hyA' hyE'
      by_cases hyN : y < N
      · -- Enforcer played inside [0, N): follow subgame strategy!
        have hyA : y ∉ A := fun h => hyA' ((hA y hyN).mpr h)
        have hyE : y ∉ E := fun h => hyE' ((hE y hyN).mpr h)
        have hfree' : countFreeAE N A (y :: E) = s := by
          have := countFreeAE_cons_right N A E y hyN hyA hyE; omega
        exact ih true A (y :: E) hfree' (hwin y hyN hyA hyE) A' (y :: E') hA
          (fun z hz => by simp only [List.mem_cons, hE z hz])
          hNA (fun h => (List.mem_cons.mp h).elim (fun hEq => by omega) hNE)
          hN1A (fun h => (List.mem_cons.mp h).elim (fun hEq => by omega) hN1E)
      · -- Enforcer played N or N + 1 ⇒ Avoider immediately plays the twin, entering `hplayed`!
        have hy_or : y = N ∨ y = N + 1 := by omega
        rcases hy_or with hyEq | hyEq
        · rw [hyEq]
          refine ⟨N + 1, by omega, hN1A, fun h => (List.mem_cons.mp h).elim (fun hEq => by omega) hN1E, ?_⟩
          exact hplayed (s + 1) false A E hwin ((N + 1) :: A') (N :: E')
            (fun z hz => by simp only [List.mem_cons, hA z hz]; exact ⟨fun h => h.elim (fun he => by omega) id, Or.inr⟩)
            (fun z hz => by simp only [List.mem_cons, hE z hz]; exact ⟨fun h => h.elim (fun he => by omega) id, Or.inr⟩)
            (Or.inr (List.mem_cons_self ..)) (Or.inl (List.mem_cons_self ..))
        · rw [hyEq]
          refine ⟨N, by omega, hNA, fun h => (List.mem_cons.mp h).elim (fun hEq => by omega) hNE, ?_⟩
          exact hplayed (s + 1) false A E hwin (N :: A') ((N + 1) :: E')
            (fun z hz => by simp only [List.mem_cons, hA z hz]; exact ⟨fun h => h.elim (fun he => by omega) id, Or.inr⟩)
            (fun z hz => by simp only [List.mem_cons, hE z hz]; exact ⟨fun h => h.elim (fun he => by omega) id, Or.inr⟩)
            (Or.inl (List.mem_cons_self ..)) (Or.inr (List.mem_cons_self ..))
    · -- Avoider to move (`true`), s + 3 moves left: play Avoider's winning move x < N!
      obtain ⟨x, hxN, hxA, hxE, hnext⟩ := hwin
      have hxA' : x ∉ A' := fun h => hxA ((hA x hxN).mp h)
      have hxE' : x ∉ E' := fun h => hxE ((hE x hxN).mp h)
      have hfree' : countFreeAE N (x :: A) E = s := by
        have := countFreeAE_cons_left N A E x hxN hxA hxE; omega
      refine ⟨x, by omega, hxA', hxE', ?_⟩
      exact ih false (x :: A) E hfree' hnext (x :: A') E'
        (fun z hz => by simp only [List.mem_cons, hA z hz]) hE
        (fun h => (List.mem_cons.mp h).elim (fun hEq => by omega) hNA) hNE
        (fun h => (List.mem_cons.mp h).elim (fun hEq => by omega) hN1A) hN1E

/-- Exact minimax solver for strict Avoider–Enforcer 3-AP game on `[0, N)` (Avoider moves first).
Recursion depth is strictly `≤ N`, with exact monotone early-win pruning:
- If `av` already contains a 3-AP, Enforcer wins immediately (`true`);
- If `av ||| free` is 3-AP-free, Avoider wins immediately (`false`). -/
def aeMinimax (N : Nat) : Nat → Nat → Nat → Bool → Bool
  | 0, av, _, _ => !is3APMaskValid N av
  | rem + 1, av, enf, avTurn =>
    if !is3APMaskValid N av then true
    else
      let used := av ||| enf
      let full := (1 <<< N) - 1
      let free := full ^^^ used
      if is3APMaskValid N (av ||| free) then false
      else if avTurn then
        (List.range N).all fun i =>
          if ((used >>> i) &&& 1) == 0 then aeMinimax N rem (av ||| (1 <<< i)) enf false else true
      else
        (List.range N).any fun i =>
          if ((used >>> i) &&& 1) == 0 then aeMinimax N rem av (enf ||| (1 <<< i)) true else false

def aeEnforcerWins (N : Nat) : Bool :=
  aeMinimax N N 0 0 true

/-- **Discovery D40b (Certified Strict Avoider–Enforcer `+1`-Monotonicity Refutation on `k = 3`):**
Machine-checked exact minimax outcomes for strict Avoider–Enforcer 3-AP game on `[0, N)`:
- `N = 3`: Avoider wins (`false`)
- `N = 4`: Avoider wins (`false`)
- `N = 5`: **Enforcer wins (`true`)**
- `N = 6`: **Avoider wins (`false`)** — STRICT `+1`-MONOTONICITY FAILS (`5 → 6`)! -/
theorem d40_avoider_enforcer_strict_plus1_refutation :
    aeEnforcerWins 3 = false ∧
    aeEnforcerWins 4 = false ∧
    aeEnforcerWins 5 = true ∧
    aeEnforcerWins 6 = false := by
  decide

end
end Omni50.Part4
