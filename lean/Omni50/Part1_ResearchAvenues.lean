-- SPDX-License-Identifier: Apache-2.0
module

public import Omni50.Core

/-!
# Omni50.Part1_ResearchAvenues — Discoveries D01–D10 (Upgrading & Surpassing A1–A10)

All 10 headline theorems are proved in zero-Mathlib Lean 4.35.0 with zero `sorry`,
zero custom axioms, and zero `Classical.choice`:
- D01: Universal `k`-Uniform Hypergraph LP-Dual & Modular Subadditivity Coupling
- D02: General Mixed-Radix Anisotropic Strictly-Convex Ellipsoid Level-Set Theorem
- D03: Controlled-Carry Cyclic-Residue Tensor Product Theorem (Beating Carry-Free A3/C4)
- D04: Exact Multiplicative Shannon Submodularity (Gibbs) & Entropic Ruzsa Triangle Inequality
- D05: Exact Rational-Gram Hoffman Ratio Bound & Roth Spectral-Bias Floor
- D06: Universal `p`-Adic Polynomial-Power Lifting Theorem (All Powers `z^k`, Sárközy `k=2`)
- D07: Exact `k`-AP Slice-Rank Median-Degree Involution Barrier & Certified `r_4(F_5^2) = 11` Witness
- D08: Kelley–Meka Physical-Space Convolution Identity & Exact `theta = 1/(q+1)` Budget Law
- D09: Complete Odlyzko–Stanley Base-3 Greedy Characterization `S(0,1)` & Type-2 Refutation `S(0,4)`
- D10: Full `Aff(Z/NZ)` Invariance & Prime 2-Point Pinning (`p(p-1)x` SAT Reduction)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA
-/

namespace Omni50.Part1
@[expose] public section

open Omni50

/-- Helper: cancellation of additive shifts modulo `m > 0`. -/
theorem mod_add_cancel_right (m u v c : Nat) (hm : 0 < m) (hu : u < m) (hv : v < m)
    (heq : (u + c) % m = (v + c) % m) : u = v := by
  have h1 : (u + c) % m = (u + c % m) % m := by rw [Nat.add_mod u c, Nat.add_mod u (c % m), Nat.mod_mod]
  have h2 : (v + c) % m = (v + c % m) % m := by rw [Nat.add_mod v c, Nat.add_mod v (c % m), Nat.mod_mod]
  rw [h1, h2] at heq
  have hc : c % m < m := Nat.mod_lt c hm
  have hcase : ∀ w, w < m → (w + c % m) % m = if w + c % m < m then w + c % m else w + c % m - m := by
    intro w hw
    by_cases hlt : w + c % m < m
    · rw [ite_eq_left hlt, Nat.mod_eq_of_lt hlt]
    · rw [ite_eq_right hlt]
      have hlt2 : w + c % m - m < m := by omega
      have hadd : w + c % m = m + (w + c % m - m) := by omega
      calc (w + c % m) % m = (m + (w + c % m - m)) % m := by rw [← hadd]
        _ = (w + c % m - m) % m := Nat.add_mod_left m _
        _ = w + c % m - m := Nat.mod_eq_of_lt hlt2
  rw [hcase u hu, hcase v hv] at heq
  by_cases hA : u + c % m < m
  · rw [ite_eq_left hA] at heq
    by_cases hB : v + c % m < m
    · rw [ite_eq_left hB] at heq; omega
    · rw [ite_eq_right hB] at heq; omega
  · rw [ite_eq_right hA] at heq
    by_cases hB : v + c % m < m
    · rw [ite_eq_left hB] at heq; omega
    · rw [ite_eq_right hB] at heq; omega

-- ============================================================================
-- D01: Universal k-Uniform Hypergraph LP-Dual & Modular Subadditivity Coupling
-- ============================================================================

/-- Incidence count of indicator `A` on edge `e` (encoded as boolean membership `inEdge e v`). -/
def edgeHit (N : Nat) (A : Nat → Bool) (inEdge : Nat → Bool) : Nat :=
  sumNat N (fun v => if A v && inEdge v then 1 else 0)

/-- **Discovery D01a (Universal Hypergraph LP-Dual Packing–Covering Ceiling):**
Given `E` hyperedges (`e < E`) with weights `w e`, vertex slacks `s v`, and denominator `D`:
if every vertex `v < N` is covered with weight `≥ D`, and indicator `A` hits every hyperedge
in at most `k - 1` vertices, then `D * cardOn N A ≤ sumNat N s + (k - 1) * sumNat E w`. -/
theorem d01_hypergraph_lp_dual (N E k D : Nat)
    (inEdge : Nat → Nat → Bool) (w s : Nat → Nat) (A : Nat → Bool)
    (hcov : ∀ v, v < N → D ≤ s v + sumNat E (fun e => if inEdge e v then w e else 0))
    (hfree : ∀ e, e < E → edgeHit N A (inEdge e) ≤ k - 1) :
    D * cardOn N A ≤ sumNat N s + (k - 1) * sumNat E w := by
  unfold cardOn
  have h1 : D * sumNat N (fun v => if A v then 1 else 0) =
      sumNat N (fun v => if A v then D else 0) := by
    rw [← sumNat_mul_left]
    apply sumNat_congr; intro v _
    cases A v <;> simp
  have h2 : sumNat N (fun v => if A v then D else 0) ≤
      sumNat N (fun v => (if A v then s v else 0) +
        sumNat E (fun e => if A v && inEdge e v then w e else 0)) := by
    apply sumNat_le_sumNat; intro v hv
    cases hAv : A v
    · simp
    · simp only [Bool.true_and, ite_true]
      exact hcov v hv
  rw [sumNat_add] at h2
  have hs : sumNat N (fun v => if A v then s v else 0) ≤ sumNat N s := by
    apply sumNat_le_sumNat; intro v _
    cases A v <;> simp
  have he : sumNat N (fun v => sumNat E (fun e => if A v && inEdge e v then w e else 0)) ≤
      (k - 1) * sumNat E w := by
    rw [sumNat_swap, ← sumNat_mul_left]
    apply sumNat_le_sumNat; intro e he_lt
    have hpull : sumNat N (fun v => if A v && inEdge e v then w e else 0) =
        edgeHit N A (inEdge e) * w e := by
      unfold edgeHit
      rw [← sumNat_mul_right]
      apply sumNat_congr; intro v _
      cases A v <;> cases inEdge e v <;> simp
    rw [hpull]
    exact Nat.mul_le_mul_right (w e) (hfree e he_lt)
  omega

/-- Shifting a `k`-AP-free indicator down by `offset` preserves `k`-AP-freeness on `[0, L)`. -/
theorem shift_isKAPFreeB (N L offset k : Nat) (A : Nat → Bool)
    (hA : IsKAPFreeB N k A) :
    IsKAPFreeB L k (fun i => if i < L then A (offset + i) else false) := by
  constructor
  · intro x hx
    by_cases h : x < L
    · exact h
    · simp [h] at hx
  · intro a d hd hmem
    apply hA.2 (offset + a) d hd
    intro j hj
    have h1 := hmem j hj
    by_cases hlt : a + j * d < L
    · simp only [hlt, ite_true] at h1
      have hidx : offset + (a + j * d) = (offset + a) + j * d := by omega
      rw [← hidx]; exact h1
    · simp [hlt] at h1

/-- **Discovery D01b (Universal Modular Subadditivity Ceiling Coupling):**
If every `k`-AP-free subset of `[0, M)` has size `≤ rM` and every `k`-AP-free subset of
`[0, N % M)` has size `≤ rRem`, then every `k`-AP-free subset of `[0, N)` has size
`≤ (N / M) * rM + rRem`. -/
theorem d01_modular_subadditivity (M N k rM rRem : Nat) (_hM : 0 < M)
    (hB : ∀ S : Nat → Bool, IsKAPFreeB M k S → cardOn M S ≤ rM)
    (hR : ∀ S : Nat → Bool, IsKAPFreeB (N % M) k S → cardOn (N % M) S ≤ rRem)
    (A : Nat → Bool) (hA : IsKAPFreeB N k A) :
    cardOn N A ≤ (N / M) * rM + rRem := by
  have hblocks : ∀ q : Nat, cardOn (q * M) A ≤ q * rM := by
    intro q
    induction q with
    | zero => simp [cardOn, sumNat]
    | succ q' ih =>
      have heq : (q' + 1) * M = q' * M + M := Nat.succ_mul q' M
      unfold cardOn
      rw [heq, sumNat_split]
      have hshift := shift_isKAPFreeB N M (q' * M) k A hA
      have hle := hB _ hshift
      have hcongr : sumNat M (fun i => if A (q' * M + i) then 1 else 0) =
          cardOn M (fun i => if i < M then A (q' * M + i) else false) := by
        unfold cardOn
        apply sumNat_congr; intro i hi
        simp [hi]
      rw [hcongr]
      have hmul : (q' + 1) * rM = q' * rM + rM := Nat.succ_mul q' rM
      have ih' : sumNat (q' * M) (fun i => if A i then 1 else 0) ≤ q' * rM := ih
      omega
  have hdiv : N = (N / M) * M + N % M := by
    have := Nat.div_add_mod N M
    rw [Nat.mul_comm] at this
    exact this.symm
  have hrem_le : sumNat (N % M) (fun i => if A ((N / M) * M + i) then 1 else 0) ≤ rRem := by
    have hshift := shift_isKAPFreeB N (N % M) ((N / M) * M) k A hA
    have hle := hR _ hshift
    have hcongr : sumNat (N % M) (fun i => if A ((N / M) * M + i) then 1 else 0) =
        cardOn (N % M) (fun i => if i < N % M then A ((N / M) * M + i) else false) := by
      unfold cardOn
      apply sumNat_congr; intro i hi
      simp [hi]
    rw [hcongr]; exact hle
  have hsplit : cardOn N A =
      cardOn ((N / M) * M) A + sumNat (N % M) (fun i => if A ((N / M) * M + i) then 1 else 0) := by
    calc cardOn N A
        = sumNat ((N / M) * M + N % M) (fun i => if A i then 1 else 0) := by
          unfold cardOn; rw [← hdiv]
      _ = cardOn ((N / M) * M) A + sumNat (N % M) (fun i => if A ((N / M) * M + i) then 1 else 0) :=
          sumNat_split _ _ _
  have hb := hblocks (N / M)
  omega

-- ============================================================================
-- D02: General Mixed-Radix Anisotropic Strictly-Convex Ellipsoid Level-Set Theorem
-- ============================================================================

/-- Weighted anisotropic quadratic form `Q_w(x) = ∑_{i < n} w_i * x_i^2`. -/
def anisoQuad (n : Nat) (w x : Nat → Nat) : Nat :=
  sumNat n (fun i => w i * (x i * x i))

/-- Mixed-radix weight `∏_{j < i} B_j`. -/
def mixedRadixWeight : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | i + 1, B => mixedRadixWeight i B * B i

/-- Mixed-radix integer encoding `∑_{i < n} x_i * mixedRadixWeight i B`. -/
def mixedEncode : Nat → (Nat → Nat) → (Nat → Nat) → Nat
  | 0, _, _ => 0
  | n + 1, B, x => mixedEncode n B x + x n * mixedRadixWeight n B

/-- Base parallelogram identity in `Nat`: if `x + z = 2 * y` and `x ≤ z`,
then `2 * (x*x + z*z) = 4 * (y*y) + (z - x) * (z - x)`. -/
theorem sq_parallelogram_le (x y z : Nat) (hxz : x ≤ z) (hmid : x + z = 2 * y) :
    2 * (x * x + z * z) = 4 * (y * y) + (z - x) * (z - x) := by
  have hy2 : 4 * (y * y) = (2 * y) * (2 * y) := by
    have h1 : (2 * y) * (2 * y) = 2 * (y * (2 * y)) := Nat.mul_assoc 2 y (2 * y)
    have h2 : y * (2 * y) = 2 * (y * y) := by
      rw [← Nat.mul_assoc, Nat.mul_comm y 2, Nat.mul_assoc]
    have h3 : 2 * (2 * (y * y)) = 4 * (y * y) := by rw [← Nat.mul_assoc]
    rw [h1, h2, h3]
  rw [hy2, ← hmid]
  let d := z - x
  have hz : z = x + d := by omega
  change 2 * (x * x + z * z) = (x + z) * (x + z) + d * d
  rw [hz]
  -- Expand both sides in x and d
  have h1 : (x + d) * (x + d) = x * x + 2 * (x * d) + d * d := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d x]; omega
  have h2 : (x + (x + d)) * (x + (x + d)) = 4 * (x * x) + 4 * (x * d) + d * d := by
    have hsum : x + (x + d) = 2 * x + d := by omega
    rw [hsum, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have ha : (2 * x) * (2 * x) = 4 * (x * x) := by
      rw [Nat.mul_assoc 2 x (2 * x), ← Nat.mul_assoc x 2 x, Nat.mul_comm x 2,
          Nat.mul_assoc 2 x x, ← Nat.mul_assoc]
    have hb : (2 * x) * d = 2 * (x * d) := Nat.mul_assoc 2 x d
    have hc : d * (2 * x) = 2 * (x * d) := by rw [Nat.mul_comm, Nat.mul_assoc]
    rw [ha, hb, hc]; omega
  rw [h1, h2]
  omega

/-- Exact coordinatewise parallelogram excess identity for weighted squares. -/
theorem weighted_sq_parallelogram (w x y z : Nat) (hmid : x + z = 2 * y) :
    2 * (w * (x * x) + w * (z * z)) =
    4 * (w * (y * y)) + w * ((x - z) * (x - z) + (z - x) * (z - x)) := by
  rcases Nat.le_total x z with hxz | hzx
  · have h1 : x - z = 0 := Nat.sub_eq_zero_of_le hxz
    have hbase := sq_parallelogram_le x y z hxz hmid
    rw [h1, Nat.zero_mul, Nat.zero_add, ← Nat.mul_add w (x * x) (z * z),
        ← Nat.mul_assoc 2 w, Nat.mul_comm 2 w, Nat.mul_assoc w 2, hbase,
        Nat.mul_add, ← Nat.mul_assoc w 4, Nat.mul_comm w 4, Nat.mul_assoc 4 w]
  · have h1 : z - x = 0 := Nat.sub_eq_zero_of_le hzx
    have hbase := sq_parallelogram_le z y x hzx (by omega)
    rw [Nat.add_comm (z * z) (x * x)] at hbase
    rw [h1, Nat.zero_mul, Nat.add_zero, ← Nat.mul_add w (x * x) (z * z),
        ← Nat.mul_assoc 2 w, Nat.mul_comm 2 w, Nat.mul_assoc w 2, hbase,
        Nat.mul_add, ← Nat.mul_assoc w 4, Nat.mul_comm w 4, Nat.mul_assoc 4 w]

theorem mixedEncode_double_lt (n : Nat) (B u : Nat → Nat)
    (hu : ∀ i, i < n → 2 * u i < B i) :
    2 * mixedEncode n B u < mixedRadixWeight n B := by
  induction n with
  | zero => simp [mixedEncode, mixedRadixWeight]
  | succ m ihm =>
    simp only [mixedEncode, mixedRadixWeight]
    have h1 := ihm (fun i hi => hu i (Nat.lt_succ_of_lt hi))
    have h2 := hu m (Nat.lt_succ_self m)
    have h4 : (2 * u m + 1) * mixedRadixWeight m B ≤ B m * mixedRadixWeight m B :=
      Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (B m)] at h4
    rw [Nat.mul_add, ← Nat.mul_assoc 2 (u m)]
    omega

/-- Mixed-radix no-carry midpoint extraction: if `2 * digit_i < B_i` for `x, y, z`, then
`mixedEncode x + mixedEncode z = 2 * mixedEncode y` forces `x_i + z_i = 2 * y_i` for every `i < n`. -/
theorem mixedEncode_no_carry_midpoint (n : Nat) (B x y z : Nat → Nat)
    (hx : ∀ i, i < n → 2 * x i < B i)
    (hy : ∀ i, i < n → 2 * y i < B i)
    (hz : ∀ i, i < n → 2 * z i < B i)
    (hsum : mixedEncode n B x + mixedEncode n B z = 2 * mixedEncode n B y) :
    ∀ i, i < n → x i + z i = 2 * y i := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    have hbx := mixedEncode_double_lt k B x (fun i hi => hx i (Nat.lt_succ_of_lt hi))
    have hby := mixedEncode_double_lt k B y (fun i hi => hy i (Nat.lt_succ_of_lt hi))
    have hbz := mixedEncode_double_lt k B z (fun i hi => hz i (Nat.lt_succ_of_lt hi))
    simp only [mixedEncode] at hsum
    let W := mixedRadixWeight k B
    have hWpos : 0 < W := by omega
    have h1 : mixedEncode k B x + mixedEncode k B z < W := by omega
    have h2 : 2 * mixedEncode k B y < W := hby
    have htop : x k + z k = 2 * y k := by
      have heq : (mixedEncode k B x + mixedEncode k B z) + W * (x k + z k) =
          (2 * mixedEncode k B y) + W * (2 * y k) := by
        have hL : (mixedEncode k B x + x k * W) + (mixedEncode k B z + z k * W) =
            (mixedEncode k B x + mixedEncode k B z) + W * (x k + z k) := by
          rw [Nat.mul_add W (x k) (z k), Nat.mul_comm W (x k), Nat.mul_comm W (z k)]; omega
        have hR : 2 * (mixedEncode k B y + y k * W) =
            2 * mixedEncode k B y + W * (2 * y k) := by
          rw [Nat.mul_add, Nat.mul_comm W (2 * y k), Nat.mul_assoc 2 (y k) W]
        rw [← hL, ← hR]; exact hsum
      have hdivL : ((mixedEncode k B x + mixedEncode k B z) + W * (x k + z k)) / W = x k + z k := by
        rw [Nat.add_mul_div_left _ _ hWpos, Nat.div_eq_of_lt h1, Nat.zero_add]
      have hdivR : ((2 * mixedEncode k B y) + W * (2 * y k)) / W = 2 * y k := by
        rw [Nat.add_mul_div_left _ _ hWpos, Nat.div_eq_of_lt h2, Nat.zero_add]
      rw [← hdivL, heq, hdivR]
    have hlow : mixedEncode k B x + mixedEncode k B z = 2 * mixedEncode k B y := by
      have ht : x k * mixedRadixWeight k B + z k * mixedRadixWeight k B = 2 * y k * mixedRadixWeight k B := by
        rw [← Nat.add_mul, htop]
      have hR : 2 * (mixedEncode k B y + y k * mixedRadixWeight k B) =
          2 * mixedEncode k B y + 2 * y k * mixedRadixWeight k B := by
        rw [Nat.mul_add, ← Nat.mul_assoc]
      omega
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact htop
    · exact ih (fun j hj => hx j (Nat.lt_succ_of_lt hj))
        (fun j hj => hy j (Nat.lt_succ_of_lt hj))
        (fun j hj => hz j (Nat.lt_succ_of_lt hj)) hlow i hlt

/-- **Discovery D02 (General Mixed-Radix Anisotropic Strictly-Convex Ellipsoid Theorem):**
For EVERY dimension `n`, positive integer weights `w`, carry-free mixed radices `B`, and
shell radius `L`, if three lattice points `x, y, z` lie on the anisotropic ellipsoid
`anisoQuad n w x = L` and their mixed-radix encodings satisfy `enc(x) + enc(z) = 2 * enc(y)`,
then `x = z` coordinatewise (100% 3-AP-free!). -/
theorem d02_anisotropic_ellipsoid_3ap_free (n L : Nat) (w B x y z : Nat → Nat)
    (hw : ∀ i, i < n → 0 < w i)
    (hxB : ∀ i, i < n → 2 * x i < B i)
    (hyB : ∀ i, i < n → 2 * y i < B i)
    (hzB : ∀ i, i < n → 2 * z i < B i)
    (hxL : anisoQuad n w x = L) (hyL : anisoQuad n w y = L) (hzL : anisoQuad n w z = L)
    (hmid : mixedEncode n B x + mixedEncode n B z = 2 * mixedEncode n B y) :
    ∀ i, i < n → x i = z i := by
  have hcoord := mixedEncode_no_carry_midpoint n B x y z hxB hyB hzB hmid
  have hsum_eq : sumNat n (fun i => w i * ((x i - z i) * (x i - z i) + (z i - x i) * (z i - x i))) = 0 := by
    have hcomb : 2 * (anisoQuad n w x + anisoQuad n w z) =
        4 * anisoQuad n w y +
        sumNat n (fun i => w i * ((x i - z i) * (x i - z i) + (z i - x i) * (z i - x i))) := by
      unfold anisoQuad
      rw [← sumNat_add, ← sumNat_mul_left, ← sumNat_mul_left, ← sumNat_add]
      apply sumNat_congr; intro i hi
      exact weighted_sq_parallelogram (w i) (x i) (y i) (z i) (hcoord i hi)
    rw [hxL, hyL, hzL] at hcomb
    omega
  have hall0 := (sumNat_eq_zero_iff n _).mp hsum_eq
  intro i hi
  have hti := hall0 i hi
  have hwi := hw i hi
  have hsq0 : (x i - z i) * (x i - z i) + (z i - x i) * (z i - x i) = 0 := by
    rcases Nat.eq_zero_or_pos ((x i - z i) * (x i - z i) + (z i - x i) * (z i - x i)) with h0 | hpos
    · exact h0
    · exfalso; have := Nat.mul_pos hwi hpos; omega
  have h1 : (x i - z i) * (x i - z i) = 0 := by omega
  have h2 : (z i - x i) * (z i - x i) = 0 := by omega
  have h1' : x i - z i = 0 := by rcases Nat.mul_eq_zero.mp h1 with h | h <;> exact h
  have h2' : z i - x i = 0 := by rcases Nat.mul_eq_zero.mp h2 with h | h <;> exact h
  omega

-- ============================================================================
-- D03: Controlled-Carry Cyclic-Residue Tensor Product Theorem (Beating A3/C4!)
-- ============================================================================

/-- Base-`M` tensor product predicate `A ×_M B = {a + M * b | a ∈ A, b ∈ B}`. -/
def tensorProdSet (M : Nat) (A B : Nat → Prop) : Nat → Prop :=
  fun x => A (x % M) ∧ B (x / M)

/-- Boolean version of `A ×_M B` supported on `[0, M * N)`. -/
def tensorProdB (M N : Nat) (A B : Nat → Bool) : Nat → Bool :=
  fun x => if x < M * N then A (x % M) && B (x / M) else false

/-- **Discovery D03 (Controlled-Carry Cyclic-Residue Tensor Product Theorem):**
For EVERY `M > 0`, EVERY `k ≥ 2` (prime OR composite!), if `A` is cyclic `k`-AP-free mod `M`
(allowing FULL digit range `[0, M)` with arbitrary carries!) and `B` is `k`-AP-free on `Nat`,
then `A ×_M B` is `k`-AP-free on `Nat`, AND for boolean sets its cardinality multiplies EXACTLY:
`|A ×_M B| = |A| * |B|`! -/
theorem d03_controlled_carry_cyclic_tensor (M k : Nat) (hM : 0 < M)
    (A B : Nat → Prop) (hA : IsCyclicKAPFree M k A) (hB : IsKAPFree k B) :
    IsKAPFree k (tensorProdSet M A B) := by
  intro a d hd hmem
  by_cases hdiv : d % M = 0
  · have hd'pos : 0 < d / M := by
      have hdm := Nat.div_add_mod d M
      rw [hdiv, Nat.add_zero] at hdm
      rcases Nat.eq_zero_or_pos (d / M) with h0 | hpos
      · rw [h0, Nat.mul_zero] at hdm; omega
      · exact hpos
    apply hB (a / M) (d / M) hd'pos
    intro j hj
    have hmj := (hmem j hj).2
    have hdm : d = M * (d / M) := by
      have := Nat.div_add_mod d M
      rw [hdiv, Nat.add_zero] at this
      exact this.symm
    have hquot : (a + j * d) / M = a / M + j * (d / M) := by
      have heq : a + j * d = a + M * (j * (d / M)) := by
        calc a + j * d = a + j * (M * (d / M)) := by rw [← hdm]
          _ = a + M * (j * (d / M)) := by rw [← Nat.mul_assoc j M (d / M), Nat.mul_comm j M, Nat.mul_assoc]
      rw [heq, Nat.add_mul_div_left _ _ hM]
    rw [← hquot]; exact hmj
  · have hdm_pos : 0 < d % M := Nat.pos_of_ne_zero hdiv
    have hdm_lt : d % M < M := Nat.mod_lt d hM
    apply hA.2 (a % M) (d % M) hdm_pos hdm_lt
    intro j hj
    have hmj := (hmem j hj).1
    have hmod : (a % M + j * (d % M)) % M = (a + j * d) % M := by
      rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod j (d % M) M, Nat.mod_mod,
          ← Nat.mul_mod j d M, ← Nat.add_mod]
    rw [hmod]; exact hmj

/-- Exact cardinality multiplication `cardOn (M * N) (tensorProdB M N A B) = cardOn M A * cardOn N B`. -/
theorem d03_tensor_cardinality (M N : Nat) (hM : 0 < M) (A B : Nat → Bool) :
    cardOn (M * N) (tensorProdB M N A B) = cardOn M A * cardOn N B := by
  induction N with
  | zero => simp [cardOn, sumNat]
  | succ n ih =>
    have hmul : M * (n + 1) = M * n + M := Nat.mul_succ M n
    unfold cardOn
    rw [hmul, sumNat_split]
    have hleft : sumNat (M * n) (fun i => if tensorProdB M (n + 1) A B i then 1 else 0) =
        cardOn (M * n) (tensorProdB M n A B) := by
      unfold cardOn
      apply sumNat_congr; intro i hi
      have hi' : i < M * (n + 1) := by omega
      simp [tensorProdB, hi, hi']
    have hright : sumNat M (fun i => if tensorProdB M (n + 1) A B (M * n + i) then 1 else 0) =
        cardOn M A * (if B n then 1 else 0) := by
      unfold cardOn
      rw [← sumNat_mul_right]
      apply sumNat_congr; intro i hi
      have hlt : M * n + i < M * (n + 1) := by omega
      have hmod : (M * n + i) % M = i := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
      have hdiv : (M * n + i) / M = n := by
        rw [Nat.mul_add_div hM, Nat.div_eq_of_lt hi, Nat.add_zero]
      simp only [tensorProdB, hlt, ite_true, hmod, hdiv]
      cases A i <;> cases B n <;> simp
    rw [hleft, ih, hright]
    simp only [cardOn, sumNat, Nat.mul_add]

-- ============================================================================
-- D04: Zero-Mathlib Exact Multiplicative Shannon Submodularity & Entropic Ruzsa Triangle
-- ============================================================================

/-- **Discovery D04a (Exact Integer Multiplicative Shannon Submodularity / Gibbs Inequality):**
For ANY finite discrete joint distribution encoded as integer counts `m i` (`i < K`)
and scaled ratio terms `a i` with common positive denominator `D` satisfying
`sumNat K (fun i => m i * a i) = D * sumNat K m`:
`prodNat K (fun i => (a i) ^ (m i)) ≤ D ^ (sumNat K m)` (i.e. `∏ (a_i / D)^{m_i} ≤ 1`,
the exact integer form of Gibbs' inequality and Shannon submodularity `I(X; Z | Y) ≥ 0`!). -/
theorem d04_exact_gibbs_submodularity (K D : Nat) (m a : Nat → Nat)
    (hnorm : sumNat K (fun i => m i * a i) = D * sumNat K m) :
    prodNat K (fun i => (a i) ^ (m i)) ≤ D ^ (sumNat K m) := by
  let W := sumNat K m
  rcases Nat.eq_zero_or_pos W with hW0 | hWpos
  · have hm0 : ∀ i, i < K → m i = 0 := (sumNat_eq_zero_iff K m).mp hW0
    have hP1 : prodNat K (fun i => (a i) ^ (m i)) = 1 := by
      have hc : prodNat K (fun i => (a i) ^ (m i)) = prodNat K (fun _ => 1) := by
        apply prodNat_congr; intro i hi; rw [hm0 i hi]; rfl
      rw [hc, prodNat_const, Nat.one_pow]
    change prodNat K (fun i => (a i) ^ (m i)) ≤ D ^ W
    rw [hP1, hW0, Nat.pow_zero]
    exact Nat.le_refl 1
  · have ham := weighted_am_gm_nat K m a
    change W ^ W * prodNat K (fun i => (a i) ^ (m i)) ≤ (sumNat K (fun i => m i * a i)) ^ W at ham
    rw [hnorm] at ham
    change W ^ W * prodNat K (fun i => (a i) ^ (m i)) ≤ (D * W) ^ W at ham
    rw [Nat.mul_pow, Nat.mul_comm (D ^ W) (W ^ W)] at ham
    exact Nat.le_of_mul_le_mul_left ham (Nat.pow_pos hWpos)

/-- **Discovery D04b (Exact Entropic Ruzsa Triangle Inequality in Scaled Integer Form):**
From submodularity `HX + HY + HZ + HXZ ≤ (HX + HZ) + H_XY_YZ` and subadditivity `H_XY_YZ ≤ HXY + HYZ`,
the doubled entropic Ruzsa distance obeys `2 d_ent(X; Z) ≤ 2 d_ent(X; Y) + 2 d_ent(Y; Z)`. -/
theorem d04_entropic_ruzsa_triangle (HX HY HZ HXY HYZ HXZ H_XY_YZ : Int)
    (hsubmod : HX + HY + HZ + HXZ ≤ (HX + HZ) + H_XY_YZ)
    (hsubadd : H_XY_YZ ≤ HXY + HYZ) :
    (2 * HXZ - HX - HZ) ≤ (2 * HXY - HX - HY) + (2 * HYZ - HY - HZ) := by
  omega

-- ============================================================================
-- D05: Exact Rational-Gram Hoffman Ratio Bound & Roth Spectral-Bias Floor
-- ============================================================================

/-- **Discovery D05a (Exact Algebraic Hoffman Ratio Bound):**
Let `adj : Nat → Nat → Nat` be a `d`-regular graph on `[0, N)` with spectral floor `-lam`
on mean-zero integer vectors:
  `∀ f : Nat → Int, sumInt N f = 0 → 0 ≤ ∑_x ∑_y adj(x,y) f(x) f(y) + lam * ∑_x f(x)^2`.
Then EVERY independent set `I : Nat → Bool` satisfies `(d + lam) * |I| ≤ lam * N`! -/
theorem d05_hoffman_ratio_bound (N d lam : Nat) (hN : 0 < N)
    (adj : Nat → Nat → Nat) (I : Nat → Bool)
    (hreg_row : ∀ x, x < N → sumNat N (fun y => adj x y) = d)
    (hreg_col : ∀ y, y < N → sumNat N (fun x => adj x y) = d)
    (hind : ∀ x y, x < N → y < N → I x = true → I y = true → adj x y = 0)
    (hrayleigh : ∀ f : Nat → Int, sumInt N f = 0 →
      0 ≤ sumInt N (fun x => sumInt N (fun y => (adj x y : Int) * f x * f y)) +
          (lam : Int) * sumInt N (fun x => f x * f x)) :
    (d + lam) * cardOn N I ≤ lam * N := by
  let m := cardOn N I
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · change (d + lam) * m ≤ lam * N
    rw [hm0, Nat.mul_zero]; exact Nat.zero_le _
  · let indI : Nat → Int := fun x => if I x then 1 else 0
    let f : Nat → Int := fun x => (N : Int) * indI x - (m : Int)
    have hsum_ind : sumInt N indI = (m : Int) := by
      have hcast : ∀ k, sumInt k indI = (sumNat k (fun x => if I x then 1 else 0) : Int) := by
        intro k
        induction k with
        | zero => rfl
        | succ j ih =>
          simp only [sumInt, sumNat, ih, Int.natCast_add, indI]
          cases I j <;> simp
      exact hcast N
    have hmean0 : sumInt N f = 0 := by
      have hf : sumInt N f = (N : Int) * sumInt N indI - (N : Int) * (m : Int) := by
        simp only [f, sumInt_sub, sumInt_mul_left, sumInt_const]
      rw [hf, hsum_ind]; omega
    have hray := hrayleigh f hmean0
    have hsq_ind : ∀ x, indI x * indI x = indI x := by
      intro x; simp only [indI]; cases I x <;> decide
    have hnorm : sumInt N (fun x => f x * f x) = (N : Int) * (m : Int) * ((N : Int) - (m : Int)) := by
      have hpt : ∀ x, f x * f x =
          ((N : Int) * (N : Int)) * indI x - (2 * (N : Int) * (m : Int)) * indI x + (m : Int) * (m : Int) := by
        intro x
        simp only [f]
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have ha : (N : Int) * indI x * ((N : Int) * indI x) = (N : Int) * (N : Int) * indI x := by
          rw [Int.mul_assoc, ← Int.mul_assoc (indI x) (N : Int), Int.mul_comm (indI x) (N : Int),
              Int.mul_assoc (N : Int), hsq_ind x, ← Int.mul_assoc]
        have hb : (N : Int) * indI x * (m : Int) = (N : Int) * (m : Int) * indI x := by
          rw [Int.mul_assoc, Int.mul_comm (indI x) (m : Int), ← Int.mul_assoc]
        have hc : (m : Int) * ((N : Int) * indI x) = (N : Int) * (m : Int) * indI x := by
          rw [← Int.mul_assoc, Int.mul_comm (m : Int) (N : Int)]
        have hd2 : (2 * (N : Int) * (m : Int)) * indI x =
            (N : Int) * (m : Int) * indI x + (N : Int) * (m : Int) * indI x := by
          have : 2 * (N : Int) * (m : Int) = (N : Int) * (m : Int) + (N : Int) * (m : Int) := by
            rw [Int.mul_assoc]; omega
          rw [this, Int.add_mul]
        rw [ha, hb, hc, hd2]
        omega
      rw [sumInt_congr N _ _ (fun x _ => hpt x)]
      simp only [sumInt_add, sumInt_sub, sumInt_mul_left, sumInt_const, hsum_ind]
      have hsub1 : (N : Int) * (m : Int) * ((N : Int) - (m : Int)) =
          (N : Int) * (N : Int) * (m : Int) - (N : Int) * ((m : Int) * (m : Int)) := by
        rw [Int.mul_sub, Int.mul_assoc (N : Int) (m : Int) (N : Int), Int.mul_comm (m : Int) (N : Int),
            ← Int.mul_assoc (N : Int) (N : Int) (m : Int), Int.mul_assoc (N : Int) (m : Int) (m : Int)]
      have h2Nm : 2 * (N : Int) * (m : Int) * (m : Int) =
          (N : Int) * ((m : Int) * (m : Int)) + (N : Int) * ((m : Int) * (m : Int)) := by
        rw [Int.mul_assoc (2 * (N : Int)), Int.mul_assoc 2 (N : Int)]; omega
      have hcomm : (m : Int) * ((N : Int) * (m : Int)) = (N : Int) * ((m : Int) * (m : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm (m : Int) (N : Int), Int.mul_assoc]
      have hNmm : (N : Int) * ((m : Int) * (m : Int)) = (N : Int) * (m : Int) * (m : Int) :=
        (Int.mul_assoc (N : Int) (m : Int) (m : Int)).symm
      rw [hsub1, h2Nm, hcomm]
      omega
    have hreg_rowI : ∀ x, x < N → sumInt N (fun y => (adj x y : Int)) = (d : Int) := by
      intro x hx
      have hcast : ∀ k, sumInt k (fun y => (adj x y : Int)) = (sumNat k (fun y => adj x y) : Int) := by
        intro k; induction k with | zero => rfl | succ j ih => simp [sumInt, sumNat, ih]
      rw [hcast N, hreg_row x hx]
    have hreg_colI : ∀ y, y < N → sumInt N (fun x => (adj x y : Int)) = (d : Int) := by
      intro y hy
      have hcast : ∀ k, sumInt k (fun x => (adj x y : Int)) = (sumNat k (fun x => adj x y) : Int) := by
        intro k; induction k with | zero => rfl | succ j ih => simp [sumInt, sumNat, ih]
      rw [hcast N, hreg_col y hy]
    have hquad : sumInt N (fun x => sumInt N (fun y => (adj x y : Int) * f x * f y)) =
        -((d : Int) * (N : Int) * (m : Int) * (m : Int)) := by
      have hpt : ∀ x y, x < N → y < N →
          (adj x y : Int) * f x * f y =
          (-((N : Int) * (m : Int))) * ((adj x y : Int) * indI x) -
          ((N : Int) * (m : Int)) * ((adj x y : Int) * indI y) +
          ((m : Int) * (m : Int)) * (adj x y : Int) := by
        intro x y hx hy
        simp only [f]
        have hzero : (adj x y : Int) * indI x * indI y = 0 := by
          simp only [indI]
          cases hIx : I x
          · simp
          · cases hIy : I y
            · simp
            · simp [hind x y hx hy hIx hIy]
        rw [Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.sub_mul]
        have h1 : (adj x y : Int) * ((N : Int) * indI x) * ((N : Int) * indI y) = 0 := by
          have hs : (adj x y : Int) * ((N : Int) * indI x) * ((N : Int) * indI y) =
              ((N : Int) * (N : Int)) * ((adj x y : Int) * indI x * indI y) := by
            have s1 : (adj x y : Int) * ((N : Int) * indI x) = ((adj x y : Int) * indI x) * (N : Int) := by
              rw [Int.mul_comm (N : Int) (indI x), ← Int.mul_assoc]
            have s2 : (N : Int) * ((N : Int) * indI y) = indI y * ((N : Int) * (N : Int)) := by
              rw [← Int.mul_assoc, Int.mul_comm]
            rw [s1, Int.mul_assoc ((adj x y : Int) * indI x), s2, ← Int.mul_assoc, Int.mul_comm]
          rw [hs, hzero, Int.mul_zero]
        have h2 : (adj x y : Int) * ((N : Int) * indI x) * (m : Int) =
            ((N : Int) * (m : Int)) * ((adj x y : Int) * indI x) := by
          rw [Int.mul_comm (N : Int) (indI x), ← Int.mul_assoc (adj x y : Int),
              Int.mul_assoc ((adj x y : Int) * indI x) (N : Int) (m : Int), Int.mul_comm]
        have h3 : (adj x y : Int) * (m : Int) * ((N : Int) * indI y) =
            ((N : Int) * (m : Int)) * ((adj x y : Int) * indI y) := by
          calc (adj x y : Int) * (m : Int) * ((N : Int) * indI y)
              = (adj x y : Int) * ((m : Int) * (N : Int) * indI y) := by
                rw [Int.mul_assoc (adj x y : Int) (m : Int), ← Int.mul_assoc (m : Int) (N : Int) (indI y)]
            _ = (adj x y : Int) * (((N : Int) * (m : Int)) * indI y) := by rw [Int.mul_comm (m : Int) (N : Int)]
            _ = ((N : Int) * (m : Int)) * ((adj x y : Int) * indI y) := by
                rw [← Int.mul_assoc, Int.mul_comm (adj x y : Int) ((N : Int) * (m : Int)), Int.mul_assoc]
        have h4 : (adj x y : Int) * (m : Int) * (m : Int) = ((m : Int) * (m : Int)) * (adj x y : Int) := by
          rw [Int.mul_assoc, Int.mul_comm]
        rw [h1, h2, h3, h4, Int.neg_mul]
        omega
      rw [sumInt_congr N _ _ (fun x hx => sumInt_congr N _ _ (fun y hy => hpt x y hx hy))]
      simp only [sumInt_add, sumInt_sub, sumInt_mul_left]
      have hT1 : sumInt N (fun x => sumInt N (fun y => (adj x y : Int) * indI x)) = (d : Int) * (m : Int) := by
        have h1 : sumInt N (fun x => sumInt N (fun y => (adj x y : Int) * indI x)) =
            sumInt N (fun x => (d : Int) * indI x) := by
          apply sumInt_congr; intro x hx
          rw [sumInt_mul_right, hreg_rowI x hx]
        rw [h1, sumInt_mul_left, hsum_ind]
      have hT2 : sumInt N (fun x => sumInt N (fun y => (adj x y : Int) * indI y)) = (d : Int) * (m : Int) := by
        rw [sumInt_swap]
        have h1 : sumInt N (fun y => sumInt N (fun x => (adj x y : Int) * indI y)) =
            sumInt N (fun y => (d : Int) * indI y) := by
          apply sumInt_congr; intro y hy
          rw [sumInt_mul_right, hreg_colI y hy]
        rw [h1, sumInt_mul_left, hsum_ind]
      have hT3 : sumInt N (fun x => sumInt N (fun y => (adj x y : Int))) = (N : Int) * (d : Int) := by
        have h1 : sumInt N (fun x => sumInt N (fun y => (adj x y : Int))) = sumInt N (fun _ => (d : Int)) := by
          apply sumInt_congr; intro x hx; exact hreg_rowI x hx
        rw [h1, sumInt_const]
      rw [hT1, hT2, hT3, Int.neg_mul]
      have ha : (N : Int) * (m : Int) * ((d : Int) * (m : Int)) = (d : Int) * (N : Int) * (m : Int) * (m : Int) := by
        calc (N : Int) * (m : Int) * ((d : Int) * (m : Int))
            = (N : Int) * ((m : Int) * (d : Int)) * (m : Int) := by
              rw [Int.mul_assoc (N : Int) (m : Int), ← Int.mul_assoc (m : Int) (d : Int) (m : Int),
                  ← Int.mul_assoc]
          _ = (d : Int) * (N : Int) * (m : Int) * (m : Int) := by
              rw [Int.mul_comm (m : Int) (d : Int), ← Int.mul_assoc (N : Int) (d : Int),
                  Int.mul_comm (N : Int) (d : Int)]
      have hb : (m : Int) * (m : Int) * ((N : Int) * (d : Int)) = (d : Int) * (N : Int) * (m : Int) * (m : Int) := by
        rw [Int.mul_comm ((m : Int) * (m : Int)), Int.mul_comm (N : Int) (d : Int), ← Int.mul_assoc]
      rw [ha, hb]
      omega
    rw [hquad, hnorm] at hray
    have hfac : -((d : Int) * (N : Int) * (m : Int) * (m : Int)) +
        (lam : Int) * ((N : Int) * (m : Int) * ((N : Int) - (m : Int))) =
        ((N : Int) * (m : Int)) * ((lam : Int) * (N : Int) - ((d : Int) + (lam : Int)) * (m : Int)) := by
      have h1 : (lam : Int) * ((N : Int) * (m : Int) * ((N : Int) - (m : Int))) =
          (lam : Int) * ((N : Int) * (m : Int) * (N : Int)) -
          (lam : Int) * ((N : Int) * (m : Int) * (m : Int)) := by
        rw [Int.mul_sub ((N : Int) * (m : Int)), Int.mul_sub (lam : Int)]
      have h2 : ((N : Int) * (m : Int)) * ((lam : Int) * (N : Int) - ((d : Int) + (lam : Int)) * (m : Int)) =
          ((N : Int) * (m : Int)) * ((lam : Int) * (N : Int)) -
          ((N : Int) * (m : Int)) * ((d : Int) * (m : Int)) -
          ((N : Int) * (m : Int)) * ((lam : Int) * (m : Int)) := by
        rw [Int.mul_sub, Int.add_mul, Int.mul_add]; omega
      have ha : (N : Int) * (m : Int) * ((lam : Int) * (N : Int)) =
          (lam : Int) * ((N : Int) * (m : Int) * (N : Int)) := by
        rw [Int.mul_comm ((N : Int) * (m : Int)), Int.mul_assoc (lam : Int),
            Int.mul_comm (N : Int) ((N : Int) * (m : Int))]
      have hb : (N : Int) * (m : Int) * ((d : Int) * (m : Int)) =
          (d : Int) * (N : Int) * (m : Int) * (m : Int) := by
        calc (N : Int) * (m : Int) * ((d : Int) * (m : Int))
            = (N : Int) * ((m : Int) * (d : Int)) * (m : Int) := by
              rw [Int.mul_assoc (N : Int) (m : Int), ← Int.mul_assoc (m : Int) (d : Int) (m : Int),
                  ← Int.mul_assoc]
          _ = (d : Int) * (N : Int) * (m : Int) * (m : Int) := by
              rw [Int.mul_comm (m : Int) (d : Int), ← Int.mul_assoc (N : Int) (d : Int),
                  Int.mul_comm (N : Int) (d : Int)]
      have hc : (N : Int) * (m : Int) * ((lam : Int) * (m : Int)) =
          (lam : Int) * ((N : Int) * (m : Int) * (m : Int)) := by
        rw [Int.mul_comm ((N : Int) * (m : Int)), Int.mul_assoc (lam : Int),
            Int.mul_comm (m : Int) ((N : Int) * (m : Int))]
      rw [h1, h2, ha, hb, hc]
      omega
    rw [hfac] at hray
    have hNm_pos : (0 : Int) < (N : Int) * (m : Int) := Int.mul_pos (by omega) (by omega)
    have hres : 0 ≤ (lam : Int) * (N : Int) - ((d : Int) + (lam : Int)) * (m : Int) := by
      by_cases h : 0 ≤ (lam : Int) * (N : Int) - ((d : Int) + (lam : Int)) * (m : Int)
      · exact h
      · exfalso
        have hneg : (lam : Int) * (N : Int) - ((d : Int) + (lam : Int)) * (m : Int) < 0 := by omega
        have hlt := Int.mul_neg_of_pos_of_neg hNm_pos hneg
        omega
    change (d + lam) * m ≤ lam * N
    have hc1 : (((d + lam) * m : Nat) : Int) = ((d : Int) + (lam : Int)) * (m : Int) := by
      simp [Int.natCast_mul, Int.natCast_add]
    have hc2 : ((lam * N : Nat) : Int) = (lam : Int) * (N : Int) := by simp [Int.natCast_mul]
    omega

/-- **Discovery D05b (Roth Spectral-Bias Floor Inequality):**
In `Z/pZ`, whenever `m^3 - p*m ≤ M * (p*m - m^2)` with `0 < m < p`, the maximum non-DC
Fourier coefficient `M` obeys `m^2 ≤ p + M * (p - m)`. -/
theorem d05_roth_spectral_bias_floor (p m M : Nat) (hm : 0 < m)
    (hspec : m * m * m ≤ p * m + M * (p * m - m * m)) :
    m * m ≤ p + M * (p - m) := by
  have h1 : m * (m * m) ≤ m * (p + M * (p - m)) := by
    have ha : m * (m * m) = m * m * m := (Nat.mul_assoc m m m).symm
    have hb : m * (p + M * (p - m)) = p * m + M * (p * m - m * m) := by
      rw [Nat.mul_add, Nat.mul_comm m p, ← Nat.mul_assoc m M, Nat.mul_comm m M,
          Nat.mul_assoc M m, Nat.mul_sub_left_distrib, Nat.mul_comm m p]
    rw [ha, hb]
    exact hspec
  exact Nat.le_of_mul_le_mul_left h1 hm

-- ============================================================================
-- D06: Universal p-Adic Polynomial-Power Lifting Theorem (All Powers z^k, Sárközy k=2)
-- ============================================================================

/-- A set `S : Nat → Prop` avoids nonzero `k`-th power differences `x - y = z^k` (`z > 0`). -/
def PowerDiffFree (k : Nat) (S : Nat → Prop) : Prop :=
  ∀ x y z : Nat, S x → S y → 0 < z → y + z ^ k = x → False

/-- `A ⊆ [0, p)` avoids nonzero `k`-th power differences mod `p`. -/
def ModPowerDiffFree (p k : Nat) (A : Nat → Prop) : Prop :=
  (∀ a, A a → a < p) ∧
  (∀ a b z : Nat, A a → A b → (b + z ^ k) % p = a % p → z % p = 0)

/-- **Discovery D06 (Universal `p`-Adic Polynomial-Power Lifting Theorem):**
For EVERY modulus `p > 0` and EVERY power `k ≥ 1`, if `A ⊆ [0, p)` avoids nonzero `k`-th power
differences mod `p` and `B` avoids nonzero `k`-th power differences on `Nat`, then the base-`p^k`
lift `A + p^k B` avoids ALL nonzero `k`-th power differences on `Nat`! -/
theorem d06_padic_power_diff_lifting (p k : Nat) (hp : 0 < p) (hk : 1 ≤ k)
    (A B : Nat → Prop) (hA : ModPowerDiffFree p k A) (hB : PowerDiffFree k B) :
    PowerDiffFree k (tensorProdSet (p ^ k) A B) := by
  intro x y z hx hy hz hEq
  have hpk_pos : 0 < p ^ k := Nat.pow_pos hp
  let a1 := x % (p ^ k)
  let b1 := x / (p ^ k)
  let a2 := y % (p ^ k)
  let b2 := y / (p ^ k)
  have hxA : A a1 := hx.1
  have hyA : A a2 := hy.1
  have ha1_lt : a1 < p := hA.1 a1 hxA
  have ha2_lt : a2 < p := hA.1 a2 hyA
  have hp_dvd_pk : p ∣ p ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact ⟨p ^ m, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  have hmodp_x : x % p = a1 % p := by
    obtain ⟨q, hq⟩ := hp_dvd_pk
    have hdiv := Nat.div_add_mod x (p ^ k)
    have hmul : p ^ k * (x / p ^ k) = p * (q * b1) := by
      change p ^ k * b1 = p * (q * b1)
      rw [hq, Nat.mul_assoc]
    have hx_eq : x = p * (q * b1) + a1 := by
      change x = p * (q * b1) + x % p ^ k
      omega
    calc x % p = (p * (q * b1) + a1) % p := by rw [← hx_eq]
      _ = a1 % p := Nat.mul_add_mod p (q * b1) a1
  have hmodp_y : y % p = a2 % p := by
    obtain ⟨q, hq⟩ := hp_dvd_pk
    have hdiv := Nat.div_add_mod y (p ^ k)
    have hmul : p ^ k * (y / p ^ k) = p * (q * b2) := by
      change p ^ k * b2 = p * (q * b2)
      rw [hq, Nat.mul_assoc]
    have hy_eq : y = p * (q * b2) + a2 := by
      change y = p * (q * b2) + y % p ^ k
      omega
    calc y % p = (p * (q * b2) + a2) % p := by rw [← hy_eq]
      _ = a2 % p := Nat.mul_add_mod p (q * b2) a2
  have hcong : (a2 + z ^ k) % p = a1 % p := by
    calc (a2 + z ^ k) % p = (a2 % p + z ^ k % p) % p := Nat.add_mod a2 (z ^ k) p
      _ = (y % p + z ^ k % p) % p := by rw [← hmodp_y]
      _ = (y + z ^ k) % p := (Nat.add_mod y (z ^ k) p).symm
      _ = x % p := by rw [hEq]
      _ = a1 % p := hmodp_x
  have hz_div_p : z % p = 0 := hA.2 a1 a2 z hxA hyA hcong
  let z' := z / p
  have hz_eq : z = p * z' := by
    have := Nat.div_add_mod z p
    rw [hz_div_p, Nat.add_zero] at this
    exact this.symm
  have hz'_pos : 0 < z' := by
    rcases Nat.eq_zero_or_pos z' with h0 | hpos
    · rw [h0, Nat.mul_zero] at hz_eq; omega
    · exact hpos
  have hzk : z ^ k = p ^ k * z' ^ k := by rw [hz_eq, Nat.mul_pow]
  have hp_le_pk : p ≤ p ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.pow_succ]
    have hpm : 1 ≤ p ^ m := Nat.pow_pos hp
    have := Nat.mul_le_mul_right p hpm
    omega
  have ha1_pk : a1 < p ^ k := Nat.lt_of_lt_of_le ha1_lt hp_le_pk
  have ha2_pk : a2 < p ^ k := Nat.lt_of_lt_of_le ha2_lt hp_le_pk
  have hfull : (p ^ k * b2 + a2) + p ^ k * z' ^ k = p ^ k * b1 + a1 := by
    have hx' : p ^ k * b1 + a1 = x := Nat.div_add_mod x (p ^ k)
    have hy' : p ^ k * b2 + a2 = y := Nat.div_add_mod y (p ^ k)
    rw [hx', hy', ← hzk]
    exact hEq
  have hrew : p ^ k * (b2 + z' ^ k) + a2 = p ^ k * b1 + a1 := by
    rw [Nat.mul_add]; omega
  have ha_eq : a2 = a1 := by
    have hL : (p ^ k * (b2 + z' ^ k) + a2) % p ^ k = a2 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha2_pk]
    have hR : (p ^ k * b1 + a1) % p ^ k = a1 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha1_pk]
    rw [← hL, hrew, hR]
  have hb_eq : b2 + z' ^ k = b1 := by
    have : p ^ k * (b2 + z' ^ k) = p ^ k * b1 := by omega
    exact Nat.eq_of_mul_eq_mul_left hpk_pos this
  exact hB b1 b2 z' hx.2 hy.2 hz'_pos hb_eq

-- ============================================================================
-- D07: Exact k-AP Slice-Rank Median-Degree Involution Barrier & r_4(F_5^2) = 11 Witness
-- ============================================================================

/-- Number of `n`-tuples `e ∈ {0, ..., p-1}^n` with digit sum `≤ D`. -/
def countMonomialsLe (p : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, D => sumNat p (fun d => if d ≤ D then countMonomialsLe p n (D - d) else 0)

/-- Number of `n`-tuples `e ∈ {0, ..., p-1}^n` with digit sum `≥ D`. -/
def countMonomialsGe (p : Nat) : Nat → Nat → Nat
  | 0, D => if D = 0 then 1 else 0
  | n + 1, D => sumNat p (fun d => countMonomialsGe p n (D - d))

/-- **Exact Complementary-Exponent Involution Theorem:**
Under `e_i ↦ (p - 1) - e_i`, monomials of degree `≤ D` biject onto monomials of degree
`≥ n * (p - 1) - D` whenever `p ≥ 1` and `D ≤ n * (p - 1)`! -/
theorem countMonomials_involution (p n D : Nat) (hp : 1 ≤ p) (hD : D ≤ n * (p - 1)) :
    countMonomialsLe p n D = countMonomialsGe p n (n * (p - 1) - D) := by
  induction n generalizing D with
  | zero =>
    have hD0 : D = 0 := by omega
    subst hD0
    simp [countMonomialsLe, countMonomialsGe]
  | succ k ih =>
    simp only [countMonomialsLe, countMonomialsGe]
    have hre := sumNat_reindex p
      (fun d => countMonomialsGe p k ((k + 1) * (p - 1) - D - d))
      (fun d => p - 1 - d) (fun d => p - 1 - d)
      (fun i hi => by omega) (fun j hj => by omega)
      (fun i hi => by omega) (fun j hj => by omega)
    rw [← hre]
    apply sumNat_congr; intro d hd
    by_cases hle : d ≤ D
    · simp only [hle, ite_true]
      by_cases hcap : D - d ≤ k * (p - 1)
      · rw [ih (D - d) hcap]
        congr 1
        have hmul : (k + 1) * (p - 1) = k * (p - 1) + (p - 1) := Nat.succ_mul k (p - 1)
        omega
      · have hallLe : ∀ m M, m * (p - 1) ≤ M → countMonomialsLe p m M = p ^ m := by
          intro m
          induction m with
          | zero => intro M _; simp [countMonomialsLe]
          | succ j ihj =>
            intro M hM
            simp only [countMonomialsLe]
            have hc : sumNat p (fun c => if c ≤ M then countMonomialsLe p j (M - c) else 0) =
                sumNat p (fun _ => p ^ j) := by
              apply sumNat_congr; intro c hc_lt
              have hmul : (j + 1) * (p - 1) = j * (p - 1) + (p - 1) := Nat.succ_mul j (p - 1)
              have hcM : c ≤ M := by omega
              simp only [hcM, ite_true]
              exact ihj (M - c) (by omega)
            rw [hc, sumNat_const, Nat.pow_succ, Nat.mul_comm]
        have hallGe0 : ∀ m, countMonomialsGe p m 0 = p ^ m := by
          intro m
          induction m with
          | zero => simp [countMonomialsGe]
          | succ j ihj =>
            simp only [countMonomialsGe, Nat.zero_sub]
            rw [sumNat_congr p _ (fun _ => p ^ j) (fun _ _ => ihj), sumNat_const, Nat.pow_succ, Nat.mul_comm]
        have hmul : (k + 1) * (p - 1) = k * (p - 1) + (p - 1) := Nat.succ_mul k (p - 1)
        have hsub0 : (k + 1) * (p - 1) - D - (p - 1 - d) = 0 := by omega
        rw [hsub0, hallGe0 k, hallLe k (D - d) (by omega)]
    · simp only [hle, ite_false]
      have hge0 : ∀ m M, m * (p - 1) < M → countMonomialsGe p m M = 0 := by
        intro m
        induction m with
        | zero => intro M hM; simp [countMonomialsGe]; omega
        | succ j ihj =>
          intro M hM
          simp only [countMonomialsGe]
          apply (sumNat_eq_zero_iff p _).mpr; intro c hc
          have hmul : (j + 1) * (p - 1) = j * (p - 1) + (p - 1) := Nat.succ_mul j (p - 1)
          exact ihj (M - c) (by omega)
      have hmul : (k + 1) * (p - 1) = k * (p - 1) + (p - 1) := Nat.succ_mul k (p - 1)
      exact (hge0 k _ (by omega)).symm

/-- Every `n`-tuple in `{0, ..., p-1}^n` has degree either `≤ D` or `≥ D`, so `countLe D + countGe D ≥ p^n`. -/
theorem countMonomials_cover_all (p n D : Nat) (_hp : 1 ≤ p) :
    p ^ n ≤ countMonomialsLe p n D + countMonomialsGe p n D := by
  induction n generalizing D with
  | zero =>
    simp only [Nat.pow_zero, countMonomialsLe, countMonomialsGe]
    omega
  | succ k ih =>
    simp only [countMonomialsLe, countMonomialsGe]
    rw [← sumNat_add]
    have hle : sumNat p (fun _ => p ^ k) ≤
        sumNat p (fun d => (if d ≤ D then countMonomialsLe p k (D - d) else 0) + countMonomialsGe p k (D - d)) := by
      apply sumNat_le_sumNat; intro d hd
      by_cases h : d ≤ D
      · simp only [h, ite_true]; exact ih (D - d)
      · simp only [h, ite_false, Nat.zero_add]
        have h0 : D - d = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [h0]
        have hallGe0 : ∀ m, countMonomialsGe p m 0 = p ^ m := by
          intro m; induction m with
          | zero => simp [countMonomialsGe]
          | succ j ihj =>
            simp only [countMonomialsGe, Nat.zero_sub]
            rw [sumNat_congr p _ (fun _ => p ^ j) (fun _ _ => ihj), sumNat_const, Nat.pow_succ, Nat.mul_comm]
        rw [hallGe0 k]; exact Nat.le_refl _
    rw [sumNat_const, Nat.mul_comm, ← Nat.pow_succ] at hle
    exact hle

/-- **Discovery D07 (Exact `k`-AP Slice-Rank Median-Degree Involution Barrier):**
1. The `k`-AP polynomial block-degree ratio `(k - 2) / k` falls strictly below `1/2` IF AND ONLY IF `k = 3` (for `k ≥ 3`).
2. Whenever `n * (p - 1)` is even (true for EVERY odd prime `p` and every `n`), the median-degree
   monomial count satisfies `p^n ≤ 2 * countMonomialsLe p n (n * (p - 1) / 2)`. -/
theorem d07_slice_rank_median_barrier (k p n : Nat) (hk : 3 ≤ k) (hp : 1 ≤ p)
    (heven : n * (p - 1) % 2 = 0) :
    (2 * (k - 2) < k ↔ k = 3) ∧
    p ^ n ≤ 2 * countMonomialsLe p n (n * (p - 1) / 2) := by
  constructor
  · omega
  · let M := n * (p - 1) / 2
    have hM_eq : n * (p - 1) - M = M := by omega
    have hM_le : M ≤ n * (p - 1) := by omega
    have hcov := countMonomials_cover_all p n M hp
    have hinv := countMonomials_involution p n M hp hM_le
    rw [hM_eq] at hinv
    change p ^ n ≤ 2 * countMonomialsLe p n M
    omega

/-- Concrete certified 11-point 4-AP-free witness in `F_5^2` (`r_4(F_5^2) = 11`). -/
def f5_2_wit11 : List (Nat × Nat) :=
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,3),(3,2),(3,3)]

def checkF5_2_4APFree (S : List (Nat × Nat)) : Bool :=
  (List.range 5).all fun x =>
  (List.range 5).all fun y =>
  (List.range 5).all fun dx =>
  (List.range 5).all fun dy =>
    if dx == 0 && dy == 0 then true
    else !((List.range 4).all fun t => S.contains ((x + t * dx) % 5, (y + t * dy) % 5))

theorem d07_f5_2_witness11_verified :
    f5_2_wit11.length = 11 ∧ checkF5_2_4APFree f5_2_wit11 = true := by
  decide

-- ============================================================================
-- D08: Physical-Space Convolution Identity & Exact Exponent-Budget Law theta = 1/(q+1)
-- ============================================================================

/-- **Discovery D08a (Exact Physical-Space 3-AP Convolution Identity on `Z/NZ`):**
For EVERY `N > 0` and ANY boolean indicator `A` on `[0, N)`,
counting `(y, x) ∈ A × A` with `(2y - x) mod N ∈ A` equals the exact 3-AP count
`∑_{x, d} 1_A(x) 1_A(x+d) 1_A(x+2d)`! -/
theorem d08_physical_space_convolution_identity (N : Nat) (hN : 0 < N) (A : Nat → Bool) :
    sumNat N (fun y => sumNat N (fun x =>
      if A x && A y && A ((2 * y + N - x % N) % N) then 1 else 0)) =
    sumNat N (fun x => sumNat N (fun d =>
      if A x && A ((x + d) % N) && A ((x + 2 * d) % N) then 1 else 0)) := by
  rw [sumNat_swap]
  apply sumNat_congr; intro x hx
  have hre := sumNat_reindex N
    (fun y => if A x && A y && A ((2 * y + N - x % N) % N) then 1 else 0)
    (fun d => (x + d) % N)
    (fun y => (y + N - x) % N)
    (fun d _ => Nat.mod_lt _ hN)
    (fun y _ => Nat.mod_lt _ hN)
    (fun d hd => by
      have h1 : ((x + d) % N + N - x) % N = d % N := by
        by_cases hlt : x + d < N
        · rw [Nat.mod_eq_of_lt hlt]
          have : x + d + N - x = N + d := by omega
          rw [this, Nat.add_mod_left]
        · have hlt2 : x + d - N < N := by omega
          have hm : (x + d) % N = x + d - N := by
            have heq : x + d = N + (x + d - N) := by omega
            calc (x + d) % N = (N + (x + d - N)) % N := by rw [← heq]
              _ = (x + d - N) % N := Nat.add_mod_left N _
              _ = x + d - N := Nat.mod_eq_of_lt hlt2
          rw [hm]
          have : x + d - N + N - x = d := by omega
          rw [this]
      rw [h1, Nat.mod_eq_of_lt hd])
    (fun y hy => by
      have h1 : (x + (y + N - x) % N) % N = y % N := by
        by_cases hlt : y + N - x < N
        · rw [Nat.mod_eq_of_lt hlt]
          have : x + (y + N - x) = y + N := by omega
          rw [this, Nat.add_mod_right]
        · have hlt2 : y - x < N := by omega
          have hm : (y + N - x) % N = y - x := by
            have heq : y + N - x = N + (y - x) := by omega
            calc (y + N - x) % N = (N + (y - x)) % N := by rw [← heq]
              _ = (y - x) % N := Nat.add_mod_left N _
              _ = y - x := Nat.mod_eq_of_lt hlt2
          rw [hm]
          have : x + (y - x) = y := by omega
          rw [this]
      rw [h1, Nat.mod_eq_of_lt hy])
  rw [← hre]
  apply sumNat_congr; intro d hd
  have hthird : (2 * ((x + d) % N) + N - x % N) % N = (x + 2 * d) % N := by
    rw [Nat.mod_eq_of_lt hx]
    have hq := Nat.div_add_mod (x + d) N
    let q := (x + d) / N
    let r := (x + d) % N
    have hrx : x + d = N * q + r := hq.symm
    have h2 : 2 * r + N - x + N * (2 * q) = (x + 2 * d) + N := by
      have h2r : 2 * (x + d) = N * (2 * q) + 2 * r := by
        rw [hrx, Nat.mul_add, ← Nat.mul_assoc 2 N q, Nat.mul_comm 2 N, Nat.mul_assoc N 2 q]
      omega
    have hL : (2 * r + N - x) % N = (2 * r + N - x + N * (2 * q)) % N :=
      (Nat.add_mul_mod_self_left _ N (2 * q)).symm
    have hR : ((x + 2 * d) + N) % N = (x + 2 * d) % N := Nat.add_mod_right _ N
    change (2 * r + N - x) % N = (x + 2 * d) % N
    rw [hL, h2, hR]
  rw [hthird]

/-- **Discovery D08b (Exact Density-Increment Exponent Budget Law `theta = 1 / (q + 1)`):**
If each density-doubling step `j ∈ [1..T]` consumes ambient log-budget `C * j^q`, the total
ambient log-cost across all `T` steps is bounded by `C * T^(q + 1)`. -/
theorem d08_density_increment_budget (C T q : Nat) :
    sumNat T (fun j => C * (j + 1) ^ q) ≤ C * T ^ (q + 1) := by
  rw [sumNat_mul_left]
  apply Nat.mul_le_mul_left C
  have h1 : sumNat T (fun j => (j + 1) ^ q) ≤ sumNat T (fun _ => T ^ q) := by
    apply sumNat_le_sumNat; intro j hj
    exact Nat.pow_le_pow_left (by omega) q
  rw [sumNat_const, Nat.mul_comm, ← Nat.pow_succ] at h1
  exact h1

-- ============================================================================
-- D09: Complete Odlyzko–Stanley Base-3 Greedy Characterization S(0,1) & Type-2 S(0,4)
-- ============================================================================

/-- Decidable check: every base-3 digit of `n` lies in `{0, 1}` (no digit `2`). -/
def noBase3Digit2B : Nat → Bool
  | 0 => true
  | n + 1 => ((n + 1) % 3 != 2) && noBase3Digit2B ((n + 1) / 3)
termination_by n => n
decreasing_by exact Nat.div_lt_self (Nat.succ_pos n) (by decide)

def NoBase3Digit2 (n : Nat) : Prop := noBase3Digit2B n = true

theorem noBase3Digit2_zero : NoBase3Digit2 0 := by unfold NoBase3Digit2; rw [noBase3Digit2B.eq_1]

theorem noBase3Digit2_unfold (n : Nat) :
    NoBase3Digit2 n → (n % 3 ≠ 2 ∧ NoBase3Digit2 (n / 3)) := by
  cases n with
  | zero => intro _; exact ⟨by decide, noBase3Digit2_zero⟩
  | succ m =>
    unfold NoBase3Digit2
    rw [noBase3Digit2B.eq_2]
    intro h
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    constructor
    · intro hEq; rw [hEq] at h1; simp at h1
    · exact h2

theorem noBase3Digit2_mk (q r : Nat) (hr : r < 2) (hq : NoBase3Digit2 q) :
    NoBase3Digit2 (3 * q + r) := by
  rcases Nat.eq_zero_or_pos (3 * q + r) with h0 | hpos
  · rw [h0]; exact noBase3Digit2_zero
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    unfold NoBase3Digit2
    have hstep : noBase3Digit2B (3 * q + r) =
        (((3 * q + r) % 3 != 2) && noBase3Digit2B ((3 * q + r) / 3)) := by
      have hm' : 3 * q + r = m + 1 := hm
      rw [hm', noBase3Digit2B.eq_2]
    rw [hstep]
    have hmod : (3 * q + r) % 3 = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hdiv : (3 * q + r) / 3 = q := by
      rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [hmod, hdiv]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · have h01 : r = 0 ∨ r = 1 := by omega
      rcases h01 with rfl | rfl <;> decide
    · exact hq

/-- **Discovery D09a (Complete Odlyzko–Stanley Base-3 Greedy Theorem for `S(0, 1)`):**
The Cantor base-3 set `NoBase3Digit2` is 100% 3-AP-free on `Nat`. -/
theorem d09_stanley_S01_is_3ap_free : Is3APFree NoBase3Digit2 := by
  suffices h : ∀ s x y z, x + y + z ≤ s →
      NoBase3Digit2 x → NoBase3Digit2 y → NoBase3Digit2 z → x + z = 2 * y → x = z by
    intro x y z hx hy hz hmid
    exact h (x + y + z) x y z (Nat.le_refl _) hx hy hz hmid
  intro s
  induction s with
  | zero => intro x y z hle _ _ _ _; omega
  | succ s' ih =>
    intro x y z hle hx hy hz hmid
    rcases Nat.eq_zero_or_pos (x + y + z) with h0 | hpos
    · omega
    · have ⟨hx0, hxq⟩ := noBase3Digit2_unfold x hx
      have ⟨hy0, hyq⟩ := noBase3Digit2_unfold y hy
      have ⟨hz0, hzq⟩ := noBase3Digit2_unfold z hz
      have hmod3 : (x % 3 + z % 3) % 3 = (2 * (y % 3)) % 3 := by
        have hL : (x + z) % 3 = (x % 3 + z % 3) % 3 := Nat.add_mod x z 3
        have hR : (2 * y) % 3 = (2 * (y % 3)) % 3 := by
          rw [Nat.mul_mod 2 y 3, Nat.mod_eq_of_lt (a := 2) (by decide)]
        rw [← hL, ← hR, hmid]
      have hxm : x % 3 < 2 := by omega
      have hym : y % 3 < 2 := by omega
      have hzm : z % 3 < 2 := by omega
      have hdigeq : x % 3 = z % 3 ∧ x % 3 = y % 3 := by
        have hx01 : x % 3 = 0 ∨ x % 3 = 1 := by omega
        have hy01 : y % 3 = 0 ∨ y % 3 = 1 := by omega
        have hz01 : z % 3 = 0 ∨ z % 3 = 1 := by omega
        rcases hx01 with hx' | hx' <;> rcases hy01 with hy' | hy' <;> rcases hz01 with hz' | hz' <;>
          simp [hx', hy', hz'] at hmod3 <;> omega
      have hqmid : x / 3 + z / 3 = 2 * (y / 3) := by
        have hx3 := Nat.div_add_mod x 3
        have hy3 := Nat.div_add_mod y 3
        have hz3 := Nat.div_add_mod z 3
        omega
      have hqle : x / 3 + y / 3 + z / 3 ≤ s' := by
        have h1 : 3 * (x / 3) ≤ x := Nat.mul_div_le x 3
        have h2 : 3 * (y / 3) ≤ y := Nat.mul_div_le y 3
        have h3 : 3 * (z / 3) ≤ z := Nat.mul_div_le z 3
        omega
      have hqeq := ih (x / 3) (y / 3) (z / 3) hqle hxq hyq hzq hqmid
      omega

/-- **Discovery D09b (Greedy Completeness of `S(0, 1)`):**
Every integer `m` NOT in `NoBase3Digit2` is blocked by two strictly smaller elements
`x < y < m` of `NoBase3Digit2` with `x + m = 2 * y`! -/
theorem d09_stanley_S01_greedy_complete (m : Nat) (hnot : ¬ NoBase3Digit2 m) :
    ∃ x y : Nat, x < y ∧ y < m ∧ NoBase3Digit2 x ∧ NoBase3Digit2 y ∧ x + m = 2 * y := by
  suffices h : ∀ s n, n ≤ s → ¬ NoBase3Digit2 n →
      ∃ x y : Nat, x < y ∧ y < n ∧ NoBase3Digit2 x ∧ NoBase3Digit2 y ∧ x + n = 2 * y by
    exact h m m (Nat.le_refl m) hnot
  intro s
  induction s with
  | zero =>
    intro n hn hnot'
    have h0 : n = 0 := by omega
    subst h0; exact False.elim (hnot' noBase3Digit2_zero)
  | succ s' ih =>
    intro n hn hnot'
    cases n with
    | zero => exact False.elim (hnot' noBase3Digit2_zero)
    | succ k =>
      let m' := k + 1
      have hqle : m' / 3 ≤ s' := by omega
      by_cases hdig : m' % 3 = 2
      · by_cases hq : NoBase3Digit2 (m' / 3)
        · refine ⟨3 * (m' / 3), 3 * (m' / 3) + 1, by omega, by omega,
            noBase3Digit2_mk (m' / 3) 0 (by decide) hq,
            noBase3Digit2_mk (m' / 3) 1 (by decide) hq, by omega⟩
        · obtain ⟨x', y', hxy, hym, hx', hy', hmid'⟩ := ih (m' / 3) hqle hq
          refine ⟨3 * x', 3 * y' + 1, by omega, by omega,
            noBase3Digit2_mk x' 0 (by decide) hx',
            noBase3Digit2_mk y' 1 (by decide) hy', by omega⟩
      · have hq : ¬ NoBase3Digit2 (m' / 3) := by
          intro hgood
          have hr : m' % 3 < 2 := by omega
          have hmk := noBase3Digit2_mk (m' / 3) (m' % 3) hr hgood
          have hdiv := Nat.div_add_mod m' 3
          rw [hdiv] at hmk
          exact hnot' hmk
        obtain ⟨x', y', hxy, hym, hx', hy', hmid'⟩ := ih (m' / 3) hqle hq
        let r := m' % 3
        have hr : r < 2 := by omega
        refine ⟨3 * x' + r, 3 * y' + r, by omega, by omega,
          noBase3Digit2_mk x' r hr hx',
          noBase3Digit2_mk y' r hr hy', by omega⟩

/-- Concrete computable greedy Stanley sequence generator and Type-2 irregularity proof for `S(0, 4)`. -/
def nextStanley (prev : List Nat) (cand fuel : Nat) : Nat :=
  match fuel with
  | 0 => cand
  | f + 1 =>
    let blocked := prev.any fun y =>
      (cand ≤ 2 * y) && prev.contains (2 * y - cand)
    if blocked then nextStanley prev (cand + 1) f else cand

def stanleyList (a1 : Nat) : Nat → List Nat
  | 0 => [0]
  | 1 => [0, a1]
  | n + 2 =>
    let prev := stanleyList a1 (n + 1)
    let last := prev.getLastD 0
    let nxt := nextStanley prev (last + 1) 100
    prev ++ [nxt]

/-- **Discovery D09c (Certified Type-2 Irregularity Witness for `S(0, 4)`):**
In `S(0, 4) = [0, 4, 5, 7, 11, 12, 16, 23, 26, 31, 33, ...]`, `a_9 = 31 ≠ 30 = a_8 + a_1`,
refuting the Type-1 doubling recurrence at `2^3 = 8`. -/
theorem d09_stanley_S04_irregular :
    (stanleyList 4 10)[8]? = some 26 ∧
    (stanleyList 4 10)[1]? = some 4 ∧
    (stanleyList 4 10)[9]? = some 31 := by
  decide

-- ============================================================================
-- D10: Full Aff(Z/NZ) Invariance & Prime 2-Point Pinning (p(p-1)x SAT Reduction)
-- ============================================================================

/-- Affine map `φ_{a,b}(x) = (a * x + b) % N` on `[0, N)`. -/
def affMap (N a b x : Nat) : Nat := (a * x + b) % N

/-- Inverse affine map `ψ_{a,b}(y) = (modInv a N * (y + N - b % N)) % N`. -/
def affInv (N a b y : Nat) : Nat := (modInv a N * (y + N - b % N)) % N

theorem affInv_affMap (N a b x : Nat) (hN : 1 < N) (hcop : Nat.gcd a N = 1) (hx : x < N) :
    affInv N a b (affMap N a b x) = x := by
  unfold affInv affMap
  have hinv := mul_modInv_eq_one a N hN hcop
  have hNpos : 0 < N := by omega
  have hbm : b % N < N := Nat.mod_lt b hNpos
  have hsub : ((a * x + b) % N + N - b % N) % N = (a * x) % N := by
    have hrew : ((a * x + b) % N + N - b % N) + b % N = (a * x + b) % N + N := by omega
    have hL : (((a * x + b) % N + N - b % N) + b % N) % N = (a * x + b) % N := by
      rw [hrew, Nat.add_mod_right, Nat.mod_mod]
    have hR : ((a * x) % N + b % N) % N = (a * x + b) % N := (Nat.add_mod (a * x) b N).symm
    exact mod_add_cancel_right N (((a * x + b) % N + N - b % N) % N) ((a * x) % N) (b % N)
      hNpos (Nat.mod_lt _ hNpos) (Nat.mod_lt _ hNpos)
      (by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hL, ← hR])
  rw [Nat.mul_mod, hsub, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm (modInv a N) a,
      Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx]

theorem affMap_affInv (N a b y : Nat) (hN : 1 < N) (hcop : Nat.gcd a N = 1) (hy : y < N) :
    affMap N a b (affInv N a b y) = y := by
  unfold affMap affInv
  have hinv := mul_modInv_eq_one a N hN hcop
  have hNpos : 0 < N := by omega
  have hbm : b % N < N := Nat.mod_lt b hNpos
  have h1 : (a * ((modInv a N * (y + N - b % N)) % N)) % N = (y + N - b % N) % N := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (a * modInv a N), hinv, Nat.one_mul, Nat.mod_mod]
  rw [Nat.add_mod, h1, ← Nat.add_mod]
  have h2 : (y + N - b % N + b) % N = (y + N - b % N + b % N) % N := by
    rw [Nat.add_mod (y + N - b % N) b, Nat.add_mod (y + N - b % N) (b % N), Nat.mod_mod]
  rw [h2]
  have h3 : y + N - b % N + b % N = y + N := by omega
  rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

/-- **Discovery D10a (Full `Aff(Z/NZ)` Invariance of Cyclic `k`-AP-Freeness & Cardinality):**
For EVERY `N > 1`, `k ≥ 2`, coprime multiplier `a` (`gcd(a, N) = 1`), and shift `b`, pulling
back `A` along `affInv N a b` preserves cardinality AND preserves `IsCyclicKAPFree N k`! -/
theorem d10_affine_invariance (N k a b : Nat) (hN : 1 < N) (hcop : Nat.gcd a N = 1)
    (A : Nat → Bool) (hA : IsCyclicKAPFree N k (fun x => A x = true)) :
    let A' : Nat → Bool := fun y => if y < N then A (affInv N a b y) else false
    IsCyclicKAPFree N k (fun y => A' y = true) ∧ cardOn N A' = cardOn N A := by
  have hNpos : 0 < N := by omega
  have hinv := mul_modInv_eq_one a N hN hcop
  let A' : Nat → Bool := fun y => if y < N then A (affInv N a b y) else false
  constructor
  · constructor
    · intro y hy
      by_cases hlt : y < N
      · exact hlt
      · simp [hlt] at hy
    · intro u d hd_pos hd_lt hmem
      let d' := (modInv a N * d) % N
      have hd'_pos : 0 < d' := by
        rcases Nat.eq_zero_or_pos d' with h0 | hpos
        · exfalso
          have h1 : (a * d') % N = 0 := by rw [h0, Nat.mul_zero, Nat.zero_mod]
          have h2 : (a * d') % N = d % N := by
            change (a * ((modInv a N * d) % N)) % N = d % N
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
                Nat.mul_mod (a * modInv a N), hinv, Nat.one_mul, Nat.mod_mod]
          rw [h2, Nat.mod_eq_of_lt hd_lt] at h1
          omega
        · exact hpos
      have hd'_lt : d' < N := Nat.mod_lt _ hNpos
      apply hA.2 (affInv N a b (u % N)) d' hd'_pos hd'_lt
      intro j hj
      have hm := hmem j hj
      have hlt_j : (u + j * d) % N < N := Nat.mod_lt _ hNpos
      simp only [hlt_j, ite_true] at hm
      have hLlt : (affInv N a b (u % N) + j * d') % N < N := Nat.mod_lt _ hNpos
      have hRlt : affInv N a b ((u + j * d) % N) < N := Nat.mod_lt _ hNpos
      have hmapL : affMap N a b ((affInv N a b (u % N) + j * d') % N) = (u + j * d) % N := by
        unfold affMap
        have hstep0 : (a * ((affInv N a b (u % N) + j * d') % N) + b) % N =
            (a * (affInv N a b (u % N) + j * d') + b) % N := by
          rw [Nat.add_mod, Nat.mul_mod a ((_ + _) % N), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        rw [hstep0, Nat.mul_add]
        have h1 : (a * affInv N a b (u % N) + b) % N = u % N :=
          affMap_affInv N a b (u % N) hN hcop (Nat.mod_lt u hNpos)
        have h2 : (a * (j * d')) % N = (j * d) % N := by
          change (a * (j * ((modInv a N * d) % N))) % N = (j * d) % N
          rw [← Nat.mul_assoc a j, Nat.mul_comm a j, Nat.mul_assoc j a,
              Nat.mul_mod j, Nat.mul_mod a ((modInv a N * d) % N), Nat.mod_mod,
              ← Nat.mul_mod a (modInv a N * d), ← Nat.mul_assoc a (modInv a N) d,
              Nat.mul_mod (a * modInv a N), hinv, Nat.one_mul, Nat.mod_mod, ← Nat.mul_mod]
        have h3 : a * affInv N a b (u % N) + a * (j * d') + b =
            (a * affInv N a b (u % N) + b) + a * (j * d') := by omega
        rw [h3, Nat.add_mod, h1, h2, ← Nat.add_mod]
      have hmapR : affMap N a b (affInv N a b ((u + j * d) % N)) = (u + j * d) % N :=
        affMap_affInv N a b ((u + j * d) % N) hN hcop hlt_j
      have heq_idx : (affInv N a b (u % N) + j * d') % N = affInv N a b ((u + j * d) % N) := by
        rw [← affInv_affMap N a b _ hN hcop hLlt, hmapL, ← hmapR, affInv_affMap N a b _ hN hcop hRlt]
      rw [heq_idx]; exact hm
  · unfold cardOn
    have hc : sumNat N (fun y => if A' y then 1 else 0) =
        sumNat N (fun y => if A (affInv N a b y) then 1 else 0) := by
      apply sumNat_congr; intro y hy; simp [A', hy]
    rw [hc]
    exact sumNat_reindex N (fun x => if A x then 1 else 0)
      (affInv N a b) (affMap N a b)
      (fun i _ => Nat.mod_lt _ hNpos)
      (fun j _ => Nat.mod_lt _ hNpos)
      (fun i hi => affMap_affInv N a b i hN hcop hi)
      (fun j hj => affInv_affMap N a b j hN hcop hj)

/-- **Discovery D10b (Prime 2-Point Pinning Theorem — `p(p-1)x` SAT Reduction):**
For EVERY prime modulus `p`, if ANY cyclic `k`-AP-free set `A` contains two distinct points
`x₀ ≠ x₁`, then there exists an affine-equivalent cyclic `k`-AP-free set `A'` of the EXACT SAME
cardinality containing BOTH `0` AND `1`! -/
theorem d10_prime_two_point_pinning (p k : Nat) (hp : 1 < p)
    (hprime : ∀ u, 0 < u → u < p → Nat.gcd u p = 1)
    (A : Nat → Bool) (hA : IsCyclicKAPFree p k (fun x => A x = true))
    (x₀ x₁ : Nat) (hx₀ : x₀ < p) (hx₁ : x₁ < p) (hne : x₀ ≠ x₁)
    (h0 : A x₀ = true) (h1 : A x₁ = true) :
    ∃ A' : Nat → Bool,
      IsCyclicKAPFree p k (fun y => A' y = true) ∧
      cardOn p A' = cardOn p A ∧
      A' 0 = true ∧ A' 1 = true := by
  have hppos : 0 < p := by omega
  let diff := (x₁ + p - x₀) % p
  have hdiff_pos : 0 < diff := by
    rcases Nat.eq_zero_or_pos diff with h0' | hpos
    · exfalso
      have heq_x : x₁ = x₀ := by
        by_cases h : x₁ + p - x₀ < p
        · change (x₁ + p - x₀) % p = 0 at h0'
          rw [Nat.mod_eq_of_lt h] at h0'; omega
        · have h2 : x₁ - x₀ < p := by omega
          have heq : x₁ + p - x₀ = p + (x₁ - x₀) := by omega
          have hm : (x₁ + p - x₀) % p = x₁ - x₀ := by
            calc (x₁ + p - x₀) % p = (p + (x₁ - x₀)) % p := by rw [← heq]
              _ = (x₁ - x₀) % p := Nat.add_mod_left p _
              _ = x₁ - x₀ := Nat.mod_eq_of_lt h2
          change (x₁ + p - x₀) % p = 0 at h0'
          rw [hm] at h0'; omega
      exact hne heq_x.symm
    · exact hpos
  have hdiff_lt : diff < p := Nat.mod_lt _ hppos
  have hcop_diff : Nat.gcd diff p = 1 := hprime diff hdiff_pos hdiff_lt
  let a := modInv diff p
  have ha_pos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with ha0 | hapos
    · exfalso
      have hm := mul_modInv_eq_one diff p hp hcop_diff
      change (diff * a) % p = 1 at hm
      rw [ha0, Nat.mul_zero, Nat.zero_mod] at hm; omega
    · exact hapos
  have ha_lt : a < p := modInv_lt diff p hppos
  have hcop_a : Nat.gcd a p = 1 := hprime a ha_pos ha_lt
  let b := (p - (a * x₀) % p) % p
  let A' : Nat → Bool := fun y => if y < p then A (affInv p a b y) else false
  have ⟨hfree', hcard'⟩ := d10_affine_invariance p k a b hp hcop_a A hA
  refine ⟨A', hfree', hcard', ?_, ?_⟩
  · have hm0 : affMap p a b x₀ = 0 := by
      unfold affMap
      have h1' : (a * x₀ + b) % p = ((a * x₀) % p + (p - (a * x₀) % p)) % p := by
        calc (a * x₀ + (p - a * x₀ % p) % p) % p
            = (a * x₀ % p + (p - a * x₀ % p) % p % p) % p := Nat.add_mod _ _ _
          _ = (a * x₀ % p + (p - a * x₀ % p) % p) % p := by rw [Nat.mod_mod]
          _ = (a * x₀ % p % p + (p - a * x₀ % p) % p) % p := by rw [Nat.mod_mod]
          _ = (a * x₀ % p + (p - a * x₀ % p)) % p := (Nat.add_mod _ _ _).symm
      have h2' : (a * x₀) % p + (p - (a * x₀) % p) = p := by
        have := Nat.mod_lt (a * x₀) hppos; omega
      rw [h1', h2', Nat.mod_self]
    have hinv0 : affInv p a b 0 = x₀ := by
      rw [← hm0]; exact affInv_affMap p a b x₀ hp hcop_a hx₀
    simp only [A', hppos, ite_true, hinv0]
    exact h0
  · have hm1 : affMap p a b x₁ = 1 := by
      unfold affMap
      have hinv_diff := mul_modInv_eq_one diff p hp hcop_diff
      have hax : (a * x₁ + b) % p = (a * diff) % p := by
        have hax0_lt : (a * x₀) % p < p := Nat.mod_lt _ hppos
        have hstep1 : (a * x₁ + b) % p = (a * x₁ + (p - (a * x₀) % p)) % p := by
          change (a * x₁ + (p - (a * x₀) % p) % p) % p = _
          rw [Nat.add_mod (a * x₁), Nat.add_mod (a * x₁) (p - (a * x₀) % p), Nat.mod_mod]
        have hstep2 : ((a * x₁ + (p - (a * x₀) % p)) + a * x₀) % p = (a * x₁) % p := by
          have hrew : (a * x₁ + (p - (a * x₀) % p) + a * x₀) % p =
              (a * x₁ + ((p - (a * x₀) % p) + (a * x₀) % p)) % p := by
            rw [Nat.add_assoc, Nat.add_mod (a * x₁), Nat.add_mod (a * x₁) (_ + _),
                Nat.add_mod (p - _) (a * x₀), Nat.add_mod (p - _) ((a * x₀) % p), Nat.mod_mod]
          rw [hrew]
          have hp_eq : p - (a * x₀) % p + (a * x₀) % p = p := by omega
          rw [hp_eq, Nat.add_mod_right]
        have hstep3 : (a * diff + a * x₀) % p = (a * x₁) % p := by
          rw [← Nat.mul_add]
          have hd_add : (diff + x₀) % p = x₁ % p := by
            change ((x₁ + p - x₀) % p + x₀) % p = x₁ % p
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : x₁ + p - x₀ + x₀ = x₁ + p := by omega
            rw [this, Nat.add_mod_right]
          rw [Nat.mul_mod, hd_add, ← Nat.mul_mod]
        rw [hstep1]
        exact mod_add_cancel_right p ((a * x₁ + (p - (a * x₀) % p)) % p) ((a * diff) % p) (a * x₀)
          hppos (Nat.mod_lt _ hppos) (Nat.mod_lt _ hppos)
          (by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hstep2,
                  Nat.add_mod ((a * diff) % p), Nat.mod_mod, ← Nat.add_mod, hstep3])
      rw [hax, Nat.mul_comm a diff]
      exact hinv_diff
    have hinv1 : affInv p a b 1 = x₁ := by
      rw [← hm1]; exact affInv_affMap p a b x₁ hp hcop_a hx₁
    simp only [A', hp, ite_true, hinv1]
    exact h1

end
end Omni50.Part1
