module

public import Omni50

/-!
# Palomar Challenge Specification: Fifty Omni-Frontier Discoveries for Erdős Problem #142

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA

Compact, zero-`sorry` specification of all 50 canonical discovery propositions (`D01_Spec`..`D50_Spec`).
Every theorem in `Solution.lean` proves the exact corresponding `Challenge.DXX_Spec` definitionally.
-/

namespace Challenge

@[expose] public section

open Omni50
open Omni50.Part1 Omni50.Part2 Omni50.Part3 Omni50.Part4 Omni50.Part5

-- === PART I: RESEARCH AVENUES (D01–D10) ===

def D01_Spec : Prop :=
  (∀ (N E k D : Nat) (inEdge : Nat → Nat → Bool) (w s : Nat → Nat) (A : Nat → Bool),
    (∀ v, v < N → D ≤ s v + sumNat E (fun e => if inEdge e v then w e else 0)) →
    (∀ e, e < E → edgeHit N A (inEdge e) ≤ k - 1) →
    D * cardOn N A ≤ sumNat N s + (k - 1) * sumNat E w) ∧
  (∀ (M N k rM rRem : Nat), 0 < M →
    (∀ S : Nat → Bool, IsKAPFreeB M k S → cardOn M S ≤ rM) →
    (∀ S : Nat → Bool, IsKAPFreeB (N % M) k S → cardOn (N % M) S ≤ rRem) →
    ∀ A : Nat → Bool, IsKAPFreeB N k A → cardOn N A ≤ (N / M) * rM + rRem)

def D02_Spec : Prop :=
  ∀ (n L : Nat) (w B x y z : Nat → Nat),
    (∀ i, i < n → 0 < w i) →
    (∀ i, i < n → 2 * x i < B i) →
    (∀ i, i < n → 2 * y i < B i) →
    (∀ i, i < n → 2 * z i < B i) →
    anisoQuad n w x = L → anisoQuad n w y = L → anisoQuad n w z = L →
    mixedEncode n B x + mixedEncode n B z = 2 * mixedEncode n B y →
    ∀ i, i < n → x i = z i

def D03_Spec : Prop :=
  (∀ (M k : Nat), 0 < M → ∀ (A B : Nat → Prop),
    IsCyclicKAPFree M k A → IsKAPFree k B → IsKAPFree k (tensorProdSet M A B)) ∧
  (∀ (M N : Nat), 0 < M → ∀ (A B : Nat → Bool),
    cardOn (M * N) (tensorProdB M N A B) = cardOn M A * cardOn N B)

def D04_Spec : Prop :=
  (∀ (K D : Nat) (m a : Nat → Nat),
    sumNat K (fun i => m i * a i) = D * sumNat K m →
    prodNat K (fun i => (a i) ^ (m i)) ≤ D ^ (sumNat K m)) ∧
  (∀ (HX HY HZ HXY HYZ HXZ H_XY_YZ : Int),
    HX + HY + HZ + HXZ ≤ (HX + HZ) + H_XY_YZ →
    H_XY_YZ ≤ HXY + HYZ →
    (2 * HXZ - HX - HZ) ≤ (2 * HXY - HX - HY) + (2 * HYZ - HY - HZ))

def D05_Spec : Prop :=
  (∀ (N d lam : Nat), 0 < N → ∀ (adj : Nat → Nat → Nat) (I : Nat → Bool),
    (∀ x, x < N → sumNat N (fun y => adj x y) = d) →
    (∀ y, y < N → sumNat N (fun x => adj x y) = d) →
    (∀ x y, x < N → y < N → I x = true → I y = true → adj x y = 0) →
    (∀ f : Nat → Int, sumInt N f = 0 →
      0 ≤ sumInt N (fun x => sumInt N (fun y => (adj x y : Int) * f x * f y)) +
          (lam : Int) * sumInt N (fun x => f x * f x)) →
    (d + lam) * cardOn N I ≤ lam * N) ∧
  (∀ (p m M : Nat), 0 < m → m * m * m ≤ p * m + M * (p * m - m * m) → m * m ≤ p + M * (p - m))

def D06_Spec : Prop :=
  ∀ (p k : Nat), 0 < p → 1 ≤ k → ∀ (A B : Nat → Prop),
    ModPowerDiffFree p k A → PowerDiffFree k B → PowerDiffFree k (tensorProdSet (p ^ k) A B)

def D07_Spec : Prop :=
  (∀ (k p n : Nat), 3 ≤ k → 1 ≤ p → n * (p - 1) % 2 = 0 →
    (2 * (k - 2) < k ↔ k = 3) ∧ p ^ n ≤ 2 * countMonomialsLe p n (n * (p - 1) / 2)) ∧
  (f5_2_wit11.length = 11 ∧ checkF5_2_4APFree f5_2_wit11 = true)

def D08_Spec : Prop :=
  (∀ (N : Nat), 0 < N → ∀ (A : Nat → Bool),
    sumNat N (fun y => sumNat N (fun x =>
      if A x && A y && A ((2 * y + N - x % N) % N) then 1 else 0)) =
    sumNat N (fun x => sumNat N (fun d =>
      if A x && A ((x + d) % N) && A ((x + 2 * d) % N) then 1 else 0))) ∧
  (∀ (C T q : Nat), sumNat T (fun j => C * (j + 1) ^ q) ≤ C * T ^ (q + 1))

def D09_Spec : Prop :=
  Is3APFree NoBase3Digit2 ∧
  (∀ m : Nat, ¬ NoBase3Digit2 m →
    ∃ x y : Nat, x < y ∧ y < m ∧ NoBase3Digit2 x ∧ NoBase3Digit2 y ∧ x + m = 2 * y) ∧
  ((stanleyList 4 10)[8]? = some 26 ∧ (stanleyList 4 10)[1]? = some 4 ∧ (stanleyList 4 10)[9]? = some 31)

def D10_Spec : Prop :=
  (∀ (N k a b : Nat), 1 < N → Nat.gcd a N = 1 → ∀ (A : Nat → Bool),
    IsCyclicKAPFree N k (fun x => A x = true) →
    let A' : Nat → Bool := fun y => if y < N then A (affInv N a b y) else false
    IsCyclicKAPFree N k (fun y => A' y = true) ∧ cardOn N A' = cardOn N A) ∧
  (∀ (p k : Nat), 1 < p → (∀ u, 0 < u → u < p → Nat.gcd u p = 1) →
    ∀ (A : Nat → Bool), IsCyclicKAPFree p k (fun x => A x = true) →
    ∀ x₀ x₁, x₀ < p → x₁ < p → x₀ ≠ x₁ → A x₀ = true → A x₁ = true →
    ∃ A' : Nat → Bool, IsCyclicKAPFree p k (fun y => A' y = true) ∧
      cardOn p A' = cardOn p A ∧ A' 0 = true ∧ A' 1 = true)

-- === PART II: CROSS-DOMAIN FRAMEWORKS (D11–D20) ===

def D11_Spec : Prop :=
  (∀ (p v a u j : Nat), 1 < p →
    let d := p ^ v * u
    (a + j * d) % (p ^ v) = a % (p ^ v) ∧
    ((a + j * d) / (p ^ v)) % p = (a / (p ^ v) + j * (u % p)) % p) ∧
  (∀ (p k : Nat), 1 < p → ∀ (A : Nat → Prop), IsCyclicKAPFree p k A →
    IsKAPFree k (fun x => ∀ v : Nat, A ((x / p ^ v) % p)))

def D12_Spec : Prop :=
  (∀ (q : Nat) (inc : Nat → Nat → Bool),
    (∀ v, v < (q + 1) * (q * q + 1) →
      sumNat ((q + 1) * (q * q + 1)) (fun l => if inc v l then 1 else 0) = q + 1) →
    ∀ (O S : Nat → Bool),
    (∀ l, l < (q + 1) * (q * q + 1) →
      sumNat ((q + 1) * (q * q + 1)) (fun v => if O v && inc v l then 1 else 0) ≤ 1) →
    (∀ l, l < (q + 1) * (q * q + 1) →
      sumNat ((q + 1) * (q * q + 1)) (fun v => if S v && inc v l then 1 else 0) ≤ q) →
    cardOn ((q + 1) * (q * q + 1)) O ≤ q * q + 1 ∧
    cardOn ((q + 1) * (q * q + 1)) S ≤ q * (q * q + 1)) ∧
  (doilyIsotropicTriples.length = 15 ∧ doilyOvoid5.length = 5 ∧ doilyLineFree10.length = 10 ∧
   (doilyIsotropicTriples.all fun (u, v, w) =>
     ((if doilyOvoid5.contains u then 1 else 0) + (if doilyOvoid5.contains v then 1 else 0) +
      (if doilyOvoid5.contains w then 1 else 0)) == 1) = true ∧
   (doilyIsotropicTriples.all fun (u, v, w) =>
     ((if doilyLineFree10.contains u then 1 else 0) + (if doilyLineFree10.contains v then 1 else 0) +
      (if doilyLineFree10.contains w then 1 else 0)) == 2) = true)

def D13_Spec : Prop :=
  ∀ (p x y z : Nat), 0 < p → ∀ (st : CatState), st.cat < p →
    let res := catalytic3APProgram p x y z st
    let δ := (x + z + 2 * (p - y % p)) % p
    res.cat = st.cat ∧ res.out = (st.out + (1 + p - modPow δ (p - 1) p % p) % p) % p

def D14_Spec : Prop :=
  ∀ (M k : Nat), 0 < M → 3 ≤ k → ∀ (A B : Nat → Prop),
    (∀ a, A a → 2 * a < M) → IsKAPFree k A → IsKAPFree k B → IsKAPFree k (tensorProdSet M A B)

def D15_Spec : Prop :=
  (∀ (N W w0 : Nat) (w : Nat → Nat → Int) (A : Nat → Bool),
    (∀ x, x < N → A x = true → w x x ≤ (w0 : Int)) →
    (∀ x y, x < N → y < N → x ≠ y → A x = true → A y = true → w x y ≤ 0) →
    ((W : Int) * ((cardOn N A : Int) * (cardOn N A : Int)) ≤
      (N : Int) * sumInt N (fun x => sumInt N (fun y => if A x && A y then w x y else 0))) →
    W * cardOn N A ≤ N * w0) ∧
  (∀ (N E S k B : Nat) (A : Nat → Bool) (inEdge : Nat → Nat → Bool) (lam c : Nat → Nat)
    (v : Nat → Nat → Int) (t : Nat → Int),
    (∀ e, e < E → edgeHit N A (inEdge e) ≤ k - 1) →
    ((B : Int) - (cardOn N A : Int) =
      sumInt S (fun α => (c α : Int) *
        ((sumInt N (fun i => v α i * (if A i then 1 else 0)) - t α) *
         (sumInt N (fun i => v α i * (if A i then 1 else 0)) - t α))) +
      sumInt E (fun e => (lam e : Int) * (((k - 1 : Nat) : Int) - (edgeHit N A (inEdge e) : Int)))) →
    cardOn N A ≤ B)

def D16_Spec : Prop :=
  ∀ (N Q : Nat), 0 < Q → ∀ (A R : Nat → Bool),
    (∀ x, x < N → A x = true → R (x % Q) = true) → 0 < cardOn Q R →
    ∃ r : Nat, r < Q ∧ R r = true ∧ cardOn N A ≤ cardOn Q R * fiberCard N Q r A

def D17_Spec : Prop :=
  ∀ (n : Nat) (w x : Nat → Nat), (∀ i, i < n → 0 < w i) →
    let W := prodNat n w
    W * (sumNat n x) ^ 2 ≤ sumNat n (fun i => W / w i) * sumNat n (fun i => w i * (x i * x i))

def D18_Spec : Prop :=
  (∀ (p : Nat), 0 < p → ∀ (f : Nat → Int),
    ((∃ c : Int, ∀ i, i < p → f i = c) ↔ (∀ i, i + 1 < p → f (i + 1) = f i)) ∧
    ((∀ i, i + 1 < p → f (i + 1) = f i) → sumInt p f = 0 → ∀ i, i < p → f i = 0)) ∧
  (∀ (p : Nat), 0 < p → ∀ (A : Nat → Bool),
    (∀ a1 b1 a2 b2 : Nat, a1 < p → b1 < p → a2 < p → b2 < p →
      A a1 = true → A b1 = true → A a2 = true → A b2 = true →
      a1 ≠ b1 → a2 ≠ b2 → (a1 + p - b1) % p = (a2 + p - b2) % p → a1 = a2 ∧ b1 = b2) →
    cardOn p A * (cardOn p A - 1) ≤ p - 1)

def D19_Spec : Prop :=
  (∀ (M : Nat) (G : List (Nat → Nat)) (P : Nat → Bool),
    (∀ g, g ∈ G → ∀ x, x < M → g x < M) →
    (∀ g, g ∈ G → ∀ x, x < M → P x = true → P (g x) = true) →
    ((∃ x, x < M ∧ P x = true) ↔ (∃ x, x < M ∧ IsCanonical G x ∧ P x = true))) ∧
  (∀ (N k : Nat) (A : Nat → Bool), IsKAPFreeB N k A →
    let Ar : Nat → Bool := fun x => if x < N then A (N - 1 - x) else false
    IsKAPFreeB N k Ar ∧ cardOn N Ar = cardOn N A)

def D20_Spec : Prop :=
  (∀ (N r : Nat) (ks rs : Nat → Nat),
    (∀ i, i < r → ∀ A : Nat → Bool, IsKAPFreeB N (ks i) A → cardOn N A ≤ rs i) →
    sumNat r rs < N → ∀ (col : Nat → Nat), (∀ x, x < N → col x < r) →
    ¬ (∀ i, i < r → IsKAPFreeB N (ks i) (fun x => decide (x < N) && decide (col x = i)))) ∧
  (hasMono3APMask 8 0b11001100 = false ∧ allMasksFrom 9 0 (hasMono3APMask 9) = true)

-- === PART III: ALGEBRAIC, GEOMETRIC, TOPOLOGICAL & SPECTRAL (D21–D30) ===

def D21_Spec : Prop :=
  ∀ (m : Nat), 0 < m → ∀ (L : Nat → Nat → Int),
    (∀ j, j < m → ∀ x y z, x + z = 2 * y → L j x + L j z = 2 * L j y) →
    ∀ (C : Int) (x y z : Nat), x + z = 2 * y →
    maxInt m (fun j => L j x) = C → maxInt m (fun j => L j y) = C → maxInt m (fun j => L j z) = C →
    (∀ j, j < m → L j y = C → L j x = C ∧ L j z = C) ∧
    (∃ j, j < m ∧ L j x = C ∧ L j y = C ∧ L j z = C)

def D22_Spec : Prop :=
  ∀ (M : Nat), 0 < M → ∀ (p1 p2 p3 : Nat × Nat),
    p1.1 < M → p1.2 < M → p2.1 < M → p2.2 < M → p3.1 < M → p3.2 < M →
    gridEmbed M p1.1 p1.2 + gridEmbed M p3.1 p3.2 = 2 * gridEmbed M p2.1 p2.2 →
    gridEmbed M p1.1 p1.2 < (2 * M - 1) * M ∧
    (p1.1 + p3.1 = 2 * p2.1 ∧ p1.2 + p3.2 = 2 * p2.2) ∧ Collinear2D p1 p2 p3

def D23_Spec : Prop :=
  (∀ (A : Nat → Prop), IsSidon A → Is3APFree A) ∧
  (∀ (N : Nat) (A : Nat → Bool), (cardOn N A) ^ 4 ≤ sumsetCard N A * additiveEnergy N A) ∧
  (cardOn 5 sepA4 = 4 ∧ sumsetCard 5 sepA4 = 9 ∧ additiveEnergy 5 sepA4 = 36 ∧
    (0 + 4 = 1 + 3 ∧ sepA4 0 = true ∧ sepA4 1 = true ∧ sepA4 3 = true ∧ sepA4 4 = true))

def D24_Spec : Prop :=
  (∀ x y z : Nat, x + z = 2 * y → x * z = y * y → x = z) ∧
  (∀ (q : Nat), 3 ≤ q → ∀ (C : Nat → Prop),
    (∀ c, C c → 1 ≤ c ∧ 2 * c < q) → Is3APFree C → Is3APFree (purePowerHybrid q C))

def D25_Spec : Prop :=
  (∀ (L a b c : Nat), 0 < L → 0 < a → 0 < b → 0 < c → a ∣ L → b ∣ L → c ∣ L →
    (2 * a * c = b * (a + c) ↔ L / a + L / c = 2 * (L / b)) ∧
    (a + c = 2 * b → 2 * a * c = b * (a + c) → a = c)) ∧
  (∀ (D j r : Nat) (A : Nat → Bool),
    sumNat (2 ^ j) (fun i => if A (2 ^ j + i) then 1 else 0) ≤ r →
    sumNat (2 ^ j) (fun i => if A (2 ^ j + i) then D / (2 ^ j + i) else 0) ≤ r * (D / 2 ^ j))

def D26_Spec : Prop :=
  (∀ (k : Nat) (A B : Nat → Prop), (∀ x, B x → A x) → IsKAPFree k A → IsKAPFree k B) ∧
  (reducedEulerSum 5 5 0 = -1 ∧ reducedEulerSum 6 6 0 = 0 ∧
   reducedEulerSum 7 7 0 = 1 ∧ reducedEulerSum 8 8 0 = -2)

def D27_Spec : Prop :=
  (∀ (N : Nat) (A : Nat → Prop), Is3APFree A → IsCornerFree (cornersLift N A)) ∧
  (∀ (N : Nat) (A : Nat → Bool),
    sumNat N (fun t => sumNat (2 * N) (fun x => if t ≤ x && decide (x - t < N) && A (x - t) then 1 else 0)) =
    N * cardOn N A) ∧
  (∀ (N : Nat), 0 < N → N % 2 = 1 → ∀ (A : Nat → Prop), IsCyclicKAPFree N 3 A →
    ∀ x y z a1 a2 a3, A a1 → A a2 → A a3 →
    y % N = (x + a1) % N → z % N = (y + a2) % N → z % N = (x + 2 * a3) % N → a1 = a3 ∧ a2 = a3)

def D28_Spec : Prop :=
  (∀ (N q ω : Nat), 1 < q →
    (∀ t : Nat, sumNat N (fun r => modPow ω (r * t) q) % q = if t % N = 0 then N % q else 0) →
    ∀ (f : Nat → Nat),
      sumNat N (fun r =>
        (sumNat N (fun x => f x * modPow ω (r * x) q) *
         sumNat N (fun z => f z * modPow ω (r * z) q)) *
         sumNat N (fun y => f y * modPow ω (r * (2 * (N - y % N))) q)) % q =
      (N * sumNat N (fun x => sumNat N (fun z => sumNat N (fun y =>
        if (x + z + 2 * (N - y % N)) % N = 0 then f x * f z * f y else 0)))) % q) ∧
  (modPow 4 5 11 = 1 ∧
    ((List.range 5).all fun t =>
      sumNat 5 (fun r => modPow 4 (r * t) 11) % 11 == (if t % 5 == 0 then 5 else 0)) = true)

def D29_Spec : Prop :=
  (∀ (N : Nat), 0 < N → ∀ (f : Nat → Int),
    gowersU2Int N f =
    sumInt N (fun h1 => (sumInt N (fun x => f x * f ((x + h1) % N))) *
                        (sumInt N (fun x => f x * f ((x + h1) % N)))) ∧
    0 ≤ gowersU2Int N f) ∧
  (∀ (N M : Nat), 1 < N → Nat.gcd 2 N = 1 → ∀ (f0 f1 f2 : Nat → Int),
    (∀ x, x < N → f1 x * f1 x ≤ (M : Int) * (M : Int)) →
    (∀ x, x < N → f2 x * f2 x ≤ (M : Int) * (M : Int)) →
    let S := sumInt N (fun x => sumInt N (fun d => f0 x * f1 ((x + d) % N) * f2 ((x + 2 * d) % N)))
    (S * S) * (S * S) ≤ ((N : Int) ^ 5) * ((M : Int) ^ 8) * gowersU2Int N f0)

def D30_Spec : Prop :=
  (∀ (N : Nat) (A B C : Nat → Bool),
    cardOn N B * cardOn (2 * N) (diffSetB N A C) ≤
    cardOn (2 * N) (diffSetB N A B) * cardOn (2 * N) (diffSetB N B C)) ∧
  (∀ (N : Nat) (A : Nat → Bool),
    Is3APFree (fun x => x < N ∧ A x = true) → 2 ≤ cardOn N A → 3 * cardOn N A - 3 ≤ sumsetCard N A)

-- === PART IV: INFORMATION, DYNAMICS, QUANTUM & GAMES (D31–D40) ===

def D31_Spec : Prop :=
  (∀ (N k : Nat) (A : Nat → Bool), sumNat N (shiftedInterCard N k A) = cyclicKAPCount N k A) ∧
  (∀ (p M B k : Nat), 1 < p → (∀ r, 0 < r → r < p → Nat.gcd r p = 1) →
    M ≤ p → B ≤ M → 2 ≤ k →
    (∀ S : Nat → Bool, IsKAPFree k (fun i => i < M ∧ S i = true) → cardOn M S ≤ B) →
    ∀ (A : Nat → Bool),
      (p - 1) * M * cardOn p A ≤
      (p - 1) * p * B + (M - B) * numIntervalKAPs M k * nonTrivCyclicKAPCount p k A)

def D32_Spec : Prop :=
  (∀ (L : Nat) (C : Int) (w : Nat → Int) (s : Nat → Nat) (φ : Nat → Int),
    s L = s 0 → (∀ i, i < L → w i ≤ C + φ (s (i + 1)) - φ (s i)) → sumInt L w ≤ (L : Int) * C) ∧
  (∀ (k D : Nat), 3 ≤ k → 1 ≤ D →
    (∀ B : Nat → Prop, IsKAPFree k (fun x => x < (k - 1) * D + 1 ∧ B x) →
      IsDFlowFree k D (periodicDFlowTile k D B)) ∧
    (∀ (m r : Nat) (A : Nat → Bool), IsDFlowFree k D (fun x => A x = true) →
      (∀ S : Nat → Bool, IsKAPFree k (fun x => x < (k - 1) * D + 1 ∧ S x = true) →
        cardOn ((k - 1) * D + 1) S ≤ r) →
      cardOn (m * ((k - 1) * D + 1)) A ≤ m * r))

def D33_Spec : Prop :=
  ∀ (M N K a b : Nat) (rowComp colComp : Nat → Nat),
    (∀ c, c < K → sumNat M (fun x => if rowComp x == c then 1 else 0) = a) →
    (∀ c, c < K → sumNat N (fun y => if colComp y == c then 1 else 0) = b) →
    let E : Nat → Nat → Bool := fun x y => (rowComp x == colComp y) && decide (rowComp x < K)
    bipEdgeCount M N E = K * (a * b) ∧ bipRectCount M N E = K * ((a * b) * (a * b)) ∧
    K * bipRectCount M N E = bipEdgeCount M N E * bipEdgeCount M N E

def D34_Spec : Prop :=
  ∀ (N : Int), 0 ≤ N →
    (∀ (col : Int → Nat),
      (∀ a b c : Int, 0 ≤ a → a ≤ 4 * N → 0 ≤ b → b ≤ 4 * N → 0 ≤ c → c ≤ 4 * N →
        col a = col b → col b = col c → a + c = 2 * b → a = b) →
      ∀ x y z : Int, 0 ≤ x → x ≤ N → 0 ≤ y → y ≤ N → 0 ≤ z → z ≤ N →
        let s1 := x + 2 * y + N; let s2 := 2 * N + y - z; let s3 := 3 * N - x - 2 * z
        (col s1 = col s2 ∧ col s2 = col s3) ↔ x + y + z = N) ∧
    (∀ (Cyl1 Cyl2 Cyl3 : Int → Int → Prop),
      (∀ x y z : Int, Cyl1 y z → Cyl2 x z → Cyl3 x y → x + y + z = N) →
      ∀ x y d : Int, d ≠ 0 →
        (∃ z1, Cyl1 y z1 ∧ Cyl2 x z1 ∧ Cyl3 x y) →
        (∃ z2, Cyl1 y z2 ∧ Cyl2 (x + d) z2 ∧ Cyl3 (x + d) y) →
        (∃ z3, Cyl1 (y + d) z3 ∧ Cyl2 x z3 ∧ Cyl3 x (y + d)) → False)

def D35_Spec : Prop :=
  (∀ (N C R : Nat) (col : Nat → Nat),
    (∀ x, x < N → col x < C) → (∀ c, c < C → cardOn N (fun x => col x == c) ≤ R) → N ≤ C * R) ∧
  (∀ (N : Nat), 0 < N → ∀ (A : Nat → Bool) (t : Nat),
    ∃ shifts : List Nat, shifts.length = t ∧
      N ^ t * cardOn N (uncoveredAfterShifts N A shifts) ≤ N * (N - cardOn N A) ^ t)

def D36_Spec : Prop :=
  ∀ (k s : Nat), 3 ≤ k → 1 ≤ s → s ≤ k - 2 →
    ∀ (a b : Nat → Nat) (B : Nat → Nat → Prop),
      (∀ j, a j ≤ b j ∧ b j < a (j + 1)) →
      (∀ j, (k - s) * b j < (k - s - 1) * a (j + 1)) →
      (∀ j, b (j + 1) + s * b j < (s + 1) * a (j + 1)) →
      (∀ j, IsKAPFree k (fun x => a j ≤ x ∧ x ≤ b j ∧ B j x)) →
      IsKAPFree k (fun x => ∃ j, a j ≤ x ∧ x ≤ b j ∧ B j x)

def D37_Spec : Prop :=
  (∀ (f : Nat → Nat) (n m : Nat),
    f (2 * n) * f (2 ^ m * n) * prodNat m (fun j => f (2 ^ j * n) * f (4 * (2 ^ j * n))) =
    f n * f (2 ^ (m + 1) * n) * prodNat m (fun j => f (2 ^ (j + 1) * n) * f (2 ^ (j + 1) * n))) ∧
  (∀ (f : Nat → Nat) (n m : Nat),
    (∀ j, j < m → f (2 ^ j * n) * f (4 * (2 ^ j * n)) ≤ f (2 ^ (j + 1) * n) * f (2 ^ (j + 1) * n)) →
    (∀ j, j < m → 0 < f (2 ^ (j + 1) * n)) →
    f n * f (2 ^ (m + 1) * n) ≤ f (2 * n) * f (2 ^ m * n))

def D38_Spec : Prop :=
  ∀ m : Nat,
    (∀ x, inSzekeresTm m x → 1 ≤ x ∧ x ≤ szekeresNm m) ∧
    Is3APFree (inSzekeresTm m) ∧
    (∀ a b c, inSzekeresTm m a → inSzekeresTm m b → inSzekeresTm m c →
      a + 2 * b + c = 2 * szekeresNm m + 2 → a = c)

def D39_Spec : Prop :=
  (∀ (N m : Nat),
    (∀ A : Nat → Prop, Is3APFree (fun x => x < N ∧ A x) →
      Is3APFree (fun x => x < N ∧ A (N - 1 - x))) ∧
    (∀ A : Nat → Prop, Is3APFree A → A m → ∀ x, x < m → A x → A (2 * m - x) → False)) ∧
  (sg3APValue 1 = 1 ∧ sg3APValue 2 = 0 ∧ sg3APValue 3 = 0 ∧
   sg3APValue 4 = 1 ∧ sg3APValue 5 = 1 ∧ sg3APValue 6 = 0 ∧ sg3APValue 7 = 0)

def D40_Spec : Prop :=
  (∀ (N : Nat) (H H' : List (List Nat)), (∀ W, W ∈ H → W ∈ H') →
    ∀ steps turn M B, MakerWins N H steps turn M B → MakerWins N H' steps turn M B) ∧
  (∀ (N : Nat) (H : List (List Nat)), (∀ W ∈ H, ∀ x ∈ W, x < N) →
    AvoiderWins N H N true [] [] → AvoiderWins (N + 2) H (N + 2) true [] []) ∧
  (aeEnforcerWins 3 = false ∧ aeEnforcerWins 4 = false ∧
   aeEnforcerWins 5 = true ∧ aeEnforcerWins 6 = false)

-- === PART V: COMPLEXITY, PROBABILISTIC, CONVEX & UNIFICATION (D41–D50) ===

def D41_Spec : Prop :=
  ∀ (k : Nat), 3 ≤ k →
    (∀ N, N < k → IsKAPFree k (fun x => x < N)) ∧
    (∀ N, k ≤ N → N ≤ 2 * k - 2 →
      (∀ A : Nat → Bool, IsKAPFree k (fun x => x < N ∧ A x = true) → cardOn N A ≤ N - 1) ∧
      (IsKAPFree k (fun x => x < N ∧ x ≠ k - 1) ∧ cardOn N (fun x => decide (x ≠ k - 1)) = N - 1)) ∧
    (k % 2 = 1 →
      (∀ A : Nat → Bool, IsKAPFree k (fun x => x < 2 * k - 1 ∧ A x = true) → cardOn (2 * k - 1) A ≤ 2 * k - 2) ∧
      (IsKAPFree k (fun x => x < 2 * k - 1 ∧ x ≠ k - 1) ∧ cardOn (2 * k - 1) (fun x => decide (x ≠ k - 1)) = 2 * k - 2)) ∧
    (k % 2 = 0 →
      (∀ A : Nat → Bool, IsKAPFree k (fun x => x < 2 * k - 1 ∧ A x = true) → cardOn (2 * k - 1) A ≤ 2 * k - 3) ∧
      (IsKAPFree k (fun x => x < 2 * k - 1 ∧ x ≠ 0 ∧ x ≠ k - 1) ∧
       cardOn (2 * k - 1) (fun x => decide (x ≠ 0) && decide (x ≠ k - 1)) = 2 * k - 3))

def D42_Spec : Prop :=
  ∀ (k m r : Nat), 1 ≤ k →
    (∀ B, cardOn (m * k + r + 1) (fun t => decide (t ≤ B)) ≤ m * k + r + 1) ∧
    sumNat (2 ^ (m * k + r)) (fun mask => if noFullKBlock k m mask then 1 else 0) = (2 ^ k - 1) ^ m * 2 ^ r

def D43_Spec : Prop :=
  ((list3APCount [0, 1, 2, 3, 5, 6, 7, 9] = 9 ∧ list3APCount [0, 1, 2, 3, 5, 6, 7, 8] = 8 ∧
    count3APFreeSubsetsOf [0, 1, 2, 3, 5, 6, 7, 9] 8 0 = 125 ∧
    count3APFreeSubsetsOf [0, 1, 2, 3, 5, 6, 7, 8] 8 0 = 124 ∧
    8 ^ 5 < 2 * 7 ^ 5 ∧ 2 * 7 ^ 6 < 8 ^ 6) ∧ (∀ d, 1 ≤ d → 124 ^ d < 125 ^ d)) ∧
  (∀ (a b n e deg : Nat), 5 * b < a → a < 6 * b → 0 < b → 1 ≤ n → deg ≤ e →
    (a : Int) * ((n - 1 : Nat) : Int) - (b : Int) * ((e - deg : Nat) : Int) ≤
    (a : Int) * (n : Int) - (b : Int) * (e : Int) → deg ≤ 5)

def D44_Spec : Prop :=
  ∀ (q M k : Nat), 0 < q → ∀ (A : Nat → Bool),
    (cardOn (q * M) A = sumNat q (fun r => cardOn M (fun i => A (r + i * q)))) ∧
    (IsKAPFree k (fun x => A x = true) → ∀ r, IsKAPFree k (fun i => A (r + i * q) = true)) ∧
    (∀ (S : List Nat) (E : List (List Nat)), S.Nodup → (∀ e ∈ E, e ≠ []) →
      (∀ x, x ∈ alterDelete S E → x ∈ S) ∧
      (∀ e ∈ E, ¬ (∀ x ∈ e, x ∈ alterDelete S E)) ∧
      S.length ≤ (alterDelete S E).length + E.length)

def D45_Spec : Prop :=
  ∀ (p c d : Nat), 1 < p → 2 ≤ d → ∀ (A0 A1 : Nat → Prop),
    (∀ u, A0 u → u < p) →
    (∀ u1 u2 z, A0 u1 → A0 u2 → z % p ≠ 0 → u1 % p ≠ (u2 + c * z ^ d) % p) →
    (∀ v1 v2 z, A1 v1 → A1 v2 → 0 < z → v1 ≠ v2 + c * z ^ d) →
    (∀ x y z, (∃ u1 v1, A0 u1 ∧ A1 v1 ∧ x = u1 + p ^ d * v1) →
              (∃ u2 v2, A0 u2 ∧ A1 v2 ∧ y = u2 + p ^ d * v2) → 0 < z → x ≠ y + c * z ^ d) ∧
    ((∀ x y z : Nat, x % 3 = 0 → y % 3 = 0 → x ≠ y + (z * z + 1)) ∧
     (∀ m : Nat, cardOn (3 * m) (fun x => x % 3 == 0) = m))

def D46_Spec : Prop :=
  (∀ (m : Nat) (x y z : Int), 1 ≤ m → x + z = 2 * y →
    2 * y ^ (2 * m) + 2 * (z - y) ^ (2 * m) ≤ x ^ (2 * m) + z ^ (2 * m) ∧
    (x ^ (2 * m) + z ^ (2 * m) = 2 * y ^ (2 * m) → x = z)) ∧
  (∀ (n d m : Nat), 1 ≤ n → 3 ≤ d → 2 ≤ m → n * (d - 1) ^ 2 + 1 < n * (d - 1) ^ (2 * m) + 1)

def D47_Spec : Prop :=
  ∀ (N : Nat) (A : Nat → Bool), Is3APFree (fun x => x < N ∧ A x = true) →
    (∀ m, m < N → A m = true → pairSumColl N A (2 * m) = 0) ∧
    (∀ s, 2 * pairSumColl N A s ≤ cardOn N A) ∧
    (2 * sumNat (2 * N) (pairSumColl N A) = cardOn N A * (cardOn N A - 1))

def D48_Spec : Prop :=
  ∀ (p : Nat), 3 ≤ p → (∀ a, 0 < a → a < p → Nat.gcd a p = 1) →
    (∀ x y z a b, x < p → y < p → z < p → x ≠ y → 0 < a → a < p →
      crossRatioMod p ((a * x + b) % p) ((a * y + b) % p) ((a * z + b) % p) = crossRatioMod p x y z) ∧
    (∀ x y z, x < p → y < p → z < p → x ≠ y → x ≠ z → y ≠ z →
      crossRatioMod p x y z ≠ 0 ∧ crossRatioMod p x y z ≠ 1 ∧
      ((x + z) % p = (2 * y) % p ↔ crossRatioMod p x y z = 2)) ∧
    (∀ x y z x' y' z', x < p → y < p → z < p → x' < p → y' < p → z' < p →
      x ≠ y → x' ≠ y' → crossRatioMod p x y z = crossRatioMod p x' y' z' →
      ∃ a b, 0 < a ∧ a < p ∧ b < p ∧
        (a * x + b) % p = x' ∧ (a * y + b) % p = y' ∧ (a * z + b) % p = z')

def D49_Spec : Prop :=
  (∀ (N : Nat) (A : Nat → Bool), 1 ≤ N → IsSidonB2 (fun x => x < N ∧ A x = true) →
    cardOn N A * (cardOn N A + 1) ≤ 4 * N - 2) ∧
  (∀ (k : Nat) (A : Nat → Prop), 3 ≤ k → IsSidonB2 A → IsKAPFree k A)

def D50_Spec : Prop :=
  (∀ (M k : Nat), 0 < M → 3 ≤ k → ∀ (A B : Nat → Prop),
    (∀ a, A a → 2 * a < M) → IsKAPFree k A → IsKAPFree k B → IsKAPFree k (tensorProdSet M A B)) ∧
  (∀ (n d m : Nat), 1 ≤ n → 3 ≤ d → 2 ≤ m → n * (d - 1) ^ 2 + 1 < n * (d - 1) ^ (2 * m) + 1) ∧
  (∀ (N : Nat), 0 < N → ∀ f : Nat → Int, 0 ≤ gowersU2Int N f) ∧
  (f5_2_wit11.length = 11 ∧ checkF5_2_4APFree f5_2_wit11 = true) ∧
  (doilyIsotropicTriples.length = 15 ∧ doilyOvoid5.length = 5 ∧ doilyLineFree10.length = 10) ∧
  (∀ (N : Nat) (A B C : Nat → Bool),
    cardOn N B * cardOn (2 * N) (diffSetB N A C) ≤
    cardOn (2 * N) (diffSetB N A B) * cardOn (2 * N) (diffSetB N B C)) ∧
  (∀ (N : Nat) (A : Nat → Bool),
    Is3APFree (fun x => x < N ∧ A x = true) → 2 ≤ cardOn N A → 3 * cardOn N A - 3 ≤ sumsetCard N A) ∧
  (reducedEulerSum 5 5 0 = -1 ∧ reducedEulerSum 7 7 0 = 1) ∧
  (∀ m a b c, inSzekeresTm m a → inSzekeresTm m b → inSzekeresTm m c →
    a + 2 * b + c = 2 * szekeresNm m + 2 → a = c) ∧
  (hasMono3APMask 8 0b11001100 = false ∧ allMasksFrom 9 0 (hasMono3APMask 9) = true) ∧
  (aeEnforcerWins 5 = true ∧ aeEnforcerWins 6 = false) ∧
  (∀ (k : Nat) (A : Nat → Prop), 3 ≤ k → IsSidonB2 A → IsKAPFree k A)

end
end Challenge
