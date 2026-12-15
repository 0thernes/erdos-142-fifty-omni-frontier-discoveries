module

public import Solution

/-!
# Adversarial Counterexample & Boundary-Sharpness Suite

Formal machine-checked refutations showing that weakening the key hypotheses or strengthening
the sharp bounds across Parts I–V produces FALSE statements!
-/

namespace AdversarialTests

@[expose] public section

open Omni50 Omni50.Part1 Omni50.Part2 Omni50.Part3 Omni50.Part4 Omni50.Part5

/-- **Adversarial Test 1 (D02 weight positivity is NECESSARY):**
If weight `w 0 = 0`, distinct points `(0, 1)`, `(1, 1)`, `(2, 1)` all lie on the same
anisotropic shell `L = 1` AND form a non-constant 3-AP under mixed-radix encoding! -/
theorem adv_01_d02_zero_weight_fails :
    let w : Nat → Nat := fun i => if i == 0 then 0 else 1
    let B : Nat → Nat := fun _ => 5
    let x : Nat → Nat := fun i => if i == 0 then 0 else 1
    let y : Nat → Nat := fun i => if i == 0 then 1 else 1
    let z : Nat → Nat := fun i => if i == 0 then 2 else 1
    anisoQuad 2 w x = 1 ∧ anisoQuad 2 w y = 1 ∧ anisoQuad 2 w z = 1 ∧
    mixedEncode 2 B x + mixedEncode 2 B z = 2 * mixedEncode 2 B y ∧ x 0 ≠ z 0 := by
  decide

/-- **Adversarial Test 2 (D14 half-window bound `2 * a < M` is SHARP & NECESSARY):**
At `M = 4`, allowing `a = 2` (`2 * 2 = 4`, NOT `< 4`) with 3-AP-free `A = {0, 2}` and `B = {0, 1}`
creates the non-trivial 3-AP `(0, 2, 4)` inside `tensorProdSet 4 A B`! -/
theorem adv_02_d14_half_window_sharp :
    let A : Nat → Prop := fun x => x = 0 ∨ x = 2
    let B : Nat → Prop := fun x => x = 0 ∨ x = 1
    IsKAPFree 3 A ∧ IsKAPFree 3 B ∧ ¬ IsKAPFree 3 (tensorProdSet 4 A B) := by
  have hA : IsKAPFree 3 (fun x => x = 0 ∨ x = 2) := by
    intro a d hd hmem
    have h0 := hmem 0 (by decide); have h1 := hmem 1 (by decide); have h2 := hmem 2 (by decide)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1; omega
  have hB : IsKAPFree 3 (fun x => x = 0 ∨ x = 1) := by
    intro a d hd hmem
    have h0 := hmem 0 (by decide); have h1 := hmem 1 (by decide); have h2 := hmem 2 (by decide)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1; omega
  refine ⟨hA, hB, ?_⟩
  intro hfree
  apply hfree 0 2 (by decide)
  intro j hj
  have hj012 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj012 with rfl | rfl | rfl
  · exact ⟨Or.inl (by decide), Or.inl (by decide)⟩
  · exact ⟨Or.inr (by decide), Or.inl (by decide)⟩
  · exact ⟨Or.inl (by decide), Or.inr (by decide)⟩

/-- **Adversarial Test 3 (D07 `r_4(F_5^2)` cannot be extended by `(0, 3)`):**
Adding `(0, 3)` to the 11-point witness breaks 4-AP-freeness in `F_5^2` (vertical 4-AP `(0,0),(0,1),(0,2),(0,3)`). -/
theorem adv_03_d07_f5_2_extension_fails :
    checkF5_2_4APFree ((0, 3) :: f5_2_wit11) = false := by
  decide

/-- **Adversarial Test 4 (D09 Stanley `S(0, 4)` refutes naive doubling `a(9) = a(8) + a(1)`):**
In `S(0, 4)`, `a(8) + a(1) = 26 + 4 = 30 ≠ 31 = a(9)`! -/
theorem adv_04_d09_stanley_S04_doubling_refuted :
    (stanleyList 4 10)[9]? ≠ some (26 + 4) := by
  decide

/-- **Adversarial Test 5 (D23 converse "3-AP-free → Sidon" is FALSE):**
`sepA4 = {0, 1, 3, 4}` is 3-AP-free yet NOT Sidon (`0 + 4 = 1 + 3`, energy `36 > 28`)! -/
theorem adv_05_d23_3ap_free_not_sidon :
    ¬ IsSidon (fun x => sepA4 x = true) := by
  intro hS
  have h := hS 0 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  omega

/-- **Adversarial Test 6 (D30 sumset floor `3|A| - 3` is SHARP — cannot be strengthened to `3|A| - 2`!):**
`sepA4 = {0, 1, 3, 4}` is 3-AP-free of size 4, yet `sumsetCard 5 sepA4 = 9 < 10 = 3 * 4 - 2`! -/
theorem adv_06_d30_sumset_floor_sharp :
    ¬ (3 * cardOn 5 sepA4 - 2 ≤ sumsetCard 5 sepA4) := by
  decide

/-- **Adversarial Test 7 (D38 Klein-Bottle immunity is STRICTLY STRONGER than 3-AP-freeness!):**
On `[1, 5]` (`N_2 = 5`, `2*N_2 + 2 = 12`), the set `S = {1, 3, 4}` IS 3-AP-free, YET violates
Klein-bottle immunity via `(a, b, c) = (1, 4, 3)` (`1 + 2 * 4 + 3 = 12`, `1 ≠ 3`)! -/
theorem adv_07_d38_non_szekeres_violates_klein_bottle :
    let S : Nat → Prop := fun x => x = 1 ∨ x = 3 ∨ x = 4
    Is3APFree S ∧ ∃ a b c, S a ∧ S b ∧ S c ∧ a + 2 * b + c = 2 * szekeresNm 2 + 2 ∧ a ≠ c := by
  constructor
  · intro a b c ha hb hc hmid; omega
  · exact ⟨1, 4, 3, Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by decide, by decide⟩

/-- **Adversarial Test 8 (D40 Avoider–Enforcer `+1`-monotonicity is FALSE):**
Enforcer wins on `N = 5` yet loses on `N = 6`! -/
theorem adv_08_d40_ae_plus1_monotone_false :
    ¬ (∀ N, aeEnforcerWins N = true → aeEnforcerWins (N + 1) = true) := by
  intro hmono
  have h5 : aeEnforcerWins 5 = true := Solution.D40.2.2.2.2.1
  have h6 : aeEnforcerWins 6 = true := hmono 5 h5
  have h6f : aeEnforcerWins 6 = false := Solution.D40.2.2.2.2.2
  rw [h6] at h6f; cases h6f

/-- **Adversarial Test 9 (D41 even-`k` parity fracture refutes `r_4(7) = 6`):**
For `k = 4` (even), NO 4-AP-free subset of `[0, 7)` has size `≥ 6` (`r_4(7) = 5`, NOT `2*4 - 2 = 6`)! -/
theorem adv_09_d41_even_k4_refutes_size_6 :
    ∀ A : Nat → Bool, IsKAPFree 4 (fun x => x < 7 ∧ A x = true) → ¬ (6 ≤ cardOn 7 A) := by
  intro A hfree hge
  have hle := ((Solution.D41 4 (by decide)).2.2.2 (by decide)).1 A hfree
  change cardOn 7 A ≤ 5 at hle
  omega

/-- **Adversarial Test 10 (D44 `q > 0` is NECESSARY for stride-fiber `k`-AP-freeness):**
At `q = 0`, `A = {0}` is 3-AP-free, yet the `q = 0` constant fiber `i ↦ A (0 + i * 0)` is NOT 3-AP-free! -/
theorem adv_10_d44_zero_stride_fails :
    let A : Nat → Bool := fun x => x == 0
    IsKAPFree 3 (fun x => A x = true) ∧ ¬ IsKAPFree 3 (fun i => A (0 + i * 0) = true) := by
  constructor
  · intro a d hd hmem
    have h0 := hmem 0 (by decide); have h1 := hmem 1 (by decide)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul, beq_iff_eq] at h0 h1; omega
  · intro hfree
    apply hfree 0 1 (by decide)
    intro j _; simp

/-- **Adversarial Test 11 (D45 non-intersective `z^2 + 1` refutes zero-density Sárközy):**
There exists a set `M_3` of exact positive density `1/3` on every `[0, 3*m)` avoiding `x - y = z^2 + 1`! -/
theorem adv_11_d45_non_intersective_counterexample :
    ∃ A : Nat → Bool, (∀ m, cardOn (3 * m) A = m) ∧
      (∀ x y z, A x = true → A y = true → x ≠ y + (z * z + 1)) := by
  refine ⟨fun x => x % 3 == 0, ?_, ?_⟩
  · exact (Solution.D45 2 1 2 (by decide) (by decide) (fun _ => False) (fun _ => False)
      (fun _ h => h.elim) (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim)).2.2
  · intro x y z hx hy
    simp only [beq_iff_eq] at hx hy
    exact (Solution.D45 2 1 2 (by decide) (by decide) (fun _ => False) (fun _ => False)
      (fun _ h => h.elim) (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim)).2.1 x y z hx hy

end
end AdversarialTests
