/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# The Knuth–Stolarsky conjecture on addition-chain length

H. Altman, [*Internal structure of addition chains: well-ordering*](https://arxiv.org/abs/1409.1627),
Conjecture 1.7 and Theorem 4.4. An addition chain starts at one. Each new entry is the sum
of two earlier entries, which may coincide. A small step leaves the floor of the binary
logarithm unchanged.

E. G. Thurber, [*The Scholz–Brauer problem on addition chains*, p. 229](
https://msp.org/pjm/1973/49-1/pjm-v49-n1-p25-p.pdf).
-/

@[expose] public section

namespace Arxiv.«1409.1627»

/-- If $w$ is the number of ones in the binary expansion of $n$, then every addition chain
ending at $n$ is conjectured to have at least $\lfloor\log_2 n\rfloor+\lceil\log_2 w\rceil$ steps. -/
@[category research open, AMS 11 68]
theorem knuth_stolarsky (n : ℕ) (hn : 0 < n) :
    Nat.log 2 n + Nat.clog 2 n.bitIndices.length ≤ additionChainLength n := by
  sorry

/-- The equivalent small-step formulation bounds the binary weight by $2^{s(n)}$, where
$s(n)$ is the number of small steps in a shortest chain. -/
@[category API, AMS 11 68]
theorem bound_iff_binary_weight_le {n : ℕ} (hn : 0 < n) :
    Nat.log 2 n + Nat.clog 2 n.bitIndices.length ≤ additionChainLength n ↔
      n.bitIndices.length ≤ 2 ^ (additionChainLength n - Nat.log 2 n) := by
  rw [← Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  have := (Nat.log_le_clog 2 n).trans (clog_le_additionChainLength hn)
  omega

/-- The bound holds for at most three small steps, by Gioia et al., Knuth and Thurber
(Altman, Theorem 4.4). -/
@[category research solved, AMS 11 68]
theorem knuth_stolarsky.variants.three_small_steps (n : ℕ) (hn : 0 < n)
    (hs : additionChainLength n - Nat.log 2 n ≤ 3) :
    Nat.log 2 n + Nat.clog 2 n.bitIndices.length ≤ additionChainLength n := by
  sorry

/-- The proposed lower bound is the exact length when $n$ has at most two set bits. -/
@[category research solved, AMS 11 68]
theorem knuth_stolarsky.variants.weight_le_two (n : ℕ) (hn : 0 < n)
    (hw : n.bitIndices.length ≤ 2) :
    additionChainLength n = Nat.log 2 n + Nat.clog 2 n.bitIndices.length := by
  have hu := additionChainLength_le_binary hn
  have hl := (Nat.log_le_clog 2 n).trans (clog_le_additionChainLength hn)
  by_cases h : n.bitIndices.length ≤ 1
  · rw [Nat.clog_of_right_le_one h, Nat.add_zero]
    omega
  · have hpow : 2 ^ Nat.log 2 n < n := by
      apply lt_of_le_of_ne (Nat.pow_log_le_self 2 hn.ne')
      intro heq
      have he := congrArg (fun m : ℕ ↦ m.bitIndices.length) heq
      simp only [Nat.bitIndices_two_pow, List.length_singleton] at he
      omega
    have := lt_additionChainLength_of_two_pow_lt (additionChainSteps_nonempty_of_pos hn) hpow
    rw [Nat.clog_eq_one (by omega) hw]
    omega

/-- A shortest chain has no small steps exactly when its endpoint has one set bit
(Altman, Theorem 4.4(1)). -/
@[category research solved, AMS 11 68]
theorem knuth_stolarsky.variants.no_small_steps {n : ℕ} (hn : 0 < n) :
    additionChainLength n = Nat.log 2 n ↔ n.bitIndices.length = 1 := by
  constructor
  · intro he
    have hd := le_two_pow_additionChainLength (additionChainSteps_nonempty_of_pos hn)
    rw [he] at hd
    have hp := le_antisymm hd (Nat.pow_log_le_self 2 hn.ne')
    simpa using congrArg (fun k : ℕ ↦ k.bitIndices.length) hp
  · intro hw
    simpa [hw] using knuth_stolarsky.variants.weight_le_two n hn (by omega)

/-- A power of two takes exactly one doubling per exponent. -/
@[category API, AMS 11 68]
theorem length_two_pow (a : ℕ) : additionChainLength (2 ^ a) = a := by
  simpa [Nat.log_pow (by decide : 1 < 2)] using
    knuth_stolarsky.variants.weight_le_two (2 ^ a) (by positivity) (by simp)

/-- Two distinct powers of two need one additional step beyond the larger exponent. -/
@[category API, AMS 11 68]
theorem length_add_two_powers {a b : ℕ} (hab : a < b) :
    additionChainLength (2 ^ a + 2 ^ b) = b + 1 := by
  have hbits : (2 ^ a + 2 ^ b).bitIndices = [a, b] := by
    simpa using Nat.bitIndices_sum_map_two_pow (L := [a, b])
      (by simpa [List.sortedLT_iff_pairwise] using hab)
  have hp : (2 : ℕ) ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide) hab
  have hlog : Nat.log 2 (2 ^ a + 2 ^ b) = b :=
    Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_left _ _)
      (by simpa [pow_succ, Nat.mul_two] using Nat.add_lt_add_right hp (2 ^ b))
  rw [knuth_stolarsky.variants.weight_le_two _ (by positivity) (by simp [hbits]), hlog, hbits]
  rfl

end Arxiv.«1409.1627»
