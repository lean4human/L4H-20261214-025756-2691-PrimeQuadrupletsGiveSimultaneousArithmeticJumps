import Target
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring

private theorem distinct_prime_coprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : p.Coprime q :=
  hp.coprime_iff_not_dvd.mpr (fun divides => hne ((Nat.dvd_prime_two_le hq hp.two_le).mp divides))

private theorem divisor_sum_prime {p : ℕ} (hp : p.Prime) : a056777Sigma p = p + 1 := by
  rw [a056777Sigma, hp.divisors, Finset.sum_pair (Ne.symm hp.ne_one), Nat.add_comm]

private theorem divisor_sum_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    a056777Sigma (p * q) = (p + 1) * (q + 1) := by
  unfold a056777Sigma
  rw [Nat.Coprime.sum_divisors_mul (distinct_prime_coprime hp hq hne)]
  exact congrArg₂ (· * ·) (divisor_sum_prime hp) (divisor_sum_prime hq)

theorem wishpool_solution : wishpool_target_prop := by
  intro p quad
  obtain ⟨hp, h2, h6, h8⟩ := quad
  have hp2 := hp.two_le
  have product_shift : p * (p + 8) + 12 = (p + 2) * (p + 6) := by ring
  have c1 := distinct_prime_coprime hp h8 (by omega)
  have c2 := distinct_prime_coprime h2 h6 (by omega)
  have pn : 1 < p * (p + 8) := by
    have h := Nat.mul_le_mul hp2 (show 1 ≤ p + 8 by omega)
    omega
  refine ⟨pn, Nat.not_prime_mul hp.ne_one (by omega), ?_, ?_⟩
  · rw [product_shift, Nat.totient_mul c2, Nat.totient_mul c1,
      Nat.totient_prime h2, Nat.totient_prime h6, Nat.totient_prime hp, Nat.totient_prime h8]
    let a := p - 1
    have h0 : p - 1 = a := rfl
    have hA : p + 2 - 1 = a + 2 := by omega
    have hB : p + 6 - 1 = a + 6 := by omega
    have hC : p + 8 - 1 = a + 8 := by omega
    rw [h0, hA, hB, hC]
    ring
  · rw [product_shift, divisor_sum_product h2 h6 (by omega),
      divisor_sum_product hp h8 (by omega)]
    ring
