import Mathlib

def wishpool_target_prop : Prop :=
  let represented (a b n : ℤ) : Prop :=
    ∃ x y : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ x.natAbs.Coprime y.natAbs ∧ a * x + b * y = n
  let g (a b : ℤ) : EReal := by
    classical
    let missing : Set ℤ := {n | ¬ represented a b n}
    exact
      if h : ∃ m : ℤ, IsGreatest missing m then (((h.choose : ℤ) : ℝ) : EReal)
      else ⊤
  ∀ a b : ℤ, 2 ≤ a → 2 ≤ b → a.natAbs.Coprime b.natAbs →
    (((4 * (a * b - a - b) : ℤ) : ℝ) : EReal) ≤ g a b
