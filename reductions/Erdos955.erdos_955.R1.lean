import FormalConjectures.ErdosProblems.«955»
import FormalConjecturesForMathlib.Data.Set.Density

/-! Reduction for Erdős 955: from "infinite, density exists, density is zero" to the target. -/

open Nat Filter
open scoped ArithmeticFunction ArithmeticFunction.sigma Topology

namespace OMA.R_Erdos955_erdos_955_R1

/-- The preimage of a zero-density set under the sum-of-proper-divisors function is infinite. -/
def H1 : Prop :=
  ∀ A : Set ℕ, A.HasDensity 0 → { x | Erdos955.s x ∈ A }.Infinite

/-- The preimage of a zero-density set under the sum-of-proper-divisors function has a density. -/
def H2 : Prop :=
  ∀ A : Set ℕ, A.HasDensity 0 → ∃ d : ℝ, { x | Erdos955.s x ∈ A }.HasDensity d

/-- If it has a density, that density is zero. -/
def H3 : Prop :=
  ∀ A : Set ℕ, A.HasDensity 0 → ∀ d : ℝ, { x | Erdos955.s x ∈ A }.HasDensity d → d = 0

theorem main : H1 → H2 → H3 → type_of% @Erdos955.erdos_955 := by
  intro h1 h2 h3 A hA
  obtain ⟨d, hd⟩ := h2 A hA
  have hd0 : d = 0 := h3 A hA d hd
  rw [hd0] at hd
  exact hd

end OMA.R_Erdos955_erdos_955_R1
