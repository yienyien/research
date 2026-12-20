/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Finiteness theorem.
-/
import Finitude.Necessity
import Finitude.Sufficiency

namespace Finitude

/-- **Finiteness theorem.** The distance from `R` to `T` is finite if and only if every skeleton
of `R` has a receiver of `T` of the same shape. -/
theorem finitude {R T : Ty} (hR : R.WF) (hT : T.WF) : FiniteDist R T ↔ CondC R T :=
  ⟨necessity hR hT, sufficiency hR hT⟩

end Finitude
