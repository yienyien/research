/-
Copyright (c) 2026 Aurélien Moreau.
Released under the Apache 2.0 license, as described in the file LICENSE-APACHE
at the root of this repository.
SPDX-License-Identifier: Apache-2.0
-/
/-
Théorème de finitude.
-/
import Finitude.Necessity
import Finitude.Sufficiency

namespace Finitude

/-- **Théorème de finitude.** La distance de `R` à `T` est finie si et seulement si chaque squelette
de `R` a un receveur de `T` de même forme. -/
theorem finitude {R T : Ty} (hR : R.WF) (hT : T.WF) : FiniteDist R T ↔ CondC R T :=
  ⟨necessity hR hT, sufficiency hR hT⟩

end Finitude
