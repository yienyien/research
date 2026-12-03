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
