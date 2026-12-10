import Mathlib.Order.Setoid.Basic
import Mathlib.Logic.Function.Basic

/-!
# Lossiness (Section 6, "Lossiness"; Equation 6.6)

Sometimes we only look at an attribute of the observations (toxicity, the top token, a
feature). The observation transport `𝘐𝕐` then merges observations that differ. Whatever it
merges, no later comparison can tell apart. Mechanistic claims hold only "modulo the
collapse".

The paper writes the collapse as a quotient map `𝘲 : 𝒴 → 𝒴 / ker(𝘐𝕐)` and the lossy
explanation as `𝔼_lossy = (𝘲 ∘ 𝕄, 𝕏, 𝘲 ∘ 𝕐)`. Footnote 40 admits the notation is loose. We
make it precise for observation *sets*. A set is a discrete category, and functors between
discrete categories are just functions, so we work with functions. This is also the setting
of Section 7, where `𝒳` and `𝒴` are sets (Equation 7.1).

Main declarations:

* `collapse`, `quotientMap`: the kernel `ker(𝘐𝕐)` and the quotient map `𝘲`.
* `lossyMechanism`: the mechanism `𝘲 ∘ 𝕄` of `𝔼_lossy`.
* `transport_eq_factor_comp_quotientMap`: the transport factors through `𝘲`.
* `transport_comp_eq_iff`: two mechanisms look the same through `𝘐𝕐` exactly when they agree
  modulo the collapse.
* `exactProxy_cannot_distinguish`: even an exact proxy cannot recover what `𝘐𝕐` merged.
* `coarser_indistinguishable`: a coarser view identifies more mechanisms (Figure 9).
-/

namespace Wanderings

variable {Input Obs Obs' Obs'' : Type*}

/-- **The kernel of a transport** `ker(𝘐𝕐)` (Equation 6.6): two observations are related when
the transport sends them to the same place. -/
def collapse (transport : Obs → Obs') : Setoid Obs := Setoid.ker transport

/-- **The quotient map** `𝘲 : 𝒴 → 𝒴 / ker(𝘐𝕐)` (Equation 6.6). It merges whatever the lossy
transport merges, and nothing else. -/
def quotientMap (transport : Obs → Obs') : Obs → Quotient (collapse transport) :=
  Quotient.mk _

/-- **The lossy mechanism** `𝘲 ∘ 𝕄` of `𝔼_lossy = (𝘲 ∘ 𝕄, 𝕏, 𝘲 ∘ 𝕐)` (Equation 6.6). -/
def lossyMechanism (transport : Obs → Obs') (mechanism : Input → Obs) :
    Input → Quotient (collapse transport) :=
  quotientMap transport ∘ mechanism

/-- The map from the quotient that recovers the transport. -/
def collapseFactor (transport : Obs → Obs') : Quotient (collapse transport) → Obs' :=
  Quotient.lift transport fun _ _ h => h

/-- The lossy transport factors through the quotient map: `𝘐𝕐 = factor ∘ 𝘲`. -/
theorem transport_eq_factor_comp_quotientMap (transport : Obs → Obs') :
    transport = collapseFactor transport ∘ quotientMap transport := rfl

/-- The factor out of the quotient is injective: the quotient keeps exactly the distinctions
the transport keeps. -/
theorem collapseFactor_injective (transport : Obs → Obs') :
    Function.Injective (collapseFactor transport) := by
  intro a b h
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact Quotient.sound h

/-- **"Faithful modulo `𝘐𝕐^lossy`"** (Section 6, Lossiness). Two mechanisms look the same
through the transport exactly when their lossy versions agree. Anything finer is invisible. -/
theorem transport_comp_eq_iff (transport : Obs → Obs') (m m' : Input → Obs) :
    transport ∘ m = transport ∘ m' ↔ lossyMechanism transport m = lossyMechanism transport m' :=
  by
  constructor
  · intro h
    funext x
    exact Quotient.sound (congrFun h x)
  · intro h
    funext x
    exact Quotient.exact (congrFun h x)

/-- **"Even if our proxy had exact observations, our interpretation could never recover
enough of the target"** (Section 6, Lossiness). Suppose the proxy mechanism is exactly the
transported target, `𝕄_p = 𝘐𝕐 ∘ 𝕄_t`. Then it is just as exact for every other target
mechanism that agrees with `𝕄_t` modulo the collapse. -/
theorem exactProxy_cannot_distinguish (transport : Obs → Obs') (target target' : Input → Obs)
    (proxy : Input → Obs') (exact : proxy = transport ∘ target)
    (sameModCollapse : lossyMechanism transport target = lossyMechanism transport target') :
    proxy = transport ∘ target' :=
  exact.trans ((transport_comp_eq_iff transport target target').2 sameModCollapse)

/-- **Coarser views identify more** (Figure 9: "the coarser a metric `𝘨` is, the less
identifiable our explanations will be"). If the view `g'` factors through `g`, any two
mechanisms that `g` cannot tell apart, `g'` cannot tell apart either. -/
theorem coarser_indistinguishable (g : Obs → Obs') (h : Obs' → Obs'') (m m' : Input → Obs)
    (same : g ∘ m = g ∘ m') : (h ∘ g) ∘ m = (h ∘ g) ∘ m' := by
  rw [Function.comp_assoc, same, ← Function.comp_assoc]

end Wanderings
