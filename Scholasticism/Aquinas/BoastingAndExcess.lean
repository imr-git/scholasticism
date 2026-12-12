import Scholasticism.Aquinas.PretenseAndHypocrisy

namespace Aquinas.BoastingAndExcess

/-- II-II.112.1, co. A numerical illustration distinguishes exceeding public estimation from asserting an excellence above what the speaker possesses. -/
theorem a_claim_above_reputation_can_still_be_accurate :
    ∃ reputation claim actual : Nat, reputation < claim ∧ claim = actual ∧ ¬ actual < claim :=
  ⟨1, 2, 2, by decide, rfl, by decide⟩

/-- II-II.112.2, co.. The gravity of a boast can arise either from a content contrary to divine glory or from harm intended to another. -/
theorem the_object_or_desired_gain_can_make_a_boast_grave
    {A : Type}
    (denigratesGod intendsGraveHarm contraryToCharity : A → Prop)
    (boast : A)
    (caseSplit : denigratesGod boast ∨ intendsGraveHarm boast)
    (divine : ∀ a, denigratesGod a → contraryToCharity a)
    (neighbor : ∀ a, intendsGraveHarm a → contraryToCharity a) :
    contraryToCharity boast := caseSplit.elim (divine boast) (neighbor boast)

end Aquinas.BoastingAndExcess
