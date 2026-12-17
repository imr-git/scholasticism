import Scholasticism.Aquinas.HopeDespair

namespace Aquinas.HopePresumption

/-- II-II.21.1, co.. A good possible only with assistance can still lie outside what that assistance has promised under the assumed conditions. -/
theorem relying_on_aid_does_not_entail_warrant_for_any_requested_outcome
    {G : Type}
    (claimed promisedUnderConditions : G → Prop)
    (pardonWithoutRepentance : G)
    (claim : claimed pardonWithoutRepentance)
    (orderOfPardon : ¬ promisedUnderConditions pardonWithoutRepentance) :
    ¬ (∀ g, claimed g → promisedUnderConditions g) := fun h => orderOfPardon (h pardonWithoutRepentance claim)

/-- II-II.21.2, co.. Aquinas judges presumptuous expectation by the condition omitted from its estimate of divine mercy. -/
theorem pardon_with_repentance_does_not_warrant_pardon_without_it
    {A : Type}
    (receivesPardon repents expectsPardon : A → Prop)
    (person : A)
    (claim : expectsPardon person)
    (refusesReturn : ¬ repents person)
    (orderOfMercy : ∀ x, receivesPardon x → repents x) :
    expectsPardon person ∧ ¬ receivesPardon person := ⟨claim, fun h => refusesReturn (orderOfMercy person h)⟩

/-- II-II.21.3, co.. Their common reference to divine aid makes the likeness intelligible, while right ordering distinguishes genuine hope. -/
theorem hope_and_presumption_can_share_an_object_while_differing_in_order
    {V G : Type}
    (restsOn : V → G)
    (ordered : V → Prop)
    (hope presumption : V)
    (commonHelp : restsOn hope = restsOn presumption)
    (measure : ordered hope)
    (excess : ¬ ordered presumption) :
    restsOn hope = restsOn presumption ∧ hope ≠ presumption := ⟨commonHelp, fun h => excess (h ▸ measure)⟩

/-- II-II.21.4, co.. Aquinas traces display-seeking confidence in one’s own resources and the proud claim to exceptional divine treatment to different immediate motives. -/
theorem overestimating_ones_own_power_differs_from_claiming_exceptional_treatment
    {M G : Type}
    (motive : M → G)
    (display privilege : G)
    (selfReliance exceptionalClaim : M)
    (vainglory : motive selfReliance = display)
    (pride : motive exceptionalClaim = privilege)
    (motives : display ≠ privilege) :
    selfReliance ≠ exceptionalClaim := fun h => motives (vainglory.symm.trans ((congrArg motive h).trans pride))

end Aquinas.HopePresumption
