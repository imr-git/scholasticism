import Scholasticism.Aquinas.ReligiousProfession

namespace Aquinas.WorksOfTheReligious

/-- II-II.187.1, co.. Aquinas distinguishes a person’s religious state from order, jurisdiction or a commission authorizing a public ministry. -/
theorem profession_leaves_the_question_of_jurisdiction_to_a_further_authorization
    {P : Type}
    (professed commissioned authorized : P → Prop)
    (minister : P)
    (profession : professed minister)
    (commission : commissioned minister)
    (delegation : ∀ p, commissioned p → authorized p) :
    ∃ p, professed p ∧ authorized p := ⟨minister, profession, delegation minister commission⟩

/-- II-II.187.2, co.. Aquinas gives a charitable necessity as a ground of acting on another’s behalf while distinguishing business undertaken for personal gain. -/
theorem temporal_business_can_be_undertaken_for_a_neighbors_necessary_good
    {A : Type}
    (necessaryForNeighbor servesCharity privateProfit : A → Prop)
    (undertaking : A)
    (need : necessaryForNeighbor undertaking)
    (endOfWork : ∀ a, necessaryForNeighbor a → servesCharity a)
    (motive : ¬ privateProfit undertaking) :
    ∃ a, servesCharity a ∧ ¬ privateProfit a := ⟨undertaking, endOfWork undertaking need, motive⟩

/-- II-II.187.3, co.. Aquinas’s argument from subsistence has a condition shared by religious and secular people when manual work is the sole available means. -/
theorem the_necessity_of_manual_labor_can_turn_on_the_absence_of_other_support
    {P : Type}
    (lacksOtherSupport mustSecureFood obligedToWork : P → Prop)
    (religious layperson : P)
    (firstNeed : lacksOtherSupport religious ∧ mustSecureFood religious)
    (secondNeed : lacksOtherSupport layperson ∧ mustSecureFood layperson)
    (means : ∀ p, lacksOtherSupport p → mustSecureFood p → obligedToWork p) :
    obligedToWork religious ∧ obligedToWork layperson := ⟨means religious firstNeed.1 firstNeed.2, means layperson secondNeed.1 secondNeed.2⟩

/-- II-II.187.4, co.. Aquinas’s first ground for living on alms is the right received from the donor’s liberality. -/
theorem a_gift_for_support_may_be_used_according_to_the_donors_grant
    {G : Type}
    (donatedForSupport grantedToCommunity mayUseForSupport : G → Prop)
    (alms : G)
    (gift : donatedForSupport alms)
    (title : ∀ g, donatedForSupport g → grantedToCommunity g)
    (use : ∀ g, grantedToCommunity g → mayUseForSupport g) :
    mayUseForSupport alms := use alms (title alms gift)

/-- II-II.187.5, co.. Aquinas distinguishes the social abasement of begging from purposes such as supporting someone in need or making study possible. -/
theorem the_humiliation_of_asking_does_not_exclude_a_lawful_purpose
    {A : Type}
    (humbleExterior supportsNecessaryStudy permissible : A → Prop)
    (request : A)
    (appearance : humbleExterior request)
    (endOfRequest : supportsNecessaryStudy request)
    (allowedGround : ∀ a, supportsNecessaryStudy a → permissible a) :
    ∃ a, humbleExterior a ∧ permissible a := ⟨request, appearance, allowedGround request endOfRequest⟩

/-- II-II.187.6, co.. Aquinas contrasts plain dress chosen for humility with the same kind of exterior chosen through avarice or neglect. -/
theorem the_same_poor_clothing_can_express_different_moral_dispositions
    {A : Type}
    (plainDress humbleMotive miserlyMotive : A → Prop)
    (first second : A)
    (humble : plainDress first ∧ humbleMotive first)
    (miserly : plainDress second ∧ miserlyMotive second)
    (distinctMotive : ∀ a, miserlyMotive a → ¬ humbleMotive a) :
    (∃ a, plainDress a ∧ humbleMotive a) ∧ ¬ (∀ a, plainDress a → humbleMotive a) := ⟨⟨first, humble⟩, fun h => distinctMotive second miserly.2 (h second miserly.1)⟩

end Aquinas.WorksOfTheReligious
