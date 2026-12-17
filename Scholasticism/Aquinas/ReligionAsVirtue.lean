import Scholasticism.Aquinas.JusticeAndAnnexedVirtues

namespace Aquinas.ReligionAsVirtue

/-- II-II.81.1, co.. Aquinas brings rereading divine worship, choosing God again, and binding oneself to God to a common direction toward a first principle and ultimate end. -/
theorem several_accounts_of_religions_name_refer_to_a_common_end
    {A G : Type}
    (referredTo : A → G → Prop)
    (recollection renewedChoice bond : A)
    (god : G)
    (reconsideration : referredTo recollection god)
    (choosing : referredTo renewedChoice god)
    (attachment : referredTo bond god) :
    ∃ g, referredTo recollection g ∧ referredTo renewedChoice g ∧ referredTo bond g := ⟨god, reconsideration, choosing, attachment⟩

/-- II-II.81.2, co.. Aquinas concludes that the work of religion is good by appeal to the goodness of due order. -/
theorem rendering_honor_due_to_god_orders_the_agent_to_its_recipient
    {A : Type}
    (offersDueHonor rightlyOrdered goodAct : A → Prop)
    (worship : A)
    (debt : offersDueHonor worship)
    (order : ∀ a, offersDueHonor a → rightlyOrdered a)
    (good : ∀ a, rightlyOrdered a → goodAct a) :
    goodAct worship := good worship (order worship debt)

/-- II-II.81.3, co.. Reference to the first principle gives one formal reason for acts acknowledging divine creation and government. -/
theorem creation_and_governance_share_one_formal_ground_of_reverence
    {A R K : Type}
    (formalReason : A → R)
    (kindOfWorship : A → K)
    (forCreation forGovernance : A)
    (onePrinciple : formalReason forCreation = formalReason forGovernance)
    (specification : ∀ a b, formalReason a = formalReason b → kindOfWorship a = kindOfWorship b) :
    kindOfWorship forCreation = kindOfWorship forGovernance := specification forCreation forGovernance onePrinciple

/-- II-II.81.4, co.. The honor offered under divine excellence differs in its formal reason from the honor paid to a human office. -/
theorem the_distinctive_excellence_of_god_specifies_a_distinct_honor
    {H R : Type}
    (excellenceHonored : H → R)
    (worship civilHonor : H)
    (grounds : excellenceHonored worship ≠ excellenceHonored civilHonor) :
    worship ≠ civilHonor := fun h => grounds (congrArg excellenceHonored h)

/-- II-II.81.5, co.. Aquinas distinguishes the acts and offerings around which religion operates from God as their end, differentiating this moral virtue from the theological virtues. -/
theorem the_immediate_object_of_worship_and_the_one_honored_are_distinct_roles
    {V : Type}
    (reachesGodAsEnd directlyHasGodAsObject : V → Prop)
    (religion : V)
    (divineHonor : reachesGodAsEnd religion)
    (objectOfCult : ¬ directlyHasGodAsObject religion) :
    ¬ (∀ v, reachesGodAsEnd v → directlyHasGodAsObject v) := fun h => objectOfCult (h religion divineHonor)

/-- II-II.81.6, co.. Aquinas compares moral virtues by the proximity of their proper acts to the ultimate end. -/
theorem the_immediate_order_to_divine_honor_explains_religions_rank_among_moral_virtues
    {V : Type}
    (immediatelyHonors indirectlyServes : V → Prop)
    (higherInOrder : V → V → Prop)
    (worship other : V)
    (direct : immediatelyHonors worship)
    (indirect : indirectlyServes other)
    (comparison : ∀ v w, immediatelyHonors v → indirectlyServes w → higherInOrder v w) :
    higherInOrder worship other := comparison worship other direct indirect

/-- II-II.81.7, co.. The embodied worshipper can be moved by a sensible sign to the inward act that Aquinas treats as principal. -/
theorem an_outward_sign_can_dispose_the_person_to_inward_reverence
    {S P : Type}
    (perceived evokesAttention : P → S → Prop)
    (inwardReverence : P → Prop)
    (worshipper : P)
    (sign : S)
    (sense : perceived worshipper sign)
    (recollection : ∀ p s, perceived p s → evokesAttention p s)
    (disposition : ∀ p s, evokesAttention p s → inwardReverence p) :
    inwardReverence worshipper := disposition worshipper sign (recollection worshipper sign sense)

/-- II-II.81.8, co.. The account of sanctity extends the orientation of religion to works whose immediate description belongs to another virtue. -/
theorem sanctity_can_refer_works_of_other_virtues_to_divine_service
    {A : Type}
    (hasOtherVirtuousObject referredToGod explicitlyCultic : A → Prop)
    (work : A)
    (otherVirtue : hasOtherVirtuousObject work)
    (dedication : referredToGod work)
    (immediate : ¬ explicitlyCultic work) :
    ∃ a, hasOtherVirtuousObject a ∧ referredToGod a ∧ ¬ explicitlyCultic a := ⟨work, otherVirtue, dedication, immediate⟩

end Aquinas.ReligionAsVirtue
