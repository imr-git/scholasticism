import Scholasticism.Aquinas.SubjectsOfFaithDisputed
import Scholasticism.Aquinas.FaithCause

namespace Aquinas.CausesOfFaithDisputed

/-- II-II.6.1, arg. 1. The objection reads Augustine’s account of science generating and nourishing faith as identifying a wholly acquired habit. -/
theorem assigning_every_effect_of_teaching_to_acquisition_would_exclude_infusion
    {H : Type}
    (generatedThroughInstruction whollyAcquired infused : H → Prop)
    (faith : H)
    (augustine : generatedThroughInstruction faith)
    (acquisitionRule : ∀ h, generatedThroughInstruction h → whollyAcquired h)
    (exclusiveCauses : ∀ h, whollyAcquired h → ¬ infused h) :
    ¬ infused faith := exclusiveCauses faith (acquisitionRule faith augustine)

/-- II-II.6.1, arg. 2. The objection cites the household of the official in John 4 together with Romans 10 on hearing and infers acquisition from the sensible occasion. -/
theorem outward_hearing_and_seeing_can_describe_the_circumstances_in_which_belief_arises
    {P : Type}
    (hearsPreaching seesSign persuadedOutwardly : P → Prop)
    (witness : P)
    (wordHeard : hearsPreaching witness)
    (signSeen : seesSign witness)
    (externalRole : ∀ p, hearsPreaching p → seesSign p → persuadedOutwardly p) :
    persuadedOutwardly witness := externalRole witness wordHeard signSeen

/-- II-II.6.1, arg. 3. The objection infers from Augustine’s attribution of faith to the will that the believer can acquire it unaided. -/
theorem the_voluntariness_of_belief_entails_unaided_acquisition_only_under_a_further_rule
    {A : Type}
    (underWill unaidedAcquisition : A → Prop)
    (belief : A)
    (augustine : underWill belief)
    (proposedSufficiency : ∀ a, underWill a → unaidedAcquisition a) :
    unaidedAcquisition belief := proposedSufficiency belief augustine

/-- II-II.6.1, s. c.. The authority construes faith in the salvation attributed to grace in Ephesians 2 as a gift and excludes the recipient as its sole source. -/
theorem ephesians_names_divine_gift_as_the_source_of_faith
    {H : Type}
    (giftOfGod whollyFromSelf : H → Prop)
    (faith : H)
    (paulineGift : giftOfGod faith)
    (sourceRule : ∀ h, giftOfGod h → ¬ whollyFromSelf h) :
    giftOfGod faith ∧ ¬ whollyFromSelf faith := ⟨paulineGift, sourceRule faith paulineGift⟩

/-- II-II.6.1, ad 1. The reply grants an external role to science and locates the principal cause of the act in the interior motion to assent. -/
theorem the_knowledge_that_supports_exterior_persuasion_is_distinct_from_what_interiorly_moves_assent
    {C : Type}
    (persuadesExternally movesInternally principalCause : C → Prop)
    (instruction : C)
    (teaching : persuadesExternally instruction)
    (scope : ¬ movesInternally instruction)
    (principal : ∀ c, principalCause c → movesInternally c) :
    ∃ c, persuadesExternally c ∧ ¬ principalCause c := ⟨instruction, teaching, fun h => scope (principal instruction h)⟩

/-- II-II.6.1, ad 2. Aquinas refers back to the difference between offering testimony or a sign and bringing about interior assent. The preceding argument supplies the result when two witnesses react differently. -/
theorem two_reactions_to_one_public_sign_distinguish_external_proposal_from_its_reception
    {P S : Type}
    (seesSign : P → S)
    (assents : P → Prop)
    (witness other : P)
    (sameSign : seesSign witness = seesSign other)
    (responses : assents witness ∧ ¬ assents other) :
    ¬ (∀ x y, seesSign x = seesSign y → (assents x ↔ assents y)) := Aquinas.FaithCause.common_proclamation_is_insufficient_to_explain_different_assents seesSign assents witness other sameSign responses

/-- II-II.6.1, ad 3. Aquinas distinguishes willing from giving the will the power to reach an end above nature. -/
theorem a_voluntary_supernatural_act_may_still_require_divine_preparation
    {A : Type}
    (voluntary exceedsNaturalPower requiresGrace : A → Prop)
    (belief : A)
    (willed : voluntary belief)
    (endOfAct : exceedsNaturalPower belief)
    (elevation : ∀ a, exceedsNaturalPower a → requiresGrace a) :
    ∃ a, voluntary a ∧ requiresGrace a := ⟨belief, willed, elevation belief endOfAct⟩

/-- II-II.6.2, arg. 1. The objection invokes Deuteronomy 32 on divine works and applies an undifferentiated standard of perfection to the habit. -/
theorem treating_the_perfection_of_every_divine_work_as_unqualified_would_exclude_unformed_faith
    {H : Type}
    (divineWork completelyPerfect : H → Prop)
    (unformed : H)
    (worksRule : ∀ h, divineWork h → completelyPerfect h)
    (defect : ¬ completelyPerfect unformed) :
    ¬ divineWork unformed := fun h => defect (worksRule unformed h)

/-- II-II.6.2, arg. 2. The objection analogizes faith lacking its due form to a morally deformed act and invokes divine freedom from causation of sinful deformity. -/
theorem identifying_lack_of_charity_with_the_specific_deformity_of_sin_would_exclude_divine_origin
    {H : Type}
    (lacksCharity morallyDeformed divinelyGiven : H → Prop)
    (habit : H)
    (absence : lacksCharity habit)
    (analogy : ∀ h, lacksCharity h → morallyDeformed h)
    (causalRule : ∀ h, morallyDeformed h → ¬ divinelyGiven h) :
    ¬ divinelyGiven habit := causalRule habit (analogy habit absence)

/-- II-II.6.2, arg. 3. The objection reads the whole-person healing of John 7 as a universal rule and transfers it from unbelief to every other fault. -/
theorem an_assumption_that_each_healing_is_total_would_make_every_gift_of_faith_formed
    {P : Type}
    (givenFaith healedFromUnbelief healedCompletely formed : P → Prop)
    (recipient : P)
    (gift : givenFaith recipient)
    (effect : ∀ p, givenFaith p → healedFromUnbelief p)
    (extensionToWhole : ∀ p, healedFromUnbelief p → healedCompletely p)
    (charity : ∀ p, healedCompletely p → formed p) :
    formed recipient := charity recipient (extensionToWhole recipient (effect recipient gift))

/-- II-II.6.2, s. c.. The gloss on First Corinthians 13 treats faith without charity as a gift of God, providing a witness for the disputed combination. -/
theorem the_gloss_identifies_a_divine_gift_without_charity_as_unformed_faith
    {H : Type}
    (faith gift hasCharity : H → Prop)
    (habit : H)
    (gloss : faith habit ∧ gift habit)
    (unformed : ¬ hasCharity habit) :
    ∃ h, faith h ∧ gift h ∧ ¬ hasCharity h := ⟨habit, gloss.1, gloss.2, unformed⟩

/-- II-II.6.2, ad 1. The reply distinguishes fulfilling the account of faith itself from fulfilling the complete account of virtue. -/
theorem perfection_sufficient_for_a_habit_of_faith_can_fall_short_of_complete_virtue
    {H : Type}
    (meetsFaithDefinition fullyVirtuous : H → Prop)
    (unformed : H)
    (sufficientForHabit : meetsFaithDefinition unformed)
    (imperfection : ¬ fullyVirtuous unformed) :
    ¬ (∀ h, meetsFaithDefinition h → fullyVirtuous h) := fun h => imperfection (h unformed sufficientForHabit)

/-- II-II.6.2, ad 2. Aquinas distinguishes absence of charity from an intrinsically disordered object or circumstances, allowing an act good in its kind without charity. -/
theorem a_good_act_lacking_charitys_formation_need_not_be_morally_deformed_in_its_kind
    {A : Type}
    (goodInKind formedByCharity intrinsicallyDeformed : A → Prop)
    (work : A)
    (objectOfAct : goodInKind work)
    (charityAbsent : ¬ formedByCharity work)
    (moralKind : ∀ a, goodInKind a → ¬ intrinsicallyDeformed a) :
    ∃ a, ¬ formedByCharity a ∧ ¬ intrinsicallyDeformed a := ⟨work, charityAbsent, moralKind work objectOfAct⟩

/-- II-II.6.2, ad 3. The reply distinguishes cessation of a given act of unbelief from full remission and compares the gift without charity to prophecy. -/
theorem ceasing_one_wrong_does_not_entail_the_cessation_of_every_other_wrong
    {F : Type}
    (formerlyCommitted stillCommitted : F → Prop)
    (unbelief otherFault : F)
    (oldUnbelief : formerlyCommitted unbelief)
    (cessation : ¬ stillCommitted unbelief)
    (other : stillCommitted otherFault) :
    (∃ f, formerlyCommitted f ∧ ¬ stillCommitted f) ∧ ¬ (∀ f, ¬ stillCommitted f) := ⟨⟨unbelief, oldUnbelief, cessation⟩, fun h => h otherFault other⟩

end Aquinas.CausesOfFaithDisputed
