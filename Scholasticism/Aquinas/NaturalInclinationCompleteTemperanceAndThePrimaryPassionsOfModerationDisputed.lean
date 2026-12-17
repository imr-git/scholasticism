import Scholasticism.Aquinas.MoralPassionOrder
import Scholasticism.Aquinas.WhatACommonPreceptCanDetermineAndWhatCounselCommendsDisputed

namespace Aquinas.NaturalInclinationCompleteTemperanceAndThePrimaryPassionsOfModerationDisputed

/-- II-II.141.1, arg. 1. Aristotle supplies both the natural aptitude for virtue and a natural attraction to pleasures. The objection needs restraint of an attractive object to conflict with the relevant inclination of nature. This depends on equating physical attraction and rational fittingness. -/
theorem the_appeal_to_natural_attraction_excludes_temperance_only_if_every_attraction_is_already_proportionate_to_a_rational_agent
    {G : Type}
    (attractive fitting restrainedByTemperance : G → Prop)
    (pleasure : G)
    (allAttraction : ∀ g, attractive g → fitting g)
    (natural : attractive pleasure)
    (opposition : ∀ g, fitting g → ¬ restrainedByTemperance g) :
    ¬ restrainedByTemperance pleasure := opposition pleasure (allAttraction pleasure natural)

/-- II-II.141.1, arg. 2. The objection points to a timid or avaricious person who nonetheless seems temperate. If a proof of connection concerns perfect virtue, the observation defeats identification of outward moderation with that complete state. -/
theorem an_outwardly_moderate_person_lacking_another_virtue_challenges_connection_only_if_outward_moderation_is_perfect_habit
    {P : Type}
    (appearsModerate perfectlyTemperate possessesOtherVirtue : P → Prop)
    (person : P)
    (observation : appearsModerate person)
    (defect : ¬ possessesOtherVirtue person)
    (connection : ∀ p, perfectlyTemperate p → possessesOtherVirtue p) :
    ∃ p, appearsModerate p ∧ ¬ perfectlyTemperate p := ⟨person,observation,fun h => defect (connection person h)⟩

/-- II-II.141.1, arg. 3. The objection presumes that all gifts have been assigned elsewhere. Even a complete enumeration excludes a further correspondence only if the same gift cannot also correspond through another respect. -/
theorem enumerating_the_gifts_already_assigned_to_other_virtues_excludes_a_correspondence_only_if_assignments_are_exclusive
    {G : Type}
    (givenToOther correspondsToTemperance : G → Prop)
    (inventory : ∀ g, givenToOther g)
    (unique : ∀ g, givenToOther g → ¬ correspondsToTemperance g) :
    ¬ (∃ g, correspondsToTemperance g) := fun h => h.elim (fun g tg => unique g (inventory g) tg)

/-- II-II.141.1, s. c.. The contrary cites Augustine. The answer makes the moral reason explicit using Dionysius’s account of the human good. The previous theorem gives the positive consequence of moderation by reason. -/
theorem augustines_classification_of_temperance_is_supported_by_its_direction_to_the_good_of_reason
    {A : Type}
    (rationallyModerated accordsWithReason humanGood : A → Prop)
    (act : A)
    (measure : rationallyModerated act)
    (order : ∀ a, rationallyModerated a → accordsWithReason a)
    (dionysius : ∀ a, accordsWithReason a → humanGood a) :
    humanGood act := Aquinas.TemperanceAndMeasure.temperance_serves_the_human_good_through_rational_moderation rationallyModerated accordsWithReason humanGood act measure order dionysius

/-- II-II.141.1, ad 1. The reply distinguishes the rational human mode of natural inclination from unregulated appetite. If the same fittingness criterion allows one pleasure and rejects the excess in another, temperance can preserve the natural good raised by the objection. -/
theorem restraining_an_immoderate_pleasure_is_consistent_with_pursuing_the_pleasure_that_fits_human_rational_nature
    {G : Type}
    (rationallyFit permitted restrained : G → Prop)
    (fittingPleasure excess : G)
    (proper : rationallyFit fittingPleasure)
    (immoderate : ¬ rationallyFit excess)
    (preserves : ∀ g, rationallyFit g → permitted g)
    (limits : ∀ g, (¬ rationallyFit g) → restrained g) :
    permitted fittingPleasure ∧ restrained excess := ⟨preserves fittingPleasure proper,limits excess immoderate⟩

/-- II-II.141.1, ad 2. Aquinas invokes prudence in order to distinguish perfect virtue from natural or customary moderation. The proof applies the earlier theorem on the connection of perfect habits through prudence: if this agent possessed perfect temperance, the specified other perfect virtue would also be present. -/
theorem deeds_of_natural_or_habituated_moderation_can_fall_short_of_perfect_temperance_where_another_perfect_virtue_is_absent
    {P V : Type}
    (performsModerateDeeds prudent : P → Prop)
    (hasPerfect rightEnd : P → V → Prop)
    (person : P)
    (temperance missingVirtue : V)
    (practice : performsModerateDeeds person)
    (missing : ¬ hasPerfect person missingVirtue)
    (choice : ∀ x v, hasPerfect x v → prudent x)
    (principles : ∀ x, prudent x → ∀ v, rightEnd x v)
    (formation : ∀ x v, prudent x → rightEnd x v → hasPerfect x v) :
    performsModerateDeeds person ∧ ¬ hasPerfect person temperance := ⟨practice,fun h => missing (Aquinas.MoralVirtueConnection.perfect_moral_virtues_are_connected_through_prudence hasPerfect rightEnd prudent person temperance h choice principles formation missingVirtue)⟩

/-- II-II.141.1, ad 3. Aquinas reads the Psalm’s image of bodily restraint through fear of offending God. The prior account distinguishes trust in divine aid from fear of one’s own departure. This permits the same filial fear to accompany hope and, under a further premise, the restraint of excessive pleasure. -/
theorem filial_fear_can_correspond_to_hope_in_its_primary_reference_and_to_temperance_in_restraining_an_attractive_occasional_offense
    {P : Type}
    (trustsAid fearsWithdrawal fearsDefectOfAid restrainsExcess : P → Prop)
    (person : P)
    (hope : trustsAid person)
    (filial : fearsWithdrawal person)
    (ground : ∀ p, trustsAid p → ¬ fearsDefectOfAid p)
    (restraint : ∀ p, fearsWithdrawal p → restrainsExcess p) :
    (∃ p, trustsAid p ∧ fearsWithdrawal p ∧ ¬ fearsDefectOfAid p) ∧ restrainsExcess person := ⟨Aquinas.ReverenceAndPovertyOfSpiritDisputed.trust_in_divine_help_is_compatible_with_fearing_ones_own_withdrawal_from_it trustsAid fearsWithdrawal fearsDefectOfAid person hope filial ground,restraint person filial⟩

/-- II-II.141.2, arg. 1. The objection identifies integrity before God as a general feature in Augustine. Such a feature cannot establish that a virtue has no special matter unless every virtue possessing the feature has the same formal object. -/
theorem augustines_integrity_before_god_can_be_common_to_virtues_without_identifying_their_particular_objects
    {V : Type}
    (preservesIntegrity : V → Prop)
    (object : V → V)
    (temperance justice : V)
    (common : preservesIntegrity temperance ∧ preservesIntegrity justice)
    (universal : ∀ a b, preservesIntegrity a → preservesIntegrity b → object a = object b) :
    object temperance = object justice := universal temperance justice common.1 common.2

/-- II-II.141.2, arg. 2. The objection appeals to a tranquility any virtue may confer. A shared effect cannot by itself make the particular matter of different virtues identical. -/
theorem ambroses_tranquility_of_mind_establishes_shared_benefit_without_identifying_its_most_difficult_source_of_disturbance
    {V M : Type}
    (quietsMind : V → Prop)
    (matter : V → M)
    (temperance other : V)
    (shared : quietsMind temperance ∧ quietsMind other)
    (distinct : matter temperance ≠ matter other) :
    ¬ (∀ v w, quietsMind v → quietsMind w → matter v = matter w) := fun h => distinct (h temperance other shared.1 shared.2)

/-- II-II.141.2, arg. 3. The objection recalls Cicero’s claim that all just acts are becoming. The earlier distinction between a generally measured act and strict temperance applies to a just act that does not concern the strongest attractions. -/
theorem ciceros_attribution_of_becomingness_to_just_deeds_does_not_give_every_becoming_deed_the_strict_matter_of_temperance
    {A : Type}
    (measured strictTemperance concernsStrongestAttractions : A → Prop)
    (justAct : A)
    (order : measured justAct)
    (separate : ¬ concernsStrongestAttractions justAct)
    (strict : ∀ a, strictTemperance a → concernsStrongestAttractions a) :
    ∃ a, measured a ∧ ¬ strictTemperance a := Aquinas.TemperanceAndMeasure.moderation_in_general_outreaches_temperance_in_its_strict_matter measured strictTemperance concernsStrongestAttractions justAct order separate strict

/-- II-II.141.2, s. c.. The contrary cites Ethics 2 and 3. Aquinas explains the naming by the preeminent application of a common term, as when the City means Rome. A broad use can include a case other than the preeminent one. -/
theorem aristotles_special_temperance_can_occupy_a_proper_subclass_of_the_field_of_moderation
    {X : Type}
    (calledCity : X → Prop)
    (Rome another : X)
    (principal : calledCity Rome)
    (otherUse : calledCity another)
    (distinction : another ≠ Rome) :
    calledCity Rome ∧ ¬ (∀ x, calledCity x → x = Rome) := ⟨principal,fun h => distinction (h another otherUse)⟩

/-- II-II.141.2, ad 1. The reply attributes to Augustine a general and an eminent sense of integrity. An attraction that would draw a person away from the rule of reason can supply a particular route for its preservation. -/
theorem the_integrity_protected_by_all_virtues_can_be_threatened_in_a_special_way_by_a_strong_attraction
    {A : Type}
    (restrainsAttraction avertsDeviation preservesIntegrity : A → Prop)
    (act : A)
    (restraint : restrainsAttraction act)
    (temptation : ∀ a, restrainsAttraction a → avertsDeviation a)
    (order : ∀ a, avertsDeviation a → preservesIntegrity a) :
    preservesIntegrity act := order act (temptation act restraint)

/-- II-II.141.2, ad 2. Aquinas associates the strongest disturbances with pleasures bound up with necessities. Restraining such a cause explains the special attribution without denying the common effect of other virtues. -/
theorem a_source_of_particular_unrest_can_give_temperance_an_eminent_role_in_the_tranquility_common_to_many_virtues
    {A : Type}
    (governsStrongDisturbance helpsTranquility : A → Prop)
    (temperateAct otherAct : A)
    (subjectMatter : governsStrongDisturbance temperateAct)
    (prevention : ∀ a, governsStrongDisturbance a → helpsTranquility a)
    (common : helpsTranquility otherAct)
    (difference : ¬ governsStrongDisturbance otherAct) :
    helpsTranquility temperateAct ∧ ¬ (∀ a, helpsTranquility a → governsStrongDisturbance a) := ⟨prevention temperateAct subjectMatter,fun h => difference (h otherAct common)⟩

/-- II-II.141.2, ad 3. Aquinas uses Dionysius on proportion and distinguishes a second reason arising from the kind of disorder temperance removes. He similarly discusses Isidore’s interpretation of honorability. The inference keeps these grounds distinct. -/
theorem proportion_and_the_removal_of_a_source_of_disorder_supply_two_grounds_for_associating_beauty_with_temperance
    {A : Type}
    (proportionate avertsDeformity beautifulByOrder beautifulByRemoval : A → Prop)
    (act : A)
    (first : proportionate act)
    (second : avertsDeformity act)
    (dionysius : ∀ a, proportionate a → beautifulByOrder a)
    (removal : ∀ a, avertsDeformity a → beautifulByRemoval a) :
    beautifulByOrder act ∧ beautifulByRemoval act := ⟨dionysius act first,removal act second⟩

/-- II-II.141.3, arg. 1. The objection reads Cicero’s other disordered motions as all passions. The inclusion of a secondary effect such as sorrow would refute a narrow statement about all relations, while leaving a narrower primary matter possible. -/
theorem ciceros_general_language_about_passions_excludes_a_primary_object_only_if_every_related_passion_is_primary
    {P : Type}
    (related primary : P → Prop)
    (sorrow : P)
    (relation : related sorrow)
    (secondary : ¬ primary sorrow) :
    ¬ (∀ p, related p → primary p) := fun h => secondary (h sorrow relation)

/-- II-II.141.3, arg. 2. The objection compares fear with desire and cites Augustine on forgoing pleasure to escape danger. The inference from greater difficulty to a greater need for the same kind of restraint requires equating the special offices of the virtues. -/
theorem a_more_difficult_fear_need_not_be_the_passion_that_requires_temperances_characteristic_restraint
    {P : Type}
    (harder : P → P → Prop)
    (primarilyRestrained : P → Prop)
    (fear desire : P)
    (comparison : harder fear desire)
    (desireMatter : primarilyRestrained desire)
    (transfer : ∀ p q, harder p q → primarilyRestrained q → primarilyRestrained p) :
    primarilyRestrained fear := transfer fear desire comparison desireMatter

/-- II-II.141.3, arg. 3. Ambrose and Cicero supply general language of moderation in actions. A rule transferring secondary effects into the primary subject is needed to exclude a special office regarding passions. -/
theorem the_moderation_of_external_work_does_not_imply_that_it_is_the_immediate_passion_moderated_by_temperance
    {A : Type}
    (externallyMeasured directlyRegulated : A → Prop)
    (work : A)
    (effect : externallyMeasured work)
    (transfer : ∀ a, externallyMeasured a → directlyRegulated a) :
    directlyRegulated work := transfer work effect

/-- II-II.141.3, s. c.. The contrary cites Isidore. The answer relates the distress of losing a desired pleasure to the virtue’s primary concern. The earlier rule on this secondary matter proves the connection from the loss. -/
theorem isidores_restraint_of_desire_is_principal_even_when_related_sorrow_is_an_indirect_concern
    {A : Type}
    (absenceOfPleasure relatedSorrow concernsIndirectly : A → Prop)
    (deprivation : A)
    (absence : absenceOfPleasure deprivation)
    (passion : ∀ a, absenceOfPleasure a → relatedSorrow a)
    (consequence : ∀ a, relatedSorrow a → concernsIndirectly a) :
    concernsIndirectly deprivation := Aquinas.TemperanceAndMeasure.sorrow_at_absent_pleasure_can_enter_temperance_as_a_secondary_object absenceOfPleasure relatedSorrow concernsIndirectly deprivation absence passion consequence

theorem the_prior_desire_for_a_good_is_distinguished_from_the_later_hope_conditioned_by_it : Aquinas.MoralPassionOrder.stage .desire < Aquinas.MoralPassionOrder.stage .hope :=
  Aquinas.MoralPassionOrder.hope_between_desire_and_joy.1

/-- II-II.141.3, ad 2. The reply distinguishes the direction of the passion from the intensity of the difficulty. Temperance restrains attraction to pleasure. Fortitude sustains what reason requires when aversion to an evil might draw one away. -/
theorem restraining_an_attraction_and_steadfastly_resisting_an_unreasonable_retreat_are_distinct_offices
    {P : Type}
    (excessiveAttraction aversionFromDueGood callsForRestraint callsForFirmness : P → Prop)
    (desire fear : P)
    (impulse : excessiveAttraction desire)
    (retreat : aversionFromDueGood fear)
    (measure : ∀ p, excessiveAttraction p → callsForRestraint p)
    (stability : ∀ p, aversionFromDueGood p → callsForFirmness p) :
    callsForRestraint desire ∧ callsForFirmness fear := ⟨measure desire impulse,stability fear retreat⟩

/-- II-II.141.3, ad 3. Aquinas makes the relation causal. A work arising from an interior passion can owe its measure to the regulation of that passion, so the external act enters as a consequence. -/
theorem a_measured_external_act_can_follow_from_the_measure_applied_to_its_interior_source
    {P A : Type}
    (moderated : P → Prop)
    (proceedsFrom : A → P → Prop)
    (measuredEffect : A → Prop)
    (passion : P)
    (act : A)
    (source : moderated passion)
    (succession : proceedsFrom act passion)
    (order : ∀ a p, proceedsFrom a p → moderated p → measuredEffect a) :
    measuredEffect act := order act passion succession source

end Aquinas.NaturalInclinationCompleteTemperanceAndThePrimaryPassionsOfModerationDisputed
