import Scholasticism.Aquinas.DistributingTheGiftAndSharingInOnesOffering

namespace Aquinas.MinisterialFaultAndTheDifferentEfficaciesOfPrayer

/-- III.82.5, arg. 1. The objection quotes Jerome on Zephaniah and the priestly prohibition on blemish. It transfers a normative impediment to inability. -/
theorem jeromes_rebuke_of_a_stained_priest_reaches_inability_only_if_disqualification_from_approaching_removes_consecrating_power
    {P : Type}
    (priest : P)
    (stained forbidden unable : P → Prop)
    (fault : stained priest)
    (norm : ∀ p, stained p → forbidden p)
    (transfer : ∀ p, forbidden p → unable p) :
    unable priest := transfer _ (norm _ fault)

/-- III.82.5, ad 1. Aquinas reads Jerome as describing a priest’s duty. The distinction between worthy exercise and a real sacrifice answers the inference to invalidity. -/
theorem a_priest_can_lack_the_worthiness_to_approach_and_still_accomplish_the_sacrament_if_he_does_approach
    {P : Type}
    (priest : P)
    (ordained sinful mayApproach effects : P → Prop)
    (standing : ordained priest)
    (fault : sinful priest)
    (discipline : ∀ p, sinful p → ¬ mayApproach p)
    (power : ∀ p, ordained p → effects p) :
    (effects priest ∧ ¬ mayApproach priest) ∧ ¬ (∀ p, effects p → mayApproach p) := by
  have yes := power _ standing
  have no := discipline _ fault
  exact ⟨⟨yes,no⟩,fun h => no (h _ yes)⟩

/-- III.82.5, arg. 2. Damascene attributes the change to the Spirit. The objection reads Gelasius’s rhetorical question as denying the Spirit’s coming whenever the priest is sinful. -/
theorem the_argument_from_damascene_and_gelasius_requires_taking_the_unworthiness_of_the_ministers_petition_to_exclude_the_spirits_action
    {P : Type}
    (priest : P)
    (sinful spiritActs effects : P → Prop)
    (status : sinful priest)
    (reading : ∀ p, sinful p → ¬ spiritActs p)
    (damascene : ∀ p, effects p → spiritActs p) :
    ¬ effects priest := fun h => reading _ status (damascene _ h)

/-- III.82.5, ad 2. Aquinas takes the preceding demand for clean conscience as evidence of Gelasius’s intention. Merit of the personal petition and the agency ascribed to Christ are independent grounds. -/
theorem excluding_the_priests_merit_as_ground_of_the_spirits_action_leaves_open_the_power_of_the_one_he_represents
    {P : Type}
    (priest : P)
    (personalMerit bearsCommission effect : P → Prop)
    (unworthy : ¬ personalMerit priest)
    (mandate : bearsCommission priest)
    (principal : ∀ p, bearsCommission p → effect p) :
    effect priest ∧ ¬ (∀ p, effect p → personalMerit p) := by
  have yes := principal _ mandate
  exact ⟨yes,fun h => unworthy (h _ yes)⟩

/-- III.82.5, arg. 3. The objection connects the curse with Dionysius’s description of the unworthy priest’s speech. Lombard IV.13 likewise distinguishes the reading strong enough to conclude invalidity. -/
theorem an_unrestricted_reading_of_malachis_curse_denies_efficacy_of_the_blessing_despite_the_ministers_utterance
    {B : Type}
    (blessing : B)
    (threatened uttered effective : B → Prop)
    (speech : uttered blessing)
    (included : threatened blessing)
    (reading : ∀ b, threatened b → ¬ effective b) :
    ¬ effective blessing ∧ ¬ (∀ b, uttered b → effective b) := Lombard.the_strong_reading_of_malachis_curse_excludes_the_efficacy_of_the_blessing_under_dispute blessing threatened uttered effective speech included reading

/-- III.82.5, ad 3. Aquinas emphasizes the possessive your in Malachi. One act can incur blame for the minister’s intention while remaining holy in its reference to the principal agent. -/
theorem a_blessing_considered_as_the_ministers_act_and_as_christs_instrument_admits_two_distinct_evaluations
    {A : Type}
    (blessing : A)
    (ministerWillsBad christWorks blameworthy efficacious : A → Prop)
    (intention : ministerWillsBad blessing)
    (office : christWorks blessing)
    (personal : ∀ a, ministerWillsBad a → blameworthy a)
    (principal : ∀ a, christWorks a → efficacious a) :
    (blameworthy blessing ∧ efficacious blessing) ∧ ¬ (∀ a, blameworthy a → ¬ efficacious a) := by
  have fault := personal _ intention
  have effect := principal _ office
  exact ⟨⟨fault,effect⟩,fun h => h _ fault effect⟩

/-- III.82.5, s. c.. The counterauthority gives the Creator’s word and Spirit as the ground, within the Church. The Master’s parallel repeats the same qualification. It reaches equality of the sacrament without a claim of equal personal merit. -/
theorem the_sacrament_can_have_equal_sanctity_in_two_ecclesial_celebrations_whose_ministers_differ
    {A P Q : Type}
    (first second : A)
    (christ : P)
    (principal priest : A → P)
    (sanctity : A → Q)
    (source : P → Q)
    (inChurch : A → Prop)
    (one : inChurch first)
    (other : inChurch second)
    (common : ∀ a, inChurch a → principal a = christ)
    (different : priest first ≠ priest second)
    (cause : ∀ a, sanctity a = source (principal a)) :
    sanctity first = sanctity second ∧ priest first ≠ priest second := Lombard.within_the_church_unequal_ministers_do_not_vary_the_sanctity_of_their_eucharistic_offering first second christ principal priest sanctity source inChurch one other common different cause

/-- III.82.5, co.. Aquinas also cites the good and bad servants in Matthew 24. Paul’s certainty in 1 Corinthians 4 bears on office while his absence of an accusation against himself does not establish his righteousness. -/
theorem pauls_assurance_of_his_ministry_without_assurance_of_justification_blocks_identification_of_the_two_titles_in_his_self_assessment
    {P : Type}
    (paul : P)
    (knowsMinistry knowsJustification : P → Prop)
    (office : knowsMinistry paul)
    (limit : ¬ knowsJustification paul) :
    (knowsMinistry paul ∧ ¬ knowsJustification paul) ∧ ¬ (∀ p, knowsMinistry p → knowsJustification p) := ⟨⟨office,limit⟩,fun h => limit (h _ office)⟩

/-- III.82.6, arg. 1. The objection quotes a Gregory-attributed passage concerning invisible sanctification. Its proper consequence is the equality of the sacrament, not yet a comparison of every prayer in the celebration. -/
theorem the_hidden_work_of_one_spirit_excludes_the_ministers_unequal_merits_as_a_measure_of_the_sanctity_of_the_rite
    {A P Q M : Type}
    (first second : A)
    (spirit : P)
    (source minister : A → P)
    (merit : P → M)
    (sanctity : A → Q)
    (power : P → Q)
    (firstCause : source first = spirit)
    (secondCause : source second = spirit)
    (samePower : ∀ a, sanctity a = power (source a))
    (difference : merit (minister first) ≠ merit (minister second)) :
    sanctity first = sanctity second ∧ ¬ (∀ a b, sanctity a = sanctity b → merit (minister a) = merit (minister b)) := Lombard.unequal_ministerial_merit_cannot_measure_the_sanctity_of_each_rite_whose_principal_is_the_same_spirit first second spirit source minister merit sanctity power firstCause secondCause samePower difference

/-- III.82.6, ad 1. The reply restricts the cited assertion to the holiness of the divine sacrament. The following distinctions specify the other respects under which the Mass is being compared. -/
theorem equality_of_the_divine_sacrament_does_not_force_equality_with_respect_to_a_personal_prayer
    {A V : Type}
    (first second : A)
    (sacred personal : A → V)
    (equalGift : sacred first = sacred second)
    (unequalPrayer : personal first ≠ personal second) :
    ¬ (∀ a b, sacred a = sacred b → personal a = personal b) := fun h => unequalPrayer (h _ _ equalGift)

/-- III.82.6, arg. 2. The objection invokes the one Christ who baptizes and consecrates. An unrestricted conclusion about the whole Mass requires treating all its aspects alike. -/
theorem the_baptismal_comparison_extends_to_the_value_of_the_whole_mass_only_if_its_prayers_share_the_same_basis_as_its_sacramental_effect
    {A V : Type}
    (first second : A)
    (sacrament whole : A → V)
    (same : sacrament first = sacrament second)
    (exhaustive : ∀ a b, sacrament a = sacrament b → whole a = whole b) :
    whole first = whole second := exhaustive _ _ same

/-- III.82.6, ad 2. Aquinas identifies prayers for all the faithful in the Mass as a basis of comparison not supplied by baptism in this respect. -/
theorem a_comparison_of_baptism_and_the_eucharist_in_sacramental_effect_does_not_identify_the_scope_of_their_liturgical_petitions
    {R : Type}
    (baptism meal : R)
    (samePrincipal : R → R → Prop)
    (solemnIntercession : R → Prop)
    (common : samePrincipal baptism meal)
    (distinction : ¬ solemnIntercession baptism ∧ solemnIntercession meal) :
    samePrincipal baptism meal ∧ ¬ (∀ r s, samePrincipal r s → (solemnIntercession r ↔ solemnIntercession s)) := ⟨common,fun h => distinction.1 ((h _ _ common).mpr distinction.2)⟩

/-- III.82.6, arg. 3. The objection says that extending improvement in personal merit to the rite would also make it bad when the minister is bad. The reply considers asymmetry in sharing good and guilt. -/
theorem the_reductio_from_good_better_and_bad_assumes_that_every_change_in_personal_merit_transfers_to_the_same_evaluation_of_the_mystery
    {P : Type}
    (priest : P)
    (evilPerson evilMystery : P → Prop)
    (fault : evilPerson priest)
    (holy : ¬ evilMystery priest) :
    ¬ (∀ p, evilPerson p → evilMystery p) := fun h => holy (h _ fault)

/-- III.82.6, ad 3. The Spirit’s communion in goods is distinguished from the transfer of personal evil, which Augustine requires consent to share. The nonsubscribing member is a counterexample to a symmetric rule. -/
theorem the_communication_of_a_members_good_through_charity_does_not_communicate_his_private_guilt_to_every_other_member
    {P : Type}
    (neighbor : P)
    (sharesGood consents sharesGuilt : P → Prop)
    (communion : sharesGood neighbor)
    (nonconsent : ¬ consents neighbor)
    (condition : ∀ p, sharesGuilt p → consents p) :
    (sharesGood neighbor ∧ ¬ sharesGuilt neighbor) ∧ ¬ (∀ p, sharesGood p → sharesGuilt p) := by
  have no : ¬ sharesGuilt neighbor := fun h => nonconsent (condition _ h)
  exact ⟨⟨communion,no⟩,fun h => no (h _ communion)⟩

/-- III.82.6, s. c.. The appeal concerns prayers made in a need. To apply its comparison to the whole sacrament would need a separate connection. -/
theorem the_canon_linking_greater_worthiness_to_a_petition_being_heard_supplies_a_comparison_of_intercessors
    {P : Type}
    (first second : P)
    (worthier moreReadilyHeard : P → P → Prop)
    (merit : worthier first second)
    (canon : ∀ p q, worthier p q → moreReadilyHeard p q) :
    moreReadilyHeard first second := canon _ _ merit

/-- III.82.6, co.. Aquinas distinguishes the sacrament itself, the minister’s own devotion and prayers uttered in the Church’s person. He contrasts the latter specifically with the same person’s private prayers. -/
theorem a_mass_offered_by_a_personally_unworthy_minister_can_retain_both_sacramental_value_and_the_public_intercession_of_the_church
    {A Q : Type}
    (good bad : A)
    (sacramental : A → Q)
    (churchPrayer personalFruit retainedOffice : A → Prop)
    (sameGift : sacramental good = sacramental bad)
    (standing : retainedOffice bad)
    (publicRole : ∀ a, retainedOffice a → churchPrayer a)
    (privateDifference : personalFruit good ∧ ¬ personalFruit bad) :
    (sacramental good = sacramental bad ∧ churchPrayer bad ∧ ¬ personalFruit bad) ∧ ¬ (∀ a, churchPrayer a → personalFruit a) := by
  have ecclesial := publicRole _ standing
  exact ⟨⟨sameGift,ecclesial,privateDifference.2⟩,fun h => privateDifference.2 (h _ ecclesial)⟩

end Aquinas.MinisterialFaultAndTheDifferentEfficaciesOfPrayer
