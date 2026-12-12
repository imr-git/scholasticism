import Scholasticism.Aquinas.TheSabbathAsMoralCommandAndSignDisputed
import Scholasticism.Aquinas.ContemplationAndThePublicLifeOfChrist

namespace Aquinas.SupportOwnershipAndTheScopeOfObservance

/-- III.40.3, arg. 1. Proverbs 30 requests sufficient provision without begging or riches. To transfer that petition directly to Christ’s choice the objection treats the middle condition as uniquely appropriate to every vocation. -/
theorem the_middle_petition_of_proverbs_excludes_chosen_poverty_only_if_the_same_measure_is_best_in_every_vocation
    {S : Type}
    (moderate poor : S)
    (suitable : S → Prop)
    (difference : poor ≠ moderate)
    (exclusive : ∀ s, suitable s → s = moderate) :
    ¬ suitable poor := fun h => difference (exclusive _ h)

/-- III.40.3, ad 1. Aquinas specifies the danger as wrongdoing undertaken to escape an unwelcome condition. Where the poverty is voluntarily chosen and no effort to escape it is made, this particular reason ceases to apply. The further Christological argument appeals to his incapacity for sin. -/
theorem the_danger_that_moves_proverbs_to_avoid_want_does_not_supply_the_same_reason_against_voluntary_poverty
    {P : Type}
    (christ : P)
    (choosesPoverty triesToEscape dangerFromEscape : P → Prop)
    (choice : choosesPoverty christ)
    (consent : ∀ p, choosesPoverty p → ¬ triesToEscape p)
    (danger : ∀ p, dangerFromEscape p → triesToEscape p) :
    ¬ dangerFromEscape christ ∧ ¬ (∀ p, choosesPoverty p → dangerFromEscape p) := by
  have free : ¬ dangerFromEscape christ := fun h => consent christ choice (danger christ h)
  exact ⟨free,fun all => free (all christ choice)⟩

/-- III.40.3, arg. 2. The objection moves from sharing ordinary food and clothing to ordinary possession. Its inference requires that the same level of bodily use fixes the same level of ownership. -/
theorem equality_of_diet_and_dress_implies_equality_of_possessions_only_if_ownership_is_inferred_from_use
    {P U W : Type}
    (christ neighbor : P)
    (useOfNecessities : P → U)
    (holdings : P → W)
    (community : useOfNecessities christ = useOfNecessities neighbor)
    (proxy : ∀ p q, useOfNecessities p = useOfNecessities q → holdings p = holdings q) :
    holdings christ = holdings neighbor := proxy _ _ community

/-- III.40.3, ad 2. Luke 8 names women serving from their own resources. Through the rule of a donor’s grant from II–II.187.4 the recipient may use a gift to meet needs. Dedicated support consequently permits daily subsistence without the ownership whose management occupies the preacher. -/
theorem the_gifts_reported_by_luke_can_supply_daily_necessities_without_ownership_of_revenue_producing_wealth
    {G : Type}
    (provision : G)
    (donated granted usable : G → Prop)
    (personallyOwnsWealth : Prop)
    (luke : donated provision)
    (donorsGrant : ∀ g, donated g → granted g)
    (purpose : ∀ g, granted g → usable g)
    (poverty : ¬ personallyOwnsWealth) :
    (usable provision ∧ ¬ personallyOwnsWealth) ∧ ¬ ((∃ g, usable g) → personallyOwnsWealth) := by
  have useGift := Aquinas.WorksOfTheReligious.a_gift_for_support_may_be_used_according_to_the_donors_grant donated granted usable provision luke donorsGrant purpose
  exact ⟨⟨useGift,poverty⟩,fun own => poverty (own ⟨provision,useGift⟩)⟩

/-- III.40.3, arg. 3. First Timothy addresses the rich against self-exaltation. The objection treats wealth as indispensable to a maximally commendable exemplar of humility, an additional premise left open by the apostolic exhortation. -/
theorem pauls_exhortation_to_humility_among_the_rich_excludes_a_poor_exemplar_only_under_an_exclusive_model_of_humility
    {P : Type}
    (exemplar : P)
    (rich supremeExample : P → Prop)
    (poor : ¬ rich exemplar)
    (exclusivity : ∀ p, supremeExample p → rich p) :
    ¬ supremeExample exemplar := fun h => poor (exclusivity _ h)

/-- III.40.3, ad 3. Aquinas distinguishes poverty imposed from outside from poverty willingly accepted. With humility signified by freely choosing the low condition, two persons equally poor can exhibit different evidence of the virtue. -/
theorem choice_of_an_unprivileged_condition_can_evidence_humility_where_external_deprivation_alone_does_not
    {P : Type}
    (christ constrained : P)
    (poor voluntary evidence : P → Prop)
    (first : poor christ ∧ voluntary christ)
    (second : poor constrained ∧ ¬ voluntary constrained)
    (evidentialRule : ∀ p, evidence p ↔ poor p ∧ voluntary p) :
    (evidence christ ∧ ¬ evidence constrained) ∧ ¬ (∀ p, poor p → evidence p) := by
  have other : ¬ evidence constrained := fun h => second.2 ((evidentialRule _).mp h).2
  exact ⟨⟨(evidentialRule _).mpr first,other⟩,fun all => other (all _ second.1)⟩

/-- III.40.3, s. c.. Jerome interprets Matthew 8:20 as a warning to someone seeking temporal gain. Receiving shelter under another’s roof while having no home of one’s own gives a concrete case supporting the reading of poverty. -/
theorem jeromes_reading_of_the_lodging_saying_distinguishes_shelter_provided_by_another_from_a_house_of_ones_own
    {P : Type}
    (christ : P)
    (receivesShelter ownsHouse : P → Prop)
    (jerome : receivesShelter christ ∧ ¬ ownsHouse christ) :
    (∃ p, receivesShelter p ∧ ¬ ownsHouse p) ∧ ¬ (∀ p, receivesShelter p → ownsHouse p) := ⟨⟨christ,jerome⟩,fun all => jerome.2 (all _ jerome.1)⟩

/-- III.40.4, arg. 1. The objection sees work in the cure and in the instruction to carry the bed. It gives a conclusion about violation only if work as such falls under the prohibition. The reply tests that scope against the purposes of the command. -/
theorem the_report_of_a_sabbath_cure_implies_transgression_only_under_an_unqualified_prohibition_of_work
    {A : Type}
    (cure : A)
    (sabbathWork forbidden : A → Prop)
    (event : sabbathWork cure)
    (unqualified : ∀ a, sabbathWork a → forbidden a) :
    forbidden cure := unqualified _ event

/-- III.40.4, ad 1. The reply supplies three reasons, distinguishing divine activity, bodily necessity and divine worship. For the third it cites temple ministry and interprets carrying the bed as an act praising divine power. The comparison uses II–II.122’s worship-centered account of the command. -/
theorem the_sabbath_purpose_of_divine_worship_permits_a_bodily_act_that_displays_the_cure_without_license_for_every_work
    {A : Type}
    (bed forbiddenAct : A)
    (worship bodily contrary : A → Prop)
    (praise : worship bed)
    (activity : bodily bed)
    (purpose : ∀ a, worship a → ¬ contrary a)
    (boundary : bodily forbiddenAct ∧ contrary forbiddenAct) :
    (∃ a, bodily a ∧ ¬ contrary a) ∧ ¬ (∀ a, bodily a → ¬ contrary a) := ⟨Aquinas.TheSabbathAsMoralCommandAndSignDisputed.work_that_directly_constitutes_divine_service_is_consistent_with_the_end_of_sabbath_rest worship bodily contrary bed praise activity purpose,fun all => all _ boundary.1 boundary.2⟩

/-- III.40.4, arg. 2. The objection joins Matthew 15’s teaching about food entering a person with the ritual classifications in Leviticus 11. A contradiction about one animal requires an identification of ritual uncleanness and intrinsic moral defilement. -/
theorem matthews_exclusion_of_defilement_by_food_conflicts_with_leviticus_only_if_the_two_predications_have_one_sense
    {F : Type}
    (food : F)
    (rituallyUnclean defilesSoul : F → Prop)
    (leviticus : rituallyUnclean food)
    (matthew : ¬ defilesSoul food) :
    ¬ (∀ f, rituallyUnclean f → defilesSoul f) := fun same => matthew (same _ leviticus)

/-- III.40.4, ad 2. Augustine, Against Faustus VI.7, compares the two animals and the two words wise and foolish. The differing significations are compatible with a common natural goodness, yielding a counterexample to an inference from uncleanness of signification to natural defect. -/
theorem the_lamb_and_pig_share_natural_goodness_while_their_significations_differ_under_the_law
    {F : Type}
    (lamb pig : F)
    (naturallyGood signifiesUnclean : F → Prop)
    (creation : naturallyGood lamb ∧ naturallyGood pig)
    (figures : ¬ signifiesUnclean lamb ∧ signifiesUnclean pig) :
    ((naturallyGood lamb ∧ ¬ signifiesUnclean lamb) ∧ naturallyGood pig ∧ signifiesUnclean pig) ∧ ¬ (∀ f, signifiesUnclean f → ¬ naturallyGood f) := ⟨⟨⟨creation.1,figures.1⟩,creation.2,figures.2⟩,fun all => all _ figures.2 creation.2⟩

/-- III.40.4, arg. 3. The objection cites Romans 1 on consenting to wrongdoing and Matthew 12 on Christ’s defense of the disciples. If their act did violate the Law, the objection can apply its premise about cooperation. The reply disputes that antecedent. -/
theorem consent_to_the_harvesting_of_grain_implies_consent_to_transgression_only_if_the_act_was_unlawful
    {A : Type}
    (plucking : A)
    (permits unlawful consentsToWrong : A → Prop)
    (defense : permits plucking)
    (objection : unlawful plucking)
    (participation : ∀ a, permits a → unlawful a → consentsToWrong a) :
    consentsToWrong plucking := participation _ defense objection

/-- III.40.4, ad 3. In Matthew 12 Jesus appeals to David’s taking the sacred bread. Aquinas treats the hunger of the disciples as the corresponding necessity. Given the exception, an ordinarily restricted act does not amount to transgression in either case. -/
theorem the_cases_of_david_and_the_hungry_disciples_distinguish_an_ordinary_restriction_from_transgression_under_necessity
    {A : Type}
    (bread grain : A)
    (ordinarilyRestricted neededForHunger transgresses : A → Prop)
    (david : ordinarilyRestricted bread ∧ neededForHunger bread)
    (disciples : ordinarilyRestricted grain ∧ neededForHunger grain)
    (exemption : ∀ a, ordinarilyRestricted a → neededForHunger a → ¬ transgresses a) :
    (¬ transgresses bread ∧ ¬ transgresses grain) ∧ ¬ (∀ a, ordinarilyRestricted a → transgresses a) := by
  have grainAllowed := exemption grain disciples.1 disciples.2
  exact ⟨⟨exemption bread david.1 david.2,grainAllowed⟩,fun all => grainAllowed (all grain disciples.1)⟩

/-- III.40.4, s. c.. Chrysostom’s interpretation of Matthew 5:17 assigns two senses to fulfillment, observing the law’s precepts and bringing justification by faith. From the insufficiency of the letter one cannot infer that Christ himself transgressed the law. -/
theorem chrysostoms_two_senses_of_fulfillment_allow_faith_to_accomplish_what_observance_of_the_letter_could_not
    {P : Type}
    (christ : P)
    (observesPrecepts bringsJustification : P → Prop)
    (letterSuffices : Prop)
    (conduct : observesPrecepts christ)
    (faith : bringsJustification christ)
    (letter : ¬ letterSuffices) :
    (observesPrecepts christ ∧ bringsJustification christ ∧ ¬ letterSuffices) ∧ ¬ (¬ letterSuffices → ¬ observesPrecepts christ) := ⟨⟨conduct,faith,letter⟩,fun inf => inf letter conduct⟩

end Aquinas.SupportOwnershipAndTheScopeOfObservance
