import Scholasticism.Aquinas.VoicesAttentionAndTheDurationOfDesireDisputed
import Scholasticism.Aquinas.MoralMerit

namespace Aquinas.MeritMercyAndTheOrderOfThanksgivingDisputed

/-- II-II.83.15, arg. 1. The objection argues that prayer precedes grace while merit proceeds from grace. Its conclusion needs the grace yet requested to be the only grace that could already prompt the prayer. -/
theorem requesting_grace_in_luke_makes_prayer_precede_the_gift_requested_but_does_not_exclude_every_prior_gift
    {A : Type}
    (hasPriorGrace merits : A → Prop)
    (petition : A)
    (absenceAssumed : ¬ hasPriorGrace petition)
    (meritNeedsGrace : ∀ a, merits a → hasPriorGrace a) :
    ¬ merits petition := fun h => absenceAssumed (meritNeedsGrace petition h)

/-- II-II.83.15, arg. 2. The objector adduces Paul’s request to have the thorn removed. The case challenges an entailment from praying to receiving that precise object. -/
theorem pauls_unremoved_thorn_challenges_guaranteed_reception_of_the_exact_thing_asked_for
    {A : Type}
    (prayer specificRequestObtained : A → Prop)
    (paulsPrayer : A)
    (petition : prayer paulsPrayer)
    (thornRemains : ¬ specificRequestObtained paulsPrayer) :
    ¬ (∀ a, prayer a → specificRequestObtained a) := fun h => thornRemains (h paulsPrayer petition)

/-- II-II.83.15, arg. 3. The objection cites James on praying in faith and adduces unformed faith. Having faith alone therefore need not establish the title to merit. -/
theorem unformed_faith_supplies_a_case_that_blocks_the_sufficiency_of_faith_alone_for_merit
    {P : Type}
    (hasFaith hasCharitableForm meritsUnderThisAct : P → Prop)
    (person : P)
    (faith : hasFaith person)
    (unformed : ¬ hasCharitableForm person)
    (requirement : ∀ p, meritsUnderThisAct p → hasCharitableForm p) :
    hasFaith person ∧ ¬ meritsUnderThisAct person := ⟨faith, fun h => unformed (requirement person h)⟩

/-- II-II.83.15, s. c.. The contrary reads the returning prayer through the gloss: the person praying can retain a reward when others do not benefit. The asserted reward functions as evidence of merit. -/
theorem the_psalm_gloss_distinguishes_the_petitioners_reward_from_the_requested_benefit_to_others
    {A : Type}
    (hasReward benefitsOthers meritorious : A → Prop)
    (prayer : A)
    (gloss : hasReward prayer)
    (noBenefit : ¬ benefitsOthers prayer)
    (principle : ∀ a, hasReward a → meritorious a) :
    meritorious prayer ∧ ¬ benefitsOthers prayer := ⟨principle prayer gloss, noBenefit⟩

/-- II-II.83.15, ad 1. The reply distinguishes a gratuitous prompting to pray from sanctifying grace as the principle of merit. The earlier account of first grace excludes a strict title to that first gift. -/
theorem a_first_sanctifying_grace_sought_in_prayer_cannot_itself_be_the_reward_of_an_earlier_work_in_that_grace
    {G : Type}
    (first merited hasEarlierGrace : G → Prop)
    (g : G)
    (beginning : first g)
    (priority : ∀ x, first x → ¬ hasEarlierGrace x)
    (principle : ∀ x, merited x → hasEarlierGrace x) :
    ¬ merited g := Aquinas.MoralMerit.first_grace_cannot_be_the_reward_of_an_earlier_graced_work first merited hasEarlierGrace g beginning priority principle

/-- II-II.83.15, ad 2. Aquinas appeals to the limits of condign merit for another person when distinguishing intercession from assured receipt. The first-grace case follows from his earlier account of merit. -/
theorem a_friends_fitting_intercession_does_not_create_a_strict_title_to_anothers_first_grace
    {A : Type}
    (praysAsFriend fitting entitledToOthersFirstGrace hasStrictTitle : A → Prop)
    (a : A)
    (prayer : praysAsFriend a)
    (friendship : ∀ x, praysAsFriend x → fitting x)
    (limitation : ¬ hasStrictTitle a)
    (entitlement : ∀ x, entitledToOthersFirstGrace x → hasStrictTitle x) :
    fitting a ∧ ¬ entitledToOthersFirstGrace a := Aquinas.MoralMerit.a_friends_intercession_gives_congruity_without_an_enforceable_claim praysAsFriend fitting entitledToOthersFirstGrace hasStrictTitle a prayer friendship limitation entitlement

/-- II-II.83.15, ad 3. The reply assigns knowledge of divine power and mercy to faith. Charity’s direction to the merited end accounts for merit under a separate description. -/
theorem the_faith_with_which_one_asks_can_have_a_different_role_from_the_charity_grounding_merit
    {A : Type}
    (commandedByCharity directedToGlory meritorious : A → Prop)
    (prayer : A)
    (direction : commandedByCharity prayer)
    (endOfLove : ∀ a, commandedByCharity a → directedToGlory a)
    (grace : ∀ a, commandedByCharity a → directedToGlory a → meritorious a) :
    meritorious prayer := Aquinas.MoralMerit.charity_orders_acts_of_other_virtues_to_the_merited_end commandedByCharity directedToGlory meritorious prayer direction endOfLove grace

/-- II-II.83.16, arg. 1. The objection quotes the man healed in John 9 on God not hearing sinners. With that unqualified premise, the inference from being a sinner is immediate. -/
theorem the_objection_from_john_treats_the_speakers_unqualified_statement_as_a_universal_premise
    {P : Type}
    (sinner heard : P → Prop)
    (petitioner : P)
    (fault : sinner petitioner)
    (quotedClaim : ∀ p, sinner p → ¬ heard p) :
    ¬ heard petitioner := quotedClaim petitioner fault

/-- II-II.83.16, arg. 2. The objector passes from the lack of sanctifying grace and merit to inability to obtain anything by prayer. This requires equating receipt with merit. -/
theorem the_merit_objection_requires_every_grant_of_a_petition_to_be_an_earned_reward
    {A : Type}
    (merits obtainedThroughPrayer : A → Prop)
    (request : A)
    (noTitle : ¬ merits request)
    (assumedNecessity : ∀ a, obtainedThroughPrayer a → merits a) :
    ¬ obtainedThroughPrayer request := fun h => noTitle (assumedNecessity request h)

/-- II-II.83.16, arg. 3. The objector considers a person unwilling to forgive, and reads the liturgical plural as that individual’s assertion. Its sincerity test is tied to that voice. -/
theorem the_debts_clause_creates_the_objectors_dilemma_only_under_an_exclusively_individual_reading
    {P : Type}
    (forgives speaksSolelyForSelf honestlyAffirmsForgiveness : P → Prop)
    (person : P)
    (unwilling : ¬ forgives person)
    (individualVoice : speaksSolelyForSelf person)
    (truthfulness : ∀ p, speaksSolelyForSelf p → honestlyAffirmsForgiveness p → forgives p) :
    ¬ honestlyAffirmsForgiveness person := fun h => unwilling (truthfulness person individualVoice h)

/-- II-II.83.16, s. c.. The contrary cites Augustine’s reading of the publican and Chrysostom on the petitioner. One sinful person heard in mercy contradicts the unrestricted exclusion. -/
theorem the_publicans_prayer_is_the_counterinstance_augustine_offers_to_a_universal_refusal_to_hear_sinners
    {P : Type}
    (sinner heardInMercy : P → Prop)
    (publican : P)
    (confession : sinner publican)
    (augustine : heardInMercy publican) :
    ¬ (∀ p, sinner p → ¬ heardInMercy p) := fun h => h publican confession augustine

/-- II-II.83.16, ad 1. Aquinas notes the speaker’s incomplete illumination and offers a restricted reading. It covers a request for a sinful end, leaving a different request by the same person outside the restriction. -/
theorem the_reported_saying_can_be_restricted_to_a_request_proceeding_from_the_desire_of_sin
    {A : Type}
    (fromDesireOfSin heardInMercy : A → Prop)
    (repentance : A)
    (restrictedReading : ∀ a, fromDesireOfSin a → ¬ heardInMercy a)
    (publican : heardInMercy repentance) :
    ¬ fromDesireOfSin repentance := fun h => restrictedReading repentance h publican

/-- II-II.83.16, ad 2. Aquinas compares a person who can will a just thing without possessing the habit of justice. Specifying the object of the request does not establish the corresponding habit. -/
theorem a_petition_can_take_a_pious_object_even_where_the_person_lacks_the_habit_of_piety
    {P A : Type}
    (performs : P → A → Prop)
    (hasPiousHabit : P → Prop)
    (piousObject : A → Prop)
    (petitioner : P)
    (request : A)
    (act : performs petitioner request)
    (objectGood : piousObject request)
    (disposition : ¬ hasPiousHabit petitioner) :
    ¬ (∀ p a, performs p a → piousObject a → hasPiousHabit p) := fun h => disposition (h petitioner request act objectGood)

/-- II-II.83.16, ad 3. Aquinas distinguishes the ecclesial person in whose name the prayer is said from one speaker’s reluctance to forgive. His account retains a further question about that speaker’s fruit. -/
theorem the_collective_subject_of_the_churchs_prayer_can_differ_from_the_individual_speakers_disposition
    {P : Type}
    (forgives : P → Prop)
    (church speaker : P)
    (collective : forgives church)
    (personal : ¬ forgives speaker) :
    church ≠ speaker := fun h => personal (h ▸ collective)

/-- II-II.83.17, arg. 1. The objector takes obsecration to compel another and cites Origen against adjuration. Its exclusion turns on the supposed equivalence. -/
theorem the_objection_from_origen_assumes_every_obsecration_is_a_compelling_adjuration
    {A : Type}
    (obsecration compels permitted : A → Prop)
    (appeal : A)
    (form : obsecration appeal)
    (identification : ∀ a, obsecration a → compels a)
    (prohibition : ∀ a, compels a → ¬ permitted a) :
    ¬ permitted appeal := prohibition appeal (identification appeal form)

/-- II-II.83.17, arg. 2. The objection observes that prayer in the Damascene’s definition already includes the petition for a fitting good. It thereby challenges treating that broad term as a disjoint species. -/
theorem damascenes_broad_definition_of_prayer_includes_the_petitions_then_listed_under_it
    {A : Type}
    (asksFittingGood broadPrayer : A → Prop)
    (petition : A)
    (asking : asksFittingGood petition)
    (damascene : ∀ a, asksFittingGood a → broadPrayer a) :
    ∃ a, asksFittingGood a ∧ broadPrayer a := ⟨petition, asking, damascene petition asking⟩

/-- II-II.83.17, arg. 3. The objection compares thanksgiving for the past with petition for the future. Its temporal ordering is readily witnessed when the two concern different gifts. -/
theorem thanksgiving_for_an_earlier_benefit_can_precede_a_petition_for_a_later_one
    {G : Type}
    (giftTime : G → Nat)
    (earlierGift laterGift : G)
    (earlier : giftTime earlierGift < giftTime laterGift) :
    earlierGift ≠ laterGift := fun h => Nat.lt_irrefl _ (h ▸ earlier)

/-- II-II.83.17, s. c.. The contrary rests on the authority of 1 Timothy 2. It establishes the cited text as a warrant for the included forms of prayer. -/
theorem the_fourfold_vocabulary_is_attributed_to_the_apostolic_injunction_in_first_timothy
    {A : Type}
    (namedByPaul warrantedByCitation : A → Prop)
    (thanksgiving : A)
    (timothy : namedByPaul thanksgiving)
    (authority : ∀ a, namedByPaul a → warrantedByCitation a) :
    warrantedByCitation thanksgiving := authority thanksgiving timothy

/-- II-II.83.17, ad 1. Aquinas distinguishes imploring mercy from adjuration intended to compel. The difference in intention prevents a prohibition of compulsion from covering the appeal merely as such. -/
theorem an_appeal_to_mercy_can_invoke_a_sacred_ground_without_compelling_the_addressee
    {A : Type}
    (invokesSacredGround compels : A → Prop)
    (supplication : A)
    (sacred : invokesSacredGround supplication)
    (freeGift : ¬ compels supplication) :
    ¬ (∀ a, invokesSacredGround a → compels a) := fun h => freeGift (h supplication sacred)

/-- II-II.83.17, ad 2. Aquinas distinguishes the common name of all four forms from its restricted place in the division. A petition can satisfy the broad predicate while being distinguished from ascent as a component. -/
theorem the_broader_term_prayer_can_include_a_petition_even_when_the_narrower_term_names_mental_ascent
    {A : Type}
    (broadPrayer ascentComponent petitionComponent : A → Prop)
    (request : A)
    (broad : broadPrayer request)
    (component : petitionComponent request)
    (distinction : ¬ ascentComponent request) :
    ∃ a, broadPrayer a ∧ petitionComponent a ∧ ¬ ascentComponent a := ⟨request, broad, component, distinction⟩

/-- II-II.83.17, ad 3. Gratitude can stand on either side of a petition when gifts are distinguished. -/
theorem thanksgiving_for_one_gift_can_precede_the_petition_for_another_while_following_its_own_petition :
    ∃ requestFirst thanksFirst requestSecond thanksSecond : Nat,
      requestFirst < thanksFirst ∧ thanksFirst < requestSecond ∧ requestSecond < thanksSecond :=
  ⟨0, 1, 2, 3, by decide, by decide, by decide⟩

end Aquinas.MeritMercyAndTheOrderOfThanksgivingDisputed
