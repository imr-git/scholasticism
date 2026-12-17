import Scholasticism.Aquinas.RelevantQualificationsAndStewardshipOfOfficeDisputed
import Scholasticism.Lombard.InstitutionAndPrefigurationArguments
import Scholasticism.Aquinas.TheGoodnessOfTheMosaicLawAndTheOfficeOfItsMessengers

namespace Aquinas.ThePromiseToAbrahamTheScopeOfTheLawAndItsTime

/-- I-II.98.4, arg. 1. The objector takes Isaiah 49:6 to make the end universal and then extends that universality to the preparatory regime. -/
theorem isaiahs_light_to_the_nations_requires_every_nation_to_receive_the_same_preparatory_law_only_if_means_and_end_have_identical_recipients
    {P : Type}
    (includedInEnd receivesPreparation : P → Prop)
    (isaiah : ∀ p, includedInEnd p)
    (extension : ∀ p, includedInEnd p → receivesPreparation p) :
    ∀ p, receivesPreparation p := fun p => extension p (isaiah p)

/-- I-II.98.4, ad 1. Aquinas reads the prerogatives of Romans 9:4–5 through Christ’s descent according to the flesh. The universal reach in Isaiah concerns beneficiaries. It need not distribute the historical relation of origin to every beneficiary. -/
theorem one_people_can_be_the_historical_source_of_christs_human_lineage_while_people_beyond_it_share_the_promised_end
    {P : Type}
    (israel other : P)
    (givesLineage includedInEnd : P → Prop)
    (romans : givesLineage israel)
    (distinction : ¬ givesLineage other)
    (isaiah : ∀ p, includedInEnd p) :
    (givesLineage israel ∧ includedInEnd other) ∧ ¬ (∀ p, includedInEnd p → givesLineage p) := ⟨⟨romans,isaiah other⟩,fun all => distinction (all other (isaiah other))⟩

/-- I-II.98.4, arg. 2. Acts 10:34–35 affirms God’s acceptance across nations. To require an identical legislative gift the objector needs an additional distributive premise. -/
theorem peters_recognition_of_the_god_fearing_in_every_nation_would_exclude_particular_election_if_acceptance_demanded_the_same_grant
    {P : Type}
    (outsider : P)
    (fears doesRight acceptable receivesSpecialGrant : P → Prop)
    (cornelius : fears outsider ∧ doesRight outsider)
    (peter : ∀ p, fears p → doesRight p → acceptable p)
    (extension : ∀ p, acceptable p → receivesSpecialGrant p) :
    receivesSpecialGrant outsider := extension outsider (peter outsider cornelius.1 cornelius.2)

/-- I-II.98.4, ad 2. Aquinas distinguishes the donor of a free benefit from a steward distributing the property of others. His appeal to Augustine on merciful teaching presupposes the gift reading. The earlier proof about respect of persons identifies the missing claim of debt. -/
theorem an_unowed_gift_of_election_does_not_fall_under_the_stewards_obligation_to_distribute_preexisting_common_claims
    {G : Type}
    (election share : G)
    (gratuitous owed settlesDebt : G → Prop)
    (freeGift : gratuitous election)
    (freedom : ∀ g, gratuitous g → ¬ owed g)
    (justice : ∀ g, settlesDebt g → owed g)
    (trust : settlesDebt share) :
    (gratuitous election ∧ ¬ settlesDebt election) ∧ owed share ∧ election ≠ share := by
  have h := Aquinas.RelevantQualificationsAndStewardshipOfOfficeDisputed.a_gratuitous_divine_gift_and_an_amount_owed_in_justice_have_different_conditions_of_claim gratuitous owed settlesDebt election freeGift freedom justice
  exact ⟨h,justice share trust,fun e => h.2 (e.symm ▸ trust)⟩

/-- I-II.98.4, arg. 3. The objector invokes Sirach 17 on a ruler for each nation and the universal provision of temporal goods. Ascribing an equally extensive supernatural gift requires a bridge across kinds of benefit. -/
theorem assigning_angelic_ministries_to_every_nation_entails_the_same_legislation_only_if_one_benefit_brings_all_others
    {P : Type}
    (hasGuardian receivesProvision receivesLaw : P → Prop)
    (sirach : ∀ p, hasGuardian p)
    (providence : ∀ p, receivesProvision p)
    (extension : ∀ p, hasGuardian p → receivesProvision p → receivesLaw p) :
    ∀ p, receivesLaw p := fun p => extension p (sirach p) (providence p)

/-- I-II.98.4, ad 3. In Psalm 35:7 the material benefits of providence reach humans and beasts. Aquinas counts governance through angelic ministers within the order of nature and therefore declines the objection’s transfer of scope. -/
theorem the_psalms_provision_for_humans_and_animals_exhibits_a_wider_class_of_benefits_than_a_specific_gift_of_grace
    {P : Type}
    (person beast : P)
    (naturallySupported guardian specialGrant : P → Prop)
    (psalm : naturallySupported person ∧ naturallySupported beast)
    (nature : guardian person)
    (distinction : ¬ specialGrant beast) :
    (naturallySupported person ∧ guardian person) ∧ ¬ (∀ p, naturallySupported p → specialGrant p) := ⟨⟨psalm.1,nature⟩,fun all => distinction (all beast psalm.2)⟩

/-- I-II.98.4, s. c.. Romans 3:1–2 describes an entrustment, and Psalm 147 distinguishes the way God communicated the judgments to Israel. This concerns the historical conferral of a revealed deposit. -/
theorem pauls_oracles_entrusted_to_israel_and_the_psalms_distinction_of_nations_identify_a_particular_trust
    {P : Type}
    (israel other : P)
    (entrustedOracles receivedJudgments : P → Prop)
    (romans : entrustedOracles israel)
    (psalm : receivedJudgments israel ∧ ¬ receivedJudgments other) :
    (entrustedOracles israel ∧ receivedJudgments israel) ∧ ¬ (∀ p, receivedJudgments p) := ⟨⟨romans,psalm.1⟩,fun all => psalm.2 (all other)⟩

/-- I-II.98.4, co.. Aquinas rejects the proposal that Israel alone was worthy through uninterrupted fidelity, citing Exodus 32 and Deuteronomy 9. He supplies the gratuitous promise to the fathers as a different ground for the historical election of their descendants. -/
theorem the_law_despite_the_golden_calf_does_not_support_the_claim_that_its_recipients_earned_it_by_unbroken_fidelity
    {P : Type}
    (israel : P)
    (inheritsPromise setApart receivesLaw faithfulThroughout : P → Prop)
    (promise : inheritsPromise israel)
    (election : ∀ p, inheritsPromise p → setApart p)
    (purpose : ∀ p, setApart p → receivesLaw p)
    (calf : ¬ faithfulThroughout israel) :
    (receivesLaw israel ∧ ¬ faithfulThroughout israel) ∧ ¬ (∀ p, receivesLaw p → faithfulThroughout p) := by
  have l := Aquinas.MoralOldLaw.the_historical_choice_of_a_people_follows_the_prior_promise inheritsPromise setApart receivesLaw israel promise election purpose
  exact ⟨⟨l,calf⟩,fun all => calf (all israel l)⟩

/-- I-II.98.5, arg. 1. The objection appeals to Psalm 46 and the ordinary duty of a subject to obey the king’s law. It takes every subject to be addressed by this positive institution. -/
theorem the_universal_kingship_of_god_in_the_psalm_implies_universal_obligation_under_each_enactment_only_by_ignoring_its_addressees
    {P : Type}
    (subjects boundYet : P → Prop)
    (psalm : ∀ p, subjects p)
    (uniformity : ∀ p, subjects p → boundYet p) :
    ∀ p, boundYet p := fun p => uniformity p (psalm p)

/-- I-II.98.5, ad 1. Aquinas distinguishes what the king proposes to all from duties reserved to persons in his service. The earlier division of the domains of natural and positive precept applies to this analogy. -/
theorem a_subject_outside_the_special_household_remains_bound_by_a_common_precept_without_being_bound_by_the_household_ordinance
    {P : Type}
    (other : P)
    (belongs common particular : P → Prop)
    (lawForAll : ∀ p, common p)
    (restriction : ∀ p, particular p → belongs p)
    (outside : ¬ belongs other) :
    (common other ∧ ¬ particular other) ∧ ¬ (∀ p, common p → particular p) := by
  have h := Aquinas.MoralOldLaw.the_natural_and_positive_precepts_have_different_domains belongs common particular other lawForAll restriction outside
  exact ⟨h,fun all => h.2 (all other h.1)⟩

/-- I-II.98.5, arg. 2. Deuteronomy 27 places sanctions on those subject to the covenant. The objector judges the people burdened by extra observance to be worse off whenever outsiders can obtain the end without it. -/
theorem the_objection_from_deuteronomys_curse_compares_burdens_under_an_additional_standard_for_who_is_worse_off
    {P : Type}
    (israel gentile : P)
    (owesRite canReachEnd : P → Prop)
    (worse : P → P → Prop)
    (obligation : owesRite israel ∧ ¬ owesRite gentile)
    (possible : canReachEnd gentile)
    (comparison : ∀ a b, owesRite a → ¬ owesRite b → canReachEnd b → worse a b) :
    worse israel gentile := comparison israel gentile obligation.1 obligation.2 possible

/-- I-II.98.5, ad 2. Aquinas evaluates the rank at issue by proximity to God in worship. On this criterion the added rites and judgments celebrated in Deuteronomy 4 can signal a distinction of honor. This compares callings only in the specified respect. -/
theorem the_obligations_of_a_special_calling_can_exhibit_the_prerogative_of_closeness_in_divine_worship
    {P : Type}
    (people : P)
    (addedDuty closerInWorship honoredInThisRespect : P → Prop)
    (deuteronomy : addedDuty people)
    (purpose : ∀ p, addedDuty p → closerInWorship p)
    (criterion : ∀ p, closerInWorship p → honoredInThisRespect p) :
    (addedDuty people ∧ honoredInThisRespect people) ∧ ¬ (∀ p, addedDuty p → ¬ honoredInThisRespect p) := by
  have h := criterion people (purpose people deuteronomy)
  exact ⟨⟨deuteronomy,h⟩,fun all => all people deuteronomy h⟩

/-- I-II.98.5, arg. 3. Exodus 12:48 specifies admission to a particular rite. The objection adds that admission would otherwise be pointless. The proof exhibits the extra necessity premise in its reading. -/
theorem a_foreigners_admission_to_passover_under_a_condition_establishes_universal_necessity_only_if_every_helpful_admission_is_necessary_for_salvation
    {P : Type}
    (stranger : P)
    (mayEnter canBenefit requiresRite : P → Prop)
    (exodus : mayEnter stranger)
    (purpose : ∀ p, mayEnter p → canBenefit p)
    (necessity : ∀ p, canBenefit p → requiresRite p) :
    requiresRite stranger := necessity stranger (purpose stranger exodus)

/-- I-II.98.5, ad 3. Aquinas appeals to the ability to attain the end outside the additional observance, while still regarding entry as beneficial. His parallel is voluntary entry into a more demanding calling. -/
theorem a_more_secure_way_can_explain_admission_without_making_that_particular_way_a_necessary_condition_of_the_end
    {P : Type}
    (outsider : P)
    (mayEnter profitsFromEntry canAttainOutside requiresEntry : P → Prop)
    (admission : mayEnter outsider)
    (benefit : ∀ p, mayEnter p → profitsFromEntry p)
    (outside : canAttainOutside outsider)
    (necessity : ∀ p, requiresEntry p → ¬ canAttainOutside p) :
    (profitsFromEntry outsider ∧ ¬ requiresEntry outsider) ∧ ¬ (∀ p, profitsFromEntry p → requiresEntry p) := by
  have b := benefit outsider admission
  have n := fun h => necessity outsider h outside
  exact ⟨⟨b,n⟩,fun all => n (all outsider b)⟩

/-- I-II.98.5, s. c.. Dionysius speaks of non-Israelites led to God through angelic guidance. The proof uses the existence of one such person together with the article’s premise about absence of Mosaic observance. -/
theorem a_gentile_guided_to_god_without_the_special_observances_defeats_their_universal_necessity
    {P : Type}
    (stranger : P)
    (guided reachesGod keepsSpecialRites : P → Prop)
    (dionysius : guided stranger)
    (guidance : ∀ p, guided p → reachesGod p)
    (outside : ¬ keepsSpecialRites stranger) :
    (∃ p, reachesGod p ∧ ¬ keepsSpecialRites p) ∧ ¬ (∀ p, reachesGod p → keepsSpecialRites p) := by
  have h := guidance stranger dionysius
  exact ⟨⟨stranger,h,outside⟩,fun all => outside (all stranger h)⟩

/-- I-II.98.6, arg. 1. The objector starts from the need of Christ’s remedy after the first sin. The inference to the immediate institution of the Mosaic preparation requires a premise about timing. -/
theorem the_immediate_need_of_a_remedy_after_the_fall_determines_the_date_of_mosaic_law_only_if_every_preparation_must_be_given_as_soon_as_the_end_is_needed
    {T : Type}
    (first : T)
    (needsSalvation fittingTimeForLaw : T → Prop)
    (fall : needsSalvation first)
    (timing : ∀ t, needsSalvation t → fittingTimeForLaw t) :
    fittingTimeForLaw first := timing first fall

/-- I-II.98.6, ad 1. Aquinas distinguishes the objective need after the fall from human recognition of it and from the existing clarity of natural precepts. These latter considerations explain his ordering of assistance. -/
theorem the_need_of_a_saving_remedy_after_the_first_sin_can_precede_the_conditions_that_make_written_instruction_fitting
    {T : Type}
    (first : T)
    (needsRemedy recognizesNeed obscured fittedForInstruction : T → Prop)
    (fall : needsRemedy first)
    (initial : ¬ recognizesNeed first ∧ ¬ obscured first)
    (educational : ∀ t, fittedForInstruction t → recognizesNeed t ∨ obscured t) :
    (needsRemedy first ∧ ¬ fittedForInstruction first) ∧ ¬ (∀ t, needsRemedy t → fittedForInstruction t) := by
  have n : ¬ fittedForInstruction first := fun h => (educational first h).elim initial.1 initial.2
  exact ⟨⟨fall,n⟩,fun all => n (all first fall)⟩

/-- I-II.98.6, arg. 2. The objection dates the law from the promise in Genesis 12 and its messianic reading. The need for a law addressed to a people is still to be supplied. -/
theorem the_promise_to_abrahams_seed_requires_a_law_at_abrahams_call_only_if_promise_and_public_institution_must_coincide
    {T : Type}
    (abraham : T)
    (promise publicLaw : T → Prop)
    (genesis : promise abraham)
    (contemporaneity : ∀ t, promise t → publicLaw t) :
    publicLaw abraham := contemporaneity abraham genesis

/-- I-II.98.6, ad 2. Aquinas differentiates Abraham’s household from a numerous community delivered from bondage. The historical appeal to Aristotle concerns the civic body presupposed by this public legislation. -/
theorem a_household_can_receive_commands_before_its_descendants_have_become_a_people_ready_for_a_common_law
    {T : Type}
    (abraham moses : T)
    (domesticCommands assembled freePeople publicLegislationFits : T → Prop)
    (house : domesticCommands abraham ∧ ¬ assembled abraham)
    (exodus : assembled moses ∧ freePeople moses)
    (subject : ∀ t, publicLegislationFits t → assembled t)
    (institution : ∀ t, assembled t → freePeople t → publicLegislationFits t) :
    (domesticCommands abraham ∧ ¬ publicLegislationFits abraham) ∧ publicLegislationFits moses ∧ abraham ≠ moses := by
  have n := fun h => house.2 (subject abraham h)
  exact ⟨⟨house.1,n⟩,institution moses exodus.1 exodus.2,fun e => house.2 (e.symm ▸ exodus.1)⟩

/-- I-II.98.6, arg. 3. The objector parallels Abraham and David in the genealogy. Treating the later narrowing of descent as a necessary condition of public legislation postpones the gift. -/
theorem a_law_for_only_the_immediate_line_of_christ_would_have_to_await_the_renewal_of_the_promise_to_david
    {T : Type}
    (beforeDavid : T)
    (davidicBranchNamed fittingForLaw : T → Prop)
    (genealogy : ¬ davidicBranchNamed beforeDavid)
    (requirement : ∀ t, fittingForLaw t → davidicBranchNamed t) :
    ¬ fittingForLaw beforeDavid := fun h => genealogy (requirement beforeDavid h)

/-- I-II.98.6, ad 3. Aquinas reads circumcision in Romans 4 as the sign of the promise already believed by Abraham. The Master’s prior judgment of faith and later seal formalize the biblical premise. Aquinas then identifies the assembled bearers of the sign as the public addressees before David. -/
theorem the_seal_of_abrahams_prior_faith_marks_a_people_to_whom_law_can_be_given_before_davids_branch_is_identified
    {T : Type}
    (earlier later beforeDavid : T)
    (justByFaith circumcised sealed assembledUnderSign fitForLaw davidicBranchNamed : T → Prop)
    (abraham : justByFaith earlier ∧ ¬ circumcised earlier)
    (rite : circumcised later)
    (sign : ∀ s, circumcised s → justByFaith earlier → sealed s)
    (people : assembledUnderSign beforeDavid)
    (publicOrder : ∀ t, sealed later → assembledUnderSign t → fitForLaw t)
    (genealogy : ¬ davidicBranchNamed beforeDavid) :
    (justByFaith earlier ∧ ¬ circumcised earlier) ∧ (sealed later ∧ fitForLaw beforeDavid) ∧ ¬ (∀ t, fitForLaw t → davidicBranchNamed t) := by
  have signStages := Lombard.abrahams_earlier_justification_makes_his_later_circumcision_a_seal_of_a_faith_he_already_had earlier later justByFaith circumcised sealed abraham rite sign
  have fit := publicOrder beforeDavid signStages.2.1.2 people
  exact ⟨signStages.1,⟨signStages.2.1.2,fit⟩,fun all => genealogy (all beforeDavid fit)⟩

/-- I-II.98.6, s. c.. Galatians 3:19 gives transgression, angels, mediator and the coming seed. The gloss’s reading of ordinata adds the placement in a two-step order. The temporal relations combined in the proof are the exegete’s premises. -/
theorem the_gloss_on_galatians_places_the_written_law_after_the_experience_of_natural_weakness_and_before_the_promised_seed
    {T : Type}
    (experience law seed : T)
    (precedes : T → T → Prop)
    (orderOfNeed : precedes experience law)
    (promise : precedes law seed)
    (transit : ∀ x y z, precedes x y → precedes y z → precedes x z)
    (order : ∀ x, ¬ precedes x x) :
    (precedes experience seed ∧ law ≠ seed) ∧ experience ≠ law := by
  have first := transit experience law seed orderOfNeed promise
  exact ⟨⟨first,fun e => order seed (e ▸ promise)⟩,fun e => order law (e ▸ orderOfNeed)⟩

end Aquinas.ThePromiseToAbrahamTheScopeOfTheLawAndItsTime
