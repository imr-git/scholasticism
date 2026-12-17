import Scholasticism.Aquinas.ADelegatedMinistryBusinessForANeighborAndWorkForSupportDisputed

namespace Aquinas.AlmsRequestsAndTheInterpretationOfAnOutwardSignDisputed

/-- II-II.187.4, arg. 1. The objection extends the instruction on widows in First Timothy 5 and the warning about relief intended for the poor to every acceptance of alms. Aquinas specifies the circumstance of necessity in which the poor lack other relief. Available resources can then generate a positive duty to give. -/
theorem when_others_cannot_be_supported_in_any_other_way_a_person_with_means_may_have_both_to_refrain_from_receiving_and_to_give
    {P : Type}
    (hasMeans mustGive mustRefrain : P → Prop)
    (person : P)
    (noOtherRelief : Prop)
    (resources : hasMeans person)
    (emergency : noOtherRelief)
    (allocation : noOtherRelief → ∀ p, hasMeans p → mustRefrain p ∧ mustGive p) :
    mustRefrain person ∧ mustGive person := allocation emergency _ resources

/-- II-II.187.4, ad 1. The reply protects priority for the poor when no other provision can be made. The duty to supply necessities from one’s own means adds a consequence beyond merely abstaining from the funds. -/
theorem the_emergency_scope_of_the_widows_example_entails_both_priority_for_the_poor_and_help_from_available_means
    {P : Type}
    (hasMeans mustGive mustRefrain : P → Prop)
    (person : P)
    (noOtherRelief : Prop)
    (resources : hasMeans person)
    (emergency : noOtherRelief)
    (allocation : noOtherRelief → ∀ p, hasMeans p → mustRefrain p ∧ mustGive p) :
    mustRefrain person ∧ mustGive person := when_others_cannot_be_supported_in_any_other_way_a_person_with_means_may_have_both_to_refrain_from_receiving_and_to_give hasMeans mustGive mustRefrain person noOtherRelief resources emergency allocation

/-- II-II.187.4, arg. 2. The objection assigns the living of Gospel workers exclusively to prelates on the claim that religious cannot preach. The article on commission provides a professed person authorized to perform that ministry. An explicit principle concerning authorized workers then yields eligibility for support. -/
theorem a_commissioned_religious_can_fall_within_the_class_whose_labors_the_faithful_support
    {P : Type}
    (professed commissioned authorized entitled : P → Prop)
    (preacher : P)
    (status : professed preacher)
    (appointment : commissioned preacher)
    (commission : ∀ p, commissioned p → authorized p)
    (wage : ∀ p, authorized p → entitled p) :
    ∃ p, professed p ∧ entitled p := by
  obtain ⟨p, hp, ha⟩ := Aquinas.WorksOfTheReligious.profession_leaves_the_question_of_jurisdiction_to_a_further_authorization professed commissioned authorized preacher status appointment commission
  exact ⟨p,hp,wage _ ha⟩

/-- II-II.187.4, ad 2. Second Timothy speaks of the laboring husbandman and Romans 15 of material assistance in return for a spiritual benefit. Aquinas includes those who assist the preachers. A distinct helper shows why authorization to preach personally need not be a necessary condition in every case. -/
theorem serving_those_who_preach_and_preaching_by_commission_can_supply_two_distinct_cases_of_support
    {P : Type}
    (commissioned assists entitled : P → Prop)
    (preacher helper : P)
    (mission : commissioned preacher)
    (supportWork : assists helper ∧ ¬ commissioned helper)
    (workers : ∀ p, commissioned p → entitled p)
    (helpers : ∀ p, assists p → entitled p) :
    entitled preacher ∧ entitled helper ∧ ¬ (∀ p, entitled p → commissioned p) := ⟨workers _ mission,helpers _ supportWork.1,fun all => supportWork.2 (all _ (helpers _ supportWork.1))⟩

/-- II-II.187.4, arg. 3. Acts 20 favors giving over receiving. The objection compares a person who gives only part with someone who has given all and receives a little for subsistence. Aquinas argues that volume of prior giving changes the comparison and that receiving a little cannot alone settle it. -/
theorem a_ceteris_paribus_comparison_of_giving_and_receiving_does_not_rank_two_whole_lives_with_different_gifts
    {A : Type}
    (outcome : A → Nat)
    (relinquishesAll givesPart : A)
    (first : outcome relinquishesAll = 10 - 1)
    (second : outcome givesPart = 3) :
    outcome givesPart < outcome relinquishesAll := by rw [first,second]; decide

/-- II-II.187.4, ad 3. A numerical example illustrates the logical scope of the answer. Giving ten and receiving one leaves a larger net gift than giving three and receiving nothing. It neither prices charity nor identifies the numerical difference with moral worth. -/
theorem a_small_reception_after_a_large_gift_can_leave_a_larger_net_gift_than_an_unaccompanied_smaller_donation
    {A : Type}
    (outcome : A → Nat)
    (relinquishesAll givesPart : A)
    (first : outcome relinquishesAll = 10 - 1)
    (second : outcome givesPart = 3) :
    outcome givesPart < outcome relinquishesAll := a_ceteris_paribus_comparison_of_giving_and_receiving_does_not_rank_two_whole_lives_with_different_gifts outcome relinquishesAll givesPart first second

/-- II-II.187.4, arg. 4. Exodus warns about gifts affecting judgment and Proverbs speaks of the debtor’s dependence. Aquinas distinguishes a gift sought to increase wealth and food received without need, entitlement or useful work. A legitimate gift for subsistence lies outside those grounds. -/
theorem warnings_about_gifts_for_gain_do_not_extend_without_a_further_premise_to_every_gift_of_support
    {A : Type}
    (enrich owed useful gratuitousRisk : A → Prop)
    (support : A)
    (necessary : ¬ enrich support ∧ owed support)
    (diagnosis : ∀ a, gratuitousRisk a → enrich a ∨ (¬ owed a ∧ ¬ useful a)) :
    ¬ gratuitousRisk support := fun h => (diagnosis _ h).elim necessary.1 (fun gratuitous => gratuitous.1 necessary.2)

/-- II-II.187.4, ad 4. The proof records the limited grounds actually invoked. Entitlement to subsistence is relevant to the suggested danger, and its presence defeats the inference on just those grounds. -/
theorem being_entitled_to_the_gift_and_seeking_no_enrichment_excludes_the_two_stated_grounds_of_the_warning
    {A : Type}
    (enrich owed useful gratuitousRisk : A → Prop)
    (support : A)
    (necessary : ¬ enrich support ∧ owed support)
    (diagnosis : ∀ a, gratuitousRisk a → enrich a ∨ (¬ owed a ∧ ¬ useful a)) :
    ¬ gratuitousRisk support := warnings_about_gifts_for_gain_do_not_extend_without_a_further_premise_to_every_gift_of_support enrich owed useful gratuitousRisk support necessary diagnosis

/-- II-II.187.4, arg. 5. The objection cites Paul’s waiver of support. Under the account of this reply, when the need and use are manifest the hostile reception has a different cause. When the need is obscure, concern for weaker observers can remain. -/
theorem pauls_waiver_to_spare_the_weak_requires_a_distinction_between_scandal_from_weakness_and_hostility_to_a_manifest_good
    {A : Type}
    (evident weakOffense hostility : A → Prop)
    (evidentCase obscureCase : A)
    (clarity : evident evidentCase)
    (adverse : hostility evidentCase)
    (unknown : weakOffense obscureCase)
    (distinction : ∀ a, evident a → ¬ weakOffense a) :
    hostility evidentCase ∧ ¬ weakOffense evidentCase ∧ weakOffense obscureCase := ⟨adverse,distinction _ clarity,unknown⟩

/-- II-II.187.4, ad 5. Aquinas also observes that the same problem can arise where a person lives idly on common possessions. The relevant distinction is the public intelligibility and use of support, whichever form the resources take. -/
theorem manifest_need_and_utility_change_the_relevance_of_the_weak_observers_offense_to_the_reception_of_alms
    {A : Type}
    (evident weakOffense hostility : A → Prop)
    (evidentCase obscureCase : A)
    (clarity : evident evidentCase)
    (adverse : hostility evidentCase)
    (unknown : weakOffense obscureCase)
    (distinction : ∀ a, evident a → ¬ weakOffense a) :
    hostility evidentCase ∧ ¬ weakOffense evidentCase ∧ weakOffense obscureCase := pauls_waiver_to_spare_the_weak_requires_a_distinction_between_scandal_from_weakness_and_hostility_to_a_manifest_good evident weakOffense hostility evidentCase obscureCase clarity adverse unknown distinction

/-- II-II.187.4, s. c.. Gregory’s Dialogues relates that Romanus supplied Benedict during his retreat. Aquinas offers an exemplary case of lawful support for an able-bodied person. The inference requires the evaluation of the cited conduct as lawful along with the historical example. -/
theorem gregorys_account_of_benedict_being_supported_by_romanus_supplies_a_case_outside_the_proposed_universal_prohibition
    {P : Type}
    (able receives supportedLawfully : P → Prop)
    (benedict : P)
    (narrative : able benedict ∧ receives benedict)
    (exemplarLife : supportedLawfully benedict) :
    ¬ (∀ p, able p → receives p → ¬ supportedLawfully p) := fun all => all _ narrative.1 narrative.2 exemplarLife

/-- II-II.187.5, arg. 1. Augustine describes wandering hypocrites who make a financial return from a claim of holiness. Aquinas reads their purpose as the ground of the condemnation. A beneficial request outside that purpose gives an instance beyond the quoted class. -/
theorem augustines_case_of_feigned_holiness_for_gain_does_not_classify_every_request_for_assistance
    {A : Type}
    (asks forGain condemnedForGain : A → Prop)
    (sham studyGrant : A)
    (hypocrite : asks sham ∧ forGain sham)
    (useful : asks studyGrant ∧ ¬ forGain studyGrant)
    (scope : ∀ a, condemnedForGain a ↔ asks a ∧ forGain a) :
    condemnedForGain sham ∧ ¬ condemnedForGain studyGrant := ⟨(scope _).2 hypocrite,fun h => useful.2 ((scope _).1 h).2⟩

/-- II-II.187.5, ad 1. The reply identifies avarice as the operative qualification. The difference in purpose blocks an inference about all requests; it gives no approval to feigned holiness. -/
theorem a_request_for_a_useful_work_can_lie_outside_augustines_specific_condemnation_of_gainful_hypocrisy
    {A : Type}
    (asks forGain condemnedForGain : A → Prop)
    (sham studyGrant : A)
    (hypocrite : asks sham ∧ forGain sham)
    (useful : asks studyGrant ∧ ¬ forGain studyGrant)
    (scope : ∀ a, condemnedForGain a ↔ asks a ∧ forGain a) :
    condemnedForGain sham ∧ ¬ condemnedForGain studyGrant := augustines_case_of_feigned_holiness_for_gain_does_not_classify_every_request_for_assistance asks forGain condemnedForGain sham studyGrant hypocrite useful scope

/-- II-II.187.5, arg. 2. The first gloss explains the prohibition of coveting another’s goods. The second attacks a desire to live in idleness. A useful work requiring assistance and undertaken without covetousness meets neither objection on its stated terms. -/
theorem the_two_thessalonian_glosses_address_covetous_requesting_and_idleness_under_different_conditions
    {A : Type}
    (covets useful idle censured : A → Prop)
    (work : A)
    (service : useful work ∧ ¬ covets work)
    (idleness : ∀ a, useful a → ¬ idle a)
    (grounds : ∀ a, censured a → covets a ∨ idle a) :
    ¬ idle work ∧ ¬ censured work := ⟨idleness _ service.1,fun h => (grounds _ h).elim service.2 (idleness _ service.1)⟩

/-- II-II.187.5, ad 2. Aquinas defines the opposite of idleness here by actual usefulness. A public work can supply that condition even if it gives no wage to its author. -/
theorem a_useful_and_uncovetous_request_falls_outside_both_the_cited_grounds_of_blame
    {A : Type}
    (covets useful idle censured : A → Prop)
    (work : A)
    (service : useful work ∧ ¬ covets work)
    (idleness : ∀ a, useful a → ¬ idle a)
    (grounds : ∀ a, censured a → covets a ∨ idle a) :
    ¬ idle work ∧ ¬ censured work := the_two_thessalonian_glosses_address_covetous_requesting_and_idleness_under_different_conditions covets useful idle censured work service idleness grounds

/-- II-II.187.5, arg. 3. The objection reads Deuteronomy 15 as prohibiting the needy person from requesting help. Aquinas reads it as binding the rich against a refusal that forces others into destitution. The civil penalty he discusses further specifies able persons asking without use or necessity. -/
theorem a_command_to_the_rich_to_prevent_destitution_has_a_different_subject_from_a_prohibition_addressed_to_the_person_in_need
    {P : Type}
    (mustRelieve permittedToAsk : P → Prop)
    (donor recipient : P)
    (duty : mustRelieve donor)
    (request : permittedToAsk recipient) :
    mustRelieve donor ∧ ¬ (∀ p, ¬ permittedToAsk p) := ⟨duty,fun all => all _ request⟩

/-- II-II.187.5, ad 3. A model gives the donor an obligation to relieve the need and the recipient permission to ask. Those two propositions are jointly consistent and exclude the suggested universal prohibition on requests. -/
theorem deuteronomys_rule_about_preventing_destitution_can_bind_a_donor_while_the_person_in_need_may_request_assistance
    {P : Type}
    (mustRelieve permittedToAsk : P → Prop)
    (donor recipient : P)
    (duty : mustRelieve donor)
    (request : permittedToAsk recipient) :
    mustRelieve donor ∧ ¬ (∀ p, ¬ permittedToAsk p) := a_command_to_the_rich_to_prevent_destitution_has_a_different_subject_from_a_prohibition_addressed_to_the_person_in_need mustRelieve permittedToAsk donor recipient duty request

/-- II-II.187.5, arg. 4. The objection joins Damascene on shame to Ambrose on the reluctance to ask. Aquinas distinguishes a socially humiliating condition from moral dishonor. The earlier example of support needed to pursue study gives both humility of appearance and a permissible end. -/
theorem the_shame_associated_with_an_external_lack_does_not_prove_that_the_request_is_dishonest
    {A : Type}
    (humble supportsStudy permissible : A → Prop)
    (request : A)
    (outward : humble request)
    (study : supportsStudy request)
    (warranted : ∀ a, supportsStudy a → permissible a) :
    ∃ a, humble a ∧ permissible a := Aquinas.WorksOfTheReligious.the_humiliation_of_asking_does_not_exclude_a_lawful_purpose humble supportsStudy permissible request outward study warranted

/-- II-II.187.5, ad 4. The reply compares poverty or infirmity as an exterior deficiency with moral fault. The earlier case supplies a request that can be both humiliating and lawful. -/
theorem a_lawful_request_for_study_supplies_a_case_of_exterior_humiliation_without_moral_dishonor
    {A : Type}
    (humble supportsStudy permissible : A → Prop)
    (request : A)
    (outward : humble request)
    (study : supportsStudy request)
    (warranted : ∀ a, supportsStudy a → permissible a) :
    ∃ a, humble a ∧ permissible a := the_shame_associated_with_an_external_lack_does_not_prove_that_the_request_is_dishonest humble supportsStudy permissible request outward study warranted

/-- II-II.187.5, arg. 5. The gloss on Second Timothy 2 calls the allowance of a Gospel worker a right. The requested good and the way the worker elects to ask for it differ. A person can hold a right to the good while choosing a request that does not insist on enforcing the right. -/
theorem having_a_right_to_support_does_not_prevent_requesting_the_same_good_as_a_free_gift
    {P : Type}
    (entitled gratuitousRequest insists : P → Prop)
    (preacher : P)
    (right : entitled preacher)
    (choice : gratuitousRequest preacher)
    (manner : ∀ p, gratuitousRequest p → ¬ insists p) :
    entitled preacher ∧ ¬ (∀ p, entitled p → insists p) := ⟨right,fun all => manner _ choice (all _ right)⟩

/-- II-II.187.5, ad 5. The reply allows asking for what is due as a gratuitous gift for a further benefit. The distinction preserves the entitlement while removing the inference that its holder must demand it as due. -/
theorem the_preachers_choice_to_ask_gratuitously_can_leave_the_underlying_right_to_support_intact
    {P : Type}
    (entitled gratuitousRequest insists : P → Prop)
    (preacher : P)
    (right : entitled preacher)
    (choice : gratuitousRequest preacher)
    (manner : ∀ p, gratuitousRequest p → ¬ insists p) :
    entitled preacher ∧ ¬ (∀ p, entitled p → insists p) := having_a_right_to_support_does_not_prevent_requesting_the_same_good_as_a_free_gift entitled gratuitousRequest insists preacher right choice manner

/-- II-II.187.5, s. c.. Lombard’s Great Gloss on Vulgate Psalm 39:18 identifies the speaker as Christ speaking in the form of a servant and distinguishes asking another from lacking sufficiency. At Psalm 69:6 it distinguishes petition and insufficient resources again. The two descriptions in the cited case establish both predicates without an equivalence for all poor persons. -/
theorem the_two_psalm_glosses_supply_different_predicates_for_the_poor_speaker_who_asks
    {P : Type}
    (asks lacks calledMendicant calledPoor : P → Prop)
    (speaker silentPoor : P)
    (voice : asks speaker ∧ lacks speaker)
    (contrastingCase : lacks silentPoor ∧ ¬ asks silentPoor)
    (firstGloss : ∀ p, calledMendicant p ↔ asks p)
    (secondGloss : ∀ p, calledPoor p ↔ lacks p) :
    (calledMendicant speaker ∧ calledPoor speaker) ∧ ¬ (∀ p, calledPoor p → calledMendicant p) := ⟨⟨(firstGloss _).2 voice.1,(secondGloss _).2 voice.2⟩,fun all => contrastingCase.2 ((firstGloss _).1 (all _ ((secondGloss _).2 contrastingCase.1)))⟩

/-- II-II.187.6, arg. 1. The objection cites the warning about false prophets and sheep’s clothing. Augustine’s reply preserves the genuine case alongside its imitation. A false bearer of the sign does not establish that all bearers are false. -/
theorem a_false_professors_use_of_an_outward_sign_does_not_make_every_use_of_that_sign_false
    {P : Type}
    (sign sincere : P → Prop)
    (trueBearer falseBearer : P)
    (genuine : sign trueBearer ∧ sincere trueBearer)
    (imitation : sign falseBearer ∧ ¬ sincere falseBearer) :
    ¬ (∀ p, sign p → sincere p) ∧ ¬ (∀ p, sign p → ¬ sincere p) := ⟨fun all => imitation.2 (all _ imitation.1),fun all => all _ genuine.1 genuine.2⟩

/-- II-II.187.6, ad 1. Aquinas interprets ordinary religious dress as capable of signifying disregard of worldly glory. The bad example shows that the sign is not infallible evidence of the wearer’s intention. -/
theorem augustines_comparison_requires_preserving_both_the_genuine_bearer_of_the_sign_and_the_false_one
    {P : Type}
    (sign sincere : P → Prop)
    (trueBearer falseBearer : P)
    (genuine : sign trueBearer ∧ sincere trueBearer)
    (imitation : sign falseBearer ∧ ¬ sincere falseBearer) :
    ¬ (∀ p, sign p → sincere p) ∧ ¬ (∀ p, sign p → ¬ sincere p) := a_false_professors_use_of_an_outward_sign_does_not_make_every_use_of_that_sign_false sign sincere trueBearer falseBearer genuine imitation

/-- II-II.187.6, arg. 2. Jerome warns Nepotian about display through calculated plainness as well as costly apparel. Aquinas identifies the intention of seeking glory as the qualification in this part of the warning. Another wearer with the same dress may lack that intention. -/
theorem jeromes_warning_about_rough_dress_for_human_glory_cannot_be_applied_from_the_cloth_alone
    {P : Type}
    (plain seeksPraise withinWarning : P → Prop)
    (humble vain : P)
    (first : plain humble ∧ ¬ seeksPraise humble)
    (second : plain vain ∧ seeksPraise vain)
    (scope : ∀ p, withinWarning p ↔ plain p ∧ seeksPraise p) :
    withinWarning vain ∧ ¬ withinWarning humble := ⟨(scope _).2 second,fun h => first.2 ((scope _).1 h).2⟩

/-- II-II.187.6, ad 2. The reply confines the stated rebuke to the purpose for which the dress is worn. The proof identifies how an outwardly similar case falls outside it. -/
theorem seeking_human_glory_is_the_condition_distinguishing_the_case_addressed_to_nepotian
    {P : Type}
    (plain seeksPraise withinWarning : P → Prop)
    (humble vain : P)
    (first : plain humble ∧ ¬ seeksPraise humble)
    (second : plain vain ∧ seeksPraise vain)
    (scope : ∀ p, withinWarning p ↔ plain p ∧ seeksPraise p) :
    withinWarning vain ∧ ¬ withinWarning humble := jeromes_warning_about_rough_dress_for_human_glory_cannot_be_applied_from_the_cloth_alone plain seeksPraise withinWarning humble vain first second scope

/-- II-II.187.6, arg. 3. Matthew 6 and Augustine support the objection to ostentatious penitence. Aquinas distinguishes attracting notice from making the notice one’s end. A public profession may be recognizable without that intention. -/
theorem being_seen_and_acting_in_order_to_be_seen_have_different_truth_conditions
    {A : Type}
    (conspicuous seeksNotice signOfProfession : A → Prop)
    (habit : A)
    (visible : conspicuous habit)
    (purpose : signOfProfession habit ∧ ¬ seeksNotice habit) :
    signOfProfession habit ∧ ¬ (∀ a, conspicuous a → seeksNotice a) := ⟨purpose.1,fun all => purpose.2 (all _ visible)⟩

/-- II-II.187.6, ad 3. Chrysostom observes that unusual gestures attract attention; Augustine directs judgment to the person’s other works. An outwardly visible sign of profession can have an end different from attracting admiration. -/
theorem a_public_sign_of_profession_can_attract_attention_while_the_person_has_another_end_in_wearing_it
    {A : Type}
    (conspicuous seeksNotice signOfProfession : A → Prop)
    (habit : A)
    (visible : conspicuous habit)
    (purpose : signOfProfession habit ∧ ¬ seeksNotice habit) :
    signOfProfession habit ∧ ¬ (∀ a, conspicuous a → seeksNotice a) := being_seen_and_acting_in_order_to_be_seen_have_different_truth_conditions conspicuous seeksNotice signOfProfession habit visible purpose

/-- II-II.187.6, s. c.. Hebrews 11 presents persons in rough clothing, Elijah among the examples given by the gloss. The canonical prohibition of mockery supplies the normative premise applied to such a wearer. The clothing itself confers no permission to ridicule. -/
theorem hebrews_and_the_canon_on_mockery_of_plain_dress_present_a_wearer_whom_it_is_wrong_to_ridicule
    {P : Type}
    (plainlyDressed exemplar mayMock : P → Prop)
    (witness : P)
    (hebrews : plainlyDressed witness ∧ exemplar witness)
    (canon : ∀ p, plainlyDressed p → exemplar p → ¬ mayMock p) :
    plainlyDressed witness ∧ ¬ mayMock witness := ⟨hebrews.1,canon _ hebrews.1 hebrews.2⟩

end Aquinas.AlmsRequestsAndTheInterpretationOfAnOutwardSignDisputed
