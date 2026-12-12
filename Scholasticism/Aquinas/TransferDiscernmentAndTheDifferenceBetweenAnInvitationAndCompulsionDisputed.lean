import Scholasticism.Aquinas.FormationTheClaimsOfParentsAndTheDurationOfPastoralCareDisputed

namespace Aquinas.TransferDiscernmentAndTheDifferenceBetweenAnInvitationAndCompulsionDisputed

/-- II-II.189.8, arg. 1. Hebrews 10 and its gloss are read in the objection as applying to any transfer from a community. Aquinas distinguishes seeking a reputation for righteousness from seeking actual improvement. The appearance of departure does not decide which purpose obtains. -/
theorem the_gloss_on_hebrews_rebukes_leaving_to_appear_just_which_has_an_end_distinct_from_seeking_growth_in_justice
    {A : Type}
    (transfers seeksAppearance seeksJustice : A → Prop)
    (presumption devotion : A)
    (first : transfers presumption ∧ seeksAppearance presumption)
    (second : transfers devotion ∧ seeksJustice devotion ∧ ¬ seeksAppearance devotion) :
    (∃ a, transfers a ∧ seeksAppearance a) ∧ (∃ a, transfers a ∧ seeksJustice a) ∧ ¬ (∀ a, transfers a → seeksAppearance a) := ⟨⟨_,first⟩,⟨_,second.1,second.2.1⟩,fun all => second.2.2 (all _ second.1)⟩

/-- II-II.189.8, ad 1. Lack of a presumption of superiority matters to the scope of the warning. The formal result distinguishes objects of intention; it does not guarantee the success of a particular transfer. -/
theorem seeking_to_become_more_just_and_seeking_to_appear_more_just_supply_different_intentions_for_a_similar_transfer
    {A : Type}
    (transfers seeksAppearance seeksJustice : A → Prop)
    (presumption devotion : A)
    (first : transfers presumption ∧ seeksAppearance presumption)
    (second : transfers devotion ∧ seeksJustice devotion ∧ ¬ seeksAppearance devotion) :
    (∃ a, transfers a ∧ seeksAppearance a) ∧ (∃ a, transfers a ∧ seeksJustice a) ∧ ¬ (∀ a, transfers a → seeksAppearance a) := the_gloss_on_hebrews_rebukes_leaving_to_appear_just_which_has_an_end_distinct_from_seeking_growth_in_justice transfers seeksAppearance seeksJustice presumption devotion first second

/-- II-II.189.8, arg. 2. The objection treats the relative strictness of the rules as sufficient. Aquinas distinguishes communities of lay monks from those whose monks are clerics serving the sacred mysteries. The comparison changes when the liturgical work proper to the canons is added or removed. -/
theorem a_ranking_by_strictness_does_not_alone_resolve_a_transfer_between_regular_canons_and_monks
    {C : Type}
    (sameOffice stricter : C → C → Prop)
    (clericalMonks layMonks canons : C)
    (first : stricter clericalMonks canons ∧ sameOffice clericalMonks canons)
    (second : stricter layMonks canons ∧ ¬ sameOffice layMonks canons) :
    (∃ c, stricter c canons ∧ sameOffice c canons) ∧ ¬ (∀ c, stricter c canons → sameOffice c canons) := ⟨⟨_,first⟩,fun all => second.2 (all _ second.1)⟩

/-- II-II.189.8, ad 2. The reply to the decretal combines work and observance. Two communities can match in liturgical work while differing in observance, or they can differ in work itself. The inequality of one feature cannot settle the whole comparison. -/
theorem the_clerical_or_lay_character_of_the_monastic_house_changes_the_comparison_under_the_cited_decrees
    {C : Type}
    (sameOffice stricter : C → C → Prop)
    (clericalMonks layMonks canons : C)
    (first : stricter clericalMonks canons ∧ sameOffice clericalMonks canons)
    (second : stricter layMonks canons ∧ ¬ sameOffice layMonks canons) :
    (∃ c, stricter c canons ∧ sameOffice c canons) ∧ ¬ (∀ c, stricter c canons → sameOffice c canons) := a_ranking_by_strictness_does_not_alone_resolve_a_transfer_between_regular_canons_and_monks sameOffice stricter clericalMonks layMonks canons first second

/-- II-II.189.8, arg. 3. The objection reasons from a prior vow and the permission for some transfers to a duty of transferring. Aquinas distinguishes the strength of the bond from the ranking of the observance it concerns. His historical comparison with the effects on marriage illustrates those different dimensions. -/
theorem a_prior_simple_vow_to_a_more_exact_rule_need_not_override_a_present_solemn_engagement
    {V : Type}
    (stricterObject strongerBond : V → V → Prop)
    (simple solemn : V)
    (observance : stricterObject simple solemn)
    (bond : strongerBond solemn simple)
    (asymmetric : ∀ x y, strongerBond x y → ¬ strongerBond y x) :
    stricterObject simple solemn ∧ ¬ strongerBond simple solemn := ⟨observance,asymmetric _ _ bond⟩

/-- II-II.189.8, ad 3. Under the priority of solemn over simple engagement specified by the reply, the earlier promise to a stricter observance cannot of itself impose transfer after solemn profession elsewhere. -/
theorem a_more_demanding_object_of_a_vow_can_be_attached_to_the_less_binding_of_two_forms_of_commitment
    {V : Type}
    (stricterObject strongerBond : V → V → Prop)
    (simple solemn : V)
    (observance : stricterObject simple solemn)
    (bond : strongerBond solemn simple)
    (asymmetric : ∀ x y, strongerBond x y → ¬ strongerBond y x) :
    stricterObject simple solemn ∧ ¬ strongerBond simple solemn := a_prior_simple_vow_to_a_more_exact_rule_need_not_override_a_present_solemn_engagement stricterObject strongerBond simple solemn observance bond asymmetric

/-- II-II.189.8, s. c.. The historical decree permits consecrated women to change monasteries for the spiritual benefit attached to a stricter life. One case satisfying the conditions and allowed by authority establishes the limited possibility asserted in the counterargument. -/
theorem the_permission_given_in_the_cited_synod_for_a_specific_transfer_qualifies_a_universal_prohibition
    {A : Type}
    (spirituallyBeneficial permitted : A → Prop)
    (transfer : A)
    (purpose : spirituallyBeneficial transfer)
    (synod : ∀ a, spirituallyBeneficial a → permitted a) :
    ∃ a, spirituallyBeneficial a ∧ permitted a := ⟨_,purpose,synod _ purpose⟩

/-- II-II.189.9, arg. 1. Benedict and Cassian require testing those who come forward. The objection treats prior encouragement as a waiver of that test. An invited candidate still subject to probation gives a counterexample to that premise. -/
theorem encouraging_an_applicant_to_consider_entry_can_leave_the_full_period_of_probation_in_place
    {P : Type}
    (invited mustTry admittedWithoutTrial : P → Prop)
    (applicant : P)
    (encouragement : invited applicant)
    (rule : mustTry applicant)
    (distinction : ∀ p, mustTry p → ¬ admittedWithoutTrial p) :
    invited applicant ∧ ¬ (∀ p, invited p → admittedWithoutTrial p) := ⟨encouragement,fun all => distinction _ rule (all _ encouragement)⟩

/-- II-II.189.9, ad 1. The reply distinguishes initiation of the inquiry from acceptance of a permanent undertaking. An applicant can experience the demands of a community during the remaining trial. -/
theorem the_probation_prescribed_by_benedict_is_compatible_with_a_person_having_been_invited_to_consider_the_community
    {P : Type}
    (invited mustTry admittedWithoutTrial : P → Prop)
    (applicant : P)
    (encouragement : invited applicant)
    (rule : mustTry applicant)
    (distinction : ∀ p, mustTry p → ¬ admittedWithoutTrial p) :
    invited applicant ∧ ¬ (∀ p, invited p → admittedWithoutTrial p) := encouraging_an_applicant_to_consider_entry_can_leave_the_full_period_of_probation_in_place invited mustTry admittedWithoutTrial applicant encouragement rule distinction

/-- II-II.189.9, arg. 2. The objection generalizes the rebuke in Matthew 23 to everyone who invites another person to religious life. Aquinas reports Hilary’s historical reading and Jerome’s reading about corrupt teachers whose conduct gives a bad example. The checked argument concerns the scope of Jerome’s explanation. -/
theorem the_rebuke_in_matthew_twenty_three_can_turn_on_a_teachers_bad_example_and_the_harm_to_the_learner
    {A : Type}
    (invites badExample harms condemnedHere : A → Prop)
    (first second : A)
    (warning : invites first ∧ badExample first ∧ harms first)
    (other : invites second ∧ ¬ badExample second)
    (scope : ∀ a, condemnedHere a ↔ invites a ∧ badExample a ∧ harms a) :
    condemnedHere first ∧ ¬ (∀ a, invites a → condemnedHere a) := ⟨(scope _).2 warning,fun all => other.2 (((scope _).1 (all _ other.1)).2.1)⟩

/-- II-II.189.9, ad 2. Under this reading the reply’s criticism attaches to an invitation accompanied by a bad example that leaves the learner worse off. The inference to every invitation requires an independent assertion that this happens in every case. -/
theorem jeromes_reading_requires_the_bad_example_that_makes_the_person_invited_worse_off
    {A : Type}
    (invites badExample harms condemnedHere : A → Prop)
    (first second : A)
    (warning : invites first ∧ badExample first ∧ harms first)
    (other : invites second ∧ ¬ badExample second)
    (scope : ∀ a, condemnedHere a ↔ invites a ∧ badExample a ∧ harms a) :
    condemnedHere first ∧ ¬ (∀ a, invites a → condemnedHere a) := the_rebuke_in_matthew_twenty_three_can_turn_on_a_teachers_bad_example_and_the_harm_to_the_learner invites badExample harms condemnedHere first second warning other scope

/-- II-II.189.9, arg. 3. The objection notes that a person may already be promised to another community. Aquinas distinguishes someone unbound who might profit in the less rigorous setting from someone already bound by vow or oath. For the latter he expressly requires a special evident cause and dispensation. -/
theorem a_prior_vow_sets_a_condition_on_an_invitation_to_a_different_community
    {A : Type}
    (specialCause dispensed permitted : A → Prop)
    (invitation : A)
    (grounds : specialCause invitation)
    (existingBond : ¬ dispensed invitation)
    (authority : ∀ a, permitted a → specialCause a ∧ dispensed a) :
    specialCause invitation ∧ ¬ permitted invitation := ⟨grounds,fun h => existingBond ((authority _ h).2)⟩

/-- II-II.189.9, ad 3. The formal argument applies these two necessary conditions to the latter case. A claim of benefit alone does not establish the lawfulness of disregarding an earlier obligation. -/
theorem an_evident_reason_without_the_required_dispensation_does_not_itself_release_an_existing_vow
    {A : Type}
    (specialCause dispensed permitted : A → Prop)
    (invitation : A)
    (grounds : specialCause invitation)
    (existingBond : ¬ dispensed invitation)
    (authority : ∀ a, permitted a → specialCause a ∧ dispensed a) :
    specialCause invitation ∧ ¬ permitted invitation := a_prior_vow_sets_a_condition_on_an_invitation_to_a_different_community specialCause dispensed permitted invitation grounds existingBond authority

/-- II-II.189.9, s. c.. Exodus 26:3 describes two groups of tabernacle curtains joined to one another. Aquinas gives the medieval formulation that one curtain draws another, which is also used in Hugh of Saint-Cher’s exposition of Psalm 33. The transfer to a relation of moral assistance requires an interpretation of the curtains as persons and their conjunction as mutual aid. -/
theorem the_joined_curtains_in_exodus_support_an_argument_about_mutual_assistance_only_with_a_typological_reading
    {C P : Type}
    (signifies : C → P)
    (joined : C → C → Prop)
    (shouldAssist : P → P → Prop)
    (first second : C)
    (tabernacle : joined first second)
    (spiritualReading : ∀ a d, joined a d → shouldAssist (signifies a) (signifies d)) :
    ∃ x y, shouldAssist x y := ⟨_,_,spiritualReading _ _ tabernacle⟩

/-- II-II.189.10, arg. 1. First John 4 calls for testing spirits and Acts 5 supplies the objection about a purpose that later dissolves. Aquinas distinguishes the receiving community’s uncertainty about an applicant’s sincerity from the applicant’s judgment about the good of a sincere undertaking. -/
theorem the_communitys_need_to_test_an_applicants_purpose_does_not_make_the_goodness_of_the_end_itself_uncertain
    {D : Type}
    (settled needsTest : D → Prop)
    (endOfLife sincerity : D)
    (standing : settled endOfLife)
    (examination : needsTest sincerity)
    (rule : ∀ d, needsTest d → ¬ settled d) :
    settled endOfLife ∧ ¬ settled sincerity ∧ endOfLife ≠ sincerity := ⟨standing,rule _ examination,fun eq => rule _ examination (eq ▸ standing)⟩

/-- II-II.189.10, ad 1. The reply also distinguishes a later change of will from the original intention. The formal result assigns uncertainty about sincerity and a settled judgment about the end to distinct objects of inquiry. -/
theorem the_receiver_can_have_a_genuine_question_about_sincerity_when_the_goodness_of_the_proposed_end_is_settled
    {D : Type}
    (settled needsTest : D → Prop)
    (endOfLife sincerity : D)
    (standing : settled endOfLife)
    (examination : needsTest sincerity)
    (rule : ∀ d, needsTest d → ¬ settled d) :
    settled endOfLife ∧ ¬ settled sincerity ∧ endOfLife ≠ sincerity := the_communitys_need_to_test_an_applicants_purpose_does_not_make_the_goodness_of_the_end_itself_uncertain settled needsTest endOfLife sincerity standing examination rule

/-- II-II.189.10, arg. 2. The objection cites Proverbs 25 on consulting a friend about one’s affair. Aquinas appeals to Cyril’s reading of Luke 9 and the possibility that a relative may oppose the person’s spiritual good. Seeking suitable counsel is compatible with excluding an unsuitable adviser. -/
theorem the_proverb_about_consulting_a_friend_does_not_require_every_acquaintance_to_judge_a_vocation
    {P : Type}
    (close suitable : P → Prop)
    (faithful obstructive : P)
    (support : close faithful ∧ suitable faithful)
    (opposition : close obstructive ∧ ¬ suitable obstructive) :
    (∃ p, close p ∧ suitable p) ∧ ¬ (∀ p, close p → suitable p) := ⟨⟨_,support⟩,fun all => opposition.2 (all _ opposition.1)⟩

/-- II-II.189.10, ad 2. The argument concerns fitness for this decision, assessed by the adviser’s concern for the person’s good. It does not exclude family members as a class. -/
theorem consultation_with_fitting_friends_is_compatible_with_excluding_an_adviser_who_intends_to_frustrate_the_good_in_question
    {P : Type}
    (close suitable : P → Prop)
    (faithful obstructive : P)
    (support : close faithful ∧ suitable faithful)
    (opposition : close obstructive ∧ ¬ suitable obstructive) :
    (∃ p, close p ∧ suitable p) ∧ ¬ (∀ p, close p → suitable p) := the_proverb_about_consulting_a_friend_does_not_require_every_acquaintance_to_judge_a_vocation close suitable faithful obstructive support opposition

/-- II-II.189.10, arg. 3. The objection invokes the builder who calculates whether the resources are available. Aquinas grants a practical inquiry while distinguishing it from doubt about the end’s goodness. The earlier result states the logical compatibility of those judgments. -/
theorem the_cost_of_the_tower_in_luke_requires_a_practical_judgment_that_does_not_reopen_every_question_about_the_end
    {D : Type}
    (settled toConsider : D → Prop)
    (goal resources : D)
    (endGood : settled goal)
    (estimate : toConsider resources)
    (limit : ∀ d, toConsider d → ¬ settled d) :
    settled goal ∧ ¬ settled resources := Aquinas.EntranceAndCommitment.certainty_about_an_end_can_leave_room_for_counsel_about_its_means settled toConsider goal resources endGood estimate limit

/-- II-II.189.10, ad 3. Augustine’s letter to Laetus takes the cost as renunciation. The practical question is whether this person’s proposed action really supplies what the undertaking requires. The reply also invokes Augustine’s Confessions and the aid of grace, which are additional theological grounds of encouragement. -/
theorem augustines_reading_of_the_tower_distinguishes_wanting_the_means_from_having_actually_supplied_them
    {P : Type}
    (wantsMeans actuallyRenounces meetsCondition : P → Prop)
    (first second : P)
    (sincere : wantsMeans first ∧ actuallyRenounces first)
    (incomplete : wantsMeans second ∧ ¬ actuallyRenounces second)
    (condition : ∀ p, meetsCondition p ↔ actuallyRenounces p) :
    meetsCondition first ∧ ¬ (∀ p, wantsMeans p → meetsCondition p) := ⟨(condition _).2 sincere.2,fun all => incomplete.2 ((condition _).1 (all _ incomplete.1))⟩

/-- II-II.189.10, s. c.. Matthew 4 describes the prompt response of Peter and Andrew. Chrysostom takes that promptness as a feature of their obedience. The example contradicts an unrestricted demand for a long delay before every response. -/
theorem the_prompt_response_of_peter_and_andrew_gives_a_case_without_protracted_prior_consultation
    {P : Type}
    (called respondedPromptly lengthyDelay : P → Prop)
    (peter andrew : P)
    (first : called peter ∧ respondedPromptly peter)
    (second : called andrew ∧ respondedPromptly andrew)
    (promptness : ∀ p, respondedPromptly p → ¬ lengthyDelay p) :
    (¬ lengthyDelay peter ∧ ¬ lengthyDelay andrew) ∧ ¬ (∀ p, called p → lengthyDelay p) := ⟨⟨promptness _ first.2,promptness _ second.2⟩,fun all => promptness _ first.2 (all _ first.1)⟩

end Aquinas.TransferDiscernmentAndTheDifferenceBetweenAnInvitationAndCompulsionDisputed
