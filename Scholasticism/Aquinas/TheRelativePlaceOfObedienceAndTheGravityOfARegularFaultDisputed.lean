import Scholasticism.Aquinas.ContinenceObedienceTheVowAndTheWholeOfferingDisputed

namespace Aquinas.TheRelativePlaceOfObedienceAndTheGravityOfARegularFaultDisputed

/-- II-II.186.8, arg. 1. The objection argues from the absence of an equally explicit counsel of obedience alongside the command to sell. The reply takes following Christ to include accepting his direction. With both words of Matthew retained, explicit mention of poverty supplies no exclusion. -/
theorem matthews_explicit_counsel_of_poverty_does_not_exclude_an_additional_requirement_within_the_command_to_follow
    {A : Type}
    (called acceptsDirection : A → Prop)
    (relinquish follow : A)
    (sell : called relinquish)
    (discipleship : called follow)
    (interpretation : called follow → acceptsDirection follow) :
    called relinquish ∧ acceptsDirection follow := ⟨sell,interpretation discipleship⟩

/-- II-II.186.8, ad 1. Jerome’s reading of Peter stresses the addition that the disciples followed. The proof extracts the distinct practical component under the stated interpretation of following. -/
theorem peters_addition_that_the_disciples_followed_supplies_the_direction_of_will_distinct_from_the_relinquishment_of_property
    {A : Type}
    (called acceptsDirection : A → Prop)
    (relinquish follow : A)
    (sell : called relinquish)
    (discipleship : called follow)
    (interpretation : called follow → acceptsDirection follow) :
    called relinquish ∧ acceptsDirection follow := matthews_explicit_counsel_of_poverty_does_not_exclude_an_additional_requirement_within_the_command_to_follow called acceptsDirection relinquish follow sell discipleship interpretation

/-- II-II.186.8, arg. 2. On a reading of Sirach 26 that takes the things weighed to be gold and silver, the comparison has a restricted domain. Obedience can be another object of comparison outside that domain. The reading does not decide its rank. -/
theorem sirachs_comparison_with_weighed_goods_does_not_order_continence_above_every_other_virtue
    {A : Type}
    (weighed : A → Prop)
    (rankedAbove : A → A → Prop)
    (continence silver obedience : A)
    (measurable : weighed silver)
    (comparison : ∀ a, weighed a → rankedAbove continence a)
    (qualifying : ¬ rankedAbove continence obedience) :
    rankedAbove continence silver ∧ ¬ (∀ a, rankedAbove continence a) := ⟨comparison _ measurable,fun all => qualifying (all _)⟩

/-- II-II.186.8, ad 2. Aquinas offers other interpretations, including a comparison with married chastity and a broad sense of abstinence from evil. In the reading of weighed goods the proof leaves space for a higher unweighed good. -/
theorem the_comparison_with_gold_and_silver_leaves_the_relative_place_of_obedience_undecided
    {A : Type}
    (weighed : A → Prop)
    (rankedAbove : A → A → Prop)
    (continence silver obedience : A)
    (measurable : weighed silver)
    (comparison : ∀ a, weighed a → rankedAbove continence a)
    (qualifying : ¬ rankedAbove continence obedience) :
    rankedAbove continence silver ∧ ¬ (∀ a, rankedAbove continence a) := sirachs_comparison_with_weighed_goods_does_not_order_continence_above_every_other_virtue weighed rankedAbove continence silver obedience measurable comparison qualifying

/-- II-II.186.8, arg. 3. The objection compares the canonical attachment of chastity and poverty with a possible exemption from one superior. The earlier account of an exempt community demonstrates an outstanding obligation of obedience after local exemption. -/
theorem exemption_from_this_superior_can_leave_the_obligation_of_obedience_in_force
    {P : Type}
    (owes : P → P → Prop)
    (religious localHead pontiff : P)
    (exemption : ¬ owes religious localHead)
    (remaining : owes religious pontiff) :
    ¬ owes religious localHead ∧ (∃ s, owes religious s) ∧ ¬ (∀ s, ¬ owes religious s) := Aquinas.ContinenceObedienceTheVowAndTheWholeOfferingDisputed.a_hermit_or_exempt_superior_can_still_have_an_obligation_to_an_authority_outside_the_immediate_community owes religious localHead pontiff exemption remaining

/-- II-II.186.8, ad 3. Aquinas distinguishes exemption from a lower superior from release from obedience in all matters of the profession. He locates a remaining relation in the pope’s own authority. -/
theorem a_person_still_bound_to_the_higher_authority_has_received_no_dispensation_from_obedience_as_such
    {P : Type}
    (owes : P → P → Prop)
    (religious localHead pontiff : P)
    (exemption : ¬ owes religious localHead)
    (remaining : owes religious pontiff) :
    ¬ owes religious localHead ∧ (∃ s, owes religious s) ∧ ¬ (∀ s, ¬ owes religious s) := exemption_from_this_superior_can_leave_the_obligation_of_obedience_in_force owes religious localHead pontiff exemption remaining

/-- II-II.186.8, s. c.. Gregory’s Moralia 35 contrasts what belongs to another offered in sacrifice with the gift of the agent’s own will in obedience. The inference uses an order on gifts together with an explicit rule transferring the order to their offerings. -/
theorem gregorys_comparison_ranks_the_offering_of_ones_own_will_by_the_worth_of_the_thing_offered
    {A G : Type}
    (gift : A → G)
    (greater : G → G → Prop)
    (preferred : A → A → Prop)
    (obedience sacrifice : A)
    (valuation : greater (gift obedience) (gift sacrifice))
    (transfer : ∀ a b, greater (gift a) (gift b) → preferred a b) :
    preferred obedience sacrifice := transfer _ _ valuation

/-- II-II.186.9, arg. 1. First Timothy 5 supplies an instance of breaking pledged faith. For a custom contained in a rule the earlier result gives a lapse lacking both an express command and a violation of a vow. The proof therefore gives a limit to this particular ground of gravity. -/
theorem the_apostles_example_of_broken_faith_requires_an_actual_breach_of_the_profession_to_apply_on_those_terms
    {A : Type}
    (inRule commanded breaches grave : A → Prop)
    (custom : A)
    (listed : inRule custom)
    (noOrder : ¬ commanded custom)
    (noBreach : ¬ breaches custom)
    (applies : ∀ a, grave a → commanded a ∨ breaches a) :
    ∃ a, inRule a ∧ ¬ grave a := Aquinas.ReligiousProfession.the_presence_of_a_practice_in_a_rule_does_not_alone_make_every_lapse_grave inRule commanded breaches grave custom listed noOrder noBreach applies

/-- II-II.186.9, ad 1. Aquinas specifies his own Order of Preachers. A transgression of certain observances incurs the assigned penalty of its kind. Negligence, disordered desire or contempt can introduce fault on another ground. Distinguishing the two grounds keeps the historical qualification. -/
theorem the_dominican_rule_can_assign_a_penalty_to_an_omission_while_its_occasion_introduces_a_different_ground_of_fault
    {A : Type}
    (assessedPenalty faultByStatute contempt faultFromMotive : A → Prop)
    (omission : A)
    (rule : assessedPenalty omission ∧ ¬ faultByStatute omission)
    (intention : contempt omission)
    (sourceOfFault : ∀ a, contempt a → faultFromMotive a) :
    assessedPenalty omission ∧ ¬ faultByStatute omission ∧ faultFromMotive omission := ⟨rule.1,rule.2,sourceOfFault _ intention⟩

/-- II-II.186.9, arg. 2. The objection treats a rule as law and infers the gravity of a breach from its presence in the text. The reply gives a civil analogy in which a statutory penalty is determinate and falls below the gravest sanction. -/
theorem a_public_statute_can_provide_a_determinate_penalty_without_imposing_the_gravest_sanction
    {A : Type}
    (written lesser greatest : A → Prop)
    (ordinance : A)
    (text : written ordinance)
    (tariff : lesser ordinance)
    (distinction : ∀ a, lesser a → ¬ greatest a) :
    written ordinance ∧ ¬ (∀ a, written a → greatest a) := ⟨text,fun all => distinction _ tariff (all _ text)⟩

/-- II-II.186.9, ad 2. Aquinas extends the distinction to ecclesiastical ordinances and the rule. For a written ordinance attaching a particular lesser penalty, the statement that every statutory breach incurs the greatest sanction is false. -/
theorem the_civil_comparison_distinguishes_a_provision_imposing_a_lesser_penalty_from_a_command_carrying_the_gravest_consequence
    {A : Type}
    (written lesser greatest : A → Prop)
    (ordinance : A)
    (text : written ordinance)
    (tariff : lesser ordinance)
    (distinction : ∀ a, lesser a → ¬ greatest a) :
    written ordinance ∧ ¬ (∀ a, written a → greatest a) := a_public_statute_can_provide_a_determinate_penalty_without_imposing_the_gravest_sanction written lesser greatest ordinance text tariff distinction

/-- II-II.186.9, arg. 3. The objection takes repetition to imply contempt. A model indexes lapses by any natural-numbered time and leaves refusal of authority false throughout. Frequency by itself cannot prove the cause of the acts.. -/
theorem even_a_repeated_failure_at_every_observed_time_does_not_logically_establish_refusal_of_the_rules_authority
:
    ∃ lapse refuses : Nat → Prop, (∀ t, lapse t) ∧ ¬ (∃ t, refuses t) :=
  ⟨fun _ => True, fun _ => False, fun _ => True.intro, fun ⟨_, h⟩ => h⟩

/-- II-II.186.9, ad 3. Aquinas gives refusal to submit as the motive in contempt, and anger as a different possible cause. Proverbs 18 is read dispositionally. Repetition can dispose a person to future contempt while a particular present lapse still has another cause. -/
theorem a_disposition_toward_future_contempt_can_coexist_with_a_present_lapse_from_anger
    {A : Type}
    (fromAnger refuses disposes contemptuous : A → Prop)
    (lapse : A)
    (occasion : fromAnger lapse ∧ disposes lapse)
    (submission : ¬ refuses lapse)
    (motive : ∀ a, contemptuous a → refuses a) :
    fromAnger lapse ∧ disposes lapse ∧ ¬ contemptuous lapse := ⟨occasion.1,occasion.2,fun h => submission (motive _ h)⟩

/-- II-II.186.9, s. c.. Gregory compares the religious life to a quiet harbor. Aquinas’s reductio requires a further practical premise that numerous observances, each carrying grave fault for any lapse, would make the state particularly perilous. On these two premises the universal rule fails. -/
theorem gregorys_comparison_to_a_safe_harbor_and_the_objections_universal_rule_would_yield_incompatible_estimates_of_the_state
    {A : Type}
    (listed grave : A → Prop)
    (perilous : Prop)
    (harbor : ¬ perilous)
    (manyObservances : (∀ a, listed a → grave a) → perilous) :
    ¬ (∀ a, listed a → grave a) := fun universal => harbor (manyObservances universal)

/-- II-II.186.10, arg. 1. Second Chronicles 30 asks pardon for those who seek God but lack purification. The reply limits this appeal to weakness or ignorance. A deliberate refusal outside either description shows the premise needed to extend the pardon as argued. -/
theorem the_prayer_in_chronicles_for_the_imperfectly_purified_requires_a_distinction_between_weakness_and_contempt
    {A : Type}
    (weakness ignorance withinExample : A → Prop)
    (failure refusal : A)
    (hezekiah : weakness failure)
    (scope : ∀ a, withinExample a ↔ weakness a ∨ ignorance a)
    (contempt : ¬ weakness refusal ∧ ¬ ignorance refusal) :
    withinExample failure ∧ ¬ withinExample refusal := ⟨(scope _).2 (Or.inl hezekiah),fun h => ((scope _).1 h).elim contempt.1 contempt.2⟩

/-- II-II.186.10, ad 1. The reading joins the historical example and the proposed counterexample. It does not pronounce on the limits of divine forgiveness in general. -/
theorem the_qualification_in_the_chronicles_example_prevents_applying_its_reason_to_a_case_of_deliberate_refusal
    {A : Type}
    (weakness ignorance withinExample : A → Prop)
    (failure refusal : A)
    (hezekiah : weakness failure)
    (scope : ∀ a, withinExample a ↔ weakness a ∨ ignorance a)
    (contempt : ¬ weakness refusal ∧ ¬ ignorance refusal) :
    withinExample failure ∧ ¬ withinExample refusal := the_prayer_in_chronicles_for_the_imperfectly_purified_requires_a_distinction_between_weakness_and_contempt weakness ignorance withinExample failure refusal hezekiah scope contempt

/-- II-II.186.10, arg. 2. Second Chronicles 19 combines a rebuke for helping the wicked with a recognition of good works. The reply attributes Jehoshaphat’s particular lapse to the weakness of human affection. Neither feature alone identifies the motive of other agents. -/
theorem the_presence_of_good_works_in_jehoshaphats_case_does_not_alone_explain_the_motive_of_every_failing
    {P : Type}
    (didGood rebuked weakMotive malicious : P → Prop)
    (king : P)
    (chronicles : didGood king ∧ rebuked king)
    (affection : weakMotive king)
    (distinction : ∀ p, weakMotive p → ¬ malicious p) :
    didGood king ∧ rebuked king ∧ ¬ malicious king := ⟨chronicles.1,chronicles.2,distinction _ affection⟩

/-- II-II.186.10, ad 2. Aquinas’s qualification preserves the rebuke and the good works named in the same account. The distinct premise about Jehoshaphat’s affection explains the application to faults of weakness. -/
theorem a_rebuke_and_good_works_are_both_present_in_jehoshaphats_case_which_aquinas_assigns_to_weakness_of_affection
    {P : Type}
    (didGood rebuked weakMotive malicious : P → Prop)
    (king : P)
    (chronicles : didGood king ∧ rebuked king)
    (affection : weakMotive king)
    (distinction : ∀ p, weakMotive p → ¬ malicious p) :
    didGood king ∧ rebuked king ∧ ¬ malicious king := the_presence_of_good_works_in_jehoshaphats_case_does_not_alone_explain_the_motive_of_every_failing didGood rebuked weakMotive malicious king chronicles affection distinction

/-- II-II.186.10, arg. 3. James 3 says all stumble in many things. The objection needs the further premise that every fault of a professed person worsens the condition of life without qualification. A lapse of weakness followed by recovery supplies a counterexample to that inference. -/
theorem the_universality_of_some_failing_in_james_does_not_imply_that_every_failing_is_obstinate
    {P : Type}
    (falls recovers obstinate : P → Prop)
    (penitent : P)
    (lapse : falls penitent)
    (restored : recovers penitent)
    (opposed : ∀ p, recovers p → ¬ obstinate p) :
    falls penitent ∧ ¬ (∀ p, falls p → obstinate p) := ⟨lapse,fun all => opposed _ restored (all _ lapse)⟩

/-- II-II.186.10, ad 3. Aquinas cites Augustine’s experience both of progress in monasteries and of grave falls. His reply distinguishes ready recovery after weakness from the especially resistant refusal of submission. The stress is on different courses following an actual fall. -/
theorem the_ready_recovery_of_a_person_who_has_fallen_separates_that_case_from_the_obstinate_refusal_described_by_jeremiah
    {P : Type}
    (falls recovers obstinate : P → Prop)
    (penitent : P)
    (lapse : falls penitent)
    (restored : recovers penitent)
    (opposed : ∀ p, recovers p → ¬ obstinate p) :
    falls penitent ∧ ¬ (∀ p, falls p → obstinate p) := the_universality_of_some_failing_in_james_does_not_imply_that_every_failing_is_obstinate falls recovers obstinate penitent lapse restored opposed

/-- II-II.186.10, s. c.. Jeremiah 23 names the prophet and priest and describes the speaker’s grief. Aquinas reads that grief as proportioned to the evil on the comparison’s other-equal conditions. The explicit order-reflection premise is necessary to infer an ordering of the evils from the grief. -/
theorem jeremiahs_grief_supports_the_comparison_of_faults_only_with_a_rule_connecting_the_intensity_of_grief_to_the_evil
    {A : Type}
    (mournedMore worse comparable : A → A → Prop)
    (publicFault other : A)
    (prophets : mournedMore publicFault other)
    (equalConditions : comparable publicFault other)
    (measure : ∀ a b, comparable a b → mournedMore a b → worse a b) :
    worse publicFault other := measure _ _ equalConditions prophets

end Aquinas.TheRelativePlaceOfObedienceAndTheGravityOfARegularFaultDisputed
