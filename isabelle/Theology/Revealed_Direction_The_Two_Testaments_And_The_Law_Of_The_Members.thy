theory Revealed_Direction_The_Two_Testaments_And_The_Law_Of_The_Members
  imports An_Eternal_Rule_And_Its_Participation_In_Practical_Reason
begin

lemma derivation_from_an_already_divine_rule_excludes_further_revelation_only_if_the_participation_is_exhaustive:
  fixes natural :: "'n"
    and participates sufficientForEveryEnd :: "'n \<Rightarrow> bool"
    and needsFurther :: "bool"
  assumes "participates natural"
    "\<forall> n. participates n \<longrightarrow> sufficientForEveryEnd n"
    "sufficientForEveryEnd natural \<longrightarrow> \<not> needsFurther"
  shows "\<not> needsFurther"
  using assms by blast

lemma a_higher_direction_to_glory_can_be_needed_even_with_a_genuine_participation_proportioned_to_human_nature:
  fixes naturalRule higherRule :: "'r"
    and directsToGlory merelyNatural revealed participates :: "'r \<Rightarrow> bool"
  assumes "merelyNatural naturalRule \<and> participates naturalRule"
    "directsToGlory higherRule"
    "\<forall> x. merelyNatural x \<longrightarrow> \<not> directsToGlory x"
    "merelyNatural higherRule \<or> revealed higherRule"
  shows "(participates naturalRule \<and> \<not> directsToGlory naturalRule) \<and> (revealed higherRule \<and> naturalRule \<noteq> higherRule)"
proof -
  note revelation = revealed_direction_is_needed_for_the_supernatural_end[where rule=higherRule and directsToGlory=directsToGlory and merelyNatural=merelyNatural and revealed=revealed, OF assms(2,3,4)]
  from revelation assms(1,2,3) show ?thesis by metis
qed

lemma self_counsel_in_sirach_excludes_revealed_guidance_only_if_self_governance_is_exhaustive:
  fixes human :: "'p"
    and counsels usesOwnReason needsRevealedPrinciples :: "'p \<Rightarrow> bool"
  assumes "counsels human"
    "\<forall> p. counsels p \<longrightarrow> usesOwnReason p"
    "\<forall> p. usesOwnReason p \<longrightarrow> \<not> needsRevealedPrinciples p"
  shows "\<not> needsRevealedPrinciples human"
  using assms by blast

lemma reasoning_in_ones_own_counsel_can_depend_on_an_added_principle_whose_content_exceeds_natural_precepts:
  fixes person :: "'p"
    and principle :: "'q"
    and counsels :: "'p \<Rightarrow> bool"
    and requires uses :: "'p \<Rightarrow> 'q \<Rightarrow> bool"
    and natural revealed :: "'q \<Rightarrow> bool"
  assumes "counsels person"
    "requires person principle"
    "\<forall> p q. counsels p \<longrightarrow> requires p q \<longrightarrow> uses p q"
    "\<not> natural principle"
    "natural principle \<or> revealed principle"
  shows "counsels person \<and> (uses person principle \<and> revealed principle) \<and> \<not> (\<forall> q. uses person q \<longrightarrow> natural q)"
  using assms by blast

lemma the_analogy_from_natural_direction_in_animals_requires_equal_proportion_of_the_intended_ends:
  fixes human animal :: "'p"
    and moreCapable :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and naturallySufficient :: "'p \<Rightarrow> bool"
  assumes "moreCapable human animal"
    "naturallySufficient animal"
    "\<forall> p q. moreCapable p q \<longrightarrow> naturallySufficient q \<longrightarrow> naturallySufficient p"
  shows "naturallySufficient human"
  using assms by blast

lemma a_naturally_attainable_end_in_the_animal_does_not_supply_a_parallel_to_eternal_beatitude_in_man:
  fixes animal human :: "'p"
    and animalGood beatitude :: "'e"
    and appointed reachableByNature :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "appointed animal animalGood \<and> reachableByNature animal animalGood"
    "appointed human beatitude \<and> \<not> reachableByNature human beatitude"
  shows "(appointed animal animalGood \<and> reachableByNature animal animalGood) \<and> (appointed human beatitude \<and> \<not> reachableByNature human beatitude) \<and> \<not> (\<forall> p e. appointed p e \<longrightarrow> reachableByNature p e)"
  using assms by blast

lemma davids_request_for_a_divine_law_expresses_a_dependence_on_instruction_from_the_addressee_of_the_psalm:
  fixes david lord :: "'p"
    and asksForLaw looksForInstruction :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "asksForLaw david lord"
    "\<forall> p q. asksForLaw p q \<longrightarrow> looksForInstruction p q"
  shows "\<exists> p. asksForLaw p lord \<and> looksForInstruction p lord"
  using assms by blast

lemma disagreement_hidden_motives_and_the_cost_of_prohibiting_every_fault_supply_three_further_reasons_for_revealed_direction:
  fixes dispute intention toleratedEvil :: "'c"
    and affirms denies visible rightlyJudgeable needsOrder evil canForbidWithoutLoss :: "'c \<Rightarrow> bool"
  assumes "affirms dispute \<and> denies dispute"
    "needsOrder intention \<and> \<not> visible intention"
    "\<forall> c. rightlyJudgeable c \<longrightarrow> visible c"
    "evil toleratedEvil \<and> \<not> canForbidWithoutLoss toleratedEvil"
  shows "(\<exists> c. affirms c \<and> denies c) \<and> (\<exists> c. needsOrder c \<and> \<not> rightlyJudgeable c) \<and> \<not> (\<forall> c. evil c \<longrightarrow> canForbidWithoutLoss c)"
  using assms by blast

lemma one_divine_king_for_all_the_earth_yields_a_single_code_only_if_each_king_can_govern_his_realm_by_one_stage_of_law_alone:
  fixes god :: "'r"
    and oldLaw newLaw :: "'l"
    and ruler :: "'l \<Rightarrow> 'r"
  assumes "ruler oldLaw = god \<and> ruler newLaw = god"
    "\<forall> a b. ruler a = ruler b \<longrightarrow> a = b"
  shows "oldLaw = newLaw"
  using assms by metis

lemma a_single_householder_can_give_different_commands_as_the_children_in_his_charge_mature:
  fixes master :: "'r"
    and first later :: "'l"
    and child mature :: "'s"
    and ruler :: "'l \<Rightarrow> 'r"
    and suitedTo :: "'l \<Rightarrow> 's"
  assumes "ruler first = master \<and> ruler later = master"
    "suitedTo first = child \<and> suitedTo later = mature"
    "child \<noteq> mature"
  shows "ruler first = ruler later \<and> first \<noteq> later"
  using assms by metis

lemma gods_intention_of_salvation_for_all_yields_identical_laws_only_if_one_end_allows_one_legal_means_alone:
  fixes oldLaw newLaw :: "'l"
    and salvation :: "'e"
    and endOf :: "'l \<Rightarrow> 'e"
  assumes "endOf oldLaw = salvation \<and> endOf newLaw = salvation"
    "\<forall> a b. endOf a = endOf b \<longrightarrow> a = b"
  shows "oldLaw = newLaw"
  using assms by metis

lemma the_people_prepared_for_the_birth_of_christ_and_all_nations_addressed_after_his_advent_can_share_salvation_as_the_intended_end:
  fixes earlier later :: "'s"
    and preparesForChrist christHasCome perfectDirectionToAll :: "'s \<Rightarrow> bool"
  assumes "preparesForChrist earlier \<and> \<not> christHasCome earlier"
    "perfectDirectionToAll later"
    "\<forall> s. perfectDirectionToAll s \<longrightarrow> christHasCome s"
  shows "(preparesForChrist earlier \<and> \<not> perfectDirectionToAll earlier) \<and> (perfectDirectionToAll later \<and> christHasCome later) \<and> earlier \<noteq> later"
  using assms by blast

lemma the_unity_of_natural_law_transfers_to_revealed_law_only_if_nearness_to_one_source_requires_identical_particular_direction:
  fixes natural revealed :: "'n"
    and closer :: "'n \<Rightarrow> 'n \<Rightarrow> bool"
    and uniform :: "'n \<Rightarrow> bool"
  assumes "uniform natural"
    "closer revealed natural"
    "\<forall> a b. closer a b \<longrightarrow> uniform b \<longrightarrow> uniform a"
  shows "uniform revealed"
  using assms by blast

lemma common_natural_precepts_can_be_shared_while_revealed_particulars_differ_with_the_capacity_of_the_recipients:
  fixes common special :: "'q"
    and child mature :: "'q \<Rightarrow> bool"
  assumes "child common \<and> mature common"
    "child special \<and> \<not> mature special"
  shows "(child common \<and> mature common) \<and> common \<noteq> special \<and> \<not> (\<forall> p. child p \<longleftrightarrow> mature p)"
  using assms by blast

lemma the_change_of_priesthood_in_hebrews_requires_a_corresponding_change_in_law_even_with_a_common_divine_author:
  fixes levitical christ :: "'p"
    and lawOf :: "'p \<Rightarrow> 'l"
  assumes "levitical \<noteq> christ"
    "\<forall> a b. a \<noteq> b \<longrightarrow> lawOf a \<noteq> lawOf b"
  shows "lawOf levitical \<noteq> lawOf christ \<and> \<not> (\<forall> p. lawOf p = lawOf christ)"
  using assms by blast

lemma the_fomes_fails_the_essential_criterion_for_law_if_its_proper_inclination_departs_from_reason:
  fixes fomes :: "'i"
    and asRule rational departs :: "'i \<Rightarrow> bool"
  assumes "\<forall> i. departs i \<longrightarrow> \<not> rational i"
    "departs fomes"
    "\<forall> i. asRule i \<longrightarrow> rational i"
  shows "\<not> asRule fomes"
  using assms by blast

lemma the_penal_origin_of_the_fomes_can_explain_its_name_as_law_without_giving_its_disordered_inclination_directive_authority:
  fixes fomes :: "'i"
    and opposesReason directlyRational penalConsequence calledLawByOrigin :: "'i \<Rightarrow> bool"
  assumes "opposesReason fomes"
    "penalConsequence fomes"
    "\<forall> x. directlyRational x \<longrightarrow> \<not> opposesReason x"
    "\<forall> x. penalConsequence x \<longrightarrow> calledLawByOrigin x"
  shows "(calledLawByOrigin fomes \<and> \<not> directlyRational fomes) \<and> \<not> (\<forall> x. calledLawByOrigin x \<longrightarrow> directlyRational x)"
proof -
  note distinction = the_fomes_has_the_name_of_law_only_under_a_penal_description[where fomes=fomes and opposesReason=opposesReason and directlyRational=directlyRational and penalConsequence=penalConsequence, OF assms(1,2,3)]
  from distinction assms(4) show ?thesis by blast
qed

lemma refusal_to_follow_the_fomes_cannot_count_as_transgression_on_the_same_ground_as_refusal_to_follow_a_binding_rule:
  fixes fomes :: "'i"
    and binding transgressesByRefusing :: "'i \<Rightarrow> bool"
  assumes "\<forall> i. binding i \<longrightarrow> transgressesByRefusing i"
    "\<not> transgressesByRefusing fomes"
  shows "\<not> binding fomes"
  using assms by blast

lemma naming_an_effect_by_participation_in_a_rule_does_not_make_refusing_the_effect_a_violation_of_that_rule:
  fixes rule effect :: "'i"
    and measures :: "'i \<Rightarrow> 'i \<Rightarrow> bool"
    and isStandard sharesName makesRefusalWrong :: "'i \<Rightarrow> bool"
  assumes "measures rule effect"
    "isStandard rule"
    "\<forall> r i. isStandard r \<longrightarrow> measures r i \<longrightarrow> sharesName i"
    "\<not> isStandard effect"
    "\<forall> i. makesRefusalWrong i \<longrightarrow> isStandard i"
  shows "(sharesName effect \<and> \<not> makesRefusalWrong effect) \<and> rule \<noteq> effect"
proof -
  note participation = the_measure_in_reason_and_the_inclination_in_the_measured_subject_give_two_senses_of_the_name_law[where rule=rule and inclination=effect and measures=measures and isRationalStandard=isStandard and sharesName=sharesName, OF assms(1,2,3,4)]
  from participation assms(4,5) show ?thesis by blast
qed

lemma a_disposition_ordered_exclusively_to_private_satisfaction_fails_the_common_good_condition_of_law:
  fixes fomes :: "'i"
    and legal commonGood privateOnly :: "'i \<Rightarrow> bool"
  assumes "\<forall> i. legal i \<longrightarrow> commonGood i"
    "privateOnly fomes"
    "\<forall> i. privateOnly i \<longrightarrow> \<not> commonGood i"
  shows "\<not> legal fomes"
  using assms by blast

lemma the_ordered_sensitive_appetite_can_serve_preservation_while_disorder_in_the_same_kind_of_power_has_another_end:
  fixes ordered disordered :: "'i"
    and servesPreservation underReason fomes :: "'i \<Rightarrow> bool"
  assumes "servesPreservation ordered \<and> underReason ordered"
    "fomes disordered"
    "\<forall> x. fomes x \<longrightarrow> \<not> underReason x"
  shows "(servesPreservation ordered \<and> \<not> fomes ordered) \<and> ordered \<noteq> disordered"
  using assms by blast

lemma pauls_two_named_laws_have_different_orientations_when_the_members_oppose_the_judgment_of_the_mind:
  fixes members mind :: "'i"
    and namedLaw :: "'i \<Rightarrow> bool"
    and opposes :: "'i \<Rightarrow> 'i \<Rightarrow> bool"
  assumes "namedLaw members \<and> namedLaw mind \<and> opposes members mind"
    "\<forall> i. \<not> opposes i i"
  shows "members \<noteq> mind \<and> \<not> (\<forall> i. namedLaw i \<longrightarrow> \<not> opposes i mind)"
  using assms by metis

end
