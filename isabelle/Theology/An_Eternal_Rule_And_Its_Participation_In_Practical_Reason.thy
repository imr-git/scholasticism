theory An_Eternal_Rule_And_Its_Participation_In_Practical_Reason
  imports Lombard_Consent_And_Free_Judgment_Arguments Moral_Kinds_Of_Law The_Custodian_Of_The_Community_And_Public_Promulgation
begin

lemma eternal_law_would_need_an_eternally_existing_subject_if_a_law_could_only_govern_a_subject_already_actual:
  fixes eternalLaw :: "'l \<Rightarrow> bool"
    and eternallyExists governed :: "'p \<Rightarrow> bool"
  assumes "\<forall> l. eternalLaw l \<longrightarrow> (\<exists> p. eternallyExists p \<and> governed p)"
    "\<forall> p. governed p \<longrightarrow> \<not> eternallyExists p"
  shows "\<not> (\<exists> l. eternalLaw l)"
  using assms by blast

lemma a_foreknown_and_preordained_creature_can_be_intended_by_a_rule_before_it_exists_in_itself:
  fixes creature :: "'p"
    and foreknown ordained intended eternallyActual :: "'p \<Rightarrow> bool"
  assumes "foreknown creature \<and> ordained creature"
    "\<forall> p. foreknown p \<longrightarrow> ordained p \<longrightarrow> intended p"
    "\<not> eternallyActual creature"
  shows "(intended creature \<and> \<not> eternallyActual creature) \<and> \<not> (\<forall> p. intended p \<longrightarrow> eternallyActual p)"
  using assms by blast

lemma the_temporality_of_every_recipient_excludes_eternal_promulgation_if_proclamation_must_be_received_contemporaneously:
  fixes eternalLaw proclaimedEternally :: "'n \<Rightarrow> bool"
    and eternalRecipient :: "'p \<Rightarrow> bool"
  assumes "\<forall> n. eternalLaw n \<longrightarrow> proclaimedEternally n"
    "\<forall> n. proclaimedEternally n \<longrightarrow> (\<exists> p. eternalRecipient p)"
    "\<forall> p. \<not> eternalRecipient p"
  shows "\<not> (\<exists> n. eternalLaw n)"
  using assms by blast

lemma word_and_book_support_eternal_promulgation_on_the_givers_side_while_creaturely_hearing_or_reading_is_temporal:
  fixes word book :: "'m"
    and eternal issued :: "'m \<Rightarrow> bool"
    and recipient hearsEternally :: "'p \<Rightarrow> bool"
  assumes "eternal word \<and> eternal book"
    "\<forall> m. eternal m \<longrightarrow> issued m"
    "\<forall> p. recipient p \<longrightarrow> \<not> hearsEternally p"
  shows "(issued word \<and> issued book) \<and> (\<forall> p. recipient p \<longrightarrow> \<not> hearsEternally p)"
  using assms by blast

lemma an_external_end_would_preclude_an_eternal_law_on_the_supposition_that_only_the_ultimate_end_is_eternal:
  fixes law passivelyOrdered eternal :: "'l \<Rightarrow> bool"
  assumes "\<forall> l. law l \<longrightarrow> passivelyOrdered l"
    "\<forall> l. eternal l \<longrightarrow> \<not> passivelyOrdered l"
  shows "\<forall> l. law l \<longrightarrow> \<not> eternal l"
  using assms by blast

lemma divine_governance_can_direct_the_creature_to_god_without_directing_its_own_law_to_something_other_than_god:
  fixes rule god creature :: "'x"
    and ultimate :: "'x \<Rightarrow> 'x"
    and ordersTo :: "'x \<Rightarrow> 'x \<Rightarrow> 'x \<Rightarrow> bool"
  assumes "rule = god"
    "ultimate rule = god"
    "ordersTo rule creature god"
  shows "ordersTo rule creature god \<and> ultimate rule = rule \<and> \<not> (\<exists> e. ultimate rule = e \<and> e \<noteq> rule)"
  using assms by metis

lemma augustines_example_of_justly_changed_public_office_distinguishes_a_stable_standard_from_a_rule_that_varies_with_a_peoples_conduct:
  fixes earlier later :: "'t"
    and responsible corrupt grantsOffice :: "'t \<Rightarrow> bool"
  assumes "responsible earlier"
    "corrupt later"
    "\<forall> t. responsible t \<longrightarrow> grantsOffice t"
    "\<forall> t. corrupt t \<longrightarrow> \<not> grantsOffice t"
  shows "(grantsOffice earlier \<and> \<not> grantsOffice later) \<and> earlier \<noteq> later \<and> \<not> (\<forall> s t. grantsOffice s \<longleftrightarrow> grantsOffice t)"
  using assms by blast

lemma the_sufficiency_of_eternal_governance_excludes_natural_law_if_natural_law_is_assumed_to_be_an_independent_addition:
  fixes natural :: "'n"
    and genuinelyGiven independent redundant :: "'n \<Rightarrow> bool"
  assumes "genuinelyGiven natural \<longrightarrow> independent natural"
    "\<forall> n. independent n \<longrightarrow> redundant n"
    "\<forall> n. genuinelyGiven n \<longrightarrow> \<not> redundant n"
  shows "\<not> genuinelyGiven natural"
  using assms by blast

lemma an_inward_participation_can_convey_the_eternal_rule_without_establishing_two_independent_governing_principles:
  fixes eternal natural :: "'n"
    and source :: "'n \<Rightarrow> 's"
    and participates :: "'n \<Rightarrow> 'n \<Rightarrow> bool"
  assumes "participates natural eternal"
    "\<forall> p r. participates p r \<longrightarrow> source p = source r"
  shows "source natural = source eternal \<and> \<not> (\<forall> p r. participates p r \<longrightarrow> source p \<noteq> source r)"
  using assms by blast

lemma rational_and_voluntary_action_excludes_natural_direction_if_nature_is_taken_to_mean_only_the_mode_of_irrational_appetite:
  fixes human :: "'p"
    and actsRationally onlyInstinct directedNaturally :: "'p \<Rightarrow> bool"
  assumes "actsRationally human"
    "\<forall> p. actsRationally p \<longrightarrow> \<not> onlyInstinct p"
    "\<forall> p. directedNaturally p \<longrightarrow> onlyInstinct p"
  shows "\<not> directedNaturally human"
  using assms by blast

lemma the_natural_principles_of_reason_and_the_natural_appetite_for_the_end_supply_two_grounds_of_a_voluntary_choice:
  fixes choice :: "'a"
    and reasoned desiresMeans usesFirstTruth desiresEnd voluntary :: "'a \<Rightarrow> bool"
  assumes "reasoned choice \<and> desiresMeans choice \<and> voluntary choice"
    "\<forall> a. reasoned a \<longrightarrow> usesFirstTruth a"
    "\<forall> a. desiresMeans a \<longrightarrow> desiresEnd a"
  shows "(usesFirstTruth choice \<and> desiresEnd choice \<and> voluntary choice) \<and> \<not> (\<forall> a. voluntary a \<longrightarrow> \<not> usesFirstTruth a)"
  using assms by blast

lemma less_subjection_for_freer_agents_would_exclude_natural_law_for_man_if_animal_and_human_subjection_shared_one_scale:
  fixes human beast :: "'p"
    and freer :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and underLaw :: "'p \<Rightarrow> bool"
  assumes "freer human beast"
    "\<not> underLaw beast"
    "\<forall> p q. freer p q \<longrightarrow> underLaw p \<longrightarrow> underLaw q"
  shows "\<not> underLaw human"
  using assms by blast

lemma human_and_animal_participation_in_eternal_direction_differ_in_the_rational_mode_required_for_the_proper_use_of_law:
  fixes human beast :: "'p"
    and shares rational properLaw analogous :: "'p \<Rightarrow> bool"
  assumes "shares human \<and> shares beast"
    "rational human \<and> \<not> rational beast"
    "\<forall> p. shares p \<longrightarrow> (properLaw p \<longleftrightarrow> rational p)"
    "\<forall> p. shares p \<longrightarrow> \<not> rational p \<longrightarrow> analogous p"
  shows "properLaw human \<and> (analogous beast \<and> \<not> properLaw beast) \<and> human \<noteq> beast"
  using assms by blast

lemma a_gentile_can_discern_good_and_evil_without_possessing_the_written_mosaic_law_in_the_gloss_on_romans_two:
  fixes wrong right :: "'o"
    and good evil :: "'a"
    and chosen :: "'o \<Rightarrow> 'a"
    and judgesGood judgesEvil :: "'o \<Rightarrow> 'a \<Rightarrow> bool"
    and rationalShare directsSelf hasWritten aided :: "'o \<Rightarrow> bool"
  assumes "\<forall> c. rationalShare c"
    "\<forall> c. rationalShare c \<longrightarrow> judgesGood c good \<and> judgesEvil c evil"
    "\<forall> c. (judgesGood c good \<and> judgesEvil c evil) \<longrightarrow> directsSelf c"
    "\<not> hasWritten wrong"
    "\<forall> c a. judgesEvil c a \<longrightarrow> \<not> judgesGood c a"
    "chosen wrong = evil"
    "chosen right = good"
    "\<forall> c. chosen c = good \<longrightarrow> aided c"
  shows "(judgesGood wrong good \<and> judgesEvil wrong (chosen wrong) \<and> directsSelf wrong \<and> \<not> hasWritten wrong) \<and> (chosen wrong \<noteq> good \<and> aided right) \<and> \<not> (\<forall> c a. judgesGood c a \<longrightarrow> chosen c = a)"
proof -
  have allDiscern: "\<forall>c. judgesGood c good \<and> judgesEvil c evil" using assms(1,2) by blast
  note choice = discerning_the_good_and_the_evil_does_not_ensure_choice_of_the_good_that_one_discerns[where wrong=wrong and right=right and good=good and evil=evil and chosen=chosen and judgesGood=judgesGood and judgesEvil=judgesEvil and aided=aided, OF allDiscern assms(5,6,7,8)]
  have participates: "rationalShare wrong" using assms(1) by blast
  note direction = rational_participation_in_eternal_law_accounts_for_natural_law[where a=wrong and rationalShare=rationalShare and discerningGood="\<lambda>c. judgesGood c good \<and> judgesEvil c evil" and directsSelf=directsSelf, OF participates assms(2,3)]
  from choice direction assms(4) show ?thesis by blast
qed

lemma if_a_participant_received_every_determination_of_eternal_law_no_further_human_determination_would_be_needed:
  fixes eternallyOrdered naturallySettled requiresDetermination :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. eternallyOrdered c"
    "\<forall> c. eternallyOrdered c \<longrightarrow> naturallySettled c"
    "\<forall> c. naturallySettled c \<longrightarrow> \<not> requiresDetermination c"
  shows "\<not> (\<exists> c. requiresDetermination c)"
  using assms by blast

lemma sharing_a_general_practical_principle_need_not_supply_the_local_determination_of_every_case_it_orders:
  fixes caseUnderRule :: "'c"
    and sharesGeneral needsFurther determinedByNature :: "'c \<Rightarrow> bool"
  assumes "sharesGeneral caseUnderRule"
    "\<not> determinedByNature caseUnderRule"
    "\<forall> c. sharesGeneral c \<longrightarrow> \<not> determinedByNature c \<longrightarrow> needsFurther c"
  shows "(sharesGeneral caseUnderRule \<and> needsFurther caseUnderRule) \<and> \<not> (\<forall> c. sharesGeneral c \<longrightarrow> determinedByNature c)"
  using assms by blast

lemma aristotles_measure_argument_would_exclude_a_human_law_if_reason_could_measure_no_kind_of_object:
  fixes humanLaw :: "'n \<Rightarrow> bool"
    and suppliesMeasure :: "'n \<Rightarrow> bool"
  assumes "\<forall> n. humanLaw n \<longrightarrow> suppliesMeasure n"
    "\<forall> n. \<not> suppliesMeasure n"
  shows "\<not> (\<exists> n. humanLaw n)"
  using assms by blast

lemma a_principle_of_human_reason_can_measure_things_to_be_done_while_receiving_its_measure_from_things_in_nature:
  fixes deed naturalThing :: "'x"
    and toBeDone alreadyNatural measuredByReason :: "'x \<Rightarrow> bool"
  assumes "toBeDone deed \<and> alreadyNatural naturalThing"
    "\<forall> x. toBeDone x \<longrightarrow> measuredByReason x"
    "\<forall> x. alreadyNatural x \<longrightarrow> \<not> measuredByReason x"
  shows "(measuredByReason deed \<and> \<not> measuredByReason naturalThing) \<and> deed \<noteq> naturalThing"
  using assms by blast

lemma the_uncertainty_of_human_deliberation_excludes_law_only_if_every_measure_requires_demonstrative_certainty:
  fixes humanLegal humanJudgment infallible :: "'n \<Rightarrow> bool"
  assumes "\<forall> n. humanLegal n \<longrightarrow> humanJudgment n"
    "\<forall> n. humanJudgment n \<longrightarrow> \<not> infallible n"
    "\<forall> n. humanLegal n \<longrightarrow> infallible n"
  shows "\<not> (\<exists> n. humanLegal n)"
  using assms by blast

lemma adequacy_to_contingent_action_need_not_equal_the_certainty_of_a_demonstration:
  fixes directive :: "'n"
    and adequateInKind measure infallible :: "'n \<Rightarrow> bool"
  assumes "adequateInKind directive \<and> \<not> infallible directive"
    "\<forall> n. adequateInKind n \<longrightarrow> measure n"
  shows "(measure directive \<and> \<not> infallible directive) \<and> \<not> (\<forall> n. measure n \<longrightarrow> infallible n)"
  using assms by blast

lemma the_temporal_ordinance_in_augustines_dialogue_can_change_justly_while_the_supreme_standard_is_unaltered:
  fixes civic supreme :: "'n"
    and first later :: "'t"
    and applies :: "'n \<Rightarrow> 't \<Rightarrow> bool"
    and human :: "'n \<Rightarrow> bool"
  assumes "applies civic first \<and> \<not> applies civic later"
    "\<forall> t. applies supreme t"
    "human civic"
  shows "(human civic \<and> applies civic first \<and> \<not> applies civic later) \<and> civic \<noteq> supreme"
  using assms by metis

end
