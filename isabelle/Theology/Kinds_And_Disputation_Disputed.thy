theory Kinds_And_Disputation_Disputed
  imports Absence_And_Dissent_Disputed
begin

lemma unity_of_the_good_departed_from_cannot_by_itself_distinguish_kinds_of_error:
  fixes goodLeft :: "'e \<Rightarrow> 'g"
    and firstTruth :: "'g"
    and first second :: "'e"
  assumes "goodLeft first = firstTruth"
    "goodLeft second = firstTruth"
  shows "goodLeft first = goodLeft second"
  using assms by simp

lemma counting_every_distinct_material_mistake_separately_would_preserve_all_their_distinctions_in_the_kinds:
  fixes kind :: "'e \<Rightarrow> 'k"
    and first second :: "'e"
  assumes "first \<noteq> second"
    "\<forall> a b. kind a = kind b \<longrightarrow> a = b"
  shows "kind first \<noteq> kind second"
  using assms by blast

lemma one_bearer_can_be_in_error_on_more_than_one_material_question:
  fixes holds :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and person :: "'p"
    and first second :: "'e"
  assumes "holds person first"
    "holds person second"
    "first \<noteq> second"
  shows "\<exists> p. \<exists> x y. x \<noteq> y \<and> holds p x \<and> holds p y"
  using assms by blast

lemma a_single_due_order_can_be_missed_in_more_than_one_way:
  fixes opposedTo :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
    and good :: "'g"
    and one another :: "'e"
  assumes "one \<noteq> another"
    "opposedTo one good"
    "opposedTo another good"
  shows "\<exists> g. \<exists> x y. x \<noteq> y \<and> opposedTo x g \<and> opposedTo y g"
  using assms by blast

lemma errors_can_share_a_good_forsaken_while_differing_in_the_affirmations_pursued:
  fixes abandons :: "'e \<Rightarrow> 'g"
    and affirms :: "'e \<Rightarrow> 'c"
    and first second :: "'e"
  assumes "abandons first = abandons second"
    "affirms first \<noteq> affirms second"
  shows "\<not> (\<forall> x y. abandons x = abandons y \<longrightarrow> affirms x = affirms y)"
  using assms by blast

lemma counting_material_errors_does_not_count_differences_in_the_formal_relation_to_a_rule:
  fixes relation :: "'e \<Rightarrow> 'r"
    and first second :: "'e"
  assumes "first \<noteq> second"
    "relation first = relation second"
  shows "\<not> (\<forall> x y. relation x = relation y \<longrightarrow> x = y)"
  using assms by (rule different_errors_can_have_the_same_relation_to_faith)

lemma distinct_faults_can_inhere_in_the_same_person_without_becoming_the_same_fault:
  fixes has :: "'p \<Rightarrow> 'd \<Rightarrow> bool"
    and bearer :: "'p"
    and first second :: "'d"
  assumes "has bearer first"
    "has bearer second"
    "first \<noteq> second"
  shows "\<not> (\<forall> p d e. has p d \<longrightarrow> has p e \<longrightarrow> d = e)"
  using assms by blast

lemma assigning_gravity_by_the_importance_of_the_article_alone_gives_the_first_objections_comparison:
  fixes affectsMorePrincipal materiallyGraver :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and first second :: "'e"
  assumes "affectsMorePrincipal first second"
    "\<forall> a b. affectsMorePrincipal a b \<longrightarrow> materiallyGraver a b"
  shows "materiallyGraver first second"
  using assms by blast

lemma a_measure_combining_number_and_importance_of_errors_still_measures_material_departure:
  fixes rejectsMore rejectsMoreCentral higherMaterialTally :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and first second :: "'e"
  assumes "rejectsMore first second"
    "rejectsMoreCentral first second"
    "\<forall> a b. rejectsMore a b \<longrightarrow> rejectsMoreCentral a b \<longrightarrow> higherMaterialTally a b"
  shows "higherMaterialTally first second"
  using assms by blast

lemma acknowledging_a_source_can_supply_one_good_feature_in_an_otherwise_disputed_position:
  fixes acknowledges :: "'p \<Rightarrow> 'w \<Rightarrow> bool"
    and retainsGood mitigatingFeature :: "'p \<Rightarrow> bool"
    and person :: "'p"
    and scripture :: "'w"
  assumes "acknowledges person scripture"
    "\<forall> p. acknowledges p scripture \<longrightarrow> retainsGood p"
    "\<forall> p. retainsGood p \<longrightarrow> mitigatingFeature p"
  shows "mitigatingFeature person"
  using assms by blast

lemma the_comparison_in_second_peter_turns_on_earlier_knowledge_and_subsequent_departure:
  fixes knewWay turnedBack neverKnew :: "'p \<Rightarrow> bool"
    and graverInThisRespect :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and former newcomer :: "'p"
  assumes "knewWay former \<and> turnedBack former"
    "neverKnew newcomer"
    "\<forall> p q. knewWay p \<longrightarrow> turnedBack p \<longrightarrow> neverKnew q \<longrightarrow> graverInThisRespect p q"
  shows "graverInThisRespect former newcomer"
  using assms by blast

lemma a_collective_reply_distinguishes_counts_of_material_mistakes_from_a_prior_profession:
  fixes professed :: "'p \<Rightarrow> bool"
    and tally :: "'p \<Rightarrow> 'm"
    and former newcomer :: "'p"
  assumes "professed former"
    "\<not> professed newcomer"
    "tally former = tally newcomer"
  shows "\<not> (\<forall> x y. tally x = tally y \<longrightarrow> (professed x \<longleftrightarrow> professed y))"
  using assms by (rule extent_of_material_error_does_not_measure_every_resistance)

lemma identifying_all_public_discussion_with_verbal_strife_would_bring_it_under_the_pauline_prohibition:
  fixes publicDiscussion verbalStrife disallowed :: "'a \<Rightarrow> bool"
    and dispute :: "'a"
  assumes "publicDiscussion dispute"
    "\<forall> a. publicDiscussion a \<longrightarrow> verbalStrife a"
    "\<forall> a. verbalStrife a \<longrightarrow> disallowed a"
  shows "disallowed dispute"
  using assms by blast

lemma the_historical_prohibition_on_reopening_a_council_judgment_would_apply_if_public_discussion_reopened_it:
  fixes publicInquiry reopensDecision prohibitedByRule :: "'a \<Rightarrow> bool"
    and debate :: "'a"
  assumes "publicInquiry debate"
    "\<forall> a. publicInquiry a \<longrightarrow> reopensDecision a"
    "\<forall> a. reopensDecision a \<longrightarrow> prohibitedByRule a"
  shows "prohibitedByRule debate"
  using assms by blast

lemma understanding_every_argument_as_expression_of_doubt_excludes_argument_about_a_settled_claim:
  fixes arguesAbout doubts :: "'c \<Rightarrow> bool"
    and article :: "'c"
  assumes "\<not> doubts article"
    "\<forall> c. arguesAbout c \<longrightarrow> doubts c"
  shows "\<not> arguesAbout article"
  using assms by blast

lemma pauls_discussion_in_acts_supplies_a_scriptural_instance_of_public_argument:
  fixes approvedInActs publiclyArgues :: "'a \<Rightarrow> bool"
    and paulineDiscussion :: "'a"
  assumes "approvedInActs paulineDiscussion \<and> publiclyArgues paulineDiscussion"
  shows "\<not> (\<forall> a. publiclyArgues a \<longrightarrow> \<not> approvedInActs a)"
  using assms by blast

lemma a_prohibition_of_disordered_contention_leaves_room_for_a_noncontentious_explanation:
  fixes engagesArgument quarrels fallsUnderWarning :: "'a \<Rightarrow> bool"
    and explanation :: "'a"
  assumes "engagesArgument explanation"
    "\<not> quarrels explanation"
    "\<forall> a. fallsUnderWarning a \<longrightarrow> quarrels a"
  shows "\<exists> a. engagesArgument a \<and> \<not> fallsUnderWarning a"
  using assms by blast

lemma explaining_a_settled_teaching_is_distinct_from_submitting_it_to_a_new_trial:
  fixes preservesTeaching reopensAsDoubt prohibitedByReading :: "'a \<Rightarrow> bool"
    and explanation :: "'a"
  assumes "preservesTeaching explanation"
    "\<not> reopensAsDoubt explanation"
    "\<forall> a. prohibitedByReading a \<longrightarrow> reopensAsDoubt a"
  shows "\<exists> a. preservesTeaching a \<and> \<not> prohibitedByReading a"
  using assms by blast

lemma giving_a_reason_to_another_need_not_express_the_speakers_own_doubt:
  fixes explains doubts :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and teacher :: "'p"
    and claim :: "'c"
  assumes "explains teacher claim"
    "\<not> doubts teacher claim"
  shows "\<not> (\<forall> p c. explains p c \<longrightarrow> doubts p c)"
  using assms by blast

lemma the_tares_parable_supplies_a_reason_to_refrain_when_action_would_harm_others:
  fixes harmsBystanders permittedByParable :: "'a \<Rightarrow> bool"
    and measure :: "'a"
  assumes "harmsBystanders measure"
    "\<forall> a. permittedByParable a \<longrightarrow> \<not> harmsBystanders a"
  shows "\<not> permittedByParable measure"
  using assms by blast

lemma the_councils_ban_on_forcing_initial_belief_supplies_a_case_against_universal_coercion:
  fixes coveredByConciliarBan permissibleCompulsion :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "coveredByConciliarBan person"
    "\<forall> p. coveredByConciliarBan p \<longrightarrow> \<not> permissibleCompulsion p"
  shows "\<not> (\<forall> p. permissibleCompulsion p)"
  using assms by blast

lemma the_voluntariness_of_believing_excludes_compulsion_that_would_eliminate_willing:
  fixes anActOfBelief voluntary whollyInvoluntary :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. anActOfBelief a \<longrightarrow> voluntary a"
    "\<forall> a. whollyInvoluntary a \<longrightarrow> \<not> voluntary a"
  shows "\<forall> a. whollyInvoluntary a \<longrightarrow> \<not> anActOfBelief a"
  using assms by blast

lemma conforming_ones_will_to_the_divine_will_excludes_intending_the_death_named_in_ezekiel:
  fixes divinelyWilled rightlyIntended :: "'e \<Rightarrow> bool"
    and deathOfSinner :: "'e"
  assumes "\<not> divinelyWilled deathOfSinner"
    "\<forall> e. rightlyIntended e \<longrightarrow> divinelyWilled e"
  shows "\<not> rightlyIntended deathOfSinner"
  using assms by blast

lemma luke_14_requires_an_interpretation_of_the_house_and_its_entry_before_a_conclusion_about_faith:
  fixes banquetHouse readAsChurch entryReadThroughFaith :: "'i \<Rightarrow> bool"
    and imageOfHouse :: "'i"
  assumes "banquetHouse imageOfHouse"
    "\<forall> x. banquetHouse x \<longrightarrow> readAsChurch x"
    "\<forall> x. readAsChurch x \<longrightarrow> entryReadThroughFaith x"
  shows "entryReadThroughFaith imageOfHouse"
  using assms by blast

lemma the_danger_to_the_wheat_limits_a_reading_of_the_tares_parable:
  fixes wouldUprootWheat fallsUnderCitedRestraint :: "'a \<Rightarrow> bool"
    and proposedAct :: "'a"
  assumes "wouldUprootWheat proposedAct"
    "\<forall> a. wouldUprootWheat a \<longrightarrow> fallsUnderCitedRestraint a"
  shows "\<exists> a. wouldUprootWheat a \<and> fallsUnderCitedRestraint a"
  using assms by blast

lemma the_refusal_to_impose_initial_belief_applies_to_one_who_has_never_professed:
  fixes previouslyProfessed boundByPriorProfession :: "'p \<Rightarrow> bool"
    and newcomer :: "'p"
  assumes "\<not> previouslyProfessed newcomer"
    "\<forall> p. boundByPriorProfession p \<longrightarrow> previouslyProfessed p"
  shows "\<not> boundByPriorProfession newcomer"
  using assms by blast

lemma a_voluntary_undertaking_can_give_rise_to_a_later_obligation:
  fixes voluntarilyPromised laterDue :: "'a \<Rightarrow> bool"
    and work :: "'a"
  assumes "voluntarilyPromised work"
    "\<forall> a. voluntarilyPromised a \<longrightarrow> laterDue a"
  shows "\<exists> a. voluntarilyPromised a \<and> laterDue a"
  using assms by blast

lemma grief_at_a_loss_and_desire_for_others_recovery_are_distinct_attitudes:
  fixes grieved intended :: "'e \<Rightarrow> bool"
    and loss restoration :: "'e"
  assumes "grieved loss"
    "intended restoration"
    "loss \<noteq> restoration"
  shows "\<exists> x y. x \<noteq> y \<and> grieved x \<and> intended y"
  using assms by blast

end
