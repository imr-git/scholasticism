theory Aquinas_SupplementJudicialAuthorityAndDelegation
  imports Aquinas_SupplementTimeAndPlaceOfJudgment
begin

lemma exclusive_honour_due_to_the_son_excludes_fellow_judges_only_under_an_unqualified_reading_of_judging:
  fixes son :: "'person"
    and judges honour :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. judges p \<longrightarrow> honour p"
    "\<forall> p. honour p \<longrightarrow> p = son"
  shows "\<forall> p. p \<noteq> son \<longrightarrow> \<not> judges p"
  using assms by auto

lemma authority_over_human_recompense_excludes_another_judge_if_all_judgment_requires_sovereignty_over_its_object:
  fixes god :: "'person"
    and judges sovereign :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. judges p \<longrightarrow> sovereign p"
    "\<forall> p. sovereign p \<longrightarrow> p = god"
  shows "\<forall> p. judges p \<longrightarrow> p = god"
  using assms by auto

lemma divine_power_alone_excludes_an_independent_judgment_without_already_excluding_instrumental_notice:
  fixes christ :: "'person"
    and independent producesInteriorKnowledge divine :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. independent p \<longrightarrow> producesInteriorKnowledge p"
    "\<forall> p. producesInteriorKnowledge p \<longrightarrow> divine p"
    "\<forall> p. divine p \<longrightarrow> p = christ"
  shows "\<forall> p. independent p \<longrightarrow> p = christ"
  using assms by auto

lemma the_promise_of_seats_and_judgment_in_matthew_attributes_a_judicial_role_to_its_addressees:
  fixes disciple :: "'person"
    and addressee seated participates :: "'person \<Rightarrow> bool"
  assumes "addressee disciple"
    "\<forall> p. addressee p \<longrightarrow> seated p \<and> participates p"
  shows "\<exists> p. addressee p \<and> seated p \<and> participates p"
  using assms by auto

lemma the_elders_in_isaiah_establish_attendance_and_require_a_role_premise_to_establish_judicial_participation:
  fixes elder :: "'person"
    and attends appointed judges :: "'person \<Rightarrow> bool"
  assumes "attends elder"
    "\<forall> p. attends p \<longrightarrow> appointed p"
    "\<forall> p. appointed p \<longrightarrow> judges p"
  shows "attends elder \<and> judges elder"
  using assms by auto

lemma comparison_consent_and_a_seat_of_honour_are_distinct_from_promulgating_a_sentence_to_others:
  fixes comparison consent seat :: "'kind"
    and exemplary approves seated announces :: "'kind \<Rightarrow> bool"
  assumes "exemplary comparison \<and> approves consent \<and> seated seat"
    "\<not> announces comparison \<and> \<not> announces consent \<and> \<not> announces seat"
  shows "\<not> (\<forall> a. exemplary a \<or> approves a \<or> seated a \<longrightarrow> announces a)"
  using assms by auto

lemma a_sentence_received_from_the_principal_judge_can_be_proclaimed_by_another_without_transferring_the_authority_that_established_it:
  fixes god assessor hearer :: "'person"
    and sentence :: "'kind"
    and issued learnt :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and announces :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "issued god sentence"
    "\<forall> p d. issued p d \<longrightarrow> p = god"
    "assessor \<noteq> god"
    "\<forall> d. issued god d \<longrightarrow> learnt assessor d"
    "\<forall> d. learnt assessor d \<longrightarrow> announces assessor hearer d"
  shows "learnt assessor sentence \<and> announces assessor hearer sentence \<and> \<not> issued assessor sentence"
  using assms(1,3) assms(2)[rule_format, of assessor sentence] assms(4)[rule_format, of sentence] assms(5)[rule_format, of sentence] by blast

lemma the_exclusive_judgment_of_authority_is_consistent_with_an_assessors_announcement:
  fixes god assessor hearer :: "'person"
    and sentence :: "'kind"
    and issued learnt :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and announces :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "issued god sentence"
    "\<forall> p d. issued p d \<longrightarrow> p = god"
    "assessor \<noteq> god"
    "\<forall> d. issued god d \<longrightarrow> learnt assessor d"
    "\<forall> d. learnt assessor d \<longrightarrow> announces assessor hearer d"
  shows "announces assessor hearer sentence \<and> \<not> issued assessor sentence"
  using a_sentence_received_from_the_principal_judge_can_be_proclaimed_by_another_without_transferring_the_authority_that_established_it[where god=god and assessor=assessor and hearer=hearer and sentence=sentence and issued=issued and learnt=learnt and announces=announces] assms by blast

lemma an_exclusive_domain_of_sovereignty_does_not_rule_out_a_minister_making_the_verdict_public:
  fixes assessor :: "'person"
    and announces sovereign :: "'person \<Rightarrow> bool"
  assumes "announces assessor \<and> \<not> sovereign assessor"
  shows "\<not> (\<forall> p. announces p \<longrightarrow> sovereign p)"
  using assms by auto

lemma communication_of_a_judgment_can_run_in_opposite_directions_without_assigning_the_same_rank_to_both_speakers:
  fixes superior inferior :: "'person"
    and illuminates speaks communicates :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "illuminates superior inferior \<and> speaks inferior superior"
    "\<forall> p q. illuminates p q \<longrightarrow> communicates p q"
    "\<forall> p q. speaks p q \<longrightarrow> communicates p q"
  shows "communicates superior inferior \<and> communicates inferior superior"
  using assms by auto

lemma limiting_the_promise_to_the_twelve_would_exclude_a_nonapostolic_disciple_who_chose_poverty:
  fixes disciple :: "'person"
    and poor apostle judge :: "'person \<Rightarrow> bool"
  assumes "poor disciple \<and> \<not> apostle disciple"
    "\<forall> p. judge p \<longrightarrow> apostle p"
  shows "\<not> (\<forall> p. poor p \<longrightarrow> judge p)"
  using assms by auto

lemma ranking_sacrifices_by_the_value_of_what_is_offered_does_not_rank_judicial_fitness_without_a_rule_of_transfer:
  fixes bodily exterior :: "'kind"
    and offering fitness :: "'kind \<Rightarrow> nat"
  assumes "offering exterior < offering bodily"
    "\<forall> x y. offering x < offering y \<longrightarrow> fitness x < fitness y"
  shows "fitness exterior < fitness bodily"
  using assms(1) assms(2)[rule_format, of exterior bodily] by blast

lemma a_teachers_words_can_provide_the_criterion_of_accusation_without_establishing_the_teachers_own_jurisdiction:
  fixes teacher :: "'person"
    and taught standard office :: "'person \<Rightarrow> bool"
  assumes "taught teacher"
    "\<forall> p. taught p \<longrightarrow> standard p"
    "\<forall> p. standard p \<longrightarrow> office p"
  shows "office teacher"
  using assms by auto

lemma the_example_of_christ_supports_a_comparison_with_the_persecuted_only_if_the_ground_of_merit_is_fully_shared:
  fixes christ persecuted :: "'person"
    and unjustlyJudged qualifies :: "'person \<Rightarrow> bool"
  assumes "unjustlyJudged christ \<and> unjustlyJudged persecuted"
    "qualifies christ"
    "\<forall> a b. unjustlyJudged a \<longrightarrow> unjustlyJudged b \<longrightarrow> qualifies a \<longrightarrow> qualifies b"
  shows "qualifies persecuted"
  using assms by auto

lemma a_lower_rank_of_essential_merit_would_prevent_exercising_office_only_if_office_always_required_higher_personal_rank:
  fixes richer poorer :: "nat"
    and delegated :: "bool"
  assumes "poorer < richer"
    "delegated \<longrightarrow> richer \<le> poorer"
  shows "\<not> delegated"
  using assms by arith

lemma job_supplies_a_textual_assignment_of_judgment_to_the_poor_without_individually_naming_its_recipients:
  fixes recipient :: "'person"
    and poor receivesJudgment :: "'person \<Rightarrow> bool"
  assumes "poor recipient \<and> receivesJudgment recipient"
  shows "\<exists> p. poor p \<and> receivesJudgment p"
  using assms by auto

lemma the_gloss_distinguishes_abandoning_all_and_following_from_right_use_of_possessions:
  fixes disciple steward :: "'person"
    and leaves follows usesRightly judges isJudged :: "'person \<Rightarrow> bool"
  assumes "leaves disciple \<and> follows disciple \<and> usesRightly steward"
    "\<forall> p. leaves p \<longrightarrow> follows p \<longrightarrow> judges p"
    "\<forall> p. usesRightly p \<longrightarrow> isJudged p"
  shows "judges disciple \<and> isJudged steward"
  using assms by auto

lemma renunciation_as_a_first_disposition_gives_the_judicial_qualification_only_in_the_completed_course_of_following_christ:
  fixes follower other :: "'person"
    and leaves follows impartial humble taught canCommunicate :: "'person \<Rightarrow> bool"
  assumes "leaves follower \<and> follows follower \<and> leaves other \<and> \<not> follows other"
    "\<forall> p. leaves p \<longrightarrow> follows p \<longrightarrow> impartial p \<and> humble p"
    "\<forall> p. leaves p \<longrightarrow> follows p \<longrightarrow> taught p"
    "\<forall> p. taught p \<longrightarrow> canCommunicate p"
  shows "(impartial follower \<and> humble follower \<and> canCommunicate follower) \<and> \<not> (\<forall> p. leaves p \<longrightarrow> follows p)"
  using assms(1) assms(2)[rule_format, of follower] assms(3)[rule_format, of follower] assms(4)[rule_format, of follower] by blast

lemma augustines_two_numerical_readings_of_twelve_are_equally_compatible_with_a_symbolic_universality:
  shows "3 + 4 = (7 :: nat) \<and> 3 * 4 = (12 :: nat) \<and> 6 + 6 = (12 :: nat)"
  by simp

lemma a_first_disposition_can_be_shared_with_later_works_of_perfection_without_becoming_a_sufficient_condition_in_isolation:
  fixes beginner mature :: "'person"
    and renounces advanced fit :: "'person \<Rightarrow> bool"
  assumes "renounces beginner \<and> \<not> advanced beginner \<and> renounces mature \<and> advanced mature"
    "\<forall> p. fit p \<longrightarrow> advanced p"
    "\<forall> p. renounces p \<longrightarrow> advanced p \<longrightarrow> fit p"
  shows "fit mature \<and> \<not> fit beginner"
  using assms by auto

lemma the_proposal_that_teaching_completes_judicial_formation_keeps_three_conditions_distinct:
  fixes formed teacherOnly :: "'person"
    and detached knowsJustice teaches :: "'person \<Rightarrow> bool"
  assumes "detached formed \<and> knowsJustice formed \<and> teaches formed"
    "teaches teacherOnly \<and> \<not> detached teacherOnly"
  shows "(\<exists> p. detached p \<and> knowsJustice p \<and> teaches p) \<and> \<not> (\<forall> p. teaches p \<longrightarrow> detached p \<and> knowsJustice p)"
  using assms by auto

lemma voluntary_humility_is_a_further_condition_in_the_analogy_with_christs_unjust_trial:
  fixes christ other :: "'person"
    and lowered freelyAccepts :: "'person \<Rightarrow> bool"
  assumes "lowered christ \<and> freelyAccepts christ \<and> lowered other \<and> \<not> freelyAccepts other"
  shows "(\<exists> p. lowered p \<and> freelyAccepts p) \<and> \<not> (\<forall> p. lowered p \<longrightarrow> freelyAccepts p)"
  using assms by auto

lemma a_lower_rank_of_essential_reward_is_compatible_with_a_delegated_office_over_a_higher_rank:
  fixes minister other :: "'person"
    and merit :: "'person \<Rightarrow> nat"
    and delegated acts :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "merit minister < merit other"
    "delegated minister other"
    "\<forall> a p. delegated a p \<longrightarrow> acts a p"
  shows "acts minister other \<and> \<not> (\<forall> a p. acts a p \<longrightarrow> merit p \<le> merit a)"
  using assms(1,2) assms(3)[rule_format, of minister other] by (metis not_less)

end
