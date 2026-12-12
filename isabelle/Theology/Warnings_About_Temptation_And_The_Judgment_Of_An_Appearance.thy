theory Warnings_About_Temptation_And_The_Judgment_Of_An_Appearance
  imports The_Light_Of_The_Mind_And_The_Beginning_Of_Deliberation Lombard_Growth_And_Temptation_Arguments Aquinas_EvesReplyTheReversalOfAugustinesQuotationAndTheLimitsOfAssent Aquinas_TheUniversalGoodAndAnInclinationReceivedWithinTheWill Lombard_Angelic_Innocence_Arguments A_Common_Origin_And_A_Particular_Suggestion
begin

lemma the_affections_that_appear_to_elevate_a_person_can_be_obstacles_to_the_return_envisaged_by_augustine:
  fixes proud humble :: "'r"
    and seemsElevating pride obstructs teachesReturn arrives :: "'r \<Rightarrow> bool"
  assumes "seemsElevating proud \<and> pride proud"
    "\<forall> r. pride r \<longrightarrow> obstructs r"
    "\<forall> r. obstructs r \<longrightarrow> \<not> arrives r"
    "teachesReturn humble \<and> arrives humble"
  shows "(seemsElevating proud \<and> \<not> arrives proud) \<and> (teachesReturn humble \<and> arrives humble) \<and> proud \<noteq> humble \<and> \<not> (\<forall> r. seemsElevating r \<longrightarrow> arrives r)"
  using assms by blast

lemma jeromes_reader_can_face_a_trial_after_baptism_without_being_necessitated_to_consent_to_vice:
  fixes hearer :: "'p"
    and baptized suggested consents guiltyOfAssent canEndure :: "'p \<Rightarrow> bool"
  assumes "baptized hearer"
    "suggested hearer"
    "\<not> consents hearer"
    "\<forall> p. guiltyOfAssent p \<longrightarrow> consents p"
    "\<forall> p. suggested p \<longrightarrow> \<not> consents p \<longrightarrow> canEndure p"
  shows "(baptized hearer \<and> suggested hearer \<and> canEndure hearer) \<and> \<not> guiltyOfAssent hearer \<and> \<not> (\<forall> p. baptized p \<longrightarrow> \<not> suggested p)"
proof -
  note h = an_unconsented_suggestion_does_not_entail_the_sin_of_the_person_tempted[where hearer=hearer and suggested=suggested and consents=consents and guiltyOfAssent=guiltyOfAssent, OF assms(2-4)]
  from h assms(1-3,5) show ?thesis by blast
qed

lemma offering_or_commending_a_finite_good_cannot_make_it_fill_every_object_of_desire:
  fixes food universal :: "'o"
    and unmet :: "'n"
    and offers recommends :: "'agent \<Rightarrow> 'o \<Rightarrow> bool"
    and proposer advocate :: "'agent"
    and attractive necessarilyMoves :: "'o \<Rightarrow> bool"
    and fills :: "'o \<Rightarrow> 'n \<Rightarrow> bool"
  assumes "attractive food"
    "\<not> fills food unmet"
    "\<forall> n. fills universal n"
    "offers proposer food"
    "recommends advocate food"
    "\<forall> x. necessarilyMoves x \<longrightarrow> (\<forall> n. fills x n)"
  shows "(offers proposer food \<and> recommends advocate food \<and> attractive food) \<and> (food \<noteq> universal \<and> \<not> necessarilyMoves food) \<and> \<not> (\<forall> x. attractive x \<longrightarrow> necessarilyMoves x)"
proof -
  note h = a_particular_good_can_attract_the_will_without_filling_the_whole_range_of_its_appetite[where created=food and divine=universal and unmet=unmet and attractive=attractive and fills=fills, OF assms(1-3)]
  from h assms(4-6) show ?thesis by blast
qed

lemma an_emotion_colored_appearance_can_be_corrected_while_awake_or_occur_in_sleep_without_an_imputable_judgment:
  fixes waking dream :: "'e"
    and hasImages usesReason imputed seemsSmall acceptedSmall corrects :: "'e \<Rightarrow> bool"
  assumes "hasImages waking \<and> usesReason waking \<and> seemsSmall waking"
    "corrects waking"
    "\<forall> e. corrects e \<longrightarrow> \<not> acceptedSmall e"
    "hasImages dream \<and> \<not> usesReason dream"
    "\<forall> e. imputed e \<longrightarrow> usesReason e"
  shows "(seemsSmall waking \<and> \<not> acceptedSmall waking) \<and> (hasImages dream \<and> \<not> imputed dream) \<and> waking \<noteq> dream \<and> \<not> (\<forall> e. hasImages e \<longrightarrow> imputed e)"
proof -
  note h = a_dream_appearance_during_suspended_rational_use_need_not_be_an_imputable_waking_judgment[where dream=dream and hasImages=hasImages and usesReason=usesReason and imputed=imputed, OF assms(4,5)]
  from h assms(1-4) show ?thesis by auto
qed

lemma the_power_attributed_to_leviathan_over_earthly_strength_is_itself_subject_to_providence_and_leaves_the_comparison_about_willing_open:
  fixes leviathan divine :: "'a"
    and bodily spiritual :: "'a \<Rightarrow> bool"
    and canMatch :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and acts permitted :: "'a \<Rightarrow> bool"
  assumes "spiritual leviathan"
    "\<forall> a. bodily a \<longrightarrow> \<not> canMatch a leviathan"
    "acts leviathan"
    "\<forall> a. acts a \<longrightarrow> permitted a"
    "\<not> bodily divine \<and> canMatch divine leviathan"
  shows "(spiritual leviathan \<and> (\<forall> a. bodily a \<longrightarrow> \<not> canMatch a leviathan)) \<and> permitted leviathan \<and> \<not> (\<forall> a. \<not> canMatch a leviathan)"
  using assms by blast

lemma dionysiuss_question_about_the_source_of_evil_preserves_the_goodness_of_the_nature_from_which_the_angel_fell:
  fixes first later :: "'t"
    and upright morallyEvil existsAsGood :: "'t \<Rightarrow> bool"
  assumes "upright first"
    "morallyEvil later"
    "\<forall> t. upright t \<longrightarrow> \<not> morallyEvil t"
    "existsAsGood later"
  shows "(first \<noteq> later \<and> \<not> (\<forall> t. morallyEvil t)) \<and> (existsAsGood later \<and> morallyEvil later) \<and> \<not> (\<forall> t. morallyEvil t \<longrightarrow> \<not> existsAsGood t)"
proof -
  note h = an_angel_who_falls_from_goodness_cannot_have_been_evil_throughout[where before=first and after=later and good=upright and evil=morallyEvil, OF assms(1-3)]
  from h assms(2,4) show ?thesis by blast
qed

lemma peters_teacher_can_promise_liberty_while_bound_to_corruption_and_promising_it_does_not_establish_having_it:
  fixes teacher volunteer :: "'p"
    and promisesFreedom free conquered subject :: "'p \<Rightarrow> bool"
  assumes "promisesFreedom teacher"
    "conquered teacher"
    "\<forall> p. conquered p \<longrightarrow> subject p"
    "\<forall> p. subject p \<longrightarrow> \<not> free p"
    "subject volunteer \<and> \<not> conquered volunteer"
  shows "(promisesFreedom teacher \<and> subject teacher \<and> \<not> free teacher) \<and> \<not> (\<forall> p. promisesFreedom p \<longrightarrow> free p) \<and> \<not> (\<forall> p. subject p \<longrightarrow> conquered p)"
  using assms by blast

lemma gregorys_comparison_about_mercy_distinguishes_infirmity_of_flesh_from_having_been_drawn_by_another:
  fixes human angel laterHuman :: "'p"
    and embodied inducedAtFall presentlyPrompted carriesEarlierCondition :: "'p \<Rightarrow> bool"
  assumes "embodied human \<and> \<not> embodied angel"
    "inducedAtFall human \<and> \<not> inducedAtFall angel"
    "embodied laterHuman \<and> carriesEarlierCondition laterHuman \<and> \<not> presentlyPrompted laterHuman"
  shows "(embodied human \<and> inducedAtFall human) \<and> (\<not> embodied angel \<and> \<not> inducedAtFall angel) \<and> (carriesEarlierCondition laterHuman \<and> \<not> presentlyPrompted laterHuman) \<and> \<not> (\<forall> p. \<not> presentlyPrompted p \<longrightarrow> \<not> carriesEarlierCondition p)"
  using assms by blast

lemma the_two_connectives_in_the_leonine_apparatus_are_distinguished_by_a_direct_but_insufficient_case_and_reconciled_by_the_two_preceding_denials:
  fixes proposer :: "'a"
    and direct sufficient :: "'a \<Rightarrow> bool"
  assumes "\<not> direct proposer"
    "\<not> sufficient proposer"
  shows "(\<not> (direct proposer \<and> sufficient proposer) \<and> \<not> (direct proposer \<or> sufficient proposer)) \<and> \<not> (\<forall> D S :: bool. \<not> (D \<and> S) \<longrightarrow> \<not> (D \<or> S))"
proof -
  have failure: "\<not> (\<forall>D S :: bool. \<not> (D \<and> S) \<longrightarrow> \<not> (D \<or> S))"
    by blast
  from assms failure show ?thesis by blast
qed

lemma a_finite_regress_to_a_source_of_deliberation_does_not_identify_that_source_with_the_determination_of_the_wrong_counsel:
  fixes start :: "'d"
    and rank :: "'d \<Rightarrow> nat"
    and inChain movedFromAbove determinedByOwnChoice fixedWrongByAnother :: "'d \<Rightarrow> bool"
  assumes "inChain start"
    "\<forall> d. inChain d \<longrightarrow> \<not> movedFromAbove d \<longrightarrow> (\<exists> e. inChain e \<and> rank e < rank d)"
    "determinedByOwnChoice start"
    "\<forall> d. determinedByOwnChoice d \<longrightarrow> \<not> fixedWrongByAnother d"
  shows "(\<exists> d. inChain d \<and> movedFromAbove d) \<and> (inChain start \<and> \<not> fixedWrongByAnother start) \<and> \<not> (\<forall> d. inChain d \<longrightarrow> fixedWrongByAnother d)"
proof -
  note h = if_every_deliberation_not_moved_from_above_depends_on_an_earlier_deliberation_in_the_chain_a_finite_descent_reaches_a_moved_act[where start=start and rank=rank and inChain=inChain and movedFromAbove=movedFromAbove, OF assms(1,2)]
  from h assms(1,3,4) show ?thesis by blast
qed

end
