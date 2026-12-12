theory Aquinas_TheSourcesOfSacredTeachingAndTheUseOfScripturalSigns
  imports Scriptural_Senses Revelation_And_Science Wisdom_And_Argument Lombard_Ends_Of_Love_Arguments
begin

lemma the_unseen_character_of_the_promised_good_can_support_the_argument_before_identifying_those_who_wait_with_those_who_love:
  fixes isaiah paul :: "'person"
    and endGood :: "'good"
    and waits loves :: "'person \<Rightarrow> bool"
    and humanSight :: "'good \<Rightarrow> bool"
    and prepared :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
  assumes "waits isaiah"
    "loves paul"
    "\<forall> p. waits p \<longrightarrow> prepared p endGood"
    "\<forall> p. loves p \<longrightarrow> prepared p endGood"
    "\<not> humanSight endGood"
  shows "(prepared isaiah endGood \<and> prepared paul endGood \<and> \<not> humanSight endGood) \<and> ((\<exists> p. waits p \<and> \<not> loves p) \<longrightarrow> \<not> (\<forall> p. waits p \<longleftrightarrow> loves p))"
  using assms by blast

lemma a_believer_can_hold_the_faith_without_the_art_of_defending_it_while_that_art_still_has_a_proper_science:
  fixes believer :: "'person"
    and doctrine :: "'discipline"
    and hasFaith canDefend :: "'person \<Rightarrow> bool"
    and science supports :: "'discipline \<Rightarrow> bool"
  assumes "hasFaith believer"
    "\<not> canDefend believer"
    "\<exists> d. science d \<and> supports d"
    "\<forall> d. supports d \<longrightarrow> d = doctrine"
  shows "science doctrine \<and> (hasFaith believer \<and> \<not> canDefend believer) \<and> \<not> (\<forall> p. hasFaith p \<longrightarrow> canDefend p)"
  using the_office_of_nurturing_faith_identifies_the_science[where doctrine=doctrine and science=science and sustains_faith=supports] assms by blast

lemma lombards_division_of_subject_matter_and_aquinass_question_about_the_aspect_of_a_science_apply_to_distinct_relations:
  fixes token object :: "'item"
    and real employed sign orderedToGod :: "'item \<Rightarrow> bool"
    and teaches :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
  assumes "teaches token object"
    "\<forall> x y. teaches x y \<longrightarrow> employed x \<and> real y"
    "\<forall> x. sign x \<longleftrightarrow> employed x"
    "\<forall> x. employed x \<longrightarrow> real x"
    "\<not> employed object"
    "orderedToGod token \<and> orderedToGod object"
  shows "(real token \<and> sign token \<and> orderedToGod token) \<and> (real object \<and> \<not> sign object \<and> orderedToGod object) \<and> \<not> (\<forall> x. orderedToGod x \<longrightarrow> sign x)"
  using a_thing_can_be_learned_through_a_sign_without_being_employed_as_a_sign_itself[where token=token and object=object and real=real and employed=employed and sign=sign and teaches=teaches, OF assms(1-5)] assms(6) by blast

lemma ambroses_scriptural_reason_against_counting_the_son_as_a_creature_survives_his_restraint_on_dialectical_proof:
  fixes son :: "'being"
    and creature recipient :: "'being \<Rightarrow> bool"
  assumes "\<forall> x. creature x \<longrightarrow> recipient x"
    "\<not> recipient son"
  shows "\<not> creature son \<and> \<not> (\<forall> x. \<not> recipient x \<longrightarrow> creature x)"
  using assms by blast

lemma pauls_denial_of_universal_nonresurrection_and_his_promise_to_those_who_belong_to_christ_use_different_premises:
  fixes christ :: "'person"
    and dead risen belongs willRise :: "'person \<Rightarrow> bool"
    and firstfruits :: "bool"
  assumes "dead christ \<and> risen christ"
    "firstfruits"
    "\<forall> x. firstfruits \<longrightarrow> belongs x \<longrightarrow> willRise x"
  shows "(\<not> (\<forall> x. dead x \<longrightarrow> \<not> risen x)) \<and> (\<forall> x. belongs x \<longrightarrow> willRise x)"
  using assms by blast

lemma the_geographical_reading_of_the_song_cannot_single_out_one_community_when_its_own_criterion_also_selects_another:
  fixes one another :: "'community"
    and southern selected :: "'community \<Rightarrow> bool"
  assumes "southern one"
    "southern another"
    "one \<noteq> another"
    "\<forall> x. southern x \<longrightarrow> selected x"
  shows "(selected one \<and> selected another) \<and> \<not> (\<forall> x. selected x \<longrightarrow> x = one)"
  using assms by metis

lemma wisdoms_singular_gift_to_jacob_and_the_unity_of_a_science_have_distinct_logical_scopes:
  fixes jacobsGift :: "'gift"
    and thisGift :: "'gift \<Rightarrow> bool"
    and received :: "'gift \<Rightarrow> bool"
    and holy revealable underAspect :: "'topic \<Rightarrow> bool"
  assumes "\<forall> g. thisGift g \<longleftrightarrow> g = jacobsGift"
    "received jacobsGift"
    "\<forall> t. holy t \<longrightarrow> revealable t"
    "\<forall> t. revealable t \<longrightarrow> underAspect t"
  shows "(\<exists> g. thisGift g \<and> received g \<and> (\<forall> h. thisGift h \<longrightarrow> h = g)) \<and> (\<forall> t. holy t \<longrightarrow> underAspect t)"
  using assms by blast

lemma a_learner_can_pass_from_a_philosophical_example_to_a_revealed_truth_without_the_example_furnishing_the_articles_authority:
  fixes natural divine :: "'ground"
    and article :: "'claim"
    and helps warrants :: "'ground \<Rightarrow> 'claim \<Rightarrow> bool"
  assumes "helps natural article"
    "warrants divine article"
    "\<not> warrants natural article"
  shows "(helps natural article \<and> warrants divine article \<and> natural \<noteq> divine) \<and> \<not> (\<forall> g p. helps g p \<longrightarrow> warrants g p)"
  using assms by metis

lemma mosess_permission_has_a_distinct_cause_without_becoming_a_command_to_divorce:
  fixes spouse :: "'person"
    and permitted commanded retained :: "'person \<Rightarrow> bool"
    and hardness :: "bool"
  assumes "hardness"
    "hardness \<longrightarrow> permitted spouse"
    "retained spouse"
    "\<forall> x. commanded x \<longrightarrow> \<not> retained x"
  shows "(permitted spouse \<and> \<not> commanded spouse) \<and> \<not> (\<forall> x. permitted x \<longrightarrow> commanded x)"
  using assms by blast

lemma the_one_ordering_a_person_to_an_end_and_the_end_to_which_the_person_is_ordered_have_distinct_roles_in_the_leonine_witnesses:
  fixes god person goal :: "'being"
    and appoints :: "'being \<Rightarrow> 'being \<Rightarrow> 'being \<Rightarrow> bool"
    and directed :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and inaccessible requiresDisclosure :: "'being \<Rightarrow> bool"
  assumes "appoints god person goal"
    "\<forall> a p e. appoints a p e \<longrightarrow> directed p e"
    "inaccessible goal"
    "\<forall> p e. directed p e \<longrightarrow> inaccessible e \<longrightarrow> requiresDisclosure e"
  shows "(directed person goal \<and> requiresDisclosure goal) \<and> (goal = god \<longrightarrow> directed person god \<and> requiresDisclosure god)"
  using assms by blast

lemma revelation_can_extend_reliable_access_to_a_second_learner_even_when_a_first_can_reach_the_truth_by_natural_reason:
  fixes first second :: "'person"
    and byReason byRevelation :: "'person \<Rightarrow> bool"
  assumes "byReason first"
    "\<not> byReason second"
    "byRevelation second"
  shows "(\<forall> x. byReason x \<longrightarrow> byReason x \<or> byRevelation x) \<and> (\<exists> x. (byReason x \<or> byRevelation x) \<and> \<not> byReason x) \<and> first \<noteq> second"
  using assms by metis

end
