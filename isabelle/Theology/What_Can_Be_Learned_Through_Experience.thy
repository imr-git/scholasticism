theory What_Can_Be_Learned_Through_Experience
  imports Infused_And_Acquired_Knowledge
begin

lemma an_unexperienced_object_escapes_acquired_knowledge_if_each_object_must_itself_have_been_experienced:
  fixes experienced acquired :: "'o \<Rightarrow> bool"
  assumes "\<exists> x. \<not> experienced x"
    "\<forall> x. acquired x \<longrightarrow> experienced x"
  shows "\<not> (\<forall> x. acquired x)"
  using assms by blast

lemma an_unexperienced_effect_can_be_known_by_reason_from_an_experienced_cause:
  fixes cause effect :: "'o"
    and experienced known :: "'o \<Rightarrow> bool"
    and derives :: "'o \<Rightarrow> 'o \<Rightarrow> bool"
  assumes "experienced cause"
    "\<not> experienced effect"
    "derives cause effect"
    "\<forall> x y. experienced x \<longrightarrow> derives x y \<longrightarrow> known y"
  shows "(known effect \<and> \<not> experienced effect) \<and> \<not> (\<forall> x. known x \<longrightarrow> experienced x)"
  using assms by blast

lemma lack_of_direct_sensation_refutes_universal_acquired_knowledge_on_an_object_by_object_sensation_rule:
  fixes sensible presented acquired :: "'o \<Rightarrow> bool"
  assumes "\<exists> x. sensible x \<and> \<not> presented x"
    "\<forall> x. acquired x \<longrightarrow> presented x"
  shows "\<exists> x. sensible x \<and> \<not> acquired x"
  using assms by blast

lemma perceiving_a_celestial_body_can_give_knowledge_of_an_unseen_terrestrial_effect_on_the_assumed_causal_account:
  fixes sky :: "'b"
    and outcome :: "'e"
    and seen knowsPower :: "'b \<Rightarrow> bool"
    and produces :: "'b \<Rightarrow> 'e \<Rightarrow> bool"
    and known sensed :: "'e \<Rightarrow> bool"
  assumes "seen sky"
    "\<forall> b. seen b \<longrightarrow> knowsPower b"
    "produces sky outcome"
    "\<forall> b e. knowsPower b \<longrightarrow> produces b e \<longrightarrow> known e"
    "\<not> sensed outcome"
  shows "known outcome \<and> \<not> sensed outcome"
  using assms by blast

lemma unrestricted_equality_of_objects_would_collapse_acquired_and_infused_grades_if_range_settled_quantity:
  fixes infused acquired :: "'o \<Rightarrow> bool"
    and equalKnowledge :: "bool"
  assumes "\<forall> x. infused x"
    "\<not> equalKnowledge"
    "(\<forall> x. acquired x \<longleftrightarrow> infused x) \<longrightarrow> equalKnowledge"
  shows "\<not> (\<forall> x. acquired x)"
  using assms by blast

lemma perfection_excludes_a_missing_addition_within_the_scope_proper_to_acquired_knowledge:
  fixes inRange acquired :: "'o \<Rightarrow> bool"
    and addable :: "bool"
  assumes "\<not> addable"
    "\<forall> x. inRange x \<longrightarrow> \<not> acquired x \<longrightarrow> addable"
  shows "\<forall> x. inRange x \<longrightarrow> acquired x"
  using assms by blast

lemma stable_fullness_of_infused_knowledge_transfers_to_acquired_knowledge_only_if_their_temporal_modes_are_alike:
  fixes infused acquired :: "'k"
    and fulfillsRange grows :: "'k \<Rightarrow> bool"
  assumes "fulfillsRange infused \<and> fulfillsRange acquired"
    "\<not> grows infused"
    "\<forall> a b. fulfillsRange a \<longrightarrow> fulfillsRange b \<longrightarrow> grows b \<longrightarrow> grows a"
  shows "\<not> grows acquired"
  using assms by blast

lemma growth_is_excluded_if_every_lack_of_a_later_attainment_is_present_imperfection:
  fixes grows admitsAddition presentlyImperfect :: "bool"
  assumes "grows \<longrightarrow> admitsAddition"
    "admitsAddition \<longrightarrow> presentlyImperfect"
    "\<not> presentlyImperfect"
  shows "\<not> grows"
  using assms by blast

lemma being_complete_for_each_age_is_compatible_with_a_later_addition_to_acquired_knowledge:
  fixes earlier later :: "'t"
    and item :: "'o"
    and due acquired :: "'t \<Rightarrow> 'o \<Rightarrow> bool"
  assumes "\<forall> t x. due t x \<longrightarrow> acquired t x"
    "due later item"
    "\<not> acquired earlier item"
  shows "(acquired later item \<and> \<not> acquired earlier item) \<and> \<not> (\<forall> t u x. acquired t x \<longrightarrow> acquired u x)"
  using assms by blast

lemma damascenes_reverence_for_the_union_excludes_an_unrestricted_growth_claim_on_the_objectors_reading:
  fixes acquiredGrowth prohibitedAddition reveresUnion :: "bool"
  assumes "acquiredGrowth \<longrightarrow> prohibitedAddition"
    "prohibitedAddition \<longrightarrow> \<not> reveresUnion"
    "reveresUnion"
  shows "\<not> acquiredGrowth"
  using assms by blast

lemma adding_a_species_by_natural_abstraction_can_leave_every_infused_species_unchanged:
  fixes item :: "'o"
    and before after infusedBefore infusedAfter :: "'o \<Rightarrow> bool"
  assumes "after item \<and> \<not> before item"
    "\<forall> x. infusedBefore x \<longleftrightarrow> infusedAfter x"
  shows "(\<exists> x. after x \<and> \<not> before x) \<and> \<not> (\<exists> x. infusedAfter x \<and> \<not> infusedBefore x)"
  using assms by blast

lemma the_progress_in_luke_is_referred_to_acquired_knowledge_by_ambroses_human_wisdom_and_the_action_of_the_agent_intellect:
  fixes wisdom :: "'k"
    and progresses human byAbstraction :: "'k \<Rightarrow> bool"
  assumes "progresses wisdom"
    "human wisdom"
    "\<forall> k. human k \<longrightarrow> byAbstraction k"
  shows "\<exists> k. progresses k \<and> byAbstraction k"
  using assms by blast

lemma the_dialogue_in_the_temple_implies_learning_if_the_roles_of_questioner_and_answerer_always_belong_to_a_pupil:
  fixes jesus doctors :: "'p"
    and asks answers learnsFrom :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "asks jesus doctors \<and> answers jesus doctors"
    "\<forall> p q. asks p q \<longrightarrow> answers p q \<longrightarrow> learnsFrom p q"
  shows "learnsFrom jesus doctors"
  using assms by blast

lemma the_preference_for_teaching_over_sensation_depends_on_treating_the_teachers_actual_forms_as_the_learners_immediate_source:
  fixes instruction sensation :: "'m"
    and moreExcellent :: "'m \<Rightarrow> 'm \<Rightarrow> bool"
    and available :: "'m \<Rightarrow> bool"
  assumes "moreExcellent instruction sensation"
    "available sensation"
    "\<forall> x y. moreExcellent x y \<longrightarrow> available y \<longrightarrow> available x"
  shows "available instruction"
  using assms by blast

lemma spoken_words_and_created_things_can_both_mediate_knowledge_as_sensible_signs:
  fixes word creature :: "'s"
    and teacher god :: "'p"
    and sensible :: "'s \<Rightarrow> bool"
    and signifies :: "'s \<Rightarrow> 'p \<Rightarrow> bool"
    and accessesThrough :: "'p \<Rightarrow> 's \<Rightarrow> bool"
  assumes "sensible word \<and> signifies word teacher"
    "sensible creature \<and> signifies creature god"
    "\<forall> s p. sensible s \<longrightarrow> signifies s p \<longrightarrow> accessesThrough p s"
    "teacher \<noteq> god"
  shows "(accessesThrough teacher word \<and> accessesThrough god creature) \<and> teacher \<noteq> god"
  using assms by blast

lemma being_yet_to_learn_something_and_hearing_it_meaningfully_together_supply_the_occasion_to_learn_from_another:
  fixes early :: "'t"
    and item :: "'o"
    and knows hears canLearn :: "'t \<Rightarrow> 'o \<Rightarrow> bool"
  assumes "\<not> knows early item"
    "hears early item"
    "\<forall> t x. hears t x \<longrightarrow> \<not> knows t x \<longrightarrow> canLearn t x"
  shows "canLearn early item"
  using assms by blast

lemma hearing_words_only_at_an_age_fit_for_discovery_blocks_the_inference_to_an_earlier_lesson:
  fixes hears fitToDiscover earlierThanFit :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. hears t \<longrightarrow> fitToDiscover t"
    "\<forall> t. earlierThanFit t \<longrightarrow> \<not> fitToDiscover t"
  shows "\<not> (\<exists> t. earlierThanFit t \<and> hears t)"
  using assms by blast

lemma the_teacher_constituted_for_all_nations_need_not_depend_on_a_human_teacher_when_he_questions_others:
  fixes christ :: "'p"
    and first asks witness :: "'p \<Rightarrow> bool"
    and learnsFrom :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "witness christ \<and> first christ"
    "\<forall> p. first p \<longrightarrow> (\<forall> q. \<not> learnsFrom p q)"
    "asks christ"
  shows "(witness christ \<and> asks christ) \<and> \<not> (\<forall> p. asks p \<longrightarrow> (\<exists> q. learnsFrom p q))"
proof -
  have h: "asks christ \<and> \<not> (\<forall>p. asks p \<longrightarrow> (\<exists>q. learnsFrom p q))"
    by (rule the_first_teacher_and_his_questions[where first=first]) (use assms in blast)+
  from h assms(1) show ?thesis by blast
qed

lemma jobs_description_of_instructive_encouragement_entails_angelic_teaching_if_it_applies_to_every_strengthening:
  fixes angel christ :: "'p"
    and strengthens teaches :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "strengthens angel christ"
    "\<forall> p q. strengthens p q \<longrightarrow> teaches p q"
  shows "teaches angel christ"
  using assms by blast

lemma the_angelic_order_in_dionysius_counts_as_instruction_only_if_it_is_addressed_to_christ_himself:
  fixes jesus :: "'p"
    and arrangement :: "'e"
    and byAngel :: "'e \<Rightarrow> bool"
    and addressedTo instructs :: "'e \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "byAngel arrangement"
    "addressedTo arrangement jesus"
    "\<forall> e p. byAngel e \<longrightarrow> addressedTo e p \<longrightarrow> instructs e p"
  shows "instructs arrangement jesus"
  using assms by blast

lemma instructing_joseph_about_the_childs_journey_does_not_make_the_child_the_addressee_of_the_instruction:
  fixes joseph jesus :: "'p"
    and journey :: "'e"
    and recipient concerns :: "'e \<Rightarrow> 'p"
    and angelic :: "'e \<Rightarrow> bool"
  assumes "angelic journey"
    "recipient journey = joseph"
    "concerns journey = jesus"
    "joseph \<noteq> jesus"
  shows "(angelic journey \<and> concerns journey = jesus) \<and> recipient journey \<noteq> jesus"
  using assms by metis

lemma heat_and_cold_would_imply_angelic_illumination_only_if_the_bodily_hierarchy_transfers_to_mental_influence:
  fixes heat cold receivesAngelicLight :: "bool"
  assumes "heat \<and> cold"
    "heat \<longrightarrow> cold \<longrightarrow> receivesAngelicLight"
  shows "receivesAngelicLight"
  using assms by blast

lemma bodily_passibility_and_a_soul_perfected_in_knowledge_can_have_different_relations_to_created_influences:
  fixes cognition :: "'e"
    and knows experience infused angelic :: "'e \<Rightarrow> bool"
    and affectedByHeat :: "bool"
  assumes "affectedByHeat"
    "knows cognition"
    "\<forall> e. knows e \<longrightarrow> experience e \<or> infused e"
    "\<forall> e. experience e \<longrightarrow> \<not> angelic e"
    "\<forall> e. infused e \<longrightarrow> \<not> angelic e"
  shows "(affectedByHeat \<and> \<not> angelic cognition) \<and> \<not> (affectedByHeat \<longrightarrow> angelic cognition)"
proof -
  have h: "\<forall>e. knows e \<longrightarrow> \<not> angelic e" by (rule ministration_does_not_entail_angelic_instruction[where experience=experience and infused=infused]) (use assms in blast)+
  from h assms(1,2) show ?thesis by blast
qed

lemma the_highest_angels_questioning_jesus_identifies_them_as_pupils_in_the_order_of_divine_operation:
  fixes jesus angel :: "'p"
    and teaches :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and asks :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "asks angel jesus"
    "\<forall> p. asks p jesus \<longrightarrow> teaches jesus p"
    "\<forall> p q. teaches p q \<longrightarrow> \<not> teaches q p"
  shows "teaches jesus angel \<and> \<not> teaches angel jesus"
  using assms by blast

end
