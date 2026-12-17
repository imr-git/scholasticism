theory Aquinas_PossessingAFormAndActuallyAttendingToIt
  imports Aquinas_DisclosedMysteriesAndTheLimitsOfTheAngelicCommission
begin

lemma taking_every_dionysian_movement_of_an_intellect_as_an_unfinished_physical_change_would_make_its_operation_potential:
  fixes understanding :: "'kind"
    and dionysian incomplete towardTerm :: "'kind \<Rightarrow> bool"
  assumes "dionysian understanding"
    "\<forall> x. dionysian x \<longrightarrow> incomplete x"
    "\<forall> x. incomplete x \<longrightarrow> towardTerm x"
  shows "incomplete understanding \<and> towardTerm understanding"
  using assms by blast

lemma desire_for_an_object_yields_a_capacity_for_later_acquisition_only_under_the_premise_of_its_present_absence:
  fixes object :: "'kind"
    and desired held attainable :: "'kind \<Rightarrow> bool"
  assumes "desired object"
    "\<forall> x. desired x \<longrightarrow> \<not> held x"
    "\<forall> x. desired x \<longrightarrow> attainable x"
  shows "(\<exists> x. attainable x \<and> \<not> held x) \<and> \<not> (\<forall> x. desired x \<longrightarrow> held x)"
  using assms by blast

lemma potency_in_a_created_substance_implies_an_interval_of_unrealized_knowledge_only_with_a_temporal_transfer_rule:
  fixes angel :: "'person"
    and hasCapacity :: "'person \<Rightarrow> bool"
    and actualAt :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "hasCapacity angel"
    "\<forall> t. actualAt angel t"
  shows "hasCapacity angel \<and> \<not> (\<forall> x. hasCapacity x \<longrightarrow> (\<exists> t. \<not> actualAt x t))"
  using assms by blast

lemma continuous_actual_contemplation_of_the_word_excludes_an_interruption_with_respect_to_that_object:
  fixes sinceCreation contemplates :: "'kind \<Rightarrow> bool"
    and idleAsToWord :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. sinceCreation t \<longrightarrow> contemplates t"
    "\<forall> t. contemplates t \<longrightarrow> \<not> idleAsToWord t"
  shows "\<not> (\<exists> t. sinceCreation t \<and> idleAsToWord t)"
  using assms by blast

lemma acquiring_a_science_and_exercising_an_already_acquired_science_are_two_distinct_transitions:
  fixes untrained trained considering :: "'kind"
    and possesses attends :: "'kind \<Rightarrow> bool"
  assumes "\<not> possesses untrained"
    "possesses trained \<and> \<not> attends trained"
    "possesses considering \<and> attends considering"
  shows "(untrained \<noteq> trained \<and> trained \<noteq> considering) \<and> \<not> (\<forall> t. possesses t \<longrightarrow> attends t)"
  using assms by metis

lemma a_connaturally_possessed_form_precludes_an_initial_lack_while_later_disclosure_can_supply_a_previously_unknown_mystery:
  fixes early later :: "'kind"
    and existsAt naturalForm knowsMystery :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. existsAt t \<longrightarrow> naturalForm t"
    "existsAt early \<and> \<not> knowsMystery early"
    "existsAt later \<and> knowsMystery later"
  shows "\<not> (\<exists> s t. existsAt s \<and> existsAt t \<and> \<not> naturalForm s \<and> naturalForm t) \<and> (naturalForm early \<and> \<not> knowsMystery early) \<and> (naturalForm later \<and> knowsMystery later)"
  using an_actually_possessed_natural_knowledge_has_no_prior_stage_of_its_absence_from_the_knower[where existsAt=existsAt and possesses=naturalForm] assms by blast

lemma an_angel_can_omit_attention_to_a_connaturally_known_object_while_remaining_in_actual_beatific_contemplation:
  fixes word thing :: "'person"
    and now :: "'kind"
    and blessed :: "'kind \<Rightarrow> bool"
    and possessed attends :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "blessed now"
    "\<forall> t. blessed t \<longrightarrow> attends word t"
    "\<forall> p t. attends p t \<longrightarrow> possessed p t"
    "possessed thing now \<and> \<not> attends thing now"
  shows "(possessed word now \<and> attends word now) \<and> (possessed thing now \<and> \<not> attends thing now) \<and> word \<noteq> thing"
  using habitual_science_and_uninterrupted_vision[where word=word and blessed=blessed and possessed=possessed and considered=attends] assms by metis

lemma a_complete_exercise_called_movement_need_not_be_a_process_still_awaiting_its_end:
  fixes understanding building :: "'kind"
    and calledMotion attained :: "'kind \<Rightarrow> bool"
  assumes "calledMotion understanding \<and> attained understanding"
    "calledMotion building \<and> \<not> attained building"
  shows "understanding \<noteq> building \<and> \<not> (\<forall> x. calledMotion x \<longrightarrow> \<not> attained x) \<and> \<not> (\<forall> x. calledMotion x \<longrightarrow> attained x)"
  using assms by metis

lemma satisfaction_without_weariness_can_retain_desire_for_the_very_vision_currently_enjoyed:
  fixes vision :: "'kind"
    and enjoys desires tiresOf lacks :: "'kind \<Rightarrow> bool"
  assumes "enjoys vision \<and> desires vision"
    "\<forall> x. enjoys x \<longrightarrow> \<not> lacks x"
    "\<forall> x. enjoys x \<longrightarrow> desires x \<longrightarrow> \<not> tiresOf x"
  shows "(desires vision \<and> \<not> tiresOf vision \<and> \<not> lacks vision) \<and> \<not> (\<forall> x. desires x \<longrightarrow> lacks x)"
  using assms by blast

lemma desire_for_a_yet_undisclosed_detail_is_compatible_with_current_vision_of_the_word:
  fixes word detail :: "'kind"
    and seenNow desired seenLater :: "'kind \<Rightarrow> bool"
  assumes "seenNow word"
    "desired detail \<and> \<not> seenNow detail \<and> seenLater detail"
  shows "(seenNow word \<and> desired detail \<and> seenLater detail) \<and> word \<noteq> detail \<and> \<not> (\<forall> x. desired x \<longrightarrow> seenNow x)"
  using assms by metis

lemma the_presence_of_a_created_capacity_can_be_permanent_without_an_interval_of_bare_unactualized_power:
  fixes now :: "'kind"
    and existsAt hasCapacity hasForm :: "'kind \<Rightarrow> bool"
  assumes "existsAt now"
    "\<forall> t. existsAt t \<longrightarrow> hasCapacity t"
    "\<forall> t. existsAt t \<longrightarrow> hasForm t"
  shows "(hasCapacity now \<and> hasForm now) \<and> \<not> (\<exists> t. existsAt t \<and> hasCapacity t \<and> \<not> hasForm t)"
  using assms by blast

end
