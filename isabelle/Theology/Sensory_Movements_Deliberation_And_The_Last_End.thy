theory Sensory_Movements_Deliberation_And_The_Last_End
  imports Moral_Need_For_Grace Willing_As_Source_And_Subject_Of_An_Act
begin

lemma a_power_shared_with_other_animals_would_exclude_fault_in_its_human_exercise_only_if_its_mode_of_exercise_were_identical:
  fixes human beast :: "'p"
    and sensitive eligible :: "'p \<Rightarrow> bool"
  assumes "sensitive human \<and> sensitive beast"
    "\<not> eligible beast"
    "\<forall> p q. sensitive p \<longrightarrow> sensitive q \<longrightarrow> eligible p \<longrightarrow> eligible q"
  shows "\<not> eligible human"
  using assms by blast

lemma the_same_description_as_sensitive_can_apply_to_a_human_and_animal_power_without_equating_their_capacity_for_rational_direction:
  fixes human beast :: "'p"
    and sensitive underReason eligible :: "'p \<Rightarrow> bool"
  assumes "sensitive human \<and> sensitive beast"
    "underReason human \<and> \<not> underReason beast"
    "\<forall> p. sensitive p \<longrightarrow> underReason p \<longrightarrow> eligible p"
  shows "(eligible human \<and> sensitive beast) \<and> \<not> (\<forall> p. sensitive p \<longrightarrow> underReason p)"
  using assms by blast

lemma the_impossibility_of_avoiding_every_disorder_does_not_supply_the_objectors_needed_premise_that_a_specific_movement_is_unavoidable:
  fixes movement :: "'a"
    and imputable avoidable :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. imputable a \<longrightarrow> avoidable a"
    "\<not> avoidable movement"
  shows "\<not> imputable movement"
  using assms by blast

lemma the_case_of_turning_to_study_can_admit_a_way_to_resist_each_single_impulse_without_a_single_way_that_resists_every_impulse:
  fixes prevents :: "bool \<Rightarrow> bool \<Rightarrow> bool"
  assumes "\<forall> course event. prevents course event \<longleftrightarrow> course = event"
  shows "(\<forall> event. \<exists> course. prevents course event) \<and> \<not> (\<exists> course. \<forall> event. prevents course event)"
proof -
  from particular_avoidability_is_not_joint_avoidability have each: "\<forall>e::bool. \<exists>c::bool. c=e" and none: "\<not>(\<exists>c::bool. \<forall>e::bool. c=e)" by (rule conjunct1, rule conjunct2)
  have a: "\<forall>e. \<exists>c. prevents c e" using each assms by blast
  have n: "\<not>(\<exists>c. \<forall>e. prevents c e)" using none assms by blast
  from a n show ?thesis by (rule conjI)
qed

lemma the_exclusion_of_all_imputation_for_a_premature_movement_depends_on_requiring_complete_deliberation_for_every_own_act:
  fixes movement :: "'a"
    and deliberate own imputable :: "'a \<Rightarrow> bool"
  assumes "\<not> deliberate movement"
    "\<forall> a. own a \<longrightarrow> deliberate a"
    "\<forall> a. imputable a \<longrightarrow> own a"
  shows "\<not> imputable movement"
  using assms by blast

lemma a_movement_prior_to_full_deliberation_can_lack_the_perfection_of_a_human_act_without_being_entirely_outside_the_genus_of_fault:
  fixes movement :: "'a"
    and deliberated complete disordered venial :: "'a \<Rightarrow> bool"
  assumes "\<not> deliberated movement"
    "disordered movement"
    "\<forall> a. complete a \<longrightarrow> deliberated a"
    "\<forall> a. disordered a \<longrightarrow> \<not> complete a \<longrightarrow> venial a"
  shows "\<not> complete movement \<and> venial movement"
  using assms by blast

lemma the_pauline_unwanted_movement_can_be_attributed_to_sensitive_appetite_without_becoming_a_deliberately_willed_evil:
  fixes motion :: "'a"
    and concupiscence hated inAppetite endorsed :: "'a \<Rightarrow> bool"
  assumes "concupiscence motion \<and> hated motion"
    "\<forall> a. concupiscence a \<longrightarrow> inAppetite a"
    "\<forall> a. hated a \<longrightarrow> \<not> endorsed a"
  shows "(inAppetite motion \<and> \<not> endorsed motion) \<and> \<not> (\<forall> a. inAppetite a \<longrightarrow> endorsed a)"
  using assms by blast

lemma a_disordered_movement_of_sensitive_appetite_can_be_imputable_when_it_participates_in_the_wills_direction:
  fixes movement :: "'a"
    and sensory commanded voluntary disordered imputable :: "'a \<Rightarrow> bool"
  assumes "sensory movement \<and> commanded movement \<and> disordered movement"
    "\<forall> a. commanded a \<longrightarrow> voluntary a"
    "\<forall> a. voluntary a \<longrightarrow> disordered a \<longrightarrow> imputable a"
  shows "sensory movement \<and> imputable movement"
proof -
  have v: "voluntary movement" and d: "disordered movement" using assms(1,2) by blast+
  note r = sensitive_appetite_can_participate_in_voluntary_disorder[where voluntary=voluntary and disordered=disordered and culpable=imputable and movement=movement, OF v d assms(3)]
  from r assms(1) show ?thesis by blast
qed

lemma the_presence_of_bodily_pleasure_in_a_mortal_fault_does_not_by_itself_locate_the_mortality_in_the_sensitive_power:
  fixes fault :: "'a"
    and bodilyObject mortal mortalFromSense :: "'a \<Rightarrow> bool"
  assumes "bodilyObject fault \<and> mortal fault"
    "\<forall> a. bodilyObject a \<longrightarrow> mortal a \<longrightarrow> mortalFromSense a"
  shows "mortalFromSense fault"
  using assms by blast

lemma sensitive_appetite_can_contribute_to_an_act_whose_mortal_character_requires_the_rational_direction_of_an_end:
  fixes choice :: "'a"
    and sensoryContribution rationalConsent mortal senseAlone :: "'a \<Rightarrow> bool"
  assumes "sensoryContribution choice \<and> mortal choice"
    "\<forall> a. mortal a \<longrightarrow> rationalConsent a"
    "\<forall> a. senseAlone a \<longrightarrow> \<not> rationalConsent a"
  shows "(sensoryContribution choice \<and> rationalConsent choice) \<and> \<not> senseAlone choice"
  using assms by blast

lemma locating_an_appetitive_virtue_in_the_sensitive_power_yields_an_argument_for_mortal_fault_there_only_if_the_contraries_are_compared_under_exactly_the_same_respect:
  fixes sense :: "'p"
    and hasVirtue canBearMortal :: "'p \<Rightarrow> bool"
  assumes "hasVirtue sense"
    "\<forall> p. hasVirtue p \<longrightarrow> canBearMortal p"
  shows "canBearMortal sense"
  using assms by blast

lemma the_perfected_act_of_an_appetitive_virtue_requires_choice_and_prudence_even_when_the_virtue_perfects_a_sensitive_power:
  fixes habitAct movement :: "'a"
    and completed chooses prudent sensory :: "'a \<Rightarrow> bool"
  assumes "completed habitAct \<and> sensory habitAct"
    "\<forall> a. completed a \<longrightarrow> chooses a \<and> prudent a"
    "sensory movement \<and> \<not> prudent movement"
  shows "(sensory habitAct \<and> chooses habitAct \<and> prudent habitAct) \<and> \<not> completed movement"
  using assms by blast

lemma a_disposition_would_force_its_completion_into_the_same_faculty_if_every_disposition_shared_the_subject_of_its_result:
  fixes venial mortal :: "'d"
    and sense :: "'p"
    and located :: "'d \<Rightarrow> 'p"
    and disposes :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "disposes venial mortal"
    "located venial = sense"
    "\<forall> x y. disposes x y \<longrightarrow> located x = located y"
  shows "located mortal = sense"
  using assms by metis

lemma a_good_imagination_can_dispose_toward_knowledge_in_a_different_power_so_disposition_alone_does_not_locate_the_result:
  fixes image knowledge :: "'d"
    and imagination intellect :: "'p"
    and located :: "'d \<Rightarrow> 'p"
    and disposes :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "disposes image knowledge"
    "located image = imagination \<and> located knowledge = intellect"
    "imagination \<noteq> intellect"
  shows "disposes image knowledge \<and> \<not> (\<forall> x y. disposes x y \<longrightarrow> located x = located y)"
  using assms by metis

lemma the_remaining_movement_of_appetite_in_someone_in_grace_prevents_identifying_every_such_movement_with_a_mortal_fault:
  fixes person :: "'p"
    and inGrace disorderedMotion mortal :: "'p \<Rightarrow> bool"
  assumes "inGrace person \<and> disorderedMotion person"
    "\<forall> p. inGrace p \<longrightarrow> \<not> mortal p"
  shows "(disorderedMotion person \<and> \<not> mortal person) \<and> \<not> (\<forall> p. disorderedMotion p \<longrightarrow> mortal p)"
  using assms by blast

lemma the_faculty_incapable_of_ordering_to_the_ultimate_end_is_incapable_of_mortal_fault_by_itself_even_when_it_can_produce_a_sensitive_movement:
  fixes sense :: "'p"
    and sensitive capableOfEnd capableMortal :: "'p \<Rightarrow> bool"
  assumes "sensitive sense"
    "\<not> capableOfEnd sense"
    "\<forall> p. capableMortal p \<longrightarrow> capableOfEnd p"
  shows "(sensitive sense \<and> \<not> capableMortal sense) \<and> \<not> (\<forall> p. sensitive p \<longrightarrow> capableMortal p)"
proof -
  note n = sensitive_appetite_alone_cannot_reverse_the_last_end[where canOrderLastEnd=capableOfEnd and capableMortal=capableMortal and sense=sense, OF assms(2,3)]
  from n assms(1) show ?thesis by blast
qed

end
