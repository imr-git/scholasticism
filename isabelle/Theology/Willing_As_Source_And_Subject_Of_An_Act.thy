theory Willing_As_Source_And_Subject_Of_An_Act
  imports Moral_Sin_Subject Persons_Wronged_And_Persons_Responsible
begin

lemma the_dionysian_principle_excludes_a_fault_from_the_will_only_if_willing_a_fault_requires_choosing_evil_as_evil:
  fixes fault :: "'a"
    and chosenAsEvil inWill :: "'a \<Rightarrow> bool"
  assumes "\<not> chosenAsEvil fault"
    "\<forall> a. inWill a \<longrightarrow> chosenAsEvil a"
  shows "\<not> inWill fault"
  using assms by blast

lemma a_chosen_object_can_be_evil_and_appear_good_to_the_agent_without_the_agent_choosing_it_under_the_description_of_evil:
  fixes object :: "'a"
    and appearsGood evil wants choosesAsEvil :: "'a \<Rightarrow> bool"
  assumes "appearsGood object \<and> evil object \<and> wants object"
    "\<forall> a. appearsGood a \<longrightarrow> wants a \<longrightarrow> \<not> choosesAsEvil a"
  shows "(wants object \<and> evil object \<and> \<not> choosesAsEvil object) \<and> \<not> (\<forall> a. wants a \<longrightarrow> \<not> evil a)"
  using assms by blast

lemma attributing_an_error_to_apprehension_excludes_willing_from_culpability_only_on_an_assumption_of_exclusive_responsibility:
  fixes choice :: "'a"
    and appearsGood actualGood apprehensiveError voluntaryDefect :: "'a \<Rightarrow> bool"
  assumes "appearsGood choice \<and> \<not> actualGood choice"
    "\<forall> a. appearsGood a \<longrightarrow> \<not> actualGood a \<longrightarrow> apprehensiveError a"
    "\<forall> a. apprehensiveError a \<longrightarrow> \<not> voluntaryDefect a"
  shows "apprehensiveError choice \<and> \<not> voluntaryDefect choice"
  using assms by blast

lemma an_apprehensive_error_can_be_an_object_of_imputation_only_if_it_is_subject_to_the_will_in_the_relevant_way:
  fixes invincible negligent :: "'a"
    and error underWill imputable :: "'a \<Rightarrow> bool"
  assumes "error invincible \<and> \<not> underWill invincible"
    "error negligent \<and> imputable negligent"
    "\<forall> a. imputable a \<longrightarrow> underWill a"
  shows "(error invincible \<and> \<not> imputable invincible) \<and> underWill negligent \<and> \<not> (\<forall> a. error a \<longrightarrow> imputable a)"
  using assms by blast

lemma the_claim_that_the_will_is_first_in_culpable_causation_yields_exclusion_from_subjecthood_only_if_its_causation_is_transitive:
  fixes will :: "'p"
    and firstCulpable movesOther subjectOf :: "'p \<Rightarrow> bool"
    and prior voluntary inVoluntaryRoot imputable :: "'c \<Rightarrow> bool"
  assumes "firstCulpable will"
    "\<forall> p. firstCulpable p \<longrightarrow> movesOther p"
    "\<forall> p. movesOther p \<longrightarrow> \<not> subjectOf p"
    "\<forall> c. prior c \<longrightarrow> voluntary c \<longrightarrow> inVoluntaryRoot c"
    "\<forall> c. imputable c \<longrightarrow> voluntary c"
  shows "(\<forall> c. prior c \<longrightarrow> \<not> inVoluntaryRoot c \<longrightarrow> \<not> imputable c) \<and> \<not> subjectOf will"
  using assms by blast

lemma a_power_can_be_both_origin_and_subject_of_an_immanent_act_without_making_an_external_patient_the_subject_of_that_same_act:
  fixes choice :: "'a"
    and will patient :: "'p"
    and source subjectOf :: "'a \<Rightarrow> 'p"
    and immanent :: "'a \<Rightarrow> bool"
  assumes "source choice = will"
    "immanent choice"
    "\<forall> a. immanent a \<longrightarrow> subjectOf a = source a"
    "will \<noteq> patient"
  shows "(subjectOf choice = will \<and> source choice = will) \<and> subjectOf choice \<noteq> patient"
  using assms by metis

lemma one_faculty_of_willing_can_be_present_in_right_living_and_in_fault_without_making_unaided_will_sufficient_for_right_living:
  fixes right fault :: "'a"
    and rightlyLiving sins wills helped :: "'a \<Rightarrow> bool"
  assumes "rightlyLiving right \<and> sins fault"
    "\<forall> a. rightlyLiving a \<longrightarrow> wills a \<and> helped a"
    "\<forall> a. sins a \<longrightarrow> wills a"
    "\<forall> a. sins a \<longrightarrow> \<not> rightlyLiving a"
  shows "(wills right \<and> helped right \<and> wills fault) \<and> \<not> (\<forall> a. wills a \<longrightarrow> rightlyLiving a)"
  using assms by blast

lemma the_will_can_be_the_subject_of_a_fault_although_the_material_result_of_an_exterior_action_is_in_a_distinct_patient:
  fixes choice :: "'a"
    and will patient :: "'p"
    and origin subjectOf :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and voluntaryFault :: "'a \<Rightarrow> bool"
  assumes "voluntaryFault choice"
    "\<forall> a. voluntaryFault a \<longrightarrow> origin a will"
    "\<forall> a p. origin a p \<longrightarrow> subjectOf a p"
    "will \<noteq> patient"
  shows "(subjectOf choice will \<and> will \<noteq> patient) \<and> \<not> (\<forall> p. subjectOf choice p \<longrightarrow> p = patient)"
proof -
  note w = will_is_a_subject_of_voluntary_fault[where principle=origin and subjectOf=subjectOf and voluntaryFault=voluntaryFault and will=will and a=choice, OF assms(1-3)]
  from w assms(4) show ?thesis by blast
qed

lemma requiring_will_for_every_fault_does_not_by_itself_equate_the_will_with_every_participating_power:
  fixes fault :: "'a"
    and will :: "'p"
    and voluntary :: "'a \<Rightarrow> bool"
    and participates :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "voluntary fault"
    "\<forall> a p. voluntary a \<longrightarrow> participates a p \<longrightarrow> p = will"
  shows "\<forall> p. participates fault p \<longrightarrow> p = will"
  using assms by blast

lemma the_first_mover_and_a_moved_faculty_can_both_contribute_to_one_voluntary_act:
  fixes will appetite :: "'p"
    and act :: "'a"
    and commands :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and exercises :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and firstSource :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "commands will appetite"
    "exercises appetite act"
    "\<forall> p q a. commands p q \<longrightarrow> exercises q a \<longrightarrow> firstSource p a"
    "will \<noteq> appetite"
  shows "(firstSource will act \<and> exercises appetite act) \<and> will \<noteq> appetite"
  using assms by blast

lemma exclusive_order_to_rational_good_would_make_will_the_only_subject_if_every_moral_subject_had_to_have_that_as_its_own_formal_object:
  fixes will :: "'p"
    and universalGood subjectOfFault :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. universalGood p \<longrightarrow> p = will"
    "\<forall> p. subjectOfFault p \<longrightarrow> universalGood p"
  shows "\<forall> p. subjectOfFault p \<longrightarrow> p = will"
  using assms by blast

lemma a_particular_good_can_become_the_object_of_virtue_or_fault_through_participation_in_reason_and_will:
  fixes appetite :: "'p"
    and particularGood participates rationallyMeasured hasUniversalObject :: "'p \<Rightarrow> bool"
  assumes "particularGood appetite \<and> \<not> hasUniversalObject appetite"
    "participates appetite"
    "\<forall> p. particularGood p \<longrightarrow> participates p \<longrightarrow> rationallyMeasured p"
  shows "(rationallyMeasured appetite \<and> \<not> hasUniversalObject appetite) \<and> \<not> (\<forall> p. rationallyMeasured p \<longrightarrow> hasUniversalObject p)"
  using assms by blast

lemma if_external_limbs_and_inner_powers_participated_in_exactly_the_same_way_their_common_being_moved_would_not_distinguish_subjects_of_fault:
  fixes limb appetite :: "'p"
    and moved eligible :: "'p \<Rightarrow> bool"
  assumes "moved limb \<and> moved appetite"
    "\<not> eligible limb"
    "\<forall> p q. moved p \<longrightarrow> moved q \<longrightarrow> eligible p \<longrightarrow> eligible q"
  shows "\<not> eligible appetite"
  using assms by blast

lemma being_moved_does_not_make_an_inner_appetite_a_mere_bodily_instrument_when_it_also_acts_as_a_principle:
  fixes limb appetite :: "'p"
    and moved actsAsPrinciple :: "'p \<Rightarrow> bool"
  assumes "moved limb \<and> \<not> actsAsPrinciple limb"
    "moved appetite \<and> actsAsPrinciple appetite"
  shows "(moved limb \<and> moved appetite) \<and> limb \<noteq> appetite \<and> \<not> (\<forall> p. moved p \<longrightarrow> \<not> actsAsPrinciple p)"
  using assms by metis

lemma a_faculty_distinct_from_will_can_be_a_subject_of_fault_if_contrary_virtues_and_faults_admit_the_same_subject:
  fixes will appetite :: "'p"
    and virtueSubject faultSubject :: "'p \<Rightarrow> bool"
  assumes "virtueSubject appetite"
    "\<forall> p. virtueSubject p \<longrightarrow> faultSubject p"
    "appetite \<noteq> will"
  shows "(\<exists> p. p \<noteq> will \<and> faultSubject p) \<and> \<not> (\<forall> p. faultSubject p \<longrightarrow> p = will)"
  using assms by blast

lemma the_capacity_of_a_distinct_faculty_to_receive_a_voluntary_command_makes_it_eligible_as_a_subject_of_fully_voluntary_disorder:
  fixes faculty will :: "'p"
    and commanded eligible :: "'p \<Rightarrow> bool"
  assumes "faculty \<noteq> will"
    "commanded faculty"
    "\<forall> p. commanded p \<longrightarrow> eligible p"
  shows "(\<exists> p. p \<noteq> will \<and> eligible p) \<and> \<not> (\<forall> p. eligible p \<longrightarrow> p = will)"
proof -
  note r = command_extends_voluntariness_to_other_powers[where commanded=commanded and eligible=eligible and faculty=faculty and will=will, OF assms(1-3)]
  from r show ?thesis by blast
qed

end
