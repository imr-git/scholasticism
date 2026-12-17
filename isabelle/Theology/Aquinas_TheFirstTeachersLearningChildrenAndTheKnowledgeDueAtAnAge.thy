theory Aquinas_TheFirstTeachersLearningChildrenAndTheKnowledgeDueAtAnAge
  imports Aquinas_ElectionPreservationAndTheFixityOfTheWill
begin

lemma transmitting_what_belongs_to_the_whole_nature_does_not_transmit_the_first_teachers_individual_science:
  fixes adam child :: "'person"
    and common science :: "'gift"
    and shares :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and commonGift :: "'gift \<Rightarrow> bool"
    and has :: "'person \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes "shares child adam"
    "has adam common"
    "commonGift common"
    "\<forall> x y g. shares x y \<longrightarrow> commonGift g \<longrightarrow> has y g \<longrightarrow> has x g"
    "has adam science \<and> \<not> has child science"
  shows "(has child common \<and> \<not> has child science) \<and> \<not> (\<forall> g. has adam g \<longrightarrow> has child g)"
  using a_species_wide_gift_can_follow_a_shared_nature_even_when_a_parents_personal_characteristic_does_not[where parent=adam and child=child and justice=common and personal=science and shares=shares and species=commonGift and has=has, OF assms] assms(5) by blast

lemma absence_of_penal_ignorance_excludes_every_unknown_truth_only_if_every_truth_is_already_due:
  fixes lesson :: "'truth"
    and knows due :: "'truth \<Rightarrow> bool"
  assumes "\<forall> t. due t \<longrightarrow> knows t"
    "\<not> knows lesson"
  shows "\<not> due lesson \<and> \<not> (\<forall> t. due t) \<and> \<not> (\<forall> t. knows t)"
  using assms by blast

lemma knowledge_sufficient_for_the_work_of_justice_need_not_include_every_later_conclusion_of_a_science:
  fixes precept laterLesson :: "'truth"
    and needed known :: "'truth \<Rightarrow> bool"
  assumes "needed precept"
    "\<forall> t. needed t \<longrightarrow> known t"
    "\<not> known laterLesson"
  shows "known precept \<and> \<not> needed laterLesson \<and> \<not> (\<forall> t. known t)"
  using assms by blast

lemma aristotles_unwritten_tablet_illustrates_a_capacity_to_know_a_form_without_present_possession_of_that_form:
  fixes lesson :: "'truth"
    and attainable initiallyKnown acquired :: "'truth \<Rightarrow> bool"
  assumes "attainable lesson"
    "\<not> initiallyKnown lesson"
    "acquired lesson"
  shows "(attainable lesson \<and> acquired lesson) \<and> \<not> (\<forall> t. attainable t \<longrightarrow> initiallyKnown t) \<and> \<not> (\<forall> t. acquired t \<longrightarrow> initiallyKnown t)"
  using assms by blast

lemma the_ordinary_sensory_route_can_supply_knowledge_later_by_instruction_or_discovery_without_supposing_a_complete_science_at_birth:
  fixes child :: "'person"
    and bySense complete awaits discovers taught learns :: "'person \<Rightarrow> bool"
  assumes "bySense child"
    "\<forall> p. bySense p \<longrightarrow> awaits p"
    "\<forall> p. awaits p \<longrightarrow> \<not> complete p"
    "discovers child \<or> taught child"
    "\<forall> p. (discovers p \<or> taught p) \<longrightarrow> learns p"
  shows "(\<not> complete child \<and> learns child) \<and> \<not> (\<forall> p. learns p \<longrightarrow> complete p)"
  using natural_acquisition_excludes_complete_science_at_birth[where child=child and acquiresBySense=bySense and alreadyComplete=complete and awaitsExperience=awaits, OF assms(1,2,3)] assms(4,5) by blast

lemma what_the_first_teacher_needs_to_know_before_instruction_is_not_yet_owed_to_a_pupil_who_can_learn_it_from_him:
  fixes lesson :: "'fact"
    and teachable assigned initiallyKnows childKnowsAtBirth childLearns :: "'fact \<Rightarrow> bool"
  assumes "\<forall> f. teachable f \<longrightarrow> assigned f"
    "\<forall> f. assigned f \<longrightarrow> initiallyKnows f"
    "teachable lesson"
    "\<not> childKnowsAtBirth lesson \<and> childLearns lesson"
  shows "(initiallyKnows lesson \<and> childLearns lesson) \<and> \<not> (\<forall> f. initiallyKnows f \<longrightarrow> childKnowsAtBirth f)"
  using the_requirement_for_a_first_teacher_follows_from_the_order_of_actual_instruction_and_has_a_determinate_range[where teachable=teachable and assigned=assigned and initiallyKnows=initiallyKnows, OF assms(1,2)] assms(3,4) by blast

lemma the_knowledge_owed_to_a_child_can_change_with_age_without_any_intervening_fault_of_ignorance:
  fixes infant later :: "'stage"
    and lesson :: "'truth"
    and knows due penal :: "'stage \<Rightarrow> 'truth \<Rightarrow> bool"
  assumes "\<not> knows infant lesson"
    "\<not> due infant lesson"
    "knows later lesson"
    "due later lesson"
    "\<forall> s t. penal s t \<longrightarrow> due s t \<and> \<not> knows s t"
  shows "(\<not> penal infant lesson \<and> \<not> penal later lesson) \<and> infant \<noteq> later \<and> \<not> (\<forall> s t. \<not> knows s t \<longrightarrow> penal s t)"
  using the_earlier_stage_can_lack_a_later_lesson_without_the_obscuration_of_knowledge_due_at_its_own_time[where infant=infant and later=later and lesson=lesson and knows=knows and due=due and penal=penal, OF assms] by blast

lemma the_holy_angels_receiving_illumination_supply_a_case_of_previous_nescience_without_a_fault:
  fixes before afterStage :: "'stage"
    and holy knows :: "'stage \<Rightarrow> bool"
  assumes "holy before \<and> holy afterStage"
    "\<not> knows before \<and> knows afterStage"
  shows "before \<noteq> afterStage \<and> \<not> (\<forall> s. holy s \<longrightarrow> knows s) \<and> (\<exists> s. holy s \<and> knows s)"
  using assms by blast

lemma sufficient_direction_by_first_principles_of_right_action_is_compatible_with_unlearned_conclusions_in_other_matters:
  fixes task :: "'act"
    and rule other :: "'truth"
    and applies :: "'truth \<Rightarrow> 'act \<Rightarrow> bool"
    and known :: "'truth \<Rightarrow> bool"
    and directed :: "'act \<Rightarrow> bool"
  assumes "known rule"
    "applies rule task"
    "\<forall> p a. known p \<longrightarrow> applies p a \<longrightarrow> directed a"
    "\<not> known other"
  shows "directed task \<and> rule \<noteq> other \<and> \<not> (\<forall> t. known t)"
  using assms by blast

end
