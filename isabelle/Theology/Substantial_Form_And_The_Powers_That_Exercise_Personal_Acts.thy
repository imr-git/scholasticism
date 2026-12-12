theory Substantial_Form_And_The_Powers_That_Exercise_Personal_Acts
  imports Aquinas_HumanSoul The_Law_In_The_Members_And_The_Order_Of_Embodiment
begin

lemma the_personal_wills_inability_to_move_the_substance_of_the_soul_excludes_the_essence_only_if_every_fault_requires_that_sort_of_motion:
  fixes essence :: "'s"
    and movedByOwnWill subject :: "'s \<Rightarrow> bool"
  assumes "\<not> movedByOwnWill essence"
    "\<forall> s. subject s \<longrightarrow> movedByOwnWill s"
  shows "\<not> subject essence"
  using assms by blast

lemma the_childs_own_will_and_the_first_parents_act_through_generation_reach_distinct_immediate_terms:
  fixes essence power :: "'s"
    and generationReaches ownWillReaches :: "'s \<Rightarrow> bool"
  assumes "generationReaches essence"
    "\<not> ownWillReaches essence"
    "ownWillReaches power"
  shows "(generationReaches essence \<and> ownWillReaches power) \<and> \<not> (\<forall> s. generationReaches s \<longrightarrow> ownWillReaches s)"
  using assms by blast

lemma the_argument_from_virtue_and_its_opposite_depends_on_locating_original_justice_only_as_a_virtue_in_a_power:
  fixes power :: "'s"
    and subjectVirtue subjectGift subjectDefect :: "'s \<Rightarrow> bool"
  assumes "subjectVirtue power"
    "\<forall> s. subjectVirtue s \<longrightarrow> subjectGift s"
    "\<forall> s. subjectGift s \<longrightarrow> subjectDefect s"
  shows "subjectDefect power"
  using assms by blast

lemma the_counterfactual_child_receiving_justice_with_a_nature_distinguishes_the_endowment_from_a_virtue_earned_by_the_childs_own_exercise:
  fixes parent child :: "'p"
    and justice :: "'g"
    and sharesNature :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and speciesGift :: "'g \<Rightarrow> bool"
    and gifted :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and exercised :: "'p \<Rightarrow> bool"
  assumes "sharesNature child parent"
    "gifted parent justice"
    "speciesGift justice"
    "\<forall> x y g. sharesNature x y \<longrightarrow> speciesGift g \<longrightarrow> gifted y g \<longrightarrow> gifted x g"
    "\<not> exercised child"
  shows "(gifted child justice \<and> \<not> exercised child) \<and> \<not> (\<forall> p. gifted p justice \<longrightarrow> exercised p)"
proof -
 note h = a_gift_to_the_whole_nature_is_communicated_with_that_nature[where parent=parent and child=child and justice=justice and sharesNature=sharesNature and speciesGift=speciesGift and gifted=gifted, OF assms(1-4)]
 from h assms(5) show ?thesis by blast
qed

lemma the_analogy_between_the_two_derivations_would_give_priority_to_the_powers_if_every_later_term_were_prior_in_perfection:
  fixes flesh essence power :: "'s"
    and derived priorPerfect :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "derived flesh essence \<and> derived essence power"
    "\<forall> x y. derived x y \<longrightarrow> priorPerfect y x"
  shows "priorPerfect essence flesh \<and> priorPerfect power essence"
  using assms by blast

lemma form_can_follow_matter_in_generation_while_a_power_follows_its_substantial_subject_in_both_generation_and_perfection:
  fixes body form power :: "'s"
    and earlier moreBasic :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "earlier body form \<and> moreBasic form body"
    "earlier form power \<and> moreBasic form power"
    "\<forall> x y. moreBasic x y \<longrightarrow> \<not> moreBasic y x"
  shows "(earlier body form \<and> moreBasic form body) \<and> (earlier form power \<and> \<not> moreBasic power form) \<and> \<not> (\<forall> x y. earlier x y \<longrightarrow> moreBasic y x)"
  using assms by blast

lemma putting_concupiscence_in_a_power_would_locate_the_entire_inherited_condition_there_only_if_the_two_descriptions_were_unqualifiedly_identical:
  fixes power :: "'s"
    and seatOfDesire primarySeat :: "'s \<Rightarrow> bool"
  assumes "seatOfDesire power"
    "\<forall> s. seatOfDesire s \<longleftrightarrow> primarySeat s"
  shows "primarySeat power"
  using assms by blast

lemma the_presence_of_the_material_consequence_in_a_power_cannot_identify_that_power_as_the_first_subject_of_the_formal_defect:
  fixes essence power :: "'s"
    and formally materially :: "'s \<Rightarrow> bool"
  assumes "formally essence"
    "materially power"
    "\<not> formally power"
  shows "(formally essence \<and> materially power) \<and> \<not> (\<forall> s. materially s \<longrightarrow> formally s)"
  using assms by blast

lemma the_soul_as_form_can_be_present_in_two_living_organs_even_when_the_same_sensory_power_is_not_common_to_the_two:
  fixes eye ear :: "'o"
    and sight :: "'f"
    and living essencePresent :: "'o \<Rightarrow> bool"
    and organ :: "'o \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "living eye \<and> living ear"
    "\<forall> part. living part \<longrightarrow> essencePresent part"
    "organ eye sight"
    "\<not> organ ear sight"
  shows "(essencePresent eye \<and> essencePresent ear) \<and> (organ eye sight \<and> \<not> organ ear sight) \<and> \<not> (\<forall> part. living part \<longrightarrow> organ part sight)"
proof -
 note r = whole_essence_in_a_part_does_not_require_every_power[where eye=eye and ear=ear and vision=sight and livingPart=living and essencePresent=essencePresent and organFor=organ, OF assms]
 from r assms(4) show ?thesis by blast
qed

lemma consideration_of_the_moving_cause_locates_the_inherited_condition_in_the_essence_and_a_sin_moved_by_sensible_pleasure_in_the_appetitive_power:
  fixes essence appetite :: "'s"
    and formOfBody firstReached primaryOrigin reachedByPleasure primaryPersonal :: "'s \<Rightarrow> bool"
  assumes "formOfBody essence"
    "\<forall> s. formOfBody s \<longrightarrow> firstReached s"
    "\<forall> s. firstReached s \<longrightarrow> primaryOrigin s"
    "reachedByPleasure appetite"
    "\<forall> s. reachedByPleasure s \<longrightarrow> primaryPersonal s"
  shows "primaryOrigin essence \<and> primaryPersonal appetite"
proof -
 note r = origin_first_reaches_the_soul_as_form_of_the_body[where formOfBody=formOfBody and firstReached=firstReached and primarySubject=primaryOrigin and essence=essence, OF assms(1-3)]
 from r assms(4,5) show ?thesis by blast
qed

end
