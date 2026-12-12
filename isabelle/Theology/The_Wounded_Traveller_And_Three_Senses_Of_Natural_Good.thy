theory The_Wounded_Traveller_And_Three_Senses_Of_Natural_Good
  imports The_Stone_The_Lyre_Player_And_The_Moved_Mover Lombard_First_Evil_And_Privation_Arguments Moral_Wounds Aquinas_NaturalKnowledgeRevealedSignsAndKnowledgeThroughLove The_Seven_Motives_And_Gregorys_Ordering_Of_The_Vices
begin

lemma transferring_the_impairment_rule_from_an_angel_to_a_human_would_preserve_all_the_goods_only_if_the_rule_covered_them_all:
  fixes intactAngel intactHuman :: "'g \<Rightarrow> bool"
    and sameOrLess :: "bool"
  assumes "\<forall> g. intactAngel g"
    "sameOrLess"
    "\<forall> g. sameOrLess \<longrightarrow> intactAngel g \<longrightarrow> intactHuman g"
  shows "\<forall> g. intactHuman g"
  using assms by blast

lemma the_persistence_of_being_life_and_intelligence_in_the_dionysian_demons_allows_a_failure_to_exercise_the_capacity_for_good:
  fixes fallen :: "'p"
    and gift fact :: "'k"
    and received retains knows :: "'p \<Rightarrow> 'k \<Rightarrow> bool"
    and attends hasBeing lives :: "'p \<Rightarrow> bool"
  assumes "received fallen gift"
    "\<forall> p g. received p g \<longrightarrow> retains p g"
    "\<forall> p. retains p gift \<longrightarrow> knows p fact"
    "\<not> attends fallen"
    "hasBeing fallen"
    "lives fallen"
  shows "(hasBeing fallen \<and> lives fallen) \<and> (\<exists> f. knows fallen f) \<and> \<not> (\<forall> p f. knows p f \<longrightarrow> attends p)"
proof -
 note r = a_retained_natural_intellectual_gift_gives_an_instance_of_truth_even_when_the_will_no_longer_attends_to_its_good[where fallen=fallen and gift=gift and fact=fact and received=received and retains=retains and knows=knows and attends=attends, OF assms(1-4)]
 from r assms(5,6) show ?thesis by blast
qed

lemma a_preexisting_subject_can_be_shielded_from_subsequent_change_if_every_earlier_constituent_is_assumed_invariant:
  fixes nature action :: "'s"
    and prior :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and changes :: "'s \<Rightarrow> bool"
  assumes "prior nature action"
    "changes action"
    "\<forall> x y. prior x y \<longrightarrow> changes y \<longrightarrow> \<not> changes x"
  shows "\<not> changes nature"
  using assms by blast

lemma identity_of_the_subject_across_two_acts_does_not_force_identity_of_its_orientation_toward_the_end:
  fixes earlier later :: "'t"
    and bearer :: "'t \<Rightarrow> 'p"
    and ready :: "'t \<Rightarrow> bool"
  assumes "bearer earlier = bearer later"
    "ready earlier"
    "\<not> ready later"
  shows "(bearer earlier = bearer later \<and> earlier \<noteq> later) \<and> \<not> (\<forall> t u. bearer t = bearer u \<longrightarrow> (ready t \<longleftrightarrow> ready u))"
  using assms by blast

lemma excluding_self_action_in_one_respect_excludes_diminution_only_if_the_agent_and_recipient_of_every_effect_are_that_same_principle:
  fixes agent :: "'p"
    and actsOn :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and diminished :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. \<not> actsOn p p"
    "\<forall> p. diminished p \<longrightarrow> actsOn p p"
  shows "\<not> diminished agent"
  using assms by blast

lemma a_person_can_be_changed_through_one_power_being_moved_by_another_even_though_the_receiving_power_cannot_actualize_itself_in_the_same_respect:
  fixes moves :: "'p \<Rightarrow> 'p \<Rightarrow> 'r \<Rightarrow> bool"
    and actual potential :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
    and owner :: "'p \<Rightarrow> 'a"
    and guide recipient :: "'p"
    and respect :: "'r"
    and disposed :: "'p \<Rightarrow> bool"
  assumes "owner guide = owner recipient"
    "moves guide recipient respect"
    "\<forall> p q r. moves p q r \<longrightarrow> actual p r \<and> potential q r"
    "\<forall> p r. actual p r \<longrightarrow> \<not> potential p r"
    "\<forall> p q r. moves p q r \<longrightarrow> disposed q"
  shows "(guide \<noteq> recipient \<and> (\<exists> p q. owner p = owner q \<and> moves p q respect) \<and> \<not> moves recipient recipient respect) \<and> disposed recipient"
proof -
 have transfer: "\<And>p q r. moves p q r \<Longrightarrow> actual p r \<and> potential q r" using assms(3) by blast
 have incompatible: "\<And>p r. actual p r \<Longrightarrow> \<not> potential p r" using assms(4) by blast
 note r = distinct_principles_of_one_person_can_move_one_another_without_same_respect_self_actualization[where moves=moves and actual=actual and potential=potential and owner=owner and guide=guide and recipient=recipient and aspect=respect, OF assms(1,2) transfer incompatible]
 from r assms(2,5) show ?thesis by blast
qed

lemma an_accident_cannot_produce_itself_in_its_already_actual_subject_by_the_same_efficient_transition:
  fixes subject :: "'s"
    and quality :: "'q"
    and actual potential efficientlyIntroduces :: "'s \<Rightarrow> 'q \<Rightarrow> bool"
  assumes "actual subject quality"
    "\<forall> s q. actual s q \<longrightarrow> \<not> potential s q"
    "\<forall> s q. efficientlyIntroduces s q \<longrightarrow> potential s q"
  shows "\<not> efficientlyIntroduces subject quality"
  using assms by blast

lemma formal_disorder_in_the_act_and_the_efficient_motion_of_another_power_give_different_explanations_of_diminution:
  fixes act :: "'a"
    and appetite will :: "'p"
    and defective formallyDisordered :: "'a \<Rightarrow> bool"
    and moved :: "'p \<Rightarrow> bool"
    and affects :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "defective act"
    "\<forall> a. defective a \<longrightarrow> formallyDisordered a"
    "moved appetite"
    "affects appetite will"
    "\<forall> p q. moved p \<longrightarrow> affects p q \<longrightarrow> moved q"
  shows "formallyDisordered act \<and> moved will"
  using assms by blast

lemma the_wounded_travellers_retained_power_of_reason_allows_a_diminution_of_natural_good_without_losing_the_wounded_power:
  fixes gift reason :: "'g"
    and before after injured natural diminished :: "'g \<Rightarrow> bool"
  assumes "before gift \<and> before reason"
    "\<not> after gift"
    "injured reason"
    "after reason"
    "natural reason"
    "\<forall> g. natural g \<longrightarrow> injured g \<longrightarrow> diminished g"
  shows "((\<exists> lost retained. before lost \<and> \<not> after lost \<and> after retained \<and> lost \<noteq> retained) \<and> \<not> (\<forall> g. injured g \<longrightarrow> \<not> after g)) \<and> (natural reason \<and> after reason \<and> diminished reason)"
proof -
 note r = the_wounded_traveler_reading_distinguishes_the_loss_of_a_gift_from_the_injury_of_a_remaining_natural_power[where gift=gift and power=reason and heldBefore=before and heldAfter=after and injured=injured, OF assms(1-4)]
 from r assms(3-6) show ?thesis by blast
qed

lemma the_integrity_of_constitutive_principles_the_weakening_of_readiness_and_the_loss_of_original_justice_have_three_distinct_logical_scopes:
  fixes act :: "'a"
    and sins inclinesContrary lessReady :: "'a \<Rightarrow> bool"
    and intellectSurvives justiceRetained :: "bool"
  assumes "sins act"
    "\<forall> a. sins a \<longrightarrow> inclinesContrary a"
    "\<forall> a. inclinesContrary a \<longrightarrow> lessReady a"
    "intellectSurvives"
    "\<not> justiceRetained"
  shows "intellectSurvives \<and> lessReady act \<and> \<not> justiceRetained"
proof -
 note r = contrary_practice_weakens_inclination_to_virtue[where sins=sins and inclinesContrary=inclinesContrary and lessReadyForVirtue=lessReady and a=act, OF assms(1-3)]
 from r assms(4,5) show ?thesis by blast
qed

end
