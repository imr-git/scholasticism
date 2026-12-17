theory The_Will_As_Mover_And_Intellect_As_Proposer_Of_An_Object
  imports Aquinas_TheObjectOfWillingAndTheDirectionOfAttention Substantial_Form_And_The_Powers_That_Exercise_Personal_Acts
begin

lemma a_rule_making_the_causing_power_the_primary_subject_would_point_to_the_power_exercised_in_generation:
  fixes generative :: "'p"
    and exercisesCause firstSubject :: "'p \<Rightarrow> bool"
  assumes "exercisesCause generative"
    "\<forall> p. exercisesCause p \<longrightarrow> firstSubject p"
  shows "firstSubject generative"
  using assms by blast

lemma a_parents_act_of_generation_does_not_imply_that_the_childs_own_generative_power_was_the_agent_of_its_origin:
  fixes parent child :: "'p"
    and generatedFrom :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and activeAtOrigin :: "'p \<Rightarrow> bool"
  assumes "generatedFrom child parent"
    "activeAtOrigin parent"
    "\<not> activeAtOrigin child"
  shows "(generatedFrom child parent \<and> activeAtOrigin parent \<and> \<not> activeAtOrigin child) \<and> \<not> (\<forall> p q. generatedFrom p q \<longrightarrow> activeAtOrigin q \<longrightarrow> activeAtOrigin p)"
  using assms by blast

lemma the_closer_relation_of_an_organic_sense_to_bodily_generation_obtains_priority_over_will_only_if_proximity_to_flesh_measures_every_priority:
  fixes sense will :: "'p"
    and nearerBody priorSubject :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "nearerBody sense will"
    "\<forall> p q. nearerBody p q \<longrightarrow> priorSubject p q"
  shows "priorSubject sense will"
  using assms by blast

lemma the_relative_priority_of_sense_and_will_can_reverse_between_the_order_of_generation_and_the_order_of_perfection:
  fixes sense will :: "'p"
    and nearerBody nearerEssence :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "nearerBody sense will"
    "nearerEssence will sense"
    "\<forall> p q. nearerEssence p q \<longrightarrow> \<not> nearerEssence q p"
  shows "(nearerBody sense will \<and> nearerEssence will sense) \<and> \<not> (\<forall> p q. nearerBody p q \<longrightarrow> nearerEssence p q)"
  using assms by blast

lemma the_priority_of_intellect_in_presenting_the_good_transfers_to_priority_in_every_fault_only_upon_identifying_order_of_presentation_with_order_of_exercise:
  fixes intellect will :: "'p"
    and presents firstInFault :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "presents intellect will"
    "\<forall> p q. presents p q \<longrightarrow> firstInFault p q"
  shows "firstInFault intellect will"
  using assms by blast

lemma intellects_priority_in_presenting_and_wills_priority_in_directing_the_exercise_of_thought_do_not_put_intellect_first_as_mover_of_a_sinful_act:
  fixes intellect will :: "'p"
    and presents directs final active :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "presents intellect will"
    "directs will intellect"
    "\<forall> p q. presents p q \<longrightarrow> final p q"
    "\<forall> p q. directs p q \<longrightarrow> active p q"
    "\<forall> p q. final p q \<longrightarrow> \<not> final q p"
    "\<forall> p q. active p q \<longrightarrow> \<not> active q p"
  shows "(final intellect will \<and> active will intellect) \<and> \<not> (\<forall> p q. final p q \<longrightarrow> active p q)"
proof -
 note r = will_and_intellect_can_each_move_the_other_without_a_cycle_in_either_mode_of_causation[where intellect=intellect and will=will and presents=presents and directs=directs and final=final and active=active, OF assms]
 from r show ?thesis by blast
qed

lemma anselms_rectitude_due_to_the_will_locates_its_corresponding_privation_in_the_same_power_under_the_respect_of_willing:
  fixes will :: "'p"
    and oughtToHaveRectitude possesses lostRightOrder :: "'p \<Rightarrow> bool"
  assumes "oughtToHaveRectitude will"
    "\<not> possesses will"
    "\<forall> p. oughtToHaveRectitude p \<longrightarrow> \<not> possesses p \<longrightarrow> lostRightOrder p"
  shows "(lostRightOrder will \<and> \<not> possesses will) \<and> \<not> (\<forall> p. oughtToHaveRectitude p \<longrightarrow> possesses p)"
  using assms by blast

lemma inherence_in_the_souls_essence_and_priority_of_the_will_among_powers_are_consistent_because_the_second_priority_concerns_inclination_to_act:
  fixes will essence :: "'p"
    and firstInclination primaryPower primaryInherence :: "'p \<Rightarrow> bool"
  assumes "firstInclination will"
    "\<forall> p. firstInclination p \<longrightarrow> primaryPower p"
    "primaryInherence essence"
    "\<not> primaryPower essence"
  shows "(primaryPower will \<and> primaryInherence essence) \<and> \<not> (\<forall> p. primaryInherence p \<longrightarrow> primaryPower p)"
proof -
 note r = priority_among_powers_follows_priority_of_inclination[where will=will and essence=essence and firstInclination=firstInclination and firstPower=primaryPower and primaryInherence=primaryInherence, OF assms(1-3)]
 from r assms(4) show ?thesis by blast
qed

end
