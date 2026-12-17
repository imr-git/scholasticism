theory Resisting_The_Proposal_And_The_Authority_Collected_By_Augustine
  imports Stored_Images_And_The_Judgment_Of_What_Seems_Good
begin

lemma the_comparison_of_powers_in_job_would_imply_compelled_wrongdoing_only_if_the_stronger_could_determine_every_act_of_the_weaker:
  fixes leviathan person :: "'c"
    and stronger necessitatesFault :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "stronger leviathan person"
    "\<forall> x y. stronger x y \<longrightarrow> necessitatesFault x y"
  shows "necessitatesFault leviathan person"
  using assms by blast

lemma being_more_powerful_than_a_human_being_does_not_supply_the_power_reserved_to_the_creator_of_the_rational_will:
  fixes adversary human god :: "'c"
    and stronger :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and givesMotion causesWill createsSoul :: "'c \<Rightarrow> bool"
  assumes "stronger adversary human"
    "adversary \<noteq> god"
    "\<forall> c. givesMotion c \<longrightarrow> causesWill c"
    "\<forall> c. causesWill c \<longrightarrow> createsSoul c"
    "\<forall> c. createsSoul c \<longrightarrow> c = god"
  shows "(stronger adversary human \<and> \<not> givesMotion adversary) \<and> \<not> (\<forall> c. stronger c human \<longrightarrow> givesMotion c)"
proof -
 have n: "\<not> givesMotion adversary" proof
  assume h: "givesMotion adversary"
  have e: "adversary = god" by (rule creator_alone_moves_will_from_within[where givesVoluntaryMotion=givesMotion and causesWill=causesWill and createsRationalSoul=createsSoul, OF assms(3,4,5) h])
  from assms(2) e show False by blast
 qed
 from n assms(1) show ?thesis by blast
qed

lemma the_account_of_sensory_influence_collected_by_augustine_requires_a_further_premise_to_yield_compulsion_of_rational_consent:
  fixes encounter :: "'a"
    and presented canCloud requiresPresentation forced :: "'a \<Rightarrow> bool"
  assumes "presented encounter \<and> canCloud encounter"
    "requiresPresentation encounter"
    "\<forall> a. presented a \<longrightarrow> canCloud a \<longrightarrow> requiresPresentation a \<longrightarrow> forced a"
  shows "forced encounter"
  using assms by blast

lemma sensory_presentation_and_retained_rational_use_allow_a_case_of_resistance_even_when_the_image_influences_deliberation:
  fixes encounter :: "'a"
    and image free resistsPossible necessary :: "'a \<Rightarrow> bool"
  assumes "image encounter \<and> free encounter"
    "\<forall> a. free a \<longrightarrow> resistsPossible a"
    "\<forall> a. resistsPossible a \<longrightarrow> \<not> necessary a"
  shows "(image encounter \<and> \<not> necessary encounter) \<and> \<not> (\<forall> a. image a \<longrightarrow> necessary a)"
  using assms by blast

lemma a_necessary_impulse_of_concupiscence_would_make_fault_necessary_if_the_impulse_were_always_itself_an_imputable_fault:
  fixes situation :: "'a"
    and impulseNecessary faultNecessary :: "'a \<Rightarrow> bool"
    and everyImpulseFault :: "bool"
  assumes "impulseNecessary situation"
    "everyImpulseFault"
    "\<forall> a. impulseNecessary a \<longrightarrow> everyImpulseFault \<longrightarrow> faultNecessary a"
  shows "faultNecessary situation"
  using assms by blast

lemma an_actually_resisted_impulse_can_be_matter_for_the_exercise_of_virtue_without_imputing_a_fault_to_the_agent_for_that_impulse:
  fixes occasion :: "'a"
    and impulse resists trial fault :: "'a \<Rightarrow> bool"
  assumes "impulse occasion \<and> resists occasion"
    "\<forall> a. impulse a \<longrightarrow> resists a \<longrightarrow> trial a"
    "\<forall> a. fault a \<longrightarrow> \<not> resists a"
  shows "(trial occasion \<and> \<not> fault occasion) \<and> \<not> (\<forall> a. impulse a \<longrightarrow> fault a)"
  using assms by blast

lemma peters_admonition_to_resist_the_roaring_adversary_is_not_futile_if_compliance_is_possible:
  fixes hearer :: "'p"
    and exhorted futile necessaryDefeat :: "'p \<Rightarrow> bool"
  assumes "exhorted hearer"
    "\<forall> p. exhorted p \<longrightarrow> \<not> futile p"
    "\<forall> p. exhorted p \<longrightarrow> necessaryDefeat p \<longrightarrow> futile p"
  shows "\<not> necessaryDefeat hearer \<and> \<not> (\<forall> p. exhorted p \<longrightarrow> necessaryDefeat p)"
  using assms by blast

lemma the_capacity_to_enforce_an_outward_deed_of_a_wrong_kind_does_not_imply_the_power_to_necessitate_an_imputable_sin:
  fixes forced :: "'a"
    and disabled free imputable canResist necessaryWrong enforcedDeed :: "'a \<Rightarrow> bool"
  assumes "enforcedDeed forced"
    "disabled forced \<or> free forced"
    "\<forall> a. disabled a \<longrightarrow> \<not> imputable a"
    "\<forall> a. free a \<longrightarrow> canResist a"
    "\<forall> a. canResist a \<longrightarrow> \<not> necessaryWrong a"
  shows "(enforcedDeed forced \<and> \<not> (imputable forced \<and> necessaryWrong forced)) \<and> \<not> (\<forall> a. enforcedDeed a \<longrightarrow> imputable a \<and> necessaryWrong a)"
proof -
 have c: "disabled forced \<or> canResist forced" using assms(2,4) by blast
 note r = coercion_cannot_make_an_imputable_fault_necessary[where disabled=disabled and resistsPossible=canResist and imputable=imputable and necessitated=necessaryWrong and a=forced, OF c assms(3,5)]
 from r assms(1) show ?thesis by blast
qed

end
