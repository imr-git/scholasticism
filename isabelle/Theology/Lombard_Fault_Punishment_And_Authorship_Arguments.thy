theory Lombard_Fault_Punishment_And_Authorship_Arguments
  imports Lombard_First_Evil_And_Privation_Arguments
begin

lemma a_middle_fault_can_be_penal_for_one_fault_and_causal_for_another:
  fixes first middle last :: "'fault"
    and time :: "'fault \<Rightarrow> nat"
    and leads penaltyOf :: "'fault \<Rightarrow> 'fault \<Rightarrow> bool"
  assumes chain: "leads first middle \<and> leads middle last"
    and sequence: "\<forall>x y. leads x y \<longrightarrow> time x < time y"
    and penalty: "\<forall>x y. leads x y \<longrightarrow> penaltyOf y x"
  shows "(penaltyOf middle first \<and> leads middle last) \<and> first \<noteq> last"
using assms by (metis less_asym)

lemma a_first_fault_can_harm_its_agent_without_being_a_penalty_for_an_earlier_fault:
  fixes first :: "'act"
    and sin harms penalForFault :: "'act \<Rightarrow> bool"
    and earlier :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
  assumes firstFault: "sin first"
    and damage: "\<forall>a. sin a \<longrightarrow> harms a"
    and initial: "\<forall>a. sin a \<longrightarrow> \<not> earlier a first"
    and antecedent: "\<forall>a. penalForFault a \<longrightarrow> (\<exists>b. sin b \<and> earlier b a)"
  shows "harms first \<and> \<not> penalForFault first"
proof (rule conjI)
  show "harms first" using damage firstFault by blast
  show "\<not> penalForFault first" by (rule first_sin_cannot_punish_an_earlier_sin[where first=first and sin=sin and penaltyForSin=penalForFault and earlier=earlier, OF initial antecedent])
qed

lemma a_disordered_passion_can_be_both_suffered_and_culpable_in_different_respects:
  fixes greed :: "'affection"
    and cupidity disturbance suffered disordered culpable :: "'affection \<Rightarrow> bool"
  assumes desire: "cupidity greed"
    and upset: "\<forall>a. cupidity a \<longrightarrow> disturbance a"
    and passion: "\<forall>a. disturbance a \<longrightarrow> suffered a"
    and vicious: "disordered greed"
    and fault: "\<forall>a. disordered a \<longrightarrow> culpable a"
  shows "suffered greed \<and> culpable greed"
  using assms by metis

lemma a_principle_about_created_natures_does_not_without_a_further_premise_cover_every_act:
  fixes fault :: "'reality"
    and substance act fromGod :: "'reality \<Rightarrow> bool"
  assumes origin: "\<forall>x. substance x \<longrightarrow> fromGod x"
    and exercise: "act fault"
    and excluded: "\<not> fromGod fault"
  shows "\<not> substance fault \<and> \<not> (\<forall>x. act x \<longrightarrow> fromGod x)"
  using assms by metis

lemma the_penalty_of_death_does_not_make_its_judge_author_of_the_deserving_fault:
  fixes death fault :: "'event"
    and ordains culpable penalty :: "'event \<Rightarrow> bool"
  assumes judgmentOfDeath: "ordains death"
    and penal: "penalty death"
    and sin: "culpable fault"
    and innocent: "\<forall>x. culpable x \<longrightarrow> \<not> ordains x"
  shows "(ordains death \<and> penalty death) \<and> (death \<noteq> fault \<and> \<not> ordains fault)"
  using assms by metis

lemma a_created_subject_and_its_defect_have_distinct_authorship_under_the_privative_reading:
  fixes subject disorder :: "'aspect"
    and madeByGod positive lacksDueGood :: "'aspect \<Rightarrow> bool"
  assumes creation: "madeByGod subject"
    and produces: "\<forall>x. madeByGod x \<longrightarrow> positive x"
    and defect: "lacksDueGood disorder"
    and privation: "\<forall>x. lacksDueGood x \<longrightarrow> \<not> positive x"
  shows "\<exists>x y. x \<noteq> y \<and> madeByGod x \<and> \<not> madeByGod y"
  using a_defection_due_to_lack_is_not_a_positive_nature_produced_by_the_creator[where creature=subject and fault=disorder and madeByGod=madeByGod and positive=positive and lacksDueGood=lacksDueGood, OF creation produces defect privation] creation by blast

lemma the_argument_for_a_just_penalty_excludes_both_concealment_and_overpowering_god:
  fixes distress :: "'penalty"
    and unjust hiddenFromGod imposedAgainstPower :: "'penalty \<Rightarrow> bool"
  assumes alternatives: "\<forall>p. unjust p \<longrightarrow> hiddenFromGod p \<or> imposedAgainstPower p"
    and knowledge: "\<not> hiddenFromGod distress"
    and power: "\<not> imposedAgainstPower distress"
  shows "\<not> unjust distress"
  using assms by metis

lemma the_second_school_infers_a_fault_not_authored_by_god_from_the_prophets_distinction_of_person_and_fault:
  fixes injures :: "'act \<Rightarrow> 'person \<Rightarrow> bool"
    and attributedToGod :: "'act \<Rightarrow> bool"
  assumes propheticWitness: "\<exists>a p. injures a p"
    and goodAuthor: "\<forall>a. attributedToGod a \<longrightarrow> (\<forall>p. \<not> injures a p)"
  shows "(\<exists>a p. injures a p \<and> \<not> attributedToGod a) \<and> \<not> (\<forall>a. attributedToGod a)"
  using assms by metis

lemma calling_sin_nothing_for_its_separation_from_the_good_does_not_deny_the_sinners_act:
  fixes wrong :: "'act"
    and agent :: "'person"
    and occurs calledNothing :: "'act \<Rightarrow> bool"
    and estranges :: "'act \<Rightarrow> 'person \<Rightarrow> bool"
  assumes will: "occurs wrong"
    and departure: "estranges wrong agent"
    and reading: "\<forall>a p. estranges a p \<longrightarrow> calledNothing a"
  shows "calledNothing wrong \<and> \<not> (\<forall>a. calledNothing a \<longrightarrow> \<not> occurs a)"
  using assms by metis

lemma predestination_of_divine_works_does_not_exhaust_foreknowledge_of_sins_and_their_judgment:
  fixes fault penalty :: "'aspect"
    and foreknown predestined divineWork :: "'aspect \<Rightarrow> bool"
  assumes knowledge: "foreknown fault"
    and sin: "\<not> divineWork fault"
    and penaltyAuthorship: "divineWork penalty"
    and decree: "\<forall>x. predestined x \<longrightarrow> divineWork x"
  shows "\<not> predestined fault \<and> fault \<noteq> penalty \<and> \<not> (\<forall>x. foreknown x \<longrightarrow> predestined x)"
  using assms by metis

lemma a_work_good_in_its_kind_can_frustrate_the_criterion_for_complete_moral_goodness:
  fixes feeding :: "'act"
    and positive mercifulKind goodEnd entirelyGood :: "'act \<Rightarrow> bool"
  assumes being: "positive feeding"
    and kind: "mercifulKind feeding"
    and corruptAim: "\<not> goodEnd feeding"
    and criterion: "\<forall>a. entirelyGood a \<longrightarrow> goodEnd a"
  shows "(positive feeding \<and> mercifulKind feeding \<and> \<not> entirelyGood feeding) \<and> \<not> (\<forall>a. mercifulKind a \<longrightarrow> entirelyGood a)"
  using assms by metis

lemma an_unavoidable_fault_and_an_individually_avoidable_command_conflict_only_if_the_scope_is_shared:
  fixes fallen original :: "'state"
    and fault :: "'fault"
    and avoidable :: "'state \<Rightarrow> 'fault \<Rightarrow> bool"
    and mortal :: "'fault \<Rightarrow> bool"
  assumes necessary: "\<not> avoidable fallen fault"
  shows "(\<not> (\<forall>x. avoidable fallen x)) \<and> ((\<forall>x. mortal x \<longrightarrow> avoidable fallen x) \<longrightarrow> \<not> mortal fault) \<and> ((\<forall>x. avoidable original x) \<longrightarrow> original \<noteq> fallen)"
  using assms by metis

lemma the_sun_common_to_good_and_bad_cannot_be_the_light_lost_through_the_fire_of_disordered_desire:
  fixes sun truth :: "'light"
    and just unjust :: "'person"
    and sees :: "'person \<Rightarrow> 'light \<Rightarrow> bool"
    and knowsJustice :: "'person \<Rightarrow> bool"
  assumes common: "sees just sun \<and> sees unjust sun"
    and blind: "\<not> knowsJustice unjust"
    and meaning: "\<forall>p. sees p truth \<longrightarrow> knowsJustice p"
  shows "(sun \<noteq> truth \<and> sees unjust sun \<and> \<not> sees unjust truth) \<and> \<not> (\<forall>p. sees p sun \<longrightarrow> sees p truth)"
  using assms by metis

lemma the_middle_fault_in_gregorys_example_answers_different_questions_about_its_antecedent_and_its_concealment:
  fixes desire theft perjury :: "'fault"
    and time :: "'fault \<Rightarrow> nat"
    and leads penaltyOf conceals :: "'fault \<Rightarrow> 'fault \<Rightarrow> bool"
  assumes chain: "leads desire theft \<and> leads theft perjury"
    and sequence: "\<forall>x y. leads x y \<longrightarrow> time x < time y"
    and retribution: "\<forall>x y. leads x y \<longrightarrow> penaltyOf y x"
    and concealment: "conceals perjury theft"
  shows "((penaltyOf theft desire \<and> leads theft perjury) \<and> (conceals perjury theft \<and> desire \<noteq> perjury)) \<and> \<not> leads theft desire \<and> \<not> leads perjury theft"
proof -
 note middle = a_middle_fault_can_be_penal_for_one_fault_and_causal_for_another[where first=desire and middle=theft and last=perjury and time=time and leads=leads and penaltyOf=penaltyOf, OF chain sequence retribution]
 have order: "time desire < time theft \<and> time theft < time perjury" using sequence chain by blast
 have noReverse: "\<not> leads theft desire \<and> \<not> leads perjury theft" using sequence order by (metis less_asym)
 show ?thesis using middle concealment noReverse by blast
qed

lemma the_fire_its_action_and_the_suffering_it_produces_distinguish_three_roles_in_the_reported_account_of_punishment:
  fixes fire suffering fault corruption :: "'item"
    and bringsAbout :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
    and justPenalty fromGod :: "'item \<Rightarrow> bool"
  assumes fireEffect: "bringsAbout fire suffering"
    and material: "bringsAbout fault corruption"
    and penal: "justPenalty suffering \<and> justPenalty corruption"
    and justice: "\<forall>p. justPenalty p \<longrightarrow> fromGod p"
    and wrong: "\<not> fromGod fault"
    and irreflexive: "\<forall>x. \<not> bringsAbout x x"
  shows "(fire \<noteq> suffering \<and> fault \<noteq> corruption) \<and> (fromGod corruption \<and> \<not> justPenalty fault) \<and> \<not> (\<forall>x y. bringsAbout x y \<longrightarrow> fromGod y \<longrightarrow> fromGod x)"
  using assms by metis

lemma time_granted_for_repentance_can_be_used_to_accumulate_faults_without_making_the_giver_the_agent_of_their_misuse:
  fixes giver recipient :: "'agent"
    and interval abuse :: "'event"
    and gives performs :: "'agent \<Rightarrow> 'event \<Rightarrow> bool"
    and uses :: "'agent \<Rightarrow> 'event \<Rightarrow> 'event \<Rightarrow> bool"
  assumes grant: "gives giver interval"
    and misuse: "uses recipient interval abuse"
    and agency: "\<forall>a t x. uses a t x \<longrightarrow> performs a x"
    and permission: "\<not> performs giver abuse"
  shows "(performs recipient abuse \<and> giver \<noteq> recipient) \<and> (\<exists>t. gives giver t \<and> uses recipient t abuse) \<and> \<not> (\<forall>a b t x. gives a t \<longrightarrow> uses b t x \<longrightarrow> performs a x)"
  using assms by metis

end
