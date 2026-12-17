theory Aquinas_SupplementTeachingExemplarityAndAngelicLife
  imports Aquinas_SupplementWitnessAndTheEndOfSuffering Charity_And_Alms
begin

lemma excluding_teaching_from_all_virtuous_acts_would_exclude_its_special_reward:
  fixes teaching :: "'kind"
    and virtuous crowned :: "'kind \<Rightarrow> bool"
  assumes "\<not> virtuous teaching"
    "\<forall> k. crowned k \<longrightarrow> virtuous k"
  shows "\<not> crowned teaching"
  using assms by auto

lemma an_acquired_capacity_would_exclude_merit_only_under_a_rule_transferring_its_origin_to_every_use:
  fixes teaching :: "'kind"
    and acquired useNaturalOnly rewarded :: "'kind \<Rightarrow> bool"
  assumes "acquired teaching"
    "\<forall> k. acquired k \<longrightarrow> useNaturalOnly k"
    "\<forall> k. useNaturalOnly k \<longrightarrow> \<not> rewarded k"
  shows "\<not> rewarded teaching"
  using assms by auto

lemma an_occasion_of_pride_would_exclude_humility_only_if_every_such_occasion_were_accepted:
  fixes honor actualPride humble rewarded :: "bool"
  assumes "honor"
    "honor \<longrightarrow> actualPride"
    "actualPride \<longrightarrow> \<not> humble"
    "rewarded \<longrightarrow> humble"
  shows "\<not> rewarded"
  using assms by auto

lemma an_increment_beyond_the_common_good_requires_an_additional_respect_of_reward:
  fixes other :: "'person"
    and common increment :: "'person \<Rightarrow> bool"
  assumes "common other \<and> \<not> increment other"
  shows "\<not> (\<forall> p. common p \<longleftrightarrow> increment p)"
  using assms by auto

lemma the_vineyard_gloss_connects_its_promised_benefit_to_the_distinctive_office_of_the_teachers:
  fixes teaching :: "'kind"
    and promised special crowned :: "'kind \<Rightarrow> bool"
  assumes "promised teaching"
    "\<forall> k. promised k \<longrightarrow> special k"
    "\<forall> k. special k \<longrightarrow> crowned k"
  shows "crowned teaching"
  using assms by auto

lemma lawful_exercise_can_extend_beyond_office_while_office_can_exist_without_exercise:
  fixes teacher officeholder :: "'person"
    and actualLawful holdsOffice crown :: "'person \<Rightarrow> bool"
  assumes "actualLawful teacher \<and> \<not> holdsOffice teacher"
    "holdsOffice officeholder \<and> \<not> actualLawful officeholder"
    "\<forall> p. crown p \<longleftrightarrow> actualLawful p"
  shows "(\<exists> p. crown p \<and> \<not> holdsOffice p) \<and> (\<exists> p. holdsOffice p \<and> \<not> crown p)"
  using assms by auto

lemma teaching_can_be_a_spiritual_work_of_mercy_distinct_from_food_by_the_need_it_relieves:
  fixes food instruction hunger ignorance :: "'kind"
    and need :: "'kind \<Rightarrow> 'kind"
    and mercy :: "'kind \<Rightarrow> bool"
  assumes "need food = hunger"
    "need instruction = ignorance"
    "hunger \<noteq> ignorance"
    "mercy instruction"
  shows "mercy instruction \<and> food \<noteq> instruction"
  using assms(4) different_remedies_are_distinguished_by_the_needs_they_answer[where principalNeed=need and food=food and instruction=instruction and hunger=hunger and ignorance=ignorance, OF assms(1-3)] by blast

lemma an_acquired_teaching_ability_can_be_used_in_a_way_formed_by_charity:
  fixes lesson :: "'kind"
    and acquired freelyUsed formed meritorious :: "'kind \<Rightarrow> bool"
  assumes "acquired lesson"
    "freelyUsed lesson \<and> formed lesson"
    "\<forall> k. freelyUsed k \<longrightarrow> formed k \<longrightarrow> meritorious k"
  shows "\<exists> k. acquired k \<and> meritorious k"
  using assms by auto

lemma two_teachers_with_equal_public_honor_can_differ_in_the_end_of_their_teaching:
  fixes one two :: "'person"
    and honor serves seeksGlory :: "'person \<Rightarrow> bool"
  assumes "honor one \<and> honor two"
    "serves one \<and> seeksGlory two"
    "\<forall> p. seeksGlory p \<longrightarrow> \<not> serves p"
  shows "(\<exists> p. honor p \<and> serves p) \<and> (\<exists> p. honor p \<and> \<not> serves p)"
  using assms by auto

lemma attributing_three_distinctive_works_to_christ_would_confer_their_crown_if_the_title_followed_without_qualification:
  fixes christ :: "'person"
    and virgin martyr teacher crown :: "'person \<Rightarrow> bool"
  assumes "virgin christ \<and> martyr christ \<and> teacher christ"
    "\<forall> p. virgin p \<longrightarrow> martyr p \<longrightarrow> teacher p \<longrightarrow> crown p"
  shows "crown christ"
  using assms by auto

lemma supreme_human_excellence_yields_the_diminutive_title_only_if_the_title_itself_is_a_perfection_without_qualification:
  fixes crown :: "'kind"
    and unqualified inChrist :: "'kind \<Rightarrow> bool"
  assumes "unqualified crown"
    "\<forall> k. unqualified k \<longrightarrow> inChrist k"
  shows "inChrist crown"
  using assms by auto

lemma an_exemplar_transfers_every_title_of_its_image_only_with_a_univocal_predication_rule:
  fixes image exemplar :: "'kind"
    and resembles :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and titled :: "'kind \<Rightarrow> bool"
  assumes "resembles image exemplar"
    "titled image"
    "\<forall> x y. resembles x y \<longrightarrow> titled x \<longrightarrow> titled y"
  shows "titled exemplar"
  using assms by auto

lemma an_irreflexive_relation_of_imitating_christ_excludes_christ_from_the_class_defined_by_it:
  fixes christ :: "'person"
    and imitates :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and crowned :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. \<not> imitates p p"
    "\<forall> p. crowned p \<longrightarrow> imitates p christ"
  shows "\<not> crowned christ"
  using assms by auto

lemma unchanging_reward_and_absence_of_a_contest_at_conception_would_exclude_a_later_new_title:
  fixes atFirst later contestAtFirst :: "bool"
  assumes "later \<longrightarrow> atFirst"
    "atFirst \<longrightarrow> contestAtFirst"
    "\<not> contestAtFirst"
  shows "\<not> later"
  using assms by auto

lemma a_source_of_participated_victory_can_ground_every_imitators_title_without_receiving_that_title:
  fixes christ other :: "'person"
    and fromChrist capped :: "'person \<Rightarrow> bool"
  assumes "\<not> fromChrist christ"
    "fromChrist other"
    "\<forall> p. capped p \<longleftrightarrow> fromChrist p"
  shows "\<not> capped christ \<and> capped other"
  using assms by auto

lemma possessing_the_three_sorts_of_work_does_not_entail_the_relative_prominence_required_of_the_added_title:
  fixes hasWorks notable title :: "bool"
  assumes "hasWorks"
    "\<not> notable"
    "title \<longrightarrow> notable"
  shows "hasWorks \<and> \<not> title"
  using assms by auto

lemma plenitude_and_the_participated_mode_have_different_predicates:
  fixes christ :: "'person"
    and perfect participation aureole :: "'person \<Rightarrow> bool"
  assumes "perfect christ \<and> \<not> participation christ"
    "\<forall> p. aureole p \<longrightarrow> participation p"
  shows "\<not> (\<forall> p. perfect p \<longrightarrow> aureole p)"
  using assms by auto

lemma likeness_in_incorruption_does_not_force_an_identical_mode_of_possession:
  fixes god human :: "'kind"
    and incorrupt :: "'kind \<Rightarrow> bool"
    and mode :: "'kind \<Rightarrow> nat"
  assumes "incorrupt god \<and> incorrupt human"
    "mode god \<noteq> mode human"
  shows "\<not> (\<forall> x y. incorrupt x \<longrightarrow> incorrupt y \<longrightarrow> mode x = mode y)"
  using assms by auto

lemma calling_human_virginity_angelic_would_transfer_its_reward_only_if_the_likeness_preserved_the_meritorious_ground:
  fixes virgin angel :: "'kind"
    and resembles :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and crowned :: "'kind \<Rightarrow> bool"
  assumes "resembles virgin angel"
    "crowned virgin"
    "\<forall> x y. resembles x y \<longrightarrow> crowned x \<longrightarrow> crowned y"
  shows "crowned angel"
  using assms by auto

lemma the_ordering_of_spiritual_and_bodily_incorruption_transfers_a_special_title_only_under_a_monotonicity_premise:
  fixes bodily spiritual :: "nat"
    and titled :: "nat \<Rightarrow> bool"
  assumes "bodily < spiritual"
    "titled bodily"
    "\<forall> x y. x < y \<longrightarrow> titled x \<longrightarrow> titled y"
  shows "titled spiritual"
  using assms by auto

lemma the_angelic_teaching_argument_treats_illumination_as_qualifying_instruction:
  fixes illumination :: "'kind"
    and teaches eligible :: "'kind \<Rightarrow> bool"
  assumes "teaches illumination"
    "\<forall> k. teaches k \<longrightarrow> eligible k"
  shows "eligible illumination"
  using assms by auto

lemma if_the_title_requires_a_contest_then_the_absence_of_such_a_contest_excludes_it:
  fixes angel :: "'person"
    and contest crowned :: "'person \<Rightarrow> bool"
  assumes "\<not> contest angel"
    "\<forall> p. crowned p \<longrightarrow> contest p"
  shows "\<not> crowned angel"
  using assms by auto

lemma an_incorporeal_agent_cannot_fulfill_a_condition_that_requires_an_embodied_exercise:
  fixes angel :: "'person"
    and embodied exercise crown :: "'person \<Rightarrow> bool"
  assumes "\<not> embodied angel"
    "\<forall> p. exercise p \<longrightarrow> embodied p"
    "\<forall> p. crown p \<longrightarrow> exercise p"
  shows "\<not> crown angel"
  using assms by auto

lemma natural_endowment_common_office_and_reward_are_three_reasons_an_angelic_act_can_lack_the_human_title:
  fixes naturalTo commonOffice alreadyReward exceptional :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. naturalTo k \<or> commonOffice k \<or> alreadyReward k"
    "\<forall> k. naturalTo k \<longrightarrow> \<not> exceptional k"
    "\<forall> k. commonOffice k \<longrightarrow> \<not> exceptional k"
    "\<forall> k. alreadyReward k \<longrightarrow> \<not> exceptional k"
  shows "\<forall> k. \<not> exceptional k"
  using assms by auto

lemma naturally_lacking_a_capacity_and_freely_refraining_from_its_exercise_are_distinct:
  fixes angel human :: "'person"
    and abstains capable :: "'person \<Rightarrow> bool"
  assumes "abstains angel \<and> \<not> capable angel"
    "abstains human \<and> capable human"
  shows "\<not> (\<forall> x y. abstains x \<longrightarrow> abstains y \<longrightarrow> (capable x \<longleftrightarrow> capable y))"
  using assms by auto

lemma no_restoration_after_a_fall_makes_continuing_fidelity_necessary_for_final_angelic_good:
  fixes falls restored reachesEnd :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. reachesEnd p \<longrightarrow> falls p \<longrightarrow> restored p"
    "\<forall> p. falls p \<longrightarrow> \<not> restored p"
  shows "\<forall> p. reachesEnd p \<longrightarrow> \<not> falls p"
  using assms by auto

lemma an_operation_common_to_glorified_angels_can_instruct_humans_without_being_a_new_merit_for_the_agent:
  fixes illumination :: "'kind"
    and teaches commonGlory newMerit :: "'kind \<Rightarrow> bool"
  assumes "teaches illumination \<and> commonGlory illumination"
    "\<forall> k. commonGlory k \<longrightarrow> \<not> newMerit k"
  shows "\<exists> k. teaches k \<and> \<not> newMerit k"
  using assms by auto

end
