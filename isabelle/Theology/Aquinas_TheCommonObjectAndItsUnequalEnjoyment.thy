theory Aquinas_TheCommonObjectAndItsUnequalEnjoyment
  imports Participation_And_Attainment Lombard_Degrees_Of_Beatitude_And_Final_Will_Arguments Aquinas_SufficiencySelfKnowledgeAndTheActOfEnjoyment
begin

lemma two_absolute_highest_goods_would_collapse_to_one_under_uniqueness:
  fixes god :: "'kind"
    and happy :: "'person \<Rightarrow> bool"
    and felicity :: "'person \<Rightarrow> 'kind"
    and supreme :: "'kind \<Rightarrow> bool"
  assumes "supreme god"
    "\<forall> p. happy p \<longrightarrow> supreme (felicity p)"
    "\<forall> a c. supreme a \<longrightarrow> supreme c \<longrightarrow> a = c"
  shows "\<forall> p. happy p \<longrightarrow> felicity p = god"
  using assms by auto

lemma the_unique_final_object_identifies_each_beatitude_with_god_if_beatitude_always_means_the_object:
  fixes first second :: "'person"
    and god :: "'kind"
    and endObject felicity :: "'person \<Rightarrow> 'kind"
  assumes "\<forall> p. endObject p = god"
    "\<forall> p. felicity p = endObject p"
  shows "(felicity first = god \<and> felicity second = god) \<and> felicity first = felicity second"
  using assms by auto

lemma the_difference_in_clarity_of_two_participants_is_compatible_with_the_same_divine_object:
  fixes first second :: "'person"
    and god :: "'kind"
    and reward :: "'person \<Rightarrow> 'kind"
    and clarity :: "'person \<Rightarrow> nat"
  assumes "\<forall> p. reward p = god"
    "clarity first < clarity second"
  shows "(reward first = reward second \<and> first \<noteq> second) \<and> \<not> (\<forall> p q. reward p = reward q \<longrightarrow> clarity p = clarity q)"
  proof -
  have h: "reward first = reward second \<and> \<not> (\<forall> p q. reward p = reward q \<longrightarrow> clarity p = clarity q)" by (rule one_denarius_and_many_mansions_are_compatible_when_the_common_reward_is_enjoyed_in_unequal_degrees[where first=first and second=second and god=god and reward=reward and clarity=clarity, OF assms])
  have n: "first \<noteq> second" using assms(2) by auto
  then show ?thesis using h by blast
qed

lemma a_created_act_of_understanding_can_have_an_uncreated_object_while_divine_understanding_is_itself_uncreated:
  fixes god saint :: "'person"
    and blessed creature :: "'person \<Rightarrow> bool"
    and objectOf :: "'person \<Rightarrow> 'person"
    and actOf :: "'person \<Rightarrow> 'kind"
    and created :: "'kind \<Rightarrow> bool"
  assumes "creature saint \<and> blessed saint"
    "\<forall> p. blessed p \<longrightarrow> objectOf p = god"
    "\<forall> p. creature p \<longrightarrow> created (actOf p)"
    "objectOf god = god"
    "\<not> created (actOf god)"
  shows "(objectOf saint = objectOf god \<and> created (actOf saint)) \<and> actOf saint \<noteq> actOf god"
  using one_object_and_created_acts_of_beatitude[where god=god and blessed=blessed and creature=creature and objectOf=objectOf and actOf=actOf and created=created, OF assms(2,3)] assms(1,4,5) by metis

lemma knowledge_of_celestial_measures_is_neither_the_test_nor_a_necessary_condition_of_augustines_felicity:
  fixes faithful surveyor :: "'kind"
    and knowsGod measures happy :: "'kind \<Rightarrow> bool"
  assumes "knowsGod faithful \<and> \<not> measures faithful"
    "measures surveyor \<and> \<not> knowsGod surveyor"
    "\<forall> p. happy p \<longleftrightarrow> knowsGod p"
  shows "(happy faithful \<and> \<not> happy surveyor) \<and> \<not> (\<forall> p. measures p \<longleftrightarrow> happy p)"
  using assms by auto

lemma the_highest_participable_created_good_need_not_be_the_absolutely_highest_good:
  fixes divineGood createdAct :: "'kind"
    and participable :: "'kind \<Rightarrow> bool"
    and degree :: "'kind \<Rightarrow> nat"
  assumes "\<forall> g. participable g \<longrightarrow> degree g \<le> degree createdAct"
    "degree createdAct < degree divineGood"
  shows "\<not> participable divineGood \<and> createdAct \<noteq> divineGood"
  using assms by force

lemma the_thing_possessed_and_the_act_of_possessing_it_have_distinct_identity_conditions:
  fixes first second :: "'person"
    and money :: "'kind"
    and objectOf actOf :: "'person \<Rightarrow> 'kind"
    and owner :: "'kind \<Rightarrow> 'person"
  assumes "objectOf first = money \<and> objectOf second = money"
    "owner (actOf first) = first \<and> owner (actOf second) = second"
    "first \<noteq> second"
  shows "objectOf first = objectOf second \<and> actOf first \<noteq> actOf second"
  using assms by metis

lemma a_false_conception_of_happiness_would_disprove_inclusion_if_inclusion_transferred_its_falsehood:
  fixes counterfeit :: "'kind"
    and candidate mistaken included :: "'kind \<Rightarrow> bool"
  assumes "candidate counterfeit \<and> mistaken counterfeit"
    "\<forall> x. included x \<longrightarrow> \<not> mistaken x"
  shows "\<not> (\<forall> x. candidate x \<longrightarrow> included x)"
  using assms by auto

lemma including_corporeal_pleasure_in_its_corporeal_mode_would_imply_a_body_in_the_recipient:
  fixes god :: "'person"
    and pleasure :: "'kind"
    and bodilyGood :: "'kind \<Rightarrow> bool"
    and inSameMode :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and embodied :: "'person \<Rightarrow> bool"
  assumes "bodilyGood pleasure"
    "\<forall> g p. bodilyGood g \<longrightarrow> inSameMode g p \<longrightarrow> embodied p"
    "\<not> embodied god"
  shows "\<not> inSameMode pleasure god \<and> \<not> (\<forall> g. bodilyGood g \<longrightarrow> inSameMode g god)"
  using assms by auto

lemma every_genuine_perfection_of_a_created_happiness_falls_under_the_universal_perfection_of_its_first_cause:
  fixes god :: "'person"
    and creature :: "'person \<Rightarrow> bool"
    and caused :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and happyBy hasGood eminent :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p. creature p \<longrightarrow> caused god p"
    "\<forall> a p f. caused a p \<longrightarrow> hasGood p f \<longrightarrow> hasGood a f \<or> eminent a f"
    "\<forall> p f. happyBy p f \<longrightarrow> hasGood p f"
  shows "\<forall> p f. creature p \<longrightarrow> happyBy p f \<longrightarrow> hasGood god f \<or> eminent god f"
  using perfections_present_in_first_cause[where god=god and creature=creature and causes=caused and has=hasGood and eminent=eminent, OF assms(1,2)] assms(3) by blast

lemma what_makes_a_proposed_happiness_desirable_can_preexist_in_its_first_good_even_when_the_proposal_is_inadequate:
  fixes divineGood mistakenProposal :: "'person"
    and feature :: "'kind"
    and good :: "'kind \<Rightarrow> bool"
    and sought participation higher :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and adequate :: "'person \<Rightarrow> bool"
  assumes "sought feature mistakenProposal"
    "\<not> adequate mistakenProposal"
    "\<forall> f p. sought f p \<longrightarrow> good f"
    "\<forall> f. good f \<longrightarrow> participation f divineGood"
    "\<forall> f p. participation f p \<longrightarrow> higher f p"
  shows "higher feature divineGood \<and> \<not> (\<forall> p. sought feature p \<longrightarrow> adequate p)"
  using desirable_goods_preexist_in_divine_beatitude[where divineGood=divineGood and good=good and desiredIn=sought and participatedFrom=participation and eminentlyIn=higher, OF assms(3-5)] assms(1,2) by blast

lemma wealth_can_promise_sufficiency_without_being_either_sufficient_for_it_or_required_for_it:
  fixes rich god :: "'kind"
    and hasWealth sufficient needsHelp :: "'kind \<Rightarrow> bool"
  assumes "hasWealth rich \<and> needsHelp rich"
    "\<forall> p. needsHelp p \<longrightarrow> \<not> sufficient p"
    "sufficient god \<and> \<not> hasWealth god"
  shows "\<not> (\<forall> p. hasWealth p \<longrightarrow> sufficient p) \<and> \<not> (\<forall> p. sufficient p \<longrightarrow> hasWealth p)"
  using assms by auto

lemma a_positive_likeness_in_a_failed_good_can_be_retained_without_retaining_its_defect:
  fixes partialGood firstGood :: "'person"
    and positive missing :: "'kind"
    and hasGood :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "hasGood partialGood positive \<and> \<not> hasGood partialGood missing"
    "hasGood firstGood positive \<and> hasGood firstGood missing"
  shows "(hasGood partialGood positive \<and> hasGood firstGood positive) \<and> \<not> (\<forall> f. hasGood firstGood f \<longleftrightarrow> hasGood partialGood f)"
  using assms by auto

lemma a_good_can_have_a_bodily_and_a_spiritual_mode_of_possession_while_remaining_one_object_of_attribution:
  fixes god creature :: "'person"
    and good :: "'kind"
    and bodily spiritual :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and embodied :: "'person \<Rightarrow> bool"
  assumes "bodily creature good"
    "spiritual god good"
    "\<forall> p f. bodily p f \<longrightarrow> embodied p"
    "\<not> embodied god"
  shows "(bodily creature good \<and> spiritual god good) \<and> \<not> bodily god good \<and> creature \<noteq> god"
  using assms by auto

lemma the_unique_good_sought_can_be_enjoyed_through_a_created_act_that_is_not_itself_the_absolute_supreme_good:
  fixes god target enjoyment :: "'kind"
    and supreme created :: "'kind \<Rightarrow> bool"
    and enjoys :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "supreme god"
    "supreme target"
    "\<forall> p q. supreme p \<longrightarrow> supreme q \<longrightarrow> p = q"
    "enjoys enjoyment target"
    "created enjoyment"
    "\<not> created god"
  shows "target = god \<and> enjoys enjoyment god \<and> \<not> supreme enjoyment \<and> created enjoyment"
  proof -
  have n: "enjoyment \<noteq> god" using assms(5,6) by force
  have uniq: "\<And>x y. supreme x \<Longrightarrow> supreme y \<Longrightarrow> x = y" using assms(3) by blast
  show ?thesis using the_unique_supreme_object_can_be_attained_by_a_distinct_good[where god=god and target=target and enjoyment=enjoyment and supreme=supreme and enjoys=enjoys, OF assms(1,2) uniq assms(4) n] assms(5) by blast
qed

end
