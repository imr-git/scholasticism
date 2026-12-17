theory Aquinas_OriginalJusticeAsAGiftToNatureAndTheTimingOfInfusion
  imports Aquinas_TwoLevelsOfNaturalIntentionAndTheNumberOfFirstFamilies
begin

lemma a_child_free_from_fault_can_lack_the_merit_of_an_obedience_which_the_parent_has_not_yet_completed:
  fixes parent child :: "'person"
    and completed receivedReward fault :: "'person \<Rightarrow> bool"
  assumes "\<not> completed parent"
    "\<not> fault child"
    "receivedReward child \<longrightarrow> completed parent"
  shows "(\<not> fault child \<and> \<not> receivedReward child) \<and> \<not> (\<forall> x. \<not> fault x \<longrightarrow> receivedReward x)"
  using assms by blast

lemma the_nontransmission_of_grace_contains_no_premise_excluding_an_infusion_at_the_same_time_as_natural_birth:
  fixes birth infusion :: "'time"
    and byParent byGod gracious :: "'time \<Rightarrow> bool"
  assumes "infusion = birth"
    "byGod infusion \<and> \<not> byParent infusion"
    "\<forall> t. byGod t \<longrightarrow> gracious t"
  shows "(gracious birth \<and> \<not> byParent birth) \<and> \<not> (\<forall> t. \<not> byParent t \<longrightarrow> \<not> gracious t)"
  using assms by blast

lemma the_souls_immediate_creation_leaves_open_a_gift_received_with_it_although_neither_is_transmitted_by_the_parent:
  fixes child :: "'person"
    and born endowed createdSoul :: "'person \<Rightarrow> nat"
    and byParent bearsGift :: "'person \<Rightarrow> bool"
  assumes "\<not> byParent child"
    "createdSoul child = born child"
    "endowed child = createdSoul child"
    "bearsGift child"
  shows "(endowed child = born child \<and> bearsGift child) \<and> \<not> (\<forall> x. bearsGift x \<longrightarrow> byParent x)"
  using assms by auto

lemma anselms_conjunction_of_justice_with_rationality_in_the_offspring_is_conditional_on_the_first_parents_remaining_obedient:
  fixes innocent fallen :: "'state"
    and rational precedingSin just :: "'state \<Rightarrow> bool"
  assumes "rational innocent \<and> \<not> precedingSin innocent"
    "rational fallen \<and> \<not> just fallen"
    "\<forall> s. rational s \<longrightarrow> \<not> precedingSin s \<longrightarrow> just s"
  shows "just innocent \<and> precedingSin fallen \<and> \<not> (\<forall> s. rational s \<longrightarrow> just s)"
  using assms by blast

lemma a_species_wide_gift_can_follow_a_shared_nature_even_when_a_parents_personal_characteristic_does_not:
  fixes parent child :: "'person"
    and justice personal :: "'gift"
    and shares :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and species :: "'gift \<Rightarrow> bool"
    and has :: "'person \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes "shares child parent"
    "has parent justice"
    "species justice"
    "\<forall> x y g. shares x y \<longrightarrow> species g \<longrightarrow> has y g \<longrightarrow> has x g"
    "has parent personal \<and> \<not> has child personal"
  shows "(has child justice \<and> justice \<noteq> personal) \<and> \<not> (\<forall> g. has parent g \<longrightarrow> has child g)"
  using a_gift_to_the_whole_nature_is_communicated_with_that_nature[where parent=parent and child=child and justice=justice and sharesNature=shares and speciesGift=species and gifted=has, OF assms(1,2,3,4)] assms(5) by blast

lemma receiving_a_habit_with_an_uninjured_nature_does_not_amount_to_inheriting_the_parents_execution_of_the_act:
  fixes parent child :: "'person"
    and habit hasAct :: "'person \<Rightarrow> bool"
  assumes "habit parent \<and> habit child"
    "hasAct parent \<and> \<not> hasAct child"
  shows "(habit child \<and> \<not> hasAct child) \<and> parent \<noteq> child \<and> \<not> (\<forall> x. habit x \<longrightarrow> hasAct x)"
  using assms by blast

lemma subordination_granted_to_the_nature_requires_grace_in_each_recipient_without_making_grace_a_natural_effect:
  fixes first fallen child :: "'stage"
    and naturalPowers obedience dueToNature gracious hasJustice :: "'stage \<Rightarrow> bool"
  assumes "naturalPowers first \<and> naturalPowers fallen \<and> obedience first \<and> \<not> obedience fallen"
    "dueToNature first \<longrightarrow> naturalPowers fallen \<longrightarrow> obedience fallen"
    "\<forall> s. obedience s \<longrightarrow> (dueToNature s \<or> gracious s)"
    "hasJustice child"
    "\<forall> s. hasJustice s \<longrightarrow> obedience s"
    "\<forall> s. obedience s \<longrightarrow> gracious s"
  shows "(gracious first \<and> \<not> dueToNature first) \<and> (hasJustice child \<and> gracious child) \<and> \<not> (\<forall> s. hasJustice s \<longrightarrow> \<not> gracious s)"
  using loss_of_original_subordination_while_the_natural_powers_remain_excludes_an_exclusively_natural_ground_for_that_order[where first=first and fallen=fallen and naturalPowers=naturalPowers and obedience=obedience and dueToNature=dueToNature and gracious=gracious, OF assms(1,2,3)] assms(4,5,6) by blast

lemma the_souls_creation_at_infusion_gives_a_model_for_grace_present_at_birth_without_seminal_propagation:
  fixes child :: "'person"
    and beginning :: "nat"
    and formed infused created graceAt :: "'person \<Rightarrow> nat"
    and derivedBody derivedSoul immediate :: "'person \<Rightarrow> bool"
  assumes "beginning < formed child"
    "\<forall> x. formed x \<le> infused x"
    "\<forall> x. created x = infused x"
    "derivedBody child"
    "immediate child"
    "\<forall> x. immediate x \<longrightarrow> \<not> derivedSoul x"
    "graceAt child = created child"
  shows "(graceAt child = infused child \<and> \<not> derivedSoul child) \<and> \<not> (\<forall> x. derivedBody x \<longrightarrow> derivedSoul x)"
  using creation_at_infusion_excludes_both_precreation_at_a_common_beginning_and_propagation_alongside_the_body[where child=child and beginning=beginning and formed=formed and infused=infused and created=created and derivedBody=derivedBody and derivedSoul=derivedSoul and immediate=immediate, OF assms(1,2,3,4,5,6)] assms(7) by auto

end
