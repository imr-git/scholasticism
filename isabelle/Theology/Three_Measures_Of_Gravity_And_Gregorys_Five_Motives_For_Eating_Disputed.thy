theory Three_Measures_Of_Gravity_And_Gregorys_Five_Motives_For_Eating_Disputed
  imports Natural_Hunger_Culpable_Desire_And_The_Distinction_Of_Ends_From_Means_Disputed
begin

lemma assigning_a_severe_penalty_to_gluttony_itself_requires_identifying_the_failing_for_which_the_penalty_was_imposed:
  fixes presentIn punishedFor :: "'e \<Rightarrow> 'v \<Rightarrow> bool"
    and episode :: "'e"
    and gluttony other :: "'v"
  assumes "presentIn episode gluttony"
    "punishedFor episode other"
    "gluttony \<noteq> other"
    "\<forall> x y. punishedFor episode x \<longrightarrow> punishedFor episode y \<longrightarrow> x = y"
  shows "presentIn episode gluttony \<and> \<not> punishedFor episode gluttony"
  using assms by blast

lemma occasioning_further_faults_of_greater_weight_does_not_of_itself_make_a_fault_gravest_by_its_own_object:
  fixes occasionsOtherFaults gravestByObject :: "'a \<Rightarrow> bool"
    and gluttony :: "'a"
  assumes "occasionsOtherFaults gluttony"
    "\<not> gravestByObject gluttony"
  shows "\<not> (\<forall> a. occasionsOtherFaults a \<longrightarrow> gravestByObject a)"
  by (rule generating_further_faults_and_being_gravest_by_object_are_distinct[where gluttony=gluttony and occasionsOtherFaults=occasionsOtherFaults and gravestByObject=gravestByObject]) (use assms in auto)+

lemma the_priority_of_love_for_oneself_settles_the_rank_of_every_bodily_consequence_only_if_gravity_transfers_from_recipient_alone:
  fixes harmsOneself gravestAfterOffenseAgainstGod :: "'a \<Rightarrow> bool"
    and excess :: "'a"
  assumes "harmsOneself excess"
    "\<forall> a. harmsOneself a \<longrightarrow> gravestAfterOffenseAgainstGod a"
  shows "gravestAfterOffenseAgainstGod excess"
  using assms by blast

lemma gregorys_claim_of_lesser_guilt_can_be_read_by_the_primary_comparison_of_goods_against_which_an_act_is_directed:
  fixes damages :: "'a \<Rightarrow> 'g"
    and higherGood :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and divineOffense bodilyExcess :: "'a"
  assumes "higherGood (damages divineOffense) (damages bodilyExcess)"
    "\<forall> x y. higherGood (damages x) (damages y) \<longrightarrow> graver x y"
  shows "graver divineOffense bodilyExcess"
  by (rule the_goods_harmed_supply_a_primary_comparison[where bodilyInjury=divineOffense and theft=bodilyExcess and harms=damages and morePrincipal=higherGood and graver=graver]) (use assms in auto)+

lemma a_fault_at_the_root_and_a_fault_later_occasioned_are_two_different_places_to_locate_a_biblical_judgment:
  fixes occasions :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and root appetite consequence :: "'v"
  assumes "occasions root appetite"
    "occasions appetite consequence"
    "root \<noteq> consequence"
  shows "\<exists> x y. x \<noteq> y \<and> occasions x appetite \<and> occasions appetite y"
  using assms by blast

lemma the_preeminence_ascribed_to_a_cause_per_se_does_not_follow_from_merely_furnishing_an_occasion:
  fixes occasion perSeCause :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "occasion first second"
    "\<not> perSeCause first second"
  shows "\<not> (\<forall> x y. occasion x y \<longrightarrow> perSeCause x y)"
  using assms by blast

lemma an_unintended_unforeseen_bodily_effect_need_not_aggravate_while_a_further_imputable_consequence_still_can:
  fixes intended foreseeable imputable aggravates :: "'a \<Rightarrow> bool"
    and bodilyEffect :: "'a"
  assumes "\<not> intended bodilyEffect \<and> \<not> foreseeable bodilyEffect"
    "\<forall> x. imputable x \<longrightarrow> intended x \<or> foreseeable x"
    "\<forall> x. aggravates x \<longrightarrow> imputable x"
  shows "\<not> aggravates bodilyEffect"
  by (rule a_consequence_outside_intent_and_foresight_need_not_aggravate[where consequence=bodilyEffect and intended=intended and foreseeable=foreseeable and imputable=imputable and aggravates=aggravates]) (use assms in auto)+

lemma treating_every_circumstance_as_merely_accidental_excludes_gregorys_division_only_if_none_enters_the_motive:
  fixes circumstance givesDistinctMotive :: "'a \<Rightarrow> bool"
    and haste :: "'a"
  assumes "circumstance haste"
    "givesDistinctMotive haste"
  shows "\<not> (\<forall> a. circumstance a \<longrightarrow> \<not> givesDistinctMotive a)"
  using assms by blast

lemma the_analogy_from_time_to_place_requires_each_circumstance_to_supply_a_distinct_motive_in_the_same_way:
  fixes circumstance suppliesMotive :: "'a \<Rightarrow> bool"
    and place :: "'a"
  assumes "circumstance place"
    "\<not> suppliesMotive place"
  shows "\<not> (\<forall> a. circumstance a \<longrightarrow> suppliesMotive a)"
  using assms by blast

lemma common_attention_to_circumstances_does_not_itself_require_a_single_way_of_dividing_the_faults_opposed_to_every_virtue:
  fixes considersCircumstances circumstanceSpecifiesVice :: "'v \<Rightarrow> bool"
    and first second :: "'v"
  assumes "considersCircumstances first \<and> considersCircumstances second"
    "circumstanceSpecifiesVice first \<and> \<not> circumstanceSpecifiesVice second"
  shows "considersCircumstances first \<and> considersCircumstances second \<and> first \<noteq> second"
  using assms by blast

datatype gregorian_food_motive = Costly_Kind | Elaborate_Preparation | Excessive_Amount | Premature_Time | Eager_Manner
datatype isidorean_food_aspect = What_Food | How_Much_Food | When_Taken | How_Taken
fun isidore_aspect :: "gregorian_food_motive \<Rightarrow> isidorean_food_aspect" where
  "isidore_aspect Costly_Kind = What_Food"
| "isidore_aspect Elaborate_Preparation = What_Food"
| "isidore_aspect Excessive_Amount = How_Much_Food"
| "isidore_aspect Premature_Time = When_Taken"
| "isidore_aspect Eager_Manner = How_Taken"

lemma gregorys_five_motives_cover_isidores_four_aspects_by_grouping_kind_and_preparation_as_what_is_sought: "(\<forall>a. \<exists>g. isidore_aspect g = a) \<and> Costly_Kind \<noteq> Elaborate_Preparation \<and> isidore_aspect Costly_Kind = isidore_aspect Elaborate_Preparation"
proof -
  have cover: "\<exists>g. isidore_aspect g = a" for a
    proof (cases a)
      case What_Food then show ?thesis by (intro exI[where x=Costly_Kind]) simp
    next
      case How_Much_Food then show ?thesis by (intro exI[where x=Excessive_Amount]) simp
    next
      case When_Taken then show ?thesis by (intro exI[where x=Premature_Time]) simp
    next
      case How_Taken then show ?thesis by (intro exI[where x=Eager_Manner]) simp
    qed
  show ?thesis proof (intro conjI allI)
    fix a
    show "\<exists>g. isidore_aspect g = a" by (rule cover)
  next
    show "Costly_Kind \<noteq> Elaborate_Preparation" by simp
  next
    show "isidore_aspect Costly_Kind = isidore_aspect Elaborate_Preparation" by simp
  qed
qed

lemma impatience_with_delay_and_attraction_to_a_costly_kind_distinguish_species_when_motives_specify_them:
  fixes motive :: "'a \<Rightarrow> 'm"
    and species :: "'a \<Rightarrow> 's"
    and premature costly :: "'a"
  assumes "motive premature \<noteq> motive costly"
    "\<forall> x y. species x = species y \<longrightarrow> motive x = motive y"
  shows "species premature \<noteq> species costly"
  by (rule a_circumstance_can_supply_a_new_motive[where early=premature and delicate=costly and motive=motive and species=species, OF assms(1,2)])

lemma changing_place_without_a_change_of_appetitive_motive_does_not_introduce_a_further_species_by_that_standard:
  fixes motive :: "'a \<Rightarrow> 'm"
    and speciesOfMotive :: "'m \<Rightarrow> 's"
    and here elsewhere :: "'a"
  assumes "motive here = motive elsewhere"
  shows "speciesOfMotive (motive here) = speciesOfMotive (motive elsewhere)"
  using assms by simp

lemma the_same_test_can_distinguish_species_in_a_different_vice_when_its_circumstances_supply_distinct_motives:
  fixes motive :: "'a \<Rightarrow> 'm"
    and species :: "'a \<Rightarrow> 's"
    and first second :: "'a"
  assumes "motive first \<noteq> motive second"
    "\<forall> x y. species x = species y \<longrightarrow> motive x = motive y"
  shows "species first \<noteq> species second"
  by (rule a_circumstance_can_supply_a_new_motive[where early=first and delicate=second and motive=motive and species=species, OF assms(1,2)])

end
