theory The_Useful_The_Pleasant_And_The_Honorable_As_Different_Respects_Of_One_Good_Disputed
  imports Honestas_In_Interior_Choice_Its_Outward_Signs_And_The_Clarity_Of_Rational_Order_Disputed
begin

lemma shared_desire_for_its_own_sake_does_not_make_every_sensory_pleasure_honorable:
  fixes honorable pleasant :: "'a \<Rightarrow> bool"
    and disorderedDelight :: "'a"
  assumes "pleasant disorderedDelight"
    "\<not> honorable disorderedDelight"
    "\<forall> a. honorable a \<longrightarrow> pleasant a"
  shows "(\<forall> a. honorable a \<longrightarrow> pleasant a) \<and> \<not> (\<forall> a. pleasant a \<longrightarrow> honorable a)"
  by (rule honorable_and_pleasant_can_coincide_without_being_coextensive[where disorderedDelight=disorderedDelight and honorable=honorable and pleasant=pleasant]) (use assms in auto)+

lemma money_can_be_useful_and_called_honorable_without_the_two_expressions_having_the_same_criterion:
  fixes useful calledHonorable :: "'a \<Rightarrow> bool"
    and money :: "'a"
  assumes "useful money"
    "calledHonorable money"
  shows "\<exists> a. useful a \<and> calledHonorable a"
  using assms by blast

lemma even_a_universal_inclusion_of_the_truly_useful_within_the_honorable_does_not_give_the_converse:
  fixes genuinelyUseful honorable :: "'a \<Rightarrow> bool"
    and counterInstance :: "'a"
  assumes "\<forall> a. genuinelyUseful a \<longrightarrow> honorable a"
    "honorable counterInstance"
    "\<not> genuinelyUseful counterInstance"
  shows "(\<forall> a. genuinelyUseful a \<longrightarrow> honorable a) \<and> \<not> (\<forall> a. honorable a \<longrightarrow> genuinelyUseful a)"
  using assms by blast

lemma augustines_distinction_of_the_sought_and_the_referred_fits_the_earlier_threefold_analysis_of_appetite:
  fixes good means endOfAppetite forItsOwnWorth repose :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. good a \<longrightarrow> means a \<or> endOfAppetite a"
    "\<forall> a. endOfAppetite a \<longrightarrow> forItsOwnWorth a \<or> repose a"
  shows "\<forall> a. good a \<longrightarrow> means a \<or> forItsOwnWorth a \<or> repose a"
  by (rule three_terminations_of_appetite[where good=good and intermediate=means and final=endOfAppetite and sought=forItsOwnWorth and rest=repose]) (use assms in auto)+

lemma rational_appetite_and_sensory_appetite_can_seek_their_objects_as_ends_on_different_grounds:
  fixes sensiblySought rationallyFitting honorable :: "'a \<Rightarrow> bool"
    and attraction :: "'a"
  assumes "sensiblySought attraction"
    "\<not> rationallyFitting attraction"
    "\<forall> a. honorable a \<longrightarrow> rationallyFitting a"
  shows "\<exists> a. sensiblySought a \<and> \<not> honorable a"
  using assms by blast

lemma two_distinct_accounts_can_explain_the_transfer_of_an_honorific_name_to_wealth:
  fixes esteemedByMany helpsVirtue receivesName :: "'a \<Rightarrow> bool"
    and wealth :: "'a"
  assumes "esteemedByMany wealth \<or> helpsVirtue wealth"
    "\<forall> a. esteemedByMany a \<longrightarrow> receivesName a"
    "\<forall> a. helpsVirtue a \<longrightarrow> receivesName a"
  shows "receivesName wealth"
  using assms by blast

lemma something_that_serves_one_particular_purpose_can_conflict_with_the_final_rational_good_and_therefore_lack_unqualified_utility:
  fixes advances frustrates :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and trulyUseful :: "'a \<Rightarrow> bool"
    and act :: "'a"
    and privateEnd finalEnd :: "'e"
  assumes "advances act privateEnd"
    "frustrates act finalEnd"
    "\<forall> a. trulyUseful a \<longrightarrow> \<not> frustrates a finalEnd"
  shows "advances act privateEnd \<and> \<not> trulyUseful act"
  using assms by blast

lemma reciprocal_part_relations_contradict_asymmetry_only_if_both_are_taken_in_the_same_respect:
  fixes containedAsSpecies :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and temperance honestum :: "'a"
  assumes "containedAsSpecies temperance honestum"
    "\<forall> x y. containedAsSpecies x y \<longrightarrow> \<not> containedAsSpecies y x"
  shows "\<not> containedAsSpecies honestum temperance"
  using assms by blast

lemma the_passage_in_third_esdras_conflicts_with_temperance_only_if_the_reported_self_estimation_is_a_true_judgment_of_worth:
  fixes considersSelfHonorable trulyHonorable :: "'p \<Rightarrow> bool"
    and drinker :: "'p"
  assumes "considersSelfHonorable drinker"
    "\<forall> p. considersSelfHonorable p \<longrightarrow> trulyHonorable p"
  shows "trulyHonorable drinker"
  using assms by blast

lemma eleazars_honorable_end_gives_an_instance_of_honestas_in_fortitude_without_settling_every_relation_to_temperance:
  fixes courageous honorable :: "'a \<Rightarrow> bool"
    and witness :: "'a"
  assumes "courageous witness"
    "honorable witness"
  shows "\<exists> a. courageous a \<and> honorable a"
  using assms by blast

lemma the_condition_of_loving_rational_beauty_can_explain_the_part_macrobius_and_ambrose_assign_to_temperance:
  fixes temperate lovesBeauty rejectsDeformity :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "temperate act"
    "\<forall> a. temperate a \<longrightarrow> lovesBeauty a"
    "\<forall> a. lovesBeauty a \<longrightarrow> rejectsDeformity a"
  shows "rejectsDeformity act"
  by (rule moral_beauty_can_be_integral_to_temperance_as_a_condition[where act=act and temperate=temperate and lovesMoralBeauty=lovesBeauty and rejectsDeformity=rejectsDeformity]) (use assms in auto)+

lemma temperance_as_a_kind_of_the_honorable_and_love_of_beauty_as_a_condition_of_temperance_can_run_in_opposite_directions: "temperate_relation Love_Of_Moral_Beauty = Temperate_Condition \<and> (\<exists>(species::bool \<Rightarrow> bool \<Rightarrow> bool) (condition::bool \<Rightarrow> bool \<Rightarrow> bool). species False True \<and> condition True False \<and> \<not> species True False)"
  by (intro conjI, simp, rule exI[where x="\<lambda>x y. \<not>x \<and> y"], rule exI[where x="\<lambda>x y. x \<and> \<not>y"]) simp

lemma the_honor_that_drinkers_imagine_themselves_to_possess_can_be_an_appearance_without_the_excellence_it_presupposes:
  fixes esteemed possessed justified :: "'g \<Rightarrow> bool"
    and imaginedGreatness :: "'g"
  assumes "esteemed imaginedGreatness"
    "\<not> possessed imaginedGreatness"
    "\<forall> g. justified g \<longrightarrow> possessed g"
  shows "\<exists> g. esteemed g \<and> \<not> justified g"
  by (rule seeking_recognition_of_a_nonexistent_good_fails_even_if_recognition_occurs[where excellence=imaginedGreatness and recognized=esteemed and possessed=possessed and soundObjectOfGlory=justified]) (use assms in auto)+

lemma justice_can_take_precedence_by_the_good_realized_while_temperance_receives_special_honor_for_what_it_prevents:
  fixes servesWiderGood priorByGood removesMoreDisgrace :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and justice temperance :: "'v"
  assumes "servesWiderGood justice temperance"
    "\<forall> x y. servesWiderGood x y \<longrightarrow> priorByGood x y"
    "removesMoreDisgrace temperance justice"
  shows "priorByGood justice temperance \<and> removesMoreDisgrace temperance justice"
proof
  show "priorByGood justice temperance" by (rule aristotles_public_usefulness_standard_gives_justice_priority_in_the_respect_by_which_it_serves_others[where moreImmediatelyCommon=servesWiderGood]) (use assms in auto)+
  show "removesMoreDisgrace temperance justice" using assms(3) .
qed

end
