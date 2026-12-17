theory Aquinas_TheActOfUnderstandingAndItsAttributionToThisPerson
  imports Aquinas_TheSpiritRequestedInHilarysPrayer
begin

lemma the_separate_intellect_in_aristotle_would_exclude_a_form_of_the_body_if_separation_of_a_power_applied_to_the_entire_soul:
  fixes soul :: "'kind"
    and independentPower separatedSubstance informs :: "'kind \<Rightarrow> bool"
  assumes "independentPower soul"
    "\<forall> x. independentPower x \<longrightarrow> separatedSubstance x"
    "\<forall> x. separatedSubstance x \<longrightarrow> \<not> informs x"
  shows "separatedSubstance soul \<and> \<not> informs soul"
  using assms by blast

lemma a_form_determined_throughout_by_its_bodys_one_material_nature_would_be_barred_from_knowing_at_least_one_nature:
  fixes intellect :: "'person"
    and informs fixed :: "'person \<Rightarrow> bool"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> k. knows intellect k"
    "\<forall> p. informs p \<longrightarrow> fixed p"
    "\<forall> p. fixed p \<longrightarrow> (\<exists> k. \<not> knows p k)"
  shows "\<not> fixed intellect \<and> \<not> informs intellect"
  using assms by blast

lemma universal_reception_excludes_the_intellect_as_act_of_an_organ_but_excludes_an_informing_soul_only_under_a_further_identification:
  fixes soul :: "'kind"
    and universal individual organic informs :: "'kind \<Rightarrow> bool"
  assumes "universal soul"
    "\<forall> x. universal x \<longrightarrow> \<not> individual x"
    "\<forall> x. organic x \<longrightarrow> individual x"
    "\<forall> x. informs x \<longrightarrow> organic x"
  shows "\<not> organic soul \<and> \<not> informs soul"
  using assms by blast

lemma assigning_every_power_of_an_informing_soul_to_the_body_conflicts_with_its_nonorganic_intellectual_act:
  fixes soul :: "'person"
    and intellect :: "'kind"
    and informs :: "'person \<Rightarrow> bool"
    and powerOf :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and organic :: "'kind \<Rightarrow> bool"
  assumes "powerOf intellect soul"
    "\<not> organic intellect"
    "\<forall> p k. informs p \<longrightarrow> powerOf k p \<longrightarrow> organic k"
  shows "\<not> informs soul \<and> \<not> (\<forall> k. powerOf k soul \<longrightarrow> organic k)"
  using assms by blast

lemma being_what_gives_another_its_existence_would_exclude_subsistence_only_if_a_form_could_never_share_in_the_being_it_gives:
  fixes soul :: "'kind"
    and subsists informs givesBeing :: "'kind \<Rightarrow> bool"
  assumes "subsists soul"
    "\<forall> x. informs x \<longrightarrow> givesBeing x"
    "\<forall> x. givesBeing x \<longrightarrow> \<not> subsists x"
  shows "\<not> givesBeing soul \<and> \<not> informs soul"
  using assms by blast

lemma survival_after_the_bodys_death_defeats_an_informing_soul_only_if_essential_embodiment_means_continuous_actual_union:
  fixes afterDeath :: "'kind"
    and lives united :: "'kind \<Rightarrow> bool"
    and isForm :: "bool"
  assumes "lives afterDeath"
    "\<not> united afterDeath"
    "isForm \<longrightarrow> (\<forall> t. lives t \<longrightarrow> united t)"
  shows "\<not> (\<forall> t. lives t \<longrightarrow> united t) \<and> \<not> isForm"
  using assms by blast

lemma the_principle_supplying_human_rationality_is_its_form_given_the_account_of_specific_difference:
  fixes intellect humanForm :: "'kind"
    and suppliesRational :: "'kind \<Rightarrow> bool"
  assumes "suppliesRational intellect"
    "suppliesRational humanForm"
    "\<forall> x y. suppliesRational x \<longrightarrow> suppliesRational y \<longrightarrow> x = y"
  shows "intellect = humanForm \<and> (\<forall> x. suppliesRational x \<longrightarrow> x = humanForm)"
  using assms by blast

lemma the_first_principle_of_this_persons_thinking_informs_the_same_subject_to_which_the_act_is_attributed:
  fixes person intellect :: "'person"
    and thinking :: "'kind"
    and acts :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and firstBy :: "'person \<Rightarrow> 'kind \<Rightarrow> 'person"
    and informs :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "acts person thinking"
    "firstBy person thinking = intellect"
    "\<forall> x f. acts x f \<longrightarrow> informs (firstBy x f) x"
  shows "acts person thinking \<and> informs intellect person"
  proof -
  note h = the_principle_by_which_this_person_understands_is_form[where person=person and intellect=intellect and thinking=thinking and acts=acts and firstBy=firstBy and informs=informs, OF assms]
  show ?thesis using h assms by blast
qed

lemma when_socrates_performs_both_acts_personally_the_intellect_as_a_part_remains_after_the_whole_soul_and_incidental_accounts_are_excluded:
  fixes socrates soul :: "'person"
    and vision thought :: "'kind"
    and acts :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and incidental part :: "bool"
  assumes "acts socrates vision \<and> acts socrates thought"
    "\<not> acts soul vision"
    "\<not> incidental"
    "acts socrates thought \<longrightarrow> socrates = soul \<or> incidental \<or> part"
  shows "(socrates \<noteq> soul \<and> acts socrates thought) \<and> part"
  proof -
  have sight: "acts socrates vision" using assms by simp
  note h = the_human_who_senses_cannot_be_identical_to_the_soul_alone_when_sensation_belongs_to_the_composite[where human=socrates and soul=soul and seeing=vision and acts=acts, OF sight assms(2)]
  show ?thesis using h assms by blast
qed

lemma one_intelligible_can_require_both_an_images_contribution_to_truth_and_the_intellect_as_its_recipient_without_identifying_their_subjects:
  fixes image intellect :: "'person"
    and intelligible :: "'kind"
    and groundsTruth receives :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "groundsTruth image intelligible"
    "receives intellect intelligible"
    "\<not> receives image intelligible"
  shows "(groundsTruth image intelligible \<and> receives intellect intelligible) \<and> image \<noteq> intellect \<and> \<not> (\<forall> p f. groundsTruth p f \<longrightarrow> receives p f)"
  using assms by metis

lemma a_wall_supplying_the_color_that_is_seen_does_not_thereby_exercise_the_animals_act_of_sight:
  fixes wall animal :: "'person"
    and color :: "'kind"
    and supplies receives sees isSeen :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "supplies wall color \<and> isSeen wall color"
    "receives animal color \<and> sees animal color"
    "\<not> sees wall color"
  shows "(isSeen wall color \<and> sees animal color \<and> wall \<noteq> animal) \<and> \<not> (\<forall> p f. supplies p f \<longrightarrow> sees p f)"
  using assms by metis

lemma the_priority_of_thinking_to_appetite_and_appetite_to_motion_excludes_explaining_thought_by_the_posterior_motion:
  fixes thinking appetite motion :: "'kind"
    and prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "prior thinking appetite"
    "prior appetite motion"
    "\<forall> x y z. prior x y \<longrightarrow> prior y z \<longrightarrow> prior x z"
    "\<forall> x. \<not> prior x x"
  shows "prior thinking motion \<and> \<not> prior motion thinking"
  using assms by blast

lemma an_immanent_act_in_its_thinking_agent_cannot_be_located_in_a_distinct_patient_only_because_that_agent_moves_it:
  fixes intellect socrates :: "'person"
    and thinking :: "'kind"
    and seat :: "'kind \<Rightarrow> 'person"
    and moves :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "seat thinking = intellect"
    "intellect \<noteq> socrates"
    "moves intellect socrates"
  shows "(moves intellect socrates \<and> seat thinking \<noteq> socrates) \<and> \<not> (\<forall> x y. moves x y \<longrightarrow> seat thinking = x \<longrightarrow> seat thinking = y)"
  using assms by metis

lemma the_carpenters_use_of_a_saw_cannot_explain_a_persons_understanding_if_understanding_has_no_bodily_instrument:
  fixes cutting thinking :: "'kind"
    and movedAttribution bodilyTool :: "'kind \<Rightarrow> bool"
  assumes "movedAttribution cutting"
    "\<forall> f. movedAttribution f \<longrightarrow> bodilyTool f"
    "\<not> bodilyTool thinking"
  shows "(bodilyTool cutting \<and> \<not> movedAttribution thinking) \<and> cutting \<noteq> thinking"
  using assms by metis

lemma an_eyes_act_belongs_to_the_person_without_belonging_to_their_hand_and_mere_motion_does_not_supply_substantial_unity:
  fixes eye hand human :: "'kind"
    and sees :: "'kind \<Rightarrow> bool"
    and partOf :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and wholeOfMoved unity :: "bool"
  assumes "sees eye \<and> sees human \<and> \<not> sees hand"
    "partOf eye human \<and> partOf hand human"
    "wholeOfMoved"
    "wholeOfMoved \<longrightarrow> \<not> unity"
  shows "\<not> (\<forall> x y w. partOf x w \<longrightarrow> partOf y w \<longrightarrow> sees x \<longrightarrow> sees y) \<and> \<not> unity"
  using assms by blast

lemma the_operation_characteristic_of_a_human_being_identifies_the_specific_form_under_the_principle_relating_form_to_function:
  fixes human :: "'person"
    and thinking :: "'kind"
    and source :: "'person \<Rightarrow> 'kind \<Rightarrow> 'kind"
    and humanForm intellect :: "'kind"
    and proper :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "proper human thinking"
    "source human thinking = intellect"
    "\<forall> f. proper human f \<longrightarrow> source human f = humanForm"
  shows "intellect = humanForm \<and> source human thinking = humanForm"
  using assms by metis

lemma increasing_the_range_of_operation_beyond_elementary_qualities_can_culminate_in_a_power_without_a_bodily_organ:
  fixes metal plant animal human :: "'kind"
    and rank :: "'kind \<Rightarrow> nat"
    and embodied hasNonorganicAct :: "'kind \<Rightarrow> bool"
  assumes "rank metal < rank plant \<and> rank plant < rank animal \<and> rank animal < rank human"
    "embodied human \<and> hasNonorganicAct human"
  shows "(rank metal < rank human \<and> embodied human \<and> hasNonorganicAct human) \<and> \<not> (\<forall> x. embodied x \<longrightarrow> \<not> hasNonorganicAct x)"
  using assms by auto

lemma a_constituent_that_first_actualizes_matter_would_itself_be_the_soul_if_the_proposed_composite_were_form_only_in_that_part:
  fixes compound form :: "'kind"
    and firstAct :: "'kind \<Rightarrow> bool"
  assumes "form \<noteq> compound"
    "firstAct form"
    "\<forall> x y. firstAct x \<longrightarrow> firstAct y \<longrightarrow> x = y"
  shows "\<not> firstAct compound \<and> (\<exists> x. firstAct x \<and> x \<noteq> compound)"
  using if_a_composite_animates_only_through_one_constituent_then_that_constituent_is_the_first_principle_of_animation[where compound=compound and part=form and first=firstAct, OF assms] .

lemma aristotles_two_claims_about_separation_can_both_hold_when_one_concerns_the_power_and_the_other_the_generation_of_the_composite:
  fixes soul :: "'person"
    and sight thought :: "'kind"
    and powerOf :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and organic :: "'kind \<Rightarrow> bool"
    and formInMatter :: "'person \<Rightarrow> bool"
  assumes "formInMatter soul"
    "powerOf sight soul \<and> powerOf thought soul"
    "organic sight"
    "\<not> organic thought"
  shows "(formInMatter soul \<and> organic sight \<and> \<not> organic thought) \<and> \<not> (\<forall> p f. formInMatter p \<longrightarrow> powerOf f p \<longrightarrow> organic f)"
  using assms by blast

lemma the_joint_answer_to_the_second_and_third_objections_requires_independence_of_the_intellectual_power_from_an_organ:
  fixes soul :: "'person"
    and stone :: "'kind"
    and informs byOrgan :: "'person \<Rightarrow> bool"
    and universal individual :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "informs soul"
    "universal soul stone"
    "\<forall> p f. universal p f \<longrightarrow> \<not> individual p f"
    "\<forall> p f. byOrgan p \<longrightarrow> universal p f \<longrightarrow> individual p f"
  shows "(informs soul \<and> universal soul stone \<and> \<not> byOrgan soul) \<and> \<not> (\<forall> p. informs p \<longrightarrow> byOrgan p)"
  using assms by blast

lemma an_informing_soul_with_one_power_beyond_a_bodily_organ_refutes_the_rule_that_every_power_of_a_form_is_organic:
  fixes soul :: "'person"
    and thought sight :: "'kind"
    and formsBody :: "'person \<Rightarrow> bool"
    and belongs organic :: "'kind \<Rightarrow> bool"
  assumes "formsBody soul"
    "belongs thought \<and> belongs sight"
    "\<not> organic thought \<and> organic sight"
  shows "(formsBody soul \<and> thought \<noteq> sight) \<and> \<not> (\<forall> f. belongs f \<longrightarrow> organic f)"
  using assms by metis

lemma the_one_act_of_being_of_the_embodied_human_can_remain_the_souls_after_the_composite_ceases:
  fixes soul whole :: "'person"
    and now later :: "nat"
    and being :: "'kind"
    and hasBeing :: "'person \<Rightarrow> nat \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "hasBeing soul now being \<and> hasBeing whole now being"
    "hasBeing soul later being"
    "\<not> hasBeing whole later being"
  shows "(soul \<noteq> whole \<and> now \<noteq> later) \<and> (\<exists> e. hasBeing soul now e \<and> hasBeing whole now e \<and> hasBeing soul later e \<and> \<not> hasBeing whole later e)"
  using assms by metis

lemma an_inclination_to_bodily_union_can_remain_when_the_union_to_which_it_is_directed_has_ceased:
  fixes embodied separated :: "'kind"
    and apt united :: "'kind \<Rightarrow> bool"
  assumes "apt embodied \<and> united embodied"
    "apt separated \<and> \<not> united separated"
  shows "(apt embodied \<and> apt separated \<and> embodied \<noteq> separated) \<and> \<not> (\<forall> t. apt t \<longrightarrow> united t)"
  using assms by metis

end
