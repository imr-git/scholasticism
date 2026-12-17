theory Promise_Admonition_And_Demonstration_Disputed
  imports Presumption_And_Right_Expectation_Disputed Hope_Precepts
begin

lemma natural_inclination_excludes_the_need_for_instruction_only_if_it_is_sufficient_for_the_good_at_issue:
  fixes naturallySufficient needsPrecept :: "'g \<Rightarrow> bool"
    and good :: "'g"
  assumes "naturallySufficient good"
    "\<forall> g. naturallySufficient g \<longrightarrow> \<not> needsPrecept g"
  shows "\<not> needsPrecept good"
  using assms by blast

lemma the_decalogue_objection_requires_a_principle_that_every_command_regarding_a_principal_virtue_occurs_in_that_list:
  fixes principal commanded explicitInDecalogue :: "'v \<Rightarrow> bool"
    and hope :: "'v"
  assumes "principal hope"
    "\<not> explicitInDecalogue hope"
    "\<forall> v. principal v \<longrightarrow> commanded v \<longrightarrow> explicitInDecalogue v"
  shows "\<not> commanded hope"
  using assms by blast

lemma the_absence_of_an_express_negative_command_excludes_a_positive_one_only_if_both_forms_must_be_stated:
  fixes positiveCommand expressProhibitionOfOpposite :: "'a \<Rightarrow> bool"
    and hope :: "'a"
  assumes "\<not> expressProhibitionOfOpposite hope"
    "\<forall> a. positiveCommand a \<longrightarrow> expressProhibitionOfOpposite a"
  shows "\<not> positiveCommand hope"
  using assms by blast

lemma augustines_interpretation_of_john_presupposes_scriptural_instructions_concerning_hope:
  fixes scripturalInstruction concernsHope :: "'c \<Rightarrow> bool"
    and cited :: "'c"
  assumes "scripturalInstruction cited \<and> concernsHope cited"
  shows "\<not> (\<forall> c. scripturalInstruction c \<longrightarrow> \<not> concernsHope c)"
  using assms by blast

lemma a_natural_inclination_to_proportionate_goods_does_not_establish_sufficiency_for_a_supernatural_end:
  fixes proportionate naturallySufficient taughtByPromise :: "'g \<Rightarrow> bool"
    and endGood :: "'g"
  assumes "\<not> proportionate endGood"
    "\<forall> g. naturallySufficient g \<longrightarrow> proportionate g"
    "taughtByPromise endGood"
  shows "\<exists> g. taughtByPromise g \<and> \<not> naturallySufficient g"
  using assms by blast

lemma promises_in_the_decalogue_can_dispose_the_hearer_toward_obedience_at_the_first_giving_of_the_law:
  fixes hearsPromise hopes disposedToObey :: "'p \<Rightarrow> bool"
    and hearer :: "'p"
  assumes "hearsPromise hearer"
    "\<forall> p. hearsPromise p \<longrightarrow> hopes p"
    "\<forall> p. hopes p \<longrightarrow> disposedToObey p"
  shows "disposedToObey hearer"
  using assms by (rule a_promise_can_introduce_hope_before_a_command_is_received)

lemma fulfilling_a_positive_requirement_excludes_an_act_incompatible_with_its_fulfillment:
  fixes fulfillsObligation performsRequiredAct doesContrary :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. fulfillsObligation a \<longrightarrow> performsRequiredAct a"
    "\<forall> a. doesContrary a \<longrightarrow> \<not> performsRequiredAct a"
  shows "\<forall> a. fulfillsObligation a \<longrightarrow> \<not> doesContrary a"
  using assms by blast

lemma the_exclusion_of_all_beginnings_from_express_law_would_exclude_a_command_about_reverence:
  fixes beginningOfWisdom precondition commanded :: "'a \<Rightarrow> bool"
    and fear :: "'a"
  assumes "beginningOfWisdom fear"
    "\<forall> a. beginningOfWisdom a \<longrightarrow> precondition a"
    "\<forall> a. precondition a \<longrightarrow> \<not> commanded a"
  shows "\<not> commanded fear"
  using assms by blast

lemma the_argument_from_love_transfers_the_order_of_causing_an_act_to_the_order_of_giving_commands:
  fixes causes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and commandGiven expressInstructionUnneeded :: "'a \<Rightarrow> bool"
    and love fear :: "'a"
  assumes "causes love fear"
    "commandGiven love"
    "\<forall> x y. causes x y \<longrightarrow> commandGiven x \<longrightarrow> expressInstructionUnneeded y"
  shows "expressInstructionUnneeded fear"
  using assms by blast

lemma the_argument_from_the_absence_of_an_express_prohibition_again_requires_separate_negative_wording:
  fixes enjoined expressProhibitionOfContrary :: "'a \<Rightarrow> bool"
    and fear :: "'a"
  assumes "\<not> expressProhibitionOfContrary fear"
    "\<forall> a. enjoined a \<longrightarrow> expressProhibitionOfContrary a"
  shows "\<not> enjoined fear"
  using assms by blast

lemma the_question_in_deuteronomy_assigns_reverence_as_a_duty_of_the_addressee:
  fixes divinelyRequired commanded :: "'a \<Rightarrow> bool"
    and reverence :: "'a"
  assumes "divinelyRequired reverence"
    "\<forall> a. divinelyRequired a \<longrightarrow> commanded a"
  shows "commanded reverence"
  using assms by blast

lemma an_internal_principle_of_a_law_can_also_be_the_object_of_a_general_precept:
  fixes internalPrinciple taughtAsGeneralPrecept :: "'a \<Rightarrow> bool"
    and reverence :: "'a"
  assumes "internalPrinciple reverence"
    "taughtAsGeneralPrecept reverence"
  shows "\<not> (\<forall> a. internalPrinciple a \<longrightarrow> \<not> taughtAsGeneralPrecept a)"
  using assms by blast

datatype teaching_statement = FirstPrinciple | FollowingConclusion
fun stated_initially :: "teaching_statement \<Rightarrow> bool" where
  "stated_initially FirstPrinciple = True" |
  "stated_initially FollowingConclusion = False"

lemma a_conclusion_can_follow_from_a_principle_without_being_explicitly_listed_with_the_principles:
  "(\<forall>accepts. (\<forall>s. stated_initially s \<longrightarrow> accepts s) \<longrightarrow>
     (accepts FirstPrinciple \<longrightarrow> accepts FollowingConclusion) \<longrightarrow>
     accepts FollowingConclusion) \<and> \<not> stated_initially FollowingConclusion"
  by (auto dest: spec[where x=FirstPrinciple])

lemma fulfillment_of_the_precept_of_reverence_can_exclude_the_opposed_presumption_by_the_rule_for_positive_requirements:
  fixes compliesWithPrecept exhibitsReverence presumptuous :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. compliesWithPrecept a \<longrightarrow> exhibitsReverence a"
    "\<forall> a. presumptuous a \<longrightarrow> \<not> exhibitsReverence a"
  shows "\<forall> a. compliesWithPrecept a \<longrightarrow> \<not> presumptuous a"
  using assms by (rule fulfilling_a_positive_requirement_excludes_an_act_incompatible_with_its_fulfillment)

end
