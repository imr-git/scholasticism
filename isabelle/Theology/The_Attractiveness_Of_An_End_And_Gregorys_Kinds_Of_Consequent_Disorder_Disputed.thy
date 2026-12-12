theory The_Attractiveness_Of_An_End_And_Gregorys_Kinds_Of_Consequent_Disorder_Disputed
  imports Three_Measures_Of_Gravity_And_Gregorys_Five_Motives_For_Eating_Disputed
begin

lemma foods_instrumental_order_to_nutrition_does_not_preclude_the_pleasure_of_eating_being_an_end_for_an_agent:
  fixes isMeans soughtAsEnd :: "'g \<Rightarrow> bool"
    and food satisfaction :: "'g"
  assumes "isMeans food"
    "soughtAsEnd satisfaction"
    "food \<noteq> satisfaction"
  shows "\<exists> x y. x \<noteq> y \<and> isMeans x \<and> soughtAsEnd y"
  using assms by blast

lemma small_gravity_by_origin_excludes_a_capital_fault_only_if_capitality_itself_requires_maximal_gravity:
  fixes capital grave :: "'v \<Rightarrow> bool"
    and appetite :: "'v"
  assumes "\<not> grave appetite"
    "\<forall> v. capital v \<longrightarrow> grave v"
  shows "\<not> capital appetite"
  using assms by blast

lemma the_argument_from_the_one_heading_of_avarice_requires_all_sensory_ends_to_have_one_and_the_same_ground_of_attraction:
  fixes attractive :: "'g \<Rightarrow> bool"
    and ground :: "'g \<Rightarrow> 'm"
    and first second :: "'g"
  assumes "attractive first \<and> attractive second"
    "ground first \<noteq> ground second"
  shows "\<not> (\<forall> x y. attractive x \<longrightarrow> attractive y \<longrightarrow> ground x = ground y)"
  using assms by blast

lemma gregorys_inclusion_among_the_capital_vices_concerns_the_ability_of_an_end_to_direct_other_failings:
  fixes isFor guidedBy :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and capital :: "'v \<Rightarrow> bool"
    and gluttony :: "'v"
    and furtherAct :: "'a"
  assumes "capital gluttony"
    "isFor furtherAct gluttony"
    "\<forall> x v. capital v \<longrightarrow> isFor x v \<longrightarrow> guidedBy x v"
  shows "guidedBy furtherAct gluttony"
  by (rule a_capital_vice_directs_other_faults_by_the_end[where v=gluttony and a=furtherAct and capital=capital and forEndOf=isFor and guidedBy=guidedBy]) (use assms in auto)+

lemma the_enjoyment_of_eating_can_motivate_further_choices_even_if_the_agent_does_not_place_great_value_on_bodily_health:
  fixes promisesPleasure widelyDesired motivatesFurtherActs :: "'e \<Rightarrow> bool"
    and enjoyment :: "'e"
  assumes "promisesPleasure enjoyment"
    "\<forall> e. promisesPleasure e \<longrightarrow> widelyDesired e"
    "\<forall> e. widelyDesired e \<longrightarrow> motivatesFurtherActs e"
  shows "motivatesFurtherActs enjoyment"
  by (rule the_attraction_of_pleasure_can_make_an_end_motivate_other_faults[where excess=enjoyment and promisesPleasure=promisesPleasure and widelyDesired=widelyDesired and endOfOtherFaults=motivatesFurtherActs]) (use assms in auto)+

lemma conversion_toward_an_attractive_end_and_aversion_from_a_good_are_different_dimensions_of_a_fault:
  fixes occasionsOthers gravestByObject :: "'a \<Rightarrow> bool"
    and gluttony :: "'a"
  assumes "occasionsOthers gluttony"
    "\<not> gravestByObject gluttony"
  shows "\<not> (\<forall> a. occasionsOthers a \<longrightarrow> gravestByObject a)"
  by (rule generating_further_faults_and_being_gravest_by_object_are_distinct[where gluttony=gluttony and occasionsOtherFaults=occasionsOthers and gravestByObject=gravestByObject]) (use assms in auto)+

lemma a_common_instrumental_aspect_can_unite_many_useful_objects_while_two_pleasures_are_sought_under_different_aspects:
  fixes reasonForChoice :: "'g \<Rightarrow> 'r"
    and firstMeans secondMeans firstPleasure secondPleasure :: "'g"
  assumes "reasonForChoice firstMeans = reasonForChoice secondMeans"
    "reasonForChoice firstPleasure \<noteq> reasonForChoice secondPleasure"
  shows "reasonForChoice firstMeans = reasonForChoice secondMeans \<and> firstPleasure \<noteq> secondPleasure"
  using assms by blast

lemma the_proverbs_about_joy_and_error_challenge_exclusive_causation_only_if_gregorys_assignment_claims_exclusivity:
  fixes occasions :: "'v \<Rightarrow> 'e \<Rightarrow> bool"
    and gluttony other :: "'v"
    and effect :: "'e"
  assumes "other \<noteq> gluttony"
    "occasions other effect"
    "occasions gluttony effect"
  shows "occasions gluttony effect \<and> \<not> (\<forall> v. occasions v effect \<longrightarrow> v = gluttony)"
  using assms by blast

lemma a_physical_symptom_can_be_suffered_without_personal_fault:
  fixes symptom culpable :: "'a \<Rightarrow> bool"
    and event :: "'a"
  assumes "symptom event"
    "\<not> culpable event"
  shows "\<not> (\<forall> a. symptom a \<longrightarrow> culpable a)"
  using assms by blast

lemma isidores_assignment_of_an_effect_to_another_vice_contradicts_gregory_only_if_the_effect_has_a_unique_source:
  fixes parentOf :: "'v \<Rightarrow> 'e \<Rightarrow> bool"
    and lust gluttony :: "'v"
    and scurrility :: "'e"
  assumes "parentOf lust scurrility"
    "lust \<noteq> gluttony"
    "\<forall> x y e. parentOf x e \<longrightarrow> parentOf y e \<longrightarrow> x = y"
  shows "\<not> parentOf gluttony scurrility"
  using assms by blast

datatype gluttony_consequent = Mental_Dullness | Foolish_Joy | Talkativeness | Scurrility | Bodily_Impurity
datatype aspect_of_consequent = Reasoning_Aspect | Appetite_Aspect | Speech_Aspect | Gesture_Aspect | Body_Aspect
fun primary_aspect_of_consequent :: "gluttony_consequent \<Rightarrow> aspect_of_consequent" where
  "primary_aspect_of_consequent Mental_Dullness = Reasoning_Aspect"
| "primary_aspect_of_consequent Foolish_Joy = Appetite_Aspect"
| "primary_aspect_of_consequent Talkativeness = Speech_Aspect"
| "primary_aspect_of_consequent Scurrility = Gesture_Aspect"
| "primary_aspect_of_consequent Bodily_Impurity = Body_Aspect"

lemma the_five_effects_gregory_names_have_a_witness_for_each_of_the_four_mental_aspects_and_the_bodily_aspect_in_aquinass_analysis: "\<forall>a. \<exists>d. primary_aspect_of_consequent d = a"
proof
  fix a :: aspect_of_consequent
  show "\<exists>d. primary_aspect_of_consequent d = a"
    proof (cases a)
    case Reasoning_Aspect then show ?thesis by (intro exI[where x=Mental_Dullness]) simp
  next
    case Appetite_Aspect then show ?thesis by (intro exI[where x=Foolish_Joy]) simp
  next
    case Speech_Aspect then show ?thesis by (intro exI[where x=Talkativeness]) simp
  next
    case Gesture_Aspect then show ?thesis by (intro exI[where x=Scurrility]) simp
  next
    case Body_Aspect then show ?thesis by (intro exI[where x=Bodily_Impurity]) simp
  qed
qed

lemma the_impairment_of_speculative_attention_distinguishes_a_particular_effect_from_error_in_practical_choice:
  fixes absorbed impairsAttention impedesUnderstanding :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "absorbed act"
    "\<forall> a. absorbed a \<longrightarrow> impairsAttention a"
    "\<forall> a. impairsAttention a \<longrightarrow> impedesUnderstanding a"
  shows "impedesUnderstanding act"
  by (rule excessive_absorption_can_hinder_the_clarity_of_reason[where act=act and absorbedInExcess=absorbed and impairsAttention=impairsAttention and impedesReason=impedesUnderstanding]) (use assms in auto)+

lemma a_culpable_earlier_choice_giving_rise_to_a_condition_is_distinct_from_fault_in_the_bodily_response_itself:
  fixes culpable :: "'a \<Rightarrow> bool"
    and occasions :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and earlier response :: "'a"
  assumes "culpable earlier"
    "occasions earlier response"
    "\<not> culpable response"
  shows "occasions earlier response \<and> earlier \<noteq> response"
  using assms by blast

lemma one_effect_may_follow_a_present_act_in_one_way_and_a_further_intention_in_another:
  fixes fromAct fromIntention :: "'v \<Rightarrow> 'e \<Rightarrow> bool"
    and gluttony lust :: "'v"
    and behavior :: "'e"
  assumes "fromAct gluttony behavior"
    "fromIntention lust behavior"
    "gluttony \<noteq> lust"
  shows "\<exists> e. fromAct gluttony e \<and> fromIntention lust e \<and> gluttony \<noteq> lust"
  using assms by blast

end
