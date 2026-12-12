theory The_Arduous_Good_Gregorys_Four_Species_And_Bernards_Twelve_Degrees_Disputed
  imports Aquinas_RationalChoice The_Promise_To_Zion_And_The_Speaker_In_The_Pride_Objection_Disputed
begin

lemma impeding_the_exercise_of_reason_does_not_locate_the_impeding_disposition_in_reason:
  fixes subject impaired :: "'f"
    and dispositionOf obstructs :: "'f \<Rightarrow> bool"
  assumes "dispositionOf subject"
    "obstructs impaired"
    "subject \<noteq> impaired"
  shows "\<exists> s t. dispositionOf s \<and> obstructs t \<and> s \<noteq> t"
  using assms by blast

lemma the_consideration_of_anothers_defects_can_stimulate_an_appetite_without_being_that_appetite:
  fixes moves :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and considers desires :: "'a \<Rightarrow> bool"
    and comparison aspiration :: "'a"
  assumes "moves comparison aspiration"
    "considers comparison"
    "desires aspiration"
    "\<not> desires comparison"
  shows "\<exists> x y. considers x \<and> desires y \<and> moves x y \<and> x \<noteq> y"
  using assms by metis

lemma spiritual_excellence_excludes_a_purely_sensible_classification_when_sensible_appetite_is_restricted_to_sensible_goods:
  fixes arduous broad bodily :: "'a \<Rightarrow> bool"
    and aspiration :: "'a"
  assumes "arduous aspiration"
    "\<forall> a. arduous a \<longrightarrow> broad a"
    "\<not> bodily aspiration"
  shows "\<exists> a. broad a \<and> \<not> bodily a"
  by (rule an_intellectual_desire_of_excellence_can_share_the_arduous_object[where desiresDifficultExcellence=arduous and broadIrascible=broad and bodilyPassion=bodily and aspiration=aspiration, OF assms])

lemma prosper_speaks_of_love_but_the_conclusion_about_its_faculty_requires_love_and_its_effect_to_be_the_same_act:
  fixes causes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and inDesiringFaculty :: "'a \<Rightarrow> bool"
    and love presumption :: "'a"
  assumes "causes love presumption"
    "inDesiringFaculty love"
    "\<not> inDesiringFaculty presumption"
  shows "\<not> (\<forall> a b. causes a b \<longrightarrow> inDesiringFaculty a \<longrightarrow> inDesiringFaculty b)"
  using assms by blast

lemma gregorys_opposition_between_fear_and_pride_points_to_an_arduous_object_under_a_shared_object_rule:
  fixes opposed :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and arduous :: "'h \<Rightarrow> bool"
    and fear pride :: "'h"
  assumes "opposed fear pride"
    "arduous fear"
    "\<forall> h k. opposed h k \<longrightarrow> arduous h \<longrightarrow> arduous k"
  shows "arduous pride"
  using assms by blast

lemma an_agent_can_grasp_a_truth_without_relishing_it_and_can_miss_instruction_by_declining_to_listen:
  fixes understands relishes listens learnsFromTeacher :: "'p \<Rightarrow> bool"
    and knower learner :: "'p"
  assumes "understands knower"
    "\<not> relishes knower"
    "\<not> listens learner"
    "\<forall> p. learnsFromTeacher p \<longrightarrow> listens p"
  shows "(\<exists> p. understands p \<and> \<not> relishes p) \<and> \<not> learnsFromTeacher learner"
  using assms by blast

lemma a_judgment_can_present_a_false_good_while_a_prior_desire_influences_which_comparisons_are_considered:
  fixes intellect will :: "'e"
    and presents moves exerciseAsEnd efficient :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "presents intellect will"
    "moves will intellect"
    "\<forall> x y. presents x y \<longrightarrow> exerciseAsEnd x y"
    "\<forall> x y. moves x y \<longrightarrow> efficient x y"
  shows "exerciseAsEnd intellect will \<and> efficient will intellect"
  by (rule intellect_and_will_move_each_other_under_different_causes[where intellect=intellect and will=will and presentsGood=presents and directsExercise=moves and finalCause=exerciseAsEnd and efficientCause=efficient, OF assms])

lemma the_broad_sense_of_the_irascible_does_not_require_a_second_intellectual_appetitive_power:
  fixes pleasant arduous :: "'e"
    and commonGood :: "'f"
    and aspect :: "'e \<Rightarrow> 'f"
    and faculty :: "'f \<Rightarrow> 'e"
  assumes "aspect pleasant = commonGood"
    "aspect arduous = commonGood"
  shows "faculty (aspect pleasant) = faculty (aspect arduous)"
  by (rule distinct_sensory_aspects_share_one_rational_appetite[where pleasant=pleasant and arduous=arduous and universalGood=commonGood and intelligibleAspect=aspect and facultyFor=faculty, OF assms])

lemma naming_a_presumption_by_its_origin_in_love_does_not_identify_the_love_with_the_resulting_act:
  fixes lovesExcellence presumes :: "'a \<Rightarrow> bool"
    and moderate proud :: "'a"
  assumes "lovesExcellence moderate"
    "\<not> presumes moderate"
    "lovesExcellence proud \<and> presumes proud"
  shows "(\<exists> a. lovesExcellence a \<and> presumes a) \<and> \<not> (\<forall> a. lovesExcellence a \<longrightarrow> presumes a)"
  using assms by blast

lemma claiming_a_gift_as_ones_own_can_misstate_its_origin_even_when_the_good_itself_is_real:
  fixes possessed received claimsOwn :: "'g \<Rightarrow> bool"
    and gift :: "'g"
  assumes "possessed gift"
    "received gift"
    "claimsOwn gift"
  shows "\<exists> g. possessed g \<and> received g \<and> claimsOwn g"
  by (rule a_real_gift_can_be_misjudged_as_to_its_source[where possessed=possessed and received=received and claimsSelfOrigin=claimsOwn and gift=gift, OF assms])

lemma assuming_one_classification_for_the_exterior_boast_and_its_interior_motive_would_exclude_a_second_formal_opposition:
  fixes opposed causeOpposed :: "'a \<Rightarrow> 'v"
    and act :: "'a"
    and humility truth :: "'v"
  assumes "causeOpposed act = humility"
    "opposed act = causeOpposed act"
    "humility \<noteq> truth"
  shows "opposed act \<noteq> truth"
  by (rule the_argument_from_gregory_treats_the_vice_from_which_boasting_arises_as_its_sole_formal_opposition[where opposedTo=opposed and causeOpposedTo=causeOpposed and act=act and humility=humility and truth=truth, OF assms])

lemma another_name_for_an_attitude_does_not_show_that_gregory_omitted_its_formal_ground:
  fixes offersExcuse claimsMissing classified :: "'a \<Rightarrow> bool"
    and excuse :: "'a"
  assumes "offersExcuse excuse"
    "claimsMissing excuse"
    "\<forall> a. claimsMissing a \<longrightarrow> classified a"
  shows "\<exists> a. offersExcuse a \<and> classified a"
  using assms by blast

lemma species_of_a_vice_and_stages_of_expressing_it_need_not_be_counted_by_the_same_division:
  fixes species :: "'a \<Rightarrow> 's"
    and stage :: "'a \<Rightarrow> 't"
    and inward expressed :: "'a"
  assumes "species inward = species expressed"
    "stage inward \<noteq> stage expressed"
  shows "\<not> (\<forall> a b. species a = species b \<longrightarrow> stage a = stage b)"
  using assms by blast

lemma a_false_particular_appraisal_can_coexist_with_assent_to_the_universal_teaching_about_gifts:
  fixes acknowledgesUniversal :: "'p \<Rightarrow> bool"
    and takesCredit received :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and person :: "'p"
    and gift :: "'g"
  assumes "acknowledgesUniversal person"
    "takesCredit person gift"
    "received person gift"
  shows "\<not> (\<forall> p g. takesCredit p g \<longrightarrow> received p g \<longrightarrow> \<not> acknowledgesUniversal p)"
  using assms by blast

lemma exterior_falsehood_and_interior_arrogance_can_name_different_features_of_boasting:
  fixes exteriorFalsehood movedByPride :: "'a \<Rightarrow> bool"
    and habitual :: "'a"
  assumes "exteriorFalsehood habitual"
    "\<not> movedByPride habitual"
  shows "\<not> (\<forall> a. exteriorFalsehood a \<longrightarrow> movedByPride a)"
  by (rule a_habitual_boast_can_occur_without_pride_while_its_assertion_still_exceeds_the_truth[where exceedsReality=exteriorFalsehood and prideMoves=movedByPride and habitual=habitual, OF assms])

lemma self_acquittal_about_a_real_fault_falls_under_claiming_an_innocence_one_lacks:
  fixes guilty innocent claimsInnocent :: "'a \<Rightarrow> bool"
    and person :: "'a"
  assumes "guilty person"
    "\<forall> a. guilty a \<longrightarrow> \<not> innocent a"
    "claimsInnocent person"
  shows "\<exists> a. claimsInnocent a \<and> \<not> innocent a"
  using assms by blast

datatype bernard_stage = BernardCuriosity | BernardLevity | BernardFoolishMirth | BernardBoasting | BernardSingularity | BernardArrogance | BernardPresumption | BernardDefensiveness | BernardFeignedConfession | BernardRebellion | BernardLicense | BernardHabitualSin
definition bernard_stages where
  "bernard_stages = [BernardCuriosity, BernardLevity, BernardFoolishMirth, BernardBoasting, BernardSingularity, BernardArrogance, BernardPresumption, BernardDefensiveness, BernardFeignedConfession, BernardRebellion, BernardLicense, BernardHabitualSin]"
fun opposed_humility_grade where
  "opposed_humility_grade BernardCuriosity = BearingDegree"
| "opposed_humility_grade BernardLevity = MeasuredSpeech"
| "opposed_humility_grade BernardFoolishMirth = RestrainedLaughter"
| "opposed_humility_grade BernardBoasting = WaitingToSpeak"
| "opposed_humility_grade BernardSingularity = CommonRule"
| "opposed_humility_grade BernardArrogance = EsteemOfOthers"
| "opposed_humility_grade BernardPresumption = LowEstimateOfOwnWork"
| "opposed_humility_grade BernardDefensiveness = ConfessionDegree"
| "opposed_humility_grade BernardFeignedConfession = PatienceDegree"
| "opposed_humility_grade BernardRebellion = ObedienceDegree"
| "opposed_humility_grade BernardLicense = SettingAsideOwnWill"
| "opposed_humility_grade BernardHabitualSin = RemembranceOfGod"
lemma bernards_twelve_dispositions_pair_with_the_reversal_of_benedicts_named_grades:
  "map opposed_humility_grade bernard_stages = rev benedict_order"
proof -
  have paired: "map opposed_humility_grade bernard_stages = aquinas_order" by (simp add: bernard_stages_def aquinas_order_def)
  have reversed: "aquinas_order = rev benedict_order" by (rule the_twelve_named_degrees_in_aquinass_objection_reverse_benedicts_order_without_adding_or_losing_a_degree[THEN conjunct1])
  show ?thesis by (rule trans[OF paired reversed])
qed

end
