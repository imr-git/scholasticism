theory The_Teachers_Example_And_The_Judgment_Of_Pleasure
  imports Moral_Delight_Value Aquinas_Paradise Lombard_Marital_Office_And_Present_Consent_Arguments
begin

lemma the_command_to_delight_in_the_lord_and_rest_in_a_virtuous_act_exclude_universal_condemnation:
  fixes rests :: "'a \<Rightarrow> 'g \<Rightarrow> bool" and enjoined pleasure bad good :: "'a \<Rightarrow> bool"
  assumes psalm: "enjoined praise \<and> pleasure praise" and divine: "\<And>a. enjoined a \<Longrightarrow> \<not> bad a"
    and rightAct: "rests act virtue" and order: "conforms virtue" and criterion: "\<forall>a g. rests a g \<longrightarrow> conforms g \<longrightarrow> good a"
  shows "(\<exists>a. pleasure a \<and> \<not> bad a) \<and> (\<exists>a. good a) \<and> \<not> (\<forall>a. pleasure a \<longrightarrow> bad a)"
proof -
  have right: "\<exists>a. good a" by (rule good_delight_in_a_virtuous_operation[where a=act and virtue=virtue and conforms=conforms and restsIn=rests and morallyGood=good, OF rightAct order criterion])
  from right psalm divine show ?thesis by blast
qed

lemma the_teachers_visible_example_can_conflict_with_a_blanket_rule_even_when_restraint_is_the_aim:
  assumes "\<exists>a. enjoyed a" "\<And>a. enjoyed a \<Longrightarrow> prescribedAgainst a" "\<And>a. enjoyed a \<Longrightarrow> followed a"
  shows "(\<exists>a. prescribedAgainst a \<and> followed a) \<and> \<not> (\<forall>a. prescribedAgainst a \<longrightarrow> \<not> followed a)"
  using assms by blast

lemma a_temporary_interruption_of_reason_or_prophetic_activity_does_not_of_itself_establish_fault:
  "\<exists>(proper::bool \<Rightarrow> bool) interrupted prophesies sinful.
    (proper False \<and> interrupted False \<and> \<not> sinful False) \<and>
    (proper True \<and> \<not> prophesies True \<and> \<not> sinful True) \<and>
    \<not> (\<forall>a. interrupted a \<longrightarrow> sinful a) \<and> \<not> (\<forall>a. \<not> prophesies a \<longrightarrow> sinful a)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ Not], rule exI[of _ "\<lambda>_. False"], rule exI[of _ "\<lambda>_. False"]) (simp add: all_bool_eq ex_bool_eq)

lemma the_original_good_of_the_marital_office_can_be_affirmed_without_assigning_disorder_to_its_exercise:
  fixes office remedy corruption good generation ordered disorder :: "'t \<Rightarrow> bool"
  assumes beginning: "office eden" and innocence: "\<not> corruption eden" and remedial: "\<forall>t. remedy t \<longrightarrow> corruption t"
    and afterward: "remedy later" and goodness: "\<forall>t. office t \<longrightarrow> good t"
    and originalAct: "generation eden" and integrity: "ordered eden" and measure: "\<forall>t. ordered t \<longrightarrow> \<not> disorder t"
  shows "(good eden \<and> \<not> remedy eden \<and> remedy later) \<and> (generation eden \<and> \<not> disorder eden) \<and>
    \<not> (\<forall>t. generation t \<longrightarrow> disorder t)"
proof -
  have ends: "good eden \<and> \<not> remedy eden \<and> remedy later"
    by (rule the_goodness_of_the_original_marital_office_can_precede_its_later_remedial_use[where eden=eden and later=later and office=office and remedy=remedy and corruption=corruption and good=good, OF beginning innocence remedial afterward goodness])
  have act: "generation eden \<and> \<not> disorder eden"
    by (rule generation_by_the_natural_act_does_not_require_unordered_desire[where firstState=eden and generativeAct=generation and orderedPassions=ordered and disorderedDesire=disorder, OF originalAct integrity measure])
  from ends act show ?thesis by blast
qed

lemma the_temperate_person_may_share_the_childs_fitting_pleasure_and_refuse_a_different_excess:
  "\<exists>(childSeeks::bool \<Rightarrow> bool) fitting excessive adultAccepts.
    (childSeeks False \<and> fitting False \<and> adultAccepts False) \<and>
    (excessive True \<and> \<not> adultAccepts True) \<and> \<not> (\<forall>a. childSeeks a \<longrightarrow> \<not> adultAccepts a)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ Not], rule exI[of _ id], rule exI[of _ Not]) (simp add: all_bool_eq ex_bool_eq)

lemma cooking_for_pleasure_and_delighting_in_a_good_choice_defeat_two_premises_about_art:
  "\<exists>(externalProduct::bool \<Rightarrow> bool) madeByArt good pleases.
    (externalProduct True \<and> madeByArt True \<and> pleases True) \<and>
    (\<not> externalProduct False \<and> good False \<and> pleases False \<and> \<not> madeByArt False) \<and>
    \<not> (\<forall>a. madeByArt a \<longrightarrow> \<not> pleases a) \<and> \<not> (\<forall>a. good a \<longrightarrow> madeByArt a)"
  by (rule exI[of _ id], rule exI[of _ id], rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. True"]) (simp add: all_bool_eq ex_bool_eq)

lemma conditional_suitability_differs_from_a_mistaken_estimate_of_suitability:
  fixes rests :: "'a \<Rightarrow> 'g \<Rightarrow> bool" and seems fits :: "'g \<Rightarrow> bool" and good :: "'a \<Rightarrow> bool"
  assumes appraisal: "seems mistaken" and error: "\<not> fits mistaken" and atRest: "rests act mistaken"
    and criterion: "\<forall>a g. good a \<longrightarrow> rests a g \<longrightarrow> fits g"
  shows "(seems mistaken \<and> \<not> good act) \<and> (\<exists>(fitsHere::bool \<Rightarrow> bool) appears ordinarilyFits.
    (fitsHere False \<and> appears False \<and> \<not> ordinarilyFits False) \<and> (\<not> fitsHere True \<and> appears True \<and> \<not> ordinarilyFits True))"
proof
  show "seems mistaken \<and> \<not> good act" by (rule apparent_good_does_not_ensure_unqualified_goodness[where a=act and g=mistaken and restsIn=rests and seemsFitting=seems and fitting=fits and whollyGood=good, OF appraisal error atRest criterion])
  show "\<exists>(fitsHere::bool \<Rightarrow> bool) appears ordinarilyFits. (fitsHere False \<and> appears False \<and> \<not> ordinarilyFits False) \<and>
    (\<not> fitsHere True \<and> appears True \<and> \<not> ordinarilyFits True)"
    by (rule exI[of _ Not], rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. False"]) simp
qed

lemma proverbs_supplies_a_counterexample_to_unqualified_goodness_when_joy_takes_wrongdoing_as_its_object:
  assumes "\<exists>a. wrong a \<and> rejoices a" "\<And>a. rejoices a \<Longrightarrow> delights a" "\<And>a. wrong a \<Longrightarrow> rejoices a \<Longrightarrow> \<not> good a"
  shows "(\<exists>a. delights a \<and> \<not> good a) \<and> \<not> (\<forall>a. delights a \<longrightarrow> good a)"
  using assms by blast

lemma seeking_a_pleasant_end_for_itself_does_not_supply_the_rational_criterion_of_a_worthy_end:
  "\<exists>(desiredAsEnd::bool \<Rightarrow> bool) pleasant worthy useful right.
    (\<forall>a. (worthy a \<or> useful a) \<longrightarrow> right a) \<and>
    (desiredAsEnd False \<and> pleasant False \<and> \<not> right False) \<and>
    (worthy True \<and> right True) \<and> \<not> (\<forall>a. desiredAsEnd a \<longrightarrow> right a)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ id], rule exI[of _ id], rule exI[of _ id]) (simp add: all_bool_eq ex_bool_eq)

lemma every_agent_can_seek_some_pleasure_even_though_a_pleasure_is_wrong:
  "\<exists>(seeks::bool \<Rightarrow> bool \<Rightarrow> bool) (pleasant::bool \<Rightarrow> bool) right.
    (\<forall>p. \<exists>a. seeks p a \<and> pleasant a) \<and> (\<exists>a. pleasant a \<and> \<not> right a) \<and> \<not> (\<forall>a. pleasant a \<longrightarrow> right a)"
  by (rule exI[of _ "(=)"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ id]) (simp add: all_bool_eq ex_bool_eq)

lemma regarding_each_pleasure_as_a_natural_good_does_not_commit_epicurus_to_choosing_each_one:
  "\<exists>(pleasant::bool \<Rightarrow> bool) naturallyGood costly chosen.
    (\<forall>a. pleasant a \<longrightarrow> naturallyGood a) \<and>
    (pleasant False \<and> costly False \<and> \<not> chosen False) \<and>
    (pleasant True \<and> \<not> costly True \<and> chosen True) \<and> \<not> (\<forall>a. pleasant a \<longrightarrow> chosen a)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ Not], rule exI[of _ id]) (simp add: all_bool_eq ex_bool_eq)

lemma desire_before_an_act_and_pleasure_in_its_exercise_can_inherit_distinct_moral_qualities:
  fixes anticipates enjoys :: "'a \<Rightarrow> 'r"
  assumes "ordered virtuous" "opposed vicious"
    "\<And>a. ordered a \<Longrightarrow> right (anticipates a)" "\<And>a. opposed a \<Longrightarrow> wrong (anticipates a)"
    "\<And>a. ordered a \<Longrightarrow> right (anticipates a) \<Longrightarrow> right (enjoys a)"
    "\<And>a. opposed a \<Longrightarrow> wrong (anticipates a) \<Longrightarrow> wrong (enjoys a)"
  shows "(right (anticipates virtuous) \<and> right (enjoys virtuous)) \<and> (wrong (anticipates vicious) \<and> wrong (enjoys vicious))"
  using assms by blast

lemma rejoicing_in_a_choice_opposed_to_right_reason_can_exclude_unqualified_goodness:
  assumes "\<And>a. rejoices a \<Longrightarrow> rests a" "\<And>a. opposed a \<Longrightarrow> rests a \<Longrightarrow> disordered a"
    "\<And>a. disordered a \<Longrightarrow> \<not> good a"
  shows "\<And>a. opposed a \<Longrightarrow> rejoices a \<Longrightarrow> \<not> good a"
  using assms by blast

lemma the_moral_rule_about_rest_and_the_case_in_proverbs_jointly_refute_universal_goodness:
  assumes proverbs: "\<exists>a. opposed a \<and> rejoices a" and pleasure: "\<And>a. rejoices a \<Longrightarrow> pleasant a"
    and enjoyment: "\<And>a. rejoices a \<Longrightarrow> rests a" and measure: "\<And>a. opposed a \<Longrightarrow> rests a \<Longrightarrow> disordered a"
    and exclusion: "\<And>a. disordered a \<Longrightarrow> \<not> good a"
  shows "(\<exists>a. pleasant a \<and> \<not> good a) \<and> \<not> (\<forall>a. pleasant a \<longrightarrow> good a)"
proof -
  have rule: "\<And>a. opposed a \<Longrightarrow> rejoices a \<Longrightarrow> \<not> good a"
    by (rule rejoicing_in_a_choice_opposed_to_right_reason_can_exclude_unqualified_goodness[OF enjoyment measure exclusion])
  show ?thesis by (rule proverbs_supplies_a_counterexample_to_unqualified_goodness_when_joy_takes_wrongdoing_as_its_object[OF proverbs pleasure rule])
qed

end
