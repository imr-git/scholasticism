theory One_Sense_Different_Ends_And_The_Moral_Interpretation_Of_An_Outward_Sign_Disputed
  imports Consent_The_Subject_Of_Virtue_And_Pauls_Metaphor_Of_Fidelity_Disputed
begin

lemma a_common_sense_modality_does_not_identify_the_operations_to_which_two_pleasures_belong:
  fixes modality :: "'a \<Rightarrow> 's"
    and operationEnd :: "'a \<Rightarrow> 'e"
    and first second :: "'a"
  assumes "modality first = modality second"
    "operationEnd first \<noteq> operationEnd second"
  shows "\<not> (\<forall> x y. modality x = modality y \<longrightarrow> operationEnd x = operationEnd y)"
  using assms by blast

lemma a_common_analogy_of_education_or_restraint_is_insufficient_to_identify_the_two_habits_it_illuminates:
  fixes requiresRestraint :: "'v \<Rightarrow> bool"
    and first second :: "'v"
  assumes "requiresRestraint first"
    "requiresRestraint second"
    "first \<noteq> second"
  shows "\<not> (\<forall> x y. requiresRestraint x \<longrightarrow> requiresRestraint y \<longrightarrow> x = y)"
  using assms by blast

lemma the_ordering_of_one_virtue_to_another_can_be_a_relation_of_service_between_distinct_virtues:
  fixes serves :: "'v \<Rightarrow> 'e \<Rightarrow> bool"
    and properEnd :: "'v \<Rightarrow> 'e"
    and abstinence chastity :: "'v"
  assumes "serves abstinence (properEnd chastity)"
    "properEnd abstinence \<noteq> properEnd chastity"
  shows "serves abstinence (properEnd chastity) \<and> abstinence \<noteq> chastity"
  using assms by metis

lemma pauls_distinction_of_fasting_and_chastity_agrees_with_the_distinction_by_the_ends_of_their_respective_operations:
  fixes properEnd :: "'v \<Rightarrow> 'e"
    and abstinence chastity :: "'v"
    and nourishment generation :: "'e"
  assumes "properEnd abstinence = nourishment"
    "properEnd chastity = generation"
    "nourishment \<noteq> generation"
  shows "abstinence \<noteq> chastity"
  by (rule different_operations_and_ends_differentiate_chastity_from_abstinence[where properEnd=properEnd and abstinence=abstinence and chastity=chastity and sustenance=nourishment and generation=generation, OF assms])

lemma one_sensory_judgment_can_accompany_different_uses_whose_ends_order_the_associated_virtues:
  fixes properEnd :: "'v \<Rightarrow> 'e"
    and usesTouch :: "'v \<Rightarrow> bool"
    and abstinence chastity :: "'v"
    and nourishment generation :: "'e"
  assumes "usesTouch abstinence \<and> usesTouch chastity"
    "properEnd abstinence = nourishment"
    "properEnd chastity = generation"
    "nourishment \<noteq> generation"
  shows "usesTouch abstinence \<and> usesTouch chastity \<and> abstinence \<noteq> chastity"
proof (intro conjI)
  show "usesTouch abstinence" using assms(1) by blast
  show "usesTouch chastity" using assms(1) by blast
  show "abstinence \<noteq> chastity" by (rule different_operations_and_ends_differentiate_chastity_from_abstinence[where properEnd=properEnd, OF assms(2,3,4)])
qed

lemma the_relative_strength_aquinas_assigns_to_an_attraction_can_explain_an_emphatic_use_of_a_name_without_changing_its_general_meaning:
  fixes stronger needsGreaterRestraint :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
    and first second :: "'d"
  assumes "stronger first second"
    "\<forall> x y. stronger x y \<longrightarrow> needsGreaterRestraint x y"
  shows "needsGreaterRestraint first second"
  using assms by blast

lemma a_means_of_serving_a_further_virtue_can_have_an_independent_proximate_end:
  fixes serves :: "'v \<Rightarrow> 'e \<Rightarrow> bool"
    and properEnd :: "'v \<Rightarrow> 'e"
    and abstinence :: "'v"
    and preservation chastityEnd :: "'e"
  assumes "properEnd abstinence = preservation"
    "serves abstinence chastityEnd"
    "preservation \<noteq> chastityEnd"
  shows "serves abstinence chastityEnd \<and> properEnd abstinence \<noteq> chastityEnd"
  using assms by metis

lemma augustines_use_of_the_name_pudicitia_for_a_virtue_of_the_soul_does_not_alone_make_it_a_distinct_virtue_from_chastity:
  fixes denotes :: "'w \<Rightarrow> 'v"
    and first second :: "'w"
  assumes "first \<noteq> second"
    "denotes first = denotes second"
  shows "\<not> (\<forall> x y. x \<noteq> y \<longrightarrow> denotes x \<noteq> denotes y)"
  using assms by blast

lemma shame_before_every_base_deed_would_make_modesty_equally_related_to_every_virtue_only_if_degree_and_matter_were_irrelevant:
  fixes base :: "'v \<Rightarrow> bool"
    and perceivedDisgrace :: "'v \<Rightarrow> nat"
    and first second :: "'v"
  assumes "base first \<and> base second"
    "perceivedDisgrace first \<noteq> perceivedDisgrace second"
  shows "\<not> (\<forall> x y. base x \<longrightarrow> base y \<longrightarrow> perceivedDisgrace x = perceivedDisgrace y)"
  using assms by blast

lemma the_general_reproach_of_intemperance_does_not_by_itself_exclude_a_specific_address_to_a_subclass:
  fixes intemperate speciallyMarked :: "'v \<Rightarrow> bool"
    and first other :: "'v"
  assumes "intemperate first \<and> intemperate other"
    "speciallyMarked first \<and> \<not> speciallyMarked other"
  shows "(\<exists> v. intemperate v \<and> speciallyMarked v) \<and> (\<exists> v. intemperate v \<and> \<not> speciallyMarked v)"
  using assms by blast

lemma augustines_link_between_modesty_and_chastity_can_be_expressed_as_the_order_of_an_outward_sign_to_a_virtue:
  fixes outward restrained orderedToChastity :: "'a \<Rightarrow> bool"
    and gesture :: "'a"
  assumes "outward gesture"
    "restrained gesture"
    "\<forall> a. outward a \<longrightarrow> restrained a \<longrightarrow> orderedToChastity a"
  shows "orderedToChastity gesture"
  by (rule reserve_about_outward_signs_can_express_a_circumstance_of_chastity[where gesture=gesture and outwardSign=outward and governedByReserve=restrained and orderedToChastity=orderedToChastity, OF assms])

lemma augustines_substitution_of_the_general_name_explains_why_pudicitia_can_be_called_a_virtue_in_that_passage:
  fixes denotes :: "'w \<Rightarrow> 'v"
    and virtue :: "'v \<Rightarrow> bool"
    and pudicitia castitas :: "'w"
  assumes "denotes pudicitia = denotes castitas"
    "virtue (denotes castitas)"
  shows "virtue (denotes pudicitia)"
  using assms by simp

lemma the_general_baseness_of_fault_and_the_special_reproach_aquinas_associates_with_intemperance_can_coexist:
  fixes obscures lacksBeauty reproachable :: "'a \<Rightarrow> bool"
    and excess :: "'a"
  assumes "obscures excess"
    "\<forall> a. obscures a \<longrightarrow> lacksBeauty a"
    "\<forall> a. lacksBeauty a \<longrightarrow> reproachable a"
  shows "reproachable excess"
  by (rule the_loss_of_rational_measure_explains_a_ground_of_reproach[where excess=excess and obscuresRationalMeasure=obscures and lacksMoralBeauty=lacksBeauty and reproachable=reproachable, OF assms])

lemma the_explanation_aquinas_gives_for_special_reserve_depends_on_claims_about_bodily_motion_and_attention:
  fixes motionOutsideControl absorbsAttention specialReasonForReserve :: "'a \<Rightarrow> bool"
    and caseAtIssue :: "'a"
  assumes "motionOutsideControl caseAtIssue"
    "absorbsAttention caseAtIssue"
    "\<forall> a. motionOutsideControl a \<longrightarrow> absorbsAttention a \<longrightarrow> specialReasonForReserve a"
  shows "specialReasonForReserve caseAtIssue"
  using assms by blast

end
