theory Aquinas_SupplementOrderAndUseOfMaritalGoods
  imports Aquinas_SupplementThreeMaritalGoods
begin

lemma offspring_is_first_under_a_ranking_that_places_the_intended_end_first:
  fixes offspring sacrament :: "'e"
    and intendedEnd :: "'e \<Rightarrow> bool"
    and priority :: "'e \<Rightarrow> nat"
  assumes "intendedEnd offspring"
      "(\<forall> x y. intendedEnd x \<longrightarrow> priority y \<le> priority x)"
  shows "priority sacrament \<le> priority offspring"
  using assms by blast

lemma priority_of_a_specific_difference_would_subordinate_sacrament_if_it_contributed_only_a_generic_feature:
  fixes fidelity offspring sacrament :: "'e"
    and specific genericOnly :: "'e \<Rightarrow> bool"
    and rank :: "'e \<Rightarrow> nat"
  assumes "specific fidelity \<and> specific offspring"
      "genericOnly sacrament"
      "(\<forall> x y. specific x \<longrightarrow> genericOnly y \<longrightarrow> rank y < rank x)"
  shows "rank sacrament < rank fidelity \<and> rank sacrament < rank offspring"
  using assms by blast

lemma one_subsisting_marriage_without_its_supposed_inseparability_would_defeat_a_universal_condition_of_the_bond:
  fixes beforeProfession :: "'e"
    and marriage inseparable :: "'e \<Rightarrow> bool"
  assumes "marriage beforeProfession \<and> \<not> inseparable beforeProfession"
  shows "\<not> ((\<forall> x. marriage x \<longrightarrow> inseparable x))"
  using assms by blast

lemma change_in_the_act_of_consent_would_make_the_bond_changeable_only_if_an_effect_could_not_outlast_its_occurring_cause:
  fixes originalConsent bond :: "'e"
    and ceases :: "'e \<Rightarrow> bool"
    and causes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "ceases originalConsent"
      "causes originalConsent bond"
      "(\<forall> x y. causes x y \<longrightarrow> ceases x \<longrightarrow> ceases y)"
  shows "ceases bond"
  using assms by blast

lemma lack_of_a_character_excludes_inseparability_only_if_every_enduring_sacramental_power_is_a_spiritual_character:
  fixes marriage :: "'e"
    and enduring character :: "'e \<Rightarrow> bool"
  assumes "\<not> character marriage"
      "(\<forall> x. enduring x \<longrightarrow> character x)"
  shows "\<not> enduring marriage"
  using assms by blast

lemma the_definition_can_prioritize_indivisibility_over_goods_that_belong_to_actual_use:
  fixes inseparability actualOffspring actualFidelity :: "'e"
    and inDefinition :: "'e \<Rightarrow> bool"
    and essentiality :: "'e \<Rightarrow> nat"
  assumes "inDefinition inseparability \<and> \<not> inDefinition actualOffspring \<and> \<not> inDefinition actualFidelity"
      "(\<forall> x y. inDefinition x \<longrightarrow> \<not> inDefinition y \<longrightarrow> essentiality y < essentiality x)"
  shows "essentiality actualOffspring < essentiality inseparability \<and> essentiality actualFidelity < essentiality inseparability"
  using assms by blast

lemma the_sacramental_good_has_priority_in_dignity_on_the_premise_that_grace_surpasses_natural_perfection:
  fixes fidelity offspring sacrament :: "'e"
    and ofGrace ofNature :: "'e \<Rightarrow> bool"
    and dignity :: "'e \<Rightarrow> nat"
  assumes "ofGrace sacrament"
      "ofNature fidelity \<and> ofNature offspring"
      "(\<forall> x y. ofGrace x \<longrightarrow> ofNature y \<longrightarrow> dignity y < dignity x)"
  shows "dignity fidelity < dignity sacrament \<and> dignity offspring < dignity sacrament"
  using assms by blast

fun order_as_constitutive_principle :: "marital_good \<Rightarrow> nat" where
  "order_as_constitutive_principle GoodOfOffspring = 3" |
  "order_as_constitutive_principle GoodOfFidelity = 2" |
  "order_as_constitutive_principle GoodOfSacrament = 1"
fun supreme_by_sacramental_dignity :: "marital_good \<Rightarrow> bool" where
  "supreme_by_sacramental_dignity GoodOfSacrament = True" |
  "supreme_by_sacramental_dignity GoodOfOffspring = False" |
  "supreme_by_sacramental_dignity GoodOfFidelity = False"
fun belongs_to_bond_apart_from_exercise :: "marital_good \<Rightarrow> bool" where
  "belongs_to_bond_apart_from_exercise GoodOfSacrament = True" |
  "belongs_to_bond_apart_from_exercise GoodOfOffspring = False" |
  "belongs_to_bond_apart_from_exercise GoodOfFidelity = False"

lemma the_sacramental_good_leads_in_dignity_while_offspring_then_fidelity_precede_it_in_the_order_of_constitutive_principles:
  "(supreme_by_sacramental_dignity g \<longleftrightarrow> g = GoodOfSacrament) \<and>
   (belongs_to_bond_apart_from_exercise g \<longleftrightarrow> g = GoodOfSacrament) \<and>
   order_as_constitutive_principle GoodOfSacrament < order_as_constitutive_principle GoodOfFidelity \<and>
   order_as_constitutive_principle GoodOfFidelity < order_as_constitutive_principle GoodOfOffspring"
  by (cases g) simp_all

lemma offspring_can_be_first_in_intention_and_last_in_attainment_relative_to_the_same_intervening_means:
  fixes offspring means :: "'e"
    and firstInPlan firstInExecution :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "firstInPlan offspring means"
      "firstInExecution means offspring"
      "(\<forall> x y. firstInExecution x y \<longrightarrow> \<not> firstInExecution y x)"
  shows "firstInPlan offspring means \<and> \<not> firstInExecution offspring means"
  using assms by blast

lemma a_generic_sacred_sign_can_also_have_a_specific_referent_distinguishing_the_marital_sign:
  fixes marriage another :: "'e"
    and signKind :: "'e \<Rightarrow> 'f"
    and sacrament :: "'e \<Rightarrow> bool"
  assumes "sacrament marriage \<and> sacrament another"
      "signKind marriage \<noteq> signKind another"
  shows "\<not> ((\<forall> x y. sacrament x \<longrightarrow> sacrament y \<longrightarrow> signKind x = signKind y))"
  using assms by blast

lemma the_ordinary_lifetime_bond_and_the_source_distinction_of_bodily_or_spiritual_death_have_different_conditions:
  fixes consummated unconsummated :: "'e"
    and bodilyDeathEnds spiritualProfessionEnds :: "'e \<Rightarrow> bool"
  assumes "bodilyDeathEnds consummated"
      "spiritualProfessionEnds unconsummated \<and> \<not> spiritualProfessionEnds consummated"
  shows "bodilyDeathEnds consummated \<and> spiritualProfessionEnds unconsummated \<and> \<not> ((\<forall> x. spiritualProfessionEnds x))"
  using assms by blast

lemma a_short_lived_act_of_consent_can_take_a_lifelong_bond_as_its_object:
  fixes consent :: "'e"
    and bond :: "'f"
    and ceases :: "'e \<Rightarrow> bool"
    and takesAsObject :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and lifelong :: "'f \<Rightarrow> bool"
  assumes "ceases consent"
      "takesAsObject consent bond \<and> lifelong bond"
  shows "(\<exists> x y. ceases x \<and> takesAsObject x y \<and> lifelong y)"
  using assms by blast

lemma an_enduring_capacity_for_bodily_acts_can_share_permanence_with_character_sacraments_without_being_a_spiritual_character:
  fixes nuptialPower :: "'e"
    and enduring forSpiritualActs character :: "'e \<Rightarrow> bool"
  assumes "enduring nuptialPower"
      "\<not> forSpiritualActs nuptialPower"
      "(\<forall> x. character x \<longrightarrow> forSpiritualActs x)"
  shows "enduring nuptialPower \<and> \<not> character nuptialPower"
  using assms by blast

lemma choosing_the_lesser_good_at_the_cost_of_a_greater_one_is_disordered_under_the_objections_assessment_of_the_loss:
  fixes rationalBenefit otherBenefit :: "'e"
    and worthOfGood :: "'e \<Rightarrow> nat"
    and acceptableExchange :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "worthOfGood otherBenefit < worthOfGood rationalBenefit"
      "(\<forall> x y. acceptableExchange x y \<longrightarrow> worthOfGood x \<le> worthOfGood y)"
  shows "\<not> acceptableExchange rationalBenefit otherBenefit"
  using assms(1) assms(2)[rule_format, of rationalBenefit otherBenefit] by auto

lemma an_intrinsically_wrong_act_cannot_be_made_good_by_a_single_additional_circumstance:
  fixes act :: "'e"
    and intrinsicallyWrong excusedByGoods :: "'e \<Rightarrow> bool"
  assumes "intrinsicallyWrong act"
      "(\<forall> x. intrinsicallyWrong x \<longrightarrow> \<not> excusedByGoods x)"
  shows "\<not> excusedByGoods act"
  using assms by blast

lemma intense_pleasure_establishes_vice_only_if_intensity_itself_constitutes_immoderation:
  fixes act :: "'e"
    and intense immoderate vicious :: "'e \<Rightarrow> bool"
  assumes "intense act"
      "(\<forall> x. intense x \<longrightarrow> immoderate x)"
      "(\<forall> x. immoderate x \<longrightarrow> vicious x)"
  shows "vicious act"
  using assms by blast

lemma blushing_would_show_moral_fault_if_the_object_of_shame_could_only_be_a_culpable_defect:
  fixes act :: "'e"
    and blushesAt faulty :: "'e \<Rightarrow> bool"
  assumes "blushesAt act"
      "(\<forall> x. blushesAt x \<longrightarrow> faulty x)"
  shows "faulty act"
  using assms by blast

lemma the_existence_of_a_permitted_marital_act_contradicts_the_claim_that_no_marital_good_can_ever_explain_its_rectitude:
  fixes act :: "'e"
    and marital licit groundedInMarriageGoods :: "'e \<Rightarrow> bool"
  assumes "marital act \<and> licit act"
      "(\<forall> x. marital x \<longrightarrow> licit x \<longrightarrow> groundedInMarriageGoods x)"
  shows "(\<exists> x. marital x \<and> groundedInMarriageGoods x)"
  using assms by blast

lemma the_presence_of_the_due_circumstances_can_exclude_wrongness_in_the_act_itself:
  fixes act :: "'e"
    and maritalGoods dueCircumstances wrong :: "'e \<Rightarrow> bool"
  assumes "maritalGoods act"
      "(\<forall> x. maritalGoods x \<longrightarrow> dueCircumstances x)"
      "(\<forall> x. dueCircumstances x \<longrightarrow> \<not> wrong x)"
  shows "\<not> wrong act"
  using assms by blast

lemma lawful_intermittent_action_can_suspend_contemplation_without_destroying_a_rational_habit:
  fixes task :: "'e"
    and lawfullyActive interruptsContemplation destroysHabit :: "'e \<Rightarrow> bool"
  assumes "lawfullyActive task \<and> interruptsContemplation task"
      "\<not> destroysHabit task"
  shows "((\<exists> x. lawfullyActive x \<and> interruptsContemplation x)) \<and> \<not> ((\<forall> x. interruptsContemplation x \<longrightarrow> destroysHabit x))"
  using assms by blast

lemma the_penal_disobedience_of_appetite_cannot_be_used_as_an_intrinsic_fault_without_a_further_moral_premise:
  fixes act :: "'e"
    and penalDefect presentFault :: "'e \<Rightarrow> bool"
  assumes "penalDefect act \<and> \<not> presentFault act"
  shows "\<not> ((\<forall> x. penalDefect x \<longrightarrow> presentFault x))"
  using assms by blast

lemma intensity_within_the_prior_bound_of_reason_is_compatible_with_the_absence_of_excess:
  fixes act :: "'e"
    and intensity rationalLimit :: "'e \<Rightarrow> nat"
    and immoderate :: "'e \<Rightarrow> bool"
  assumes "intensity act \<le> rationalLimit act"
      "(\<forall> x. immoderate x \<longrightarrow> rationalLimit x < intensity x)"
  shows "\<not> immoderate act"
  using assms(1) assms(2)[rule_format, of act] by auto

lemma shame_in_response_to_a_penal_defect_gives_a_counterexample_to_shame_as_a_certain_sign_of_fault:
  fixes defect :: "'e"
    and givesShame penal culpable :: "'e \<Rightarrow> bool"
  assumes "penal defect \<and> \<not> culpable defect"
      "(\<forall> x. penal x \<longrightarrow> givesShame x)"
  shows "\<not> ((\<forall> x. givesShame x \<longrightarrow> culpable x))"
  using assms by blast

end
