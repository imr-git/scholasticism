theory Aquinas_TheGoodAgentTheDefectiveActAndTheIncidentalEffect
  imports Aquinas_FaultPenaltyAndTheGoodThatEachOpposes Lombard_First_Evil_And_Privation_Arguments
begin

lemma extending_the_good_trees_rule_to_every_good_cause_would_exclude_every_bad_effect_of_such_a_cause:
  fixes good bad :: "'kind \<Rightarrow> bool"
    and bears causes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> t f. good t \<longrightarrow> bears t f \<longrightarrow> \<not> bad f"
    "\<forall> t f. causes t f \<longrightarrow> bears t f"
  shows "\<not> (\<exists> t f. good t \<and> causes t f \<and> bad f)"
  using assms by blast

lemma the_exclusion_of_causation_between_opposites_requires_the_good_and_the_loss_to_be_opposed_in_the_same_respect:
  fixes good evil :: "'kind \<Rightarrow> bool"
    and opposite produces :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x y. good x \<longrightarrow> evil y \<longrightarrow> opposite x y"
    "\<forall> x y. opposite x y \<longrightarrow> \<not> produces x y"
  shows "\<forall> x y. produces x y \<longrightarrow> good x \<longrightarrow> \<not> evil y"
  using assms by blast

lemma if_every_defective_effect_requires_a_prior_evil_in_its_cause_there_cannot_be_a_caused_first_fault:
  fixes first :: "'kind"
    and defective evil :: "'kind \<Rightarrow> bool"
    and causes earlier :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "defective first"
    "\<exists> x. causes x first"
    "\<forall> x. causes x first \<longrightarrow> earlier x first"
    "\<forall> x. earlier x first \<longrightarrow> \<not> evil x"
    "\<forall> x. defective x \<longrightarrow> evil x"
  shows "\<not> (\<forall> x y. causes x y \<longrightarrow> defective y \<longrightarrow> defective x)"
  using assms by blast

lemma an_unrestricted_denial_of_all_causes_of_evil_would_exclude_even_the_good_subject_from_among_its_causes:
  fixes loss :: "'kind"
    and good :: "'kind \<Rightarrow> bool"
    and causes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> (\<exists> x. causes x loss)"
  shows "\<not> (\<exists> x. good x \<and> causes x loss) \<and> \<not> (\<exists> x. \<not> good x \<and> causes x loss)"
  using assms by blast

lemma the_good_origin_of_the_first_bad_will_does_not_require_that_its_subsequent_bad_work_come_from_a_good_will:
  fixes first deed :: "'kind"
    and causes prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and good evil :: "'kind \<Rightarrow> bool"
  assumes "\<exists> x. causes x first"
    "\<forall> x. causes x first \<longrightarrow> prior x first"
    "\<forall> x. prior x first \<longrightarrow> \<not> evil x"
    "\<forall> x. causes x first \<longrightarrow> good x \<or> evil x"
    "evil first"
    "causes first deed"
  shows "(\<exists> x. good x \<and> causes x first) \<and> (evil first \<and> causes first deed) \<and> first \<noteq> deed"
  using the_first_fault_can_be_an_evil_cause_of_later_faults_without_having_an_evil_cause_itself[where first=first and later=deed and causes=causes and prior=prior and good=good and evil=evil] assms by blast

lemma the_cause_that_displaces_a_thing_from_its_due_condition_must_have_actuality_and_hence_some_goodness:
  fixes loss :: "'kind \<Rightarrow> bool"
    and causes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and being actual perfect desirable good :: "'kind \<Rightarrow> bool"
  assumes "\<forall> y. loss y \<longrightarrow> (\<exists> x. causes x y)"
    "\<forall> x y. causes x y \<longrightarrow> being x"
    "\<forall> x. being x \<longleftrightarrow> actual x"
    "\<forall> x. actual x \<longleftrightarrow> perfect x"
    "\<forall> x. perfect x \<longleftrightarrow> desirable x"
    "\<forall> x. desirable x \<longleftrightarrow> good x"
  shows "\<forall> y. loss y \<longrightarrow> (\<exists> x. causes x y \<and> (being x \<and> good x))"
  using convertibility_of_good_and_being[where being=being and actual=actual and perfect=perfect and appetible=desirable and good=good] assms by blast

lemma the_good_capacity_of_the_subject_accounts_for_a_privation_materially_without_a_positive_form_or_end_of_that_privation:
  fixes body :: "'person"
    and form :: "'kind"
    and capable present :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and perfection :: "'kind \<Rightarrow> bool"
    and goodCapacity :: "'person \<Rightarrow> bool"
    and orderedToDue formalExplanation finalExplanation :: "'person \<Rightarrow> bool"
  assumes "capable body form"
    "\<not> present body form"
    "perfection form"
    "\<forall> p f. capable p f \<longrightarrow> perfection f \<longrightarrow> goodCapacity p"
    "\<not> orderedToDue body"
    "\<forall> p. formalExplanation p \<longrightarrow> present p form"
    "\<forall> p. finalExplanation p \<longrightarrow> orderedToDue p"
  shows "(goodCapacity body \<and> capable body form) \<and> (\<not> formalExplanation body \<and> \<not> finalExplanation body)"
  using the_subject_that_can_receive_light_is_good_as_a_capacity_even_when_it_is_dark[where body=body and light=form and capable=capable and present=present and perfection=perfection and goodCapacity=goodCapacity] assms by blast

lemma successful_induction_of_one_form_can_remove_an_incompatible_form_without_any_weakness_in_the_agent:
  fixes recipient :: "'person"
    and fireForm waterForm :: "'kind"
    and before after :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and intended :: "'kind \<Rightarrow> bool"
    and fullPower :: "bool"
  assumes "before recipient waterForm"
    "after recipient fireForm"
    "\<forall> p. after p fireForm \<longrightarrow> \<not> after p waterForm"
    "intended fireForm \<and> \<not> intended waterForm"
    "fullPower"
  shows "(before recipient waterForm \<and> \<not> after recipient waterForm) \<and> (fullPower \<and> fireForm \<noteq> waterForm)"
  using assms by metis

lemma failure_of_the_proper_effect_leaves_open_a_defect_in_the_agent_the_instrument_or_the_receiving_matter:
  fixes action :: "'kind"
    and missing failedOperation weakPower unfitInstrument unreadyMatter :: "'kind \<Rightarrow> bool"
  assumes "missing action"
    "\<forall> x. missing x \<longrightarrow> failedOperation x \<or> unreadyMatter x"
    "\<forall> x. failedOperation x \<longrightarrow> weakPower x \<or> unfitInstrument x"
  shows "(weakPower action \<or> unfitInstrument action \<or> unreadyMatter action) \<and> ((\<not> weakPower action \<and> \<not> unfitInstrument action) \<longrightarrow> unreadyMatter action)"
  using assms by blast

lemma greater_strength_of_fire_can_increase_both_its_proper_effect_and_the_corruption_of_water:
  fixes mild strong :: "'kind"
    and power imposition loss :: "'kind \<Rightarrow> nat"
  assumes "power mild < power strong"
    "\<forall> x y. power x < power y \<longrightarrow> imposition x < imposition y"
    "\<forall> x y. imposition x < imposition y \<longrightarrow> loss x < loss y"
  shows "(imposition mild < imposition strong \<and> loss mild < loss strong) \<and> \<not> (\<forall> x y. loss x < loss y \<longrightarrow> power y < power x)"
  using assms by (meson less_asym)

lemma the_moral_fruit_of_a_good_will_and_the_origin_of_a_bad_will_in_a_good_nature_are_compatible:
  fixes creature will act :: "'kind"
    and goodNature badWill goodWill badAct :: "'kind \<Rightarrow> bool"
    and originates bears :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "goodNature creature"
    "originates creature will \<and> badWill will"
    "bears will act \<and> badAct act"
    "\<forall> w f. goodWill w \<longrightarrow> bears w f \<longrightarrow> \<not> badAct f"
  shows "(\<not> goodWill will \<and> (goodNature creature \<and> originates creature will)) \<and> \<not> (\<forall> c w. goodNature c \<longrightarrow> originates c w \<longrightarrow> \<not> badWill w)"
  using assms by blast

lemma the_external_cold_that_concentrates_internal_heat_is_an_incidental_cause_of_an_opposite_in_a_different_place:
  fixes outside inside :: "'kind"
    and cold warm :: "'kind \<Rightarrow> bool"
    and drivesInto concentrates :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "cold outside \<and> \<not> warm outside"
    "drivesInto outside inside"
    "\<forall> x y. cold x \<longrightarrow> drivesInto x y \<longrightarrow> concentrates x y"
    "\<forall> x y. concentrates x y \<longrightarrow> warm y"
  shows "(concentrates outside inside \<and> warm inside) \<and> outside \<noteq> inside"
  using assms by metis

lemma failure_to_consider_a_rule_can_precede_action_without_itself_constituting_the_fault_of_acting_without_the_rule:
  fixes idle choice :: "'kind"
    and acts attends culpable :: "'kind \<Rightarrow> bool"
  assumes "\<not> acts idle \<and> acts choice"
    "\<not> attends idle \<and> \<not> attends choice"
    "\<forall> t. culpable t \<longleftrightarrow> acts t \<and> \<not> attends t"
  shows "(\<not> culpable idle \<and> culpable choice) \<and> (idle \<noteq> choice \<and> \<not> (\<forall> t. \<not> attends t \<longrightarrow> culpable t))"
  using assms by metis

lemma an_intended_effect_entailing_a_loss_supplies_an_incidental_explanation_even_when_no_agent_aims_at_that_loss:
  fixes agent form loss :: "'kind"
    and induces aims entails :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "induces agent form \<and> aims agent form"
    "entails form loss"
    "\<forall> x. \<not> aims x loss"
  shows "((\<exists> x f. induces x f \<and> (aims x f \<and> entails f loss)) \<and> \<not> (\<exists> x. aims x loss)) \<and> form \<noteq> loss"
  using assms by metis

end
