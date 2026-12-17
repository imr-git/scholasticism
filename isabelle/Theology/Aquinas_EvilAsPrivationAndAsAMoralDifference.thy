theory Aquinas_EvilAsPrivationAndAsAMoralDifference
  imports Aquinas_OneWorldByTheOrderOfItsParts Lombard_Original_And_Actual_Sin
begin

lemma treating_every_logical_genus_as_a_positive_nature_turns_aristotles_bad_genus_into_a_positive_nature:
  fixes bad :: "'kind"
    and genus positive privativeOnly :: "'kind \<Rightarrow> bool"
  assumes "genus bad"
    "\<forall> x. genus x \<longrightarrow> positive x"
    "\<forall> x. positive x \<longrightarrow> \<not> privativeOnly x"
  shows "positive bad \<and> \<not> privativeOnly bad"
  using assms by blast

lemma a_species_differentia_yields_an_evil_nature_only_if_the_differentia_is_identified_with_the_defect_itself:
  fixes viceDifference defect :: "'kind"
    and specific positive :: "'kind \<Rightarrow> bool"
  assumes "specific viceDifference"
    "\<forall> f. specific f \<longrightarrow> positive f"
    "viceDifference = defect"
  shows "positive defect \<and> \<not> (specific viceDifference \<and> \<not> positive defect)"
  using assms by metis

lemma an_intermediate_and_a_return_can_exclude_the_restricted_model_of_irreversible_privations:
  fixes person :: "'person"
    and earlier later :: "'kind"
    and bad good :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "bad person earlier \<and> good person later"
    "\<exists> p t. \<not> bad p t \<and> \<not> good p t"
  shows "(\<exists> p t. \<not> bad p t \<and> \<not> good p t) \<and> \<not> (\<forall> p t v. bad p t \<longrightarrow> \<not> good p v)"
  using assms by blast

lemma counting_corruption_as_efficient_action_would_make_its_attributed_source_an_existing_agent:
  fixes evil :: "'kind"
    and corrupts acts existsAsAgent :: "'kind \<Rightarrow> bool"
  assumes "corrupts evil"
    "\<forall> x. corrupts x \<longrightarrow> acts x"
    "\<forall> x. acts x \<longrightarrow> existsAsAgent x"
  shows "existsAsAgent evil \<and> \<not> (corrupts evil \<and> \<not> existsAsAgent evil)"
  using assms by blast

lemma an_occasion_for_a_more_visible_good_makes_the_evil_a_positive_part_only_under_a_transfer_of_predication:
  fixes contrast :: "'kind"
    and occasion constituent positive :: "'kind \<Rightarrow> bool"
  assumes "occasion contrast"
    "\<forall> x. occasion x \<longrightarrow> constituent x"
    "\<forall> x. constituent x \<longrightarrow> positive x"
  shows "constituent contrast \<and> positive contrast"
  using assms by blast

lemma the_good_activity_of_a_defective_bearer_cannot_be_predicated_of_the_defect_in_the_same_respect:
  fixes bearer defect :: "'kind"
    and hasPower effects :: "'kind \<Rightarrow> bool"
  assumes "effects bearer"
    "\<forall> x. effects x \<longrightarrow> hasPower x"
    "\<not> hasPower defect"
  shows "bearer \<noteq> defect \<and> \<not> effects defect"
  using assms by metis

lemma the_convertibility_of_being_and_good_excludes_an_evil_qua_evil_as_an_independent_positive_form:
  fixes being actual perfect appetible good evilAsSuch :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. being x \<longleftrightarrow> actual x"
    "\<forall> x. actual x \<longleftrightarrow> perfect x"
    "\<forall> x. perfect x \<longleftrightarrow> appetible x"
    "\<forall> x. appetible x \<longleftrightarrow> good x"
    "\<forall> x. evilAsSuch x \<longrightarrow> \<not> good x"
  shows "(\<forall> x. evilAsSuch x \<longrightarrow> \<not> being x) \<and> \<not> (\<exists> x. evilAsSuch x \<and> being x)"
  using convertibility_of_good_and_being[where being=being and actual=actual and perfect=perfect and appetible=appetible and good=good] assms by blast

lemma reporting_an_opinion_as_a_logical_example_need_not_commit_its_reporter_to_its_ontology:
  fixes speaker school :: "'person"
    and classification :: "'kind"
    and reports affirms :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "reports speaker classification \<and> affirms school classification"
    "\<not> affirms speaker classification"
  shows "(speaker \<noteq> school \<and> reports speaker classification) \<and> \<not> (\<forall> x y. reports x y \<longrightarrow> affirms x y)"
  using assms by metis

lemma contraries_can_be_grouped_by_possession_and_deficiency_without_making_the_deficiency_an_independent_genus_of_being:
  fixes subject :: "'person"
    and f :: "'kind"
    and due has :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and classifiedByLoss :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "due subject f \<and> \<not> has subject f"
    "\<forall> p q. due p q \<longrightarrow> \<not> has p q \<longrightarrow> classifiedByLoss p q"
  shows "classifiedByLoss subject f \<and> \<not> (\<forall> p q. classifiedByLoss p q \<longrightarrow> has p q)"
  using assms by blast

lemma the_temporal_good_actually_sought_in_intemperance_can_specify_an_act_lacking_its_due_order:
  fixes act :: "'person"
    and pleasure :: "'kind"
    and performed conforms rightlyOrdered :: "'person \<Rightarrow> bool"
    and seeks :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "performed act"
    "\<not> conforms act"
    "\<forall> x. rightlyOrdered x \<longrightarrow> conforms x"
    "seeks act pleasure"
  shows "(seeks act pleasure \<and> \<not> rightlyOrdered act) \<and> (\<exists> x. performed x \<and> \<not> rightlyOrdered x)"
  using existing_act_can_lack_its_due_order[where wrong=act and performed=performed and conforms=conforms and rightlyOrdered=rightlyOrdered] assms by blast

lemma the_correctable_prodigal_can_lack_liberality_without_being_harmful_in_the_way_that_marks_the_wicked:
  fixes giver :: "'person"
    and early late :: "'kind"
    and rightlyGives harms :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> rightlyGives giver early \<and> \<not> harms giver early"
    "rightlyGives giver late"
  shows "(\<exists> p t. \<not> rightlyGives p t \<and> \<not> harms p t) \<and> (early \<noteq> late \<and> \<not> (\<forall> p t. \<not> rightlyGives p t \<longrightarrow> harms p t))"
  using assms by metis

lemma formal_loss_and_the_agency_of_a_painter_do_not_satisfy_the_same_conditions_for_efficient_and_final_causes:
  fixes loss :: "'kind"
    and formallyRemoves activeForm attractivePerfection efficient finalCause :: "'kind \<Rightarrow> bool"
  assumes "formallyRemoves loss \<and> (\<not> activeForm loss \<and> \<not> attractivePerfection loss)"
    "\<forall> x. efficient x \<longrightarrow> activeForm x"
    "\<forall> x. finalCause x \<longrightarrow> attractivePerfection x"
  shows "formallyRemoves loss \<and> \<not> efficient loss \<and> \<not> finalCause loss"
  using assms by blast

lemma a_disorder_may_be_an_occasion_of_universal_order_through_a_good_without_being_an_agent_end_or_exemplar_itself:
  fixes defect :: "'kind"
    and connectedGood inOrder perSe efficient endRole exemplar :: "'kind \<Rightarrow> bool"
  assumes "connectedGood defect"
    "\<forall> x. connectedGood x \<longrightarrow> inOrder x"
    "\<forall> x. perSe x \<longrightarrow> efficient x \<or> endRole x \<or> exemplar x"
    "\<not> efficient defect \<and> \<not> endRole defect \<and> \<not> exemplar defect"
  shows "(inOrder defect \<and> \<not> perSe defect) \<and> \<not> (\<forall> x. inOrder x \<longrightarrow> perSe x)"
  using assms by blast

end
