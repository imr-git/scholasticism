theory Aquinas_TertiaNativity
  imports Aquinas_TertiaConception
begin

lemma birth_has_a_personal_subject_and_a_natural_terminus:
  fixes event :: "'e"
    and infant :: "'f"
    and humanity :: "'g"
    and subjectOf :: "'e \<Rightarrow> 'f"
    and terminusOf :: "'e \<Rightarrow> 'g"
  assumes "subjectOf event = infant"
      "terminusOf event = humanity"
  shows "(\<exists> e. subjectOf e = infant \<and> terminusOf e = humanity)"
  using assms by blast

lemma two_origins_can_have_one_and_the_same_personal_subject:
  fixes eternal temporal :: "'e"
    and son :: "'f"
    and subjectOf :: "'e \<Rightarrow> 'f"
  assumes "subjectOf eternal = son"
      "subjectOf temporal = son"
      "eternal \<noteq> temporal"
  shows "subjectOf eternal = subjectOf temporal \<and> eternal \<noteq> temporal"
  using assms by metis

lemma actual_maternal_origin_excludes_the_model_of_mere_passage:
  fixes mary christ :: "'e"
    and originatesBodilyFrom passedThroughOnly motherOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "originatesBodilyFrom christ mary"
      "(\<forall> x y. originatesBodilyFrom x y \<longrightarrow> motherOf y x)"
      "(\<forall> x y. passedThroughOnly x y \<longrightarrow> \<not> originatesBodilyFrom x y)"
  shows "motherOf mary christ \<and> \<not> passedThroughOnly christ mary"
  using assms by blast

lemma a_maternal_relation_transfers_across_identity_of_the_person_named:
  fixes mary bornOfMary divineWord :: "'e"
    and motherOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "motherOf mary bornOfMary"
      "bornOfMary = divineWord"
  shows "motherOf mary divineWord"
  using assms by metis

lemma a_real_maternal_relation_supplies_the_temporal_relative_predication:
  fixes mary christ :: "'e"
    and realMaternity trulySonOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "realMaternity mary christ"
      "(\<forall> x y. realMaternity x y \<longrightarrow> trulySonOf y x)"
  shows "trulySonOf christ mary"
  using assms by blast

lemma the_sources_explanation_of_labor_pain_is_conditional_on_a_bodily_change:
  fixes birth :: "'e"
    and bodilyOpening suffersOrdinaryBirthPain :: "'e \<Rightarrow> bool"
  assumes "\<not> bodilyOpening birth"
      "(\<forall> x. suffersOrdinaryBirthPain x \<longrightarrow> bodilyOpening x)"
  shows "\<not> suffersOrdinaryBirthPain birth"
  using assms by blast

lemma the_davidic_city_provides_a_sign_of_the_promised_descendant:
  fixes christ david :: "'e"
    and bethlehem :: "'f"
    and birthplace :: "'e \<Rightarrow> 'f"
    and descendant :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "birthplace christ = bethlehem"
      "birthplace david = bethlehem"
      "descendant christ david"
  shows "birthplace christ = birthplace david \<and> descendant christ david"
  using assms by metis

lemma the_chosen_time_depends_on_the_sources_premise_of_divine_providence:
  fixes birthTime :: "'e"
    and divinelyChosen orderedWisely fitting :: "'e \<Rightarrow> bool"
  assumes "divinelyChosen birthTime"
      "(\<forall> x. divinelyChosen x \<longrightarrow> orderedWisely x)"
      "(\<forall> x. orderedWisely x \<longrightarrow> fitting x)"
  shows "fitting birthTime"
  using assms by blast

lemma an_all_evident_manifestation_would_conflict_with_the_assumed_path_to_the_cross:
  fixes birth :: "'e"
    and universallyRecognized proceedsToCrucifixion :: "'e \<Rightarrow> bool"
  assumes "proceedsToCrucifixion birth"
      "(\<forall> x. universallyRecognized x \<longrightarrow> \<not> proceedsToCrucifixion x)"
  shows "\<not> universallyRecognized birth"
  using assms by blast

lemma disclosure_to_chosen_witnesses_can_reach_people_who_were_absent:
  fixes sender witness hearer :: "'e"
    and disclosesTo testifiesTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "disclosesTo sender witness"
      "testifiesTo witness hearer"
  shows "(\<exists> x. disclosesTo sender x \<and> testifiesTo x hearer)"
  using assms by blast

lemma representatives_of_distinct_groups_can_foreshadow_a_universal_scope:
  fixes shepherd magus :: "'e"
    and israelite gentile witnessed :: "'e \<Rightarrow> bool"
  assumes "israelite shepherd \<and> witnessed shepherd"
      "gentile magus \<and> witnessed magus"
  shows "((\<exists> x. israelite x \<and> witnessed x)) \<and> ((\<exists> x. gentile x \<and> witnessed x))"
  using assms by blast

lemma an_external_sign_can_disclose_power_while_the_infant_exhibits_weakness:
  fixes infant sign :: "'e"
    and ordinaryWeakness manifestsDivinePower :: "'e \<Rightarrow> bool"
  assumes "ordinaryWeakness infant"
      "manifestsDivinePower sign"
      "sign \<noteq> infant"
  shows "ordinaryWeakness infant \<and> ((\<exists> x. x \<noteq> infant \<and> manifestsDivinePower x))"
  using assms by blast

lemma the_choice_of_sign_is_relative_to_the_recipient:
  fixes magus shepherd :: "'e"
    and star angel :: "'f"
    and familiar fittingFor :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "familiar magus star"
      "familiar shepherd angel"
      "(\<forall> x y. familiar x y \<longrightarrow> fittingFor x y)"
  shows "fittingFor magus star \<and> fittingFor shepherd angel"
  using assms by blast

lemma the_order_of_witnesses_also_orders_the_corresponding_significations:
  fixes shepherds magi temple :: "'e"
    and precedes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "precedes shepherds magi"
      "precedes magi temple"
      "(\<forall> x y z. precedes x y \<longrightarrow> precedes y z \<longrightarrow> precedes x z)"
  shows "precedes shepherds temple"
  using assms by blast

lemma a_sign_with_behavior_excluded_by_ordinary_stars_is_not_an_ordinary_star:
  fixes star :: "'e"
    and ordinaryStar guidesToOneHouse :: "'e \<Rightarrow> bool"
  assumes "guidesToOneHouse star"
      "(\<forall> x. ordinaryStar x \<longrightarrow> \<not> guidesToOneHouse x)"
  shows "\<not> ordinaryStar star"
  using assms by blast

lemma the_magi_serve_as_a_figure_of_faith_across_distance:
  fixes magi :: "'e"
    and comesFromAfar worships typifiesGentileFaith :: "'e \<Rightarrow> bool"
  assumes "comesFromAfar magi"
      "worships magi"
      "(\<forall> x. comesFromAfar x \<longrightarrow> worships x \<longrightarrow> typifiesGentileFaith x)"
  shows "typifiesGentileFaith magi"
  using assms by blast

lemma voluntary_observance_can_model_obedience_without_a_personal_need_for_remission:
  fixes christ :: "'e"
    and undergoesRite needsRemission exemplifiesObedience :: "'e \<Rightarrow> bool"
  assumes "undergoesRite christ"
      "\<not> needsRemission christ"
      "(\<forall> x. undergoesRite x \<longrightarrow> exemplifiesObedience x)"
  shows "exemplifiesObedience christ \<and> \<not> needsRemission christ"
  using assms by blast

lemma a_name_signifying_salvation_fits_the_office_it_names:
  fixes christ :: "'e"
    and jesus :: "'f"
    and saves :: "'e \<Rightarrow> bool"
    and signifiesSavior :: "'f \<Rightarrow> bool"
    and fittingName :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "saves christ"
      "signifiesSavior jesus"
      "(\<forall> n x. signifiesSavior n \<longrightarrow> saves x \<longrightarrow> fittingName n x)"
  shows "fittingName jesus christ"
  using assms by blast

lemma two_observances_can_coincide_at_one_presentation:
  fixes templeVisit :: "'e"
    and firstbornPresented offeringMade :: "'e \<Rightarrow> bool"
  assumes "firstbornPresented templeVisit"
      "offeringMade templeVisit"
  shows "(\<exists> x. firstbornPresented x \<and> offeringMade x)"
  using assms by blast

lemma observance_as_an_example_does_not_imply_being_bound_by_a_purification_precept:
  fixes mary :: "'e"
    and fulfillsPurificationRule boundByPurificationRule :: "'e \<Rightarrow> bool"
  assumes "fulfillsPurificationRule mary"
      "\<not> boundByPurificationRule mary"
  shows "\<not> ((\<forall> x. fulfillsPurificationRule x \<longrightarrow> boundByPurificationRule x))"
  using assms by blast

end
