theory Honestas_In_Interior_Choice_Its_Outward_Signs_And_The_Clarity_Of_Rational_Order_Disputed
  imports The_Authority_Of_A_Witness_And_The_Conditional_Shame_Of_The_Virtuous_Disputed
begin

lemma ordering_virtue_to_happiness_removes_its_own_worth_only_if_the_two_grounds_of_desire_are_exclusive:
  fixes forHappiness forItself honorable :: "'a \<Rightarrow> bool"
    and virtue :: "'a"
  assumes "forHappiness virtue"
    "\<forall> a. forHappiness a \<longrightarrow> \<not> forItself a"
    "\<forall> a. honorable a \<longrightarrow> forItself a"
  shows "\<not> honorable virtue"
  using assms by blast

lemma an_object_honored_besides_virtue_defeats_a_universal_identification_of_honor_with_personal_virtue:
  fixes honored personalVirtue :: "'a \<Rightarrow> bool"
    and object :: "'a"
  assumes "honored object"
    "\<not> personalVirtue object"
  shows "\<not> (\<forall> a. honored a \<longrightarrow> personalVirtue a)"
  using assms by blast

lemma pauls_admonition_about_outward_decency_can_concern_conduct_that_discloses_an_interior_choice:
  fixes manifests :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and conduct choice :: "'a"
  assumes "manifests conduct choice"
    "conduct \<noteq> choice"
  shows "\<not> (\<forall> x y. manifests x y \<longrightarrow> x = y)"
  using assms by blast

lemma applying_a_scriptural_term_to_prosperity_yields_a_moral_characterization_only_on_a_univocal_reading:
  fixes receivesName morallyWorthy :: "'a \<Rightarrow> bool"
    and wealth :: "'a"
  assumes "receivesName wealth"
    "\<forall> a. receivesName a \<longrightarrow> morallyWorthy a"
  shows "morallyWorthy wealth"
  using assms by blast

lemma two_classes_with_the_same_exhaustive_division_by_cardinal_virtue_have_the_same_extension:
  fixes honorable virtuous :: "'a \<Rightarrow> bool"
    and belongs :: "'a \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "\<forall> a. honorable a \<longleftrightarrow> (\<exists> k. belongs a k)"
    "\<forall> a. virtuous a \<longleftrightarrow> (\<exists> k. belongs a k)"
  shows "\<forall> a. honorable a \<longleftrightarrow> virtuous a"
  using assms by blast

lemma something_desirable_in_its_own_right_can_also_lead_to_a_further_good:
  fixes intrinsic servesFurtherEnd :: "'a \<Rightarrow> bool"
    and virtue :: "'a"
  assumes "intrinsic virtue"
    "servesFurtherEnd virtue"
  shows "\<not> (\<forall> a. servesFurtherEnd a \<longrightarrow> \<not> intrinsic a)"
  using assms by blast

lemma virtue_can_be_due_both_honor_for_its_excellence_and_praise_for_its_order_to_happiness:
  fixes virtuous excellent meritsHonor servesEnd meritsPraise :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "virtuous act"
    "\<forall> a. virtuous a \<longrightarrow> excellent a"
    "\<forall> a. excellent a \<longrightarrow> meritsHonor a"
    "servesEnd act"
    "\<forall> a. servesEnd a \<longrightarrow> meritsPraise a"
  shows "meritsHonor act \<and> meritsPraise act"
proof
  show "meritsHonor act" by (rule virtue_can_be_called_honorable_through_the_excellence_it_realizes[where displaysVirtue=virtuous and displaysExcellence=excellent]) (use assms in auto)+
  show "meritsPraise act" using assms(4,5) by blast
qed

lemma external_conduct_supplies_a_sign_to_human_witnesses_of_the_rectitude_rooted_in_interior_choice:
  fixes humanHonor needsManifestation needsSign :: "'a \<Rightarrow> bool"
    and manifestsChoice :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and honor conduct choice :: "'a"
  assumes "humanHonor honor"
    "\<forall> a. humanHonor a \<longrightarrow> needsManifestation a"
    "\<forall> a. needsManifestation a \<longrightarrow> needsSign a"
    "manifestsChoice conduct choice"
  shows "needsSign honor \<and> manifestsChoice conduct choice"
proof
  show "needsSign honor" by (rule honor_intended_as_human_testimony_needs_an_outward_sign[where publicHonor=humanHonor and mustBeManifested=needsManifestation]) (use assms in auto)+
  show "manifestsChoice conduct choice" using assms(4) .
qed

lemma the_popular_transfer_of_the_name_to_prosperity_does_not_entail_that_the_prosperous_are_virtuous:
  fixes wealthy receivesName virtuous :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "wealthy person"
    "\<forall> p. wealthy p \<longrightarrow> receivesName p"
    "\<not> virtuous person"
  shows "\<not> (\<forall> p. receivesName p \<longrightarrow> virtuous p)"
  using assms by blast

lemma apprehending_and_desiring_can_be_distinct_acts_terminating_in_the_same_good:
  fixes directedAt :: "'f \<Rightarrow> 'a \<Rightarrow> bool"
    and sight appetite :: "'f"
    and good :: "'a"
  assumes "sight \<noteq> appetite"
    "directedAt sight good"
    "directedAt appetite good"
  shows "\<exists> x y. x \<noteq> y \<and> (\<exists> a. directedAt x a \<and> directedAt y a)"
  using assms by blast

lemma distinct_relations_of_honor_and_glory_can_refer_to_one_excellence:
  fixes regards :: "'r \<Rightarrow> 'a \<Rightarrow> bool"
    and honor glory :: "'r"
    and excellence :: "'a"
  assumes "honor \<noteq> glory"
    "regards honor excellence"
    "regards glory excellence"
  shows "\<not> (\<forall> x y a. regards x a \<longrightarrow> regards y a \<longrightarrow> x = y)"
  using assms by blast

lemma ezekiels_warning_defeats_a_reading_that_makes_any_bodily_beauty_a_sufficient_condition_of_virtue:
  fixes bodilyBeauty disordered virtuous :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "bodilyBeauty person \<and> disordered person"
    "\<forall> p. disordered p \<longrightarrow> \<not> virtuous p"
  shows "\<not> (\<forall> p. bodilyBeauty p \<longrightarrow> virtuous p)"
  using assms by blast

lemma the_pauline_parallel_in_first_corinthians_twelve_supplies_a_shared_instance_of_honor_and_seemliness_in_speech:
  fixes calledHonorable calledSeemly :: "'a \<Rightarrow> bool"
    and paulineCase :: "'a"
  assumes "calledHonorable paulineCase"
    "calledSeemly paulineCase"
  shows "\<exists> a. calledHonorable a \<and> calledSeemly a"
  using assms by blast

lemma rational_order_and_clarity_can_move_desire_through_the_apprehension_of_the_fitting_as_good:
  fixes ordered clear proportionate beautiful perceivedAsGood desirable :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "ordered act"
    "clear act"
    "\<forall> a. ordered a \<longrightarrow> clear a \<longrightarrow> proportionate a"
    "\<forall> a. proportionate a \<longrightarrow> beautiful a"
    "\<forall> a. beautiful a \<longrightarrow> perceivedAsGood a"
    "\<forall> a. perceivedAsGood a \<longrightarrow> desirable a"
  shows "desirable act"
proof -
  have beauty: "beautiful act" by (rule rational_proportion_and_clarity_ground_the_analogy_of_spiritual_beauty[where reasonOrders=ordered and radiatesReason=clear and proportionateClear=proportionate]) (use assms in auto)+
  show ?thesis using beauty assms(5,6) by blast
qed

lemma honor_can_make_the_excellence_known_which_then_becomes_the_subject_of_glory:
  fixes honorOrPraise manifests occasionsGlory :: "'a \<Rightarrow> bool"
    and recognition :: "'a"
  assumes "honorOrPraise recognition"
    "\<forall> a. honorOrPraise a \<longrightarrow> manifests a"
    "\<forall> a. manifests a \<longrightarrow> occasionsGlory a"
  shows "occasionsGlory recognition"
  by (rule magnanimity_has_a_relation_to_glory_through_honor_and_praise[where acclaim=recognition and honorOrPraise=honorOrPraise and makesExcellenceKnown=manifests and occasionsGlory=occasionsGlory]) (use assms in auto)+

lemma a_good_quality_and_the_proud_response_it_occasions_can_have_opposed_moral_character:
  fixes spirituallyGood prideful :: "'a \<Rightarrow> bool"
    and concerns :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and beauty pride :: "'a"
  assumes "spirituallyGood beauty"
    "prideful pride"
    "concerns pride beauty"
    "\<forall> a. prideful a \<longrightarrow> \<not> spirituallyGood a"
  shows "concerns pride beauty \<and> pride \<noteq> beauty"
  using assms by blast

end
