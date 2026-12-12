theory Aquinas_TwoSensesOfFormlessnessAndThreeKindsOfInitialDistinction
  imports Aquinas_WorldlyAdherenceAndNamesAppliedToCreatedThings Lombard_Matter_Light_And_Word_Arguments Lombard_Firmament_And_Sabbath_Arguments Substantial_Bearers_And_Dimensive_Quantity
begin

lemma the_description_of_earth_as_unformed_implies_an_earlier_unformed_stage_only_when_applied_to_a_subject_existing_then:
  fixes first later :: "'kind"
    and instant :: "'kind \<Rightarrow> nat"
    and describedAsUnformed adorned :: "'kind \<Rightarrow> bool"
  assumes "describedAsUnformed first"
    "\<forall> t. describedAsUnformed t \<longrightarrow> \<not> adorned t"
    "adorned later"
    "instant first < instant later"
  shows "(\<not> adorned first \<and> adorned later) \<and> (\<exists> x y. instant x < instant y \<and> \<not> adorned x \<and> adorned y)"
  using assms by blast

lemma imitation_of_the_first_cause_by_nature_transfers_earlier_potentiality_only_if_the_mode_of_production_is_also_shared:
  fixes nature creation :: "'kind"
    and imitates :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and needsEarlier :: "'kind \<Rightarrow> bool"
  assumes "imitates nature creation"
    "needsEarlier nature"
    "\<forall> x y. imitates x y \<longrightarrow> needsEarlier x \<longrightarrow> needsEarlier y"
  shows "needsEarlier creation \<and> (\<not> needsEarlier creation \<longrightarrow> \<not> (\<forall> x y. imitates x y \<longrightarrow> needsEarlier x \<longrightarrow> needsEarlier y))"
  using assms by blast

lemma the_sacramental_example_would_establish_matter_without_form_only_if_relative_dignity_orders_these_two_separabilities:
  fixes accident matter :: "'kind"
    and dignity :: "'kind \<Rightarrow> nat"
    and canLackCorrelate :: "'kind \<Rightarrow> bool"
  assumes "canLackCorrelate accident"
    "dignity accident < dignity matter"
    "\<forall> x y. dignity x < dignity y \<longrightarrow> canLackCorrelate x \<longrightarrow> canLackCorrelate y"
  shows "canLackCorrelate matter \<and> accident \<noteq> matter"
  using assms by (metis less_irrefl)

lemma the_perfection_of_the_maker_rules_out_an_unfinished_stage_only_if_every_such_stage_testifies_to_a_defective_maker:
  fixes god :: "'person"
    and workOf :: "'kind \<Rightarrow> 'person"
    and unfinished :: "'kind \<Rightarrow> bool"
    and imperfect :: "'person \<Rightarrow> bool"
  assumes "\<not> imperfect god"
    "\<forall> x. unfinished x \<longrightarrow> imperfect (workOf x)"
  shows "\<forall> x. workOf x = god \<longrightarrow> \<not> unfinished x"
  using assms by metis

lemma the_absence_of_a_later_distinction_implies_absolute_chaos_only_if_it_excludes_every_earlier_difference:
  fixes heaven earth :: "'kind"
    and whollyConfused :: "bool"
  assumes "heaven \<noteq> earth"
    "whollyConfused \<longrightarrow> (\<forall> x y. (x :: 'kind) = y)"
  shows "\<not> whollyConfused \<and> (\<exists> x y. (x :: 'kind) \<noteq> y)"
  using assms by blast

lemma the_duration_of_a_wholly_unformed_actual_subject_would_require_it_to_have_and_lack_every_ground_of_actuality:
  fixes matter :: "'kind"
    and atTime hasForm :: "'kind \<Rightarrow> nat \<Rightarrow> bool"
    and beforeDistinction :: "nat \<Rightarrow> bool"
  assumes "\<forall> x t. atTime x t \<longrightarrow> hasForm x t"
  shows "\<not> (\<exists> t. beforeDistinction t \<and> atTime matter t \<and> \<not> hasForm matter t)"
  using absolutely_formless_matter_cannot_exist_earlier[where matter=matter and existsAt=atTime and hasAnyForm=hasForm, OF assms] by blast

lemma a_persisting_original_substantial_form_would_make_each_later_form_an_accidental_modification_of_an_already_actual_substance:
  fixes birth :: "'kind"
    and sameSubstance accidental substantial :: "'kind \<Rightarrow> bool"
  assumes "substantial birth"
    "\<forall> t. sameSubstance t \<longrightarrow> accidental t"
    "\<forall> t. accidental t \<longrightarrow> \<not> substantial t"
  shows "\<not> sameSubstance birth \<and> \<not> (\<forall> t. sameSubstance t)"
  using assms by blast

lemma an_absence_of_ornament_can_precede_its_acquisition_while_the_same_initial_earth_already_has_a_substantial_form:
  fixes initial later :: "'person"
    and substantial verdure :: "'kind"
    and has :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and time :: "'person \<Rightarrow> nat"
  assumes "has initial substantial"
    "\<not> has initial verdure"
    "has later verdure"
    "time initial < time later"
  shows "((\<exists> f. has initial f) \<and> substantial \<noteq> verdure) \<and> (time initial < time later \<and> has later verdure)"
  proof -
  note h = lack_of_a_differentiated_form_need_not_leave_matter_without_any_form[where matter=initial and mixture=substantial and arrangement=verdure and hasForm=has, OF assms(1,2)]
  show ?thesis using h assms(3,4) by blast
qed

lemma material_priority_and_priority_in_mosess_account_can_hold_together_without_an_interval_before_the_formed_thing:
  fixes material formed :: "'kind"
    and fromMaterial :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and made told :: "'kind \<Rightarrow> nat"
  assumes "fromMaterial formed material"
    "\<not> fromMaterial material formed"
    "made material = made formed"
    "told material < told formed"
  shows "(material \<noteq> formed \<and> made material = made formed) \<and> told material < told formed \<and> \<not> (\<forall> x y. fromMaterial y x \<longrightarrow> made x < made y)"
  using the_order_of_mosess_account_can_follow_material_origin_even_when_material_and_form_are_concreated[where material=material and formed=formed and fromMaterial=fromMaterial and made=made and told=told, OF assms] by blast

lemma lacking_light_exposure_or_vegetation_specifies_three_different_features_without_removing_every_feature_of_heaven_and_earth:
  fixes sky earth :: "'kind"
    and lit exposed green covered :: "'kind \<Rightarrow> bool"
  assumes "\<not> lit sky"
    "covered earth"
    "\<forall> x. covered x \<longrightarrow> \<not> exposed x"
    "\<not> green earth"
  shows "(\<not> lit sky \<and> \<not> exposed earth \<and> \<not> green earth) \<and> (covered earth \<and> \<not> (\<forall> x. covered x \<longrightarrow> exposed x))"
  using assms by blast

lemma the_images_of_earth_under_forms_and_water_receiving_shapes_need_not_identify_prime_matter_with_either_element:
  fixes earth water :: "'kind"
    and familiar signifies reason :: "'kind \<Rightarrow> 'kind"
  assumes "familiar earth \<noteq> familiar water"
    "signifies earth = signifies water"
    "reason earth \<noteq> reason water"
  shows "(signifies earth = signifies water \<and> reason earth \<noteq> reason water) \<and> \<not> (\<forall> x. familiar x = signifies x)"
  using assms by metis

lemma the_earlier_capacity_required_by_natural_change_cannot_be_a_requisite_of_every_production_if_god_creates_without_a_subject:
  fixes natural creation :: "'kind"
    and change total :: "'kind \<Rightarrow> bool"
    and priorCapacity :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "change natural"
    "\<forall> w. change w \<longrightarrow> (\<exists> x. priorCapacity w x)"
    "total creation"
    "\<forall> w x. total w \<longrightarrow> \<not> priorCapacity w x"
  shows "(\<exists> x. priorCapacity natural x) \<and> \<not> (\<exists> x. priorCapacity creation x) \<and> natural \<noteq> creation"
  using assms by blast

lemma the_sacramental_accident_can_lack_actual_inherence_while_matter_wholly_without_form_lacks_any_ground_of_actuality:
  fixes accident matter :: "'kind"
    and apt inheres selfSubsists substance existsActually formed :: "'kind \<Rightarrow> bool"
  assumes "apt accident"
    "\<not> inheres accident"
    "\<forall> x. apt x \<longrightarrow> \<not> selfSubsists x"
    "\<forall> x. substance x \<longrightarrow> selfSubsists x"
    "\<forall> x. existsActually x \<longrightarrow> formed x"
    "\<not> formed matter"
  shows "(apt accident \<and> \<not> inheres accident \<and> \<not> substance accident) \<and> \<not> existsActually matter"
  proof -
  note h = preserving_an_accidents_aptitude_for_inherence_need_not_preserve_actual_inherence_or_make_it_a_substance[where quality=accident and aptToInhere=apt and actuallyInheres=inheres and selfSubsistingByNature=selfSubsists and isSubstance=substance, OF assms(1,2,3,4)]
  show ?thesis using h assms(5,6) by blast
qed

lemma ordering_a_work_through_an_imperfect_stage_can_manifest_its_makers_intention_without_implying_an_inability_to_complete_it:
  fixes maker :: "'person"
    and intermediate :: "'kind"
    and unfinished :: "'kind \<Rightarrow> bool"
    and orders capable :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "unfinished intermediate"
    "orders maker intermediate"
    "capable maker intermediate"
  shows "(unfinished intermediate \<and> orders maker intermediate \<and> capable maker intermediate) \<and> \<not> (\<forall> a w. orders a w \<longrightarrow> unfinished w \<longrightarrow> \<not> capable a w)"
  using assms by blast

lemma the_water_over_the_earth_and_the_dark_region_above_the_water_already_supply_order_before_the_later_work_of_distinction:
  fixes earth water air :: "'kind"
    and level :: "'kind \<Rightarrow> nat"
  assumes "level earth < level water"
    "level water < level air"
  shows "(level earth < level air \<and> earth \<noteq> water \<and> water \<noteq> air) \<and> \<not> (\<forall> x y. level x = level y)"
  using assms by (metis less_irrefl less_trans)

lemma augustines_report_about_plato_and_maimonidess_dark_fire_place_the_same_element_under_different_words_in_genesis:
  fixes spirit heaven darkness air fire holySpirit :: "'kind"
    and platonist guide aquinas :: "'kind \<Rightarrow> 'kind"
  assumes "platonist spirit = air \<and> guide spirit = air"
    "platonist heaven = fire \<and> guide darkness = fire"
    "heaven \<noteq> darkness"
    "aquinas spirit = holySpirit"
    "holySpirit \<noteq> air"
  shows "(platonist spirit = guide spirit \<and> platonist heaven = guide darkness \<and> heaven \<noteq> darkness) \<and> aquinas spirit \<noteq> guide spirit"
  using assms by auto

end
