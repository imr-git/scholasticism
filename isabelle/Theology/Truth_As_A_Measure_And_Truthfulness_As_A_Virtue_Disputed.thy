theory Truth_As_A_Measure_And_Truthfulness_As_A_Virtue_Disputed
  imports Personal_Fault_Communal_Consequences_And_The_Limits_Of_Judgment_Disputed Truth_And_Manifestation Aquinas_Truth
begin

lemma the_priority_of_truth_as_faiths_object_excludes_it_from_being_the_habit_only_under_that_same_description:
  fixes priorTo distinctFrom :: "'x \<Rightarrow> 'x \<Rightarrow> bool"
    and truth faith :: "'x"
  assumes "priorTo truth faith"
    "\<forall> a b. priorTo a b \<longrightarrow> distinctFrom a b"
  shows "distinctFrom truth faith"
  using assms by blast

lemma the_criticism_of_self_praise_shows_that_true_content_alone_is_insufficient_for_a_virtuous_utterance:
  fixes trueContent virtuousAct :: "'a \<Rightarrow> bool"
    and selfPraise :: "'a"
  assumes "trueContent selfPraise"
    "\<not> virtuousAct selfPraise"
  shows "\<not> (\<forall> a. trueContent a \<longrightarrow> virtuousAct a)"
  using assms by blast

lemma the_third_objection_eliminates_each_available_class_only_if_its_denial_of_a_moral_mean_holds:
  fixes virtue theological intellectual moral :: "'v \<Rightarrow> bool"
    and truthfulness :: "'v"
  assumes "\<forall> v. virtue v \<longrightarrow> theological v \<or> intellectual v \<or> moral v"
    "\<not> theological truthfulness"
    "\<not> intellectual truthfulness"
    "\<not> moral truthfulness"
  shows "\<not> virtue truthfulness"
  using assms by blast

lemma aristotles_listing_in_the_ethics_provides_a_textual_basis_for_the_virtue_classification:
  fixes listedAmongVirtues classedAsVirtue :: "'v \<Rightarrow> bool"
    and truthfulness :: "'v"
  assumes "listedAmongVirtues truthfulness"
    "\<forall> v. listedAmongVirtues v \<longrightarrow> classedAsVirtue v"
  shows "classedAsVirtue truthfulness"
  using assms by blast

lemma the_first_part_supplies_a_case_of_truth_as_conformity_of_a_work_to_its_measure:
  fixes work :: "'e"
    and maker spectator :: "'f"
    and originates conforms trueRelative :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "originates work maker"
    "\<forall> x i. originates x i \<longrightarrow> conforms x i \<longrightarrow> trueRelative x i"
    "conforms work maker"
    "\<not> originates work spectator"
  shows "trueRelative work maker \<and> \<not> originates work spectator"
  by (rule truth_of_a_work_through_its_principal_intellect[where conforms=conforms]) (use assms in auto)+

lemma a_factually_accurate_self_report_can_lack_the_circumstances_required_for_a_good_act:
  fixes fittingObject entirelyGood :: "'a \<Rightarrow> bool"
    and required observed :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and speech :: "'a"
    and occasion :: "'c"
  assumes "fittingObject speech"
    "required speech occasion"
    "\<not> observed speech occasion"
    "\<forall> x c. entirelyGood x \<longrightarrow> required x c \<longrightarrow> observed x c"
  shows "fittingObject speech \<and> \<not> entirelyGood speech"
  by (rule circumstance_can_spoil_an_objectively_fitting_act[where required=required and observed=observed and missing=occasion]) (use assms in auto)+

lemma truthful_self_description_has_a_mean_of_quantity_and_a_distinct_mean_of_occasion:
  fixes amountAccurate fittingOccasion completeVirtuousAct :: "'a \<Rightarrow> bool"
    and untimely :: "'a"
  assumes "amountAccurate untimely"
    "\<not> fittingOccasion untimely"
    "\<forall> a. completeVirtuousAct a \<longrightarrow> fittingOccasion a"
  shows "amountAccurate untimely \<and> \<not> completeVirtuousAct untimely"
  using assms by blast

lemma the_objection_takes_convertibility_in_subject_as_identity_of_every_formal_description:
  fixes trueOf goodOf :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. trueOf t \<longleftrightarrow> goodOf t"
  shows "(\<forall> t. trueOf t \<longrightarrow> goodOf t) \<and> (\<forall> t. goodOf t \<longrightarrow> trueOf t)"
  using assms by blast

lemma an_act_of_courage_can_manifest_a_habit_without_disclosure_being_its_intended_good:
  fixes manifestsHabit aimsAtDisclosure :: "'a \<Rightarrow> bool"
    and braveAct :: "'a"
  assumes "manifestsHabit braveAct"
    "\<not> aimsAtDisclosure braveAct"
  shows "\<not> (\<forall> a. manifestsHabit a \<longrightarrow> aimsAtDisclosure a)"
  using assms by blast

lemma the_appeal_to_isaiahs_walking_in_truth_would_extend_the_language_of_right_living_to_every_act_of_virtue:
  fixes virtuousAct uprightLiving truthOfLife :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. virtuousAct a \<longrightarrow> uprightLiving a"
    "\<forall> a. uprightLiving a \<longrightarrow> truthOfLife a"
  shows "\<forall> a. virtuousAct a \<longrightarrow> truthOfLife a"
  using assms by blast

lemma a_shared_opposition_to_pretence_identifies_simplicity_with_truthfulness_only_if_every_other_feature_matches:
  fixes opposedTo :: "'v \<Rightarrow> 'f \<Rightarrow> bool"
    and truthfulness simplicity :: "'v"
    and pretense :: "'f"
  assumes "opposedTo truthfulness pretense"
    "opposedTo simplicity pretense"
    "\<forall> v w f. opposedTo v f \<longrightarrow> opposedTo w f \<longrightarrow> v = w"
  shows "truthfulness = simplicity"
  using assms by blast

lemma the_enumeration_in_ethics_two_treats_truthfulness_as_a_distinct_entry:
  fixes separatelyEnumerated classedAsSpecial :: "'v \<Rightarrow> bool"
    and truthfulness :: "'v"
  assumes "separatelyEnumerated truthfulness"
    "\<forall> v. separatelyEnumerated v \<longrightarrow> classedAsSpecial v"
  shows "classedAsSpecial truthfulness"
  using assms by blast

lemma the_first_parts_results_on_being_truth_and_goodness_yield_their_convertibility_in_subject:
  fixes being knowable trueOfThing actual perfect appetible good :: "'e \<Rightarrow> bool"
  assumes "\<forall> x. being x \<longleftrightarrow> knowable x"
    "\<forall> x. trueOfThing x \<longleftrightarrow> knowable x"
    "\<forall> x. being x \<longleftrightarrow> actual x"
    "\<forall> x. actual x \<longleftrightarrow> perfect x"
    "\<forall> x. perfect x \<longleftrightarrow> appetible x"
    "\<forall> x. appetible x \<longleftrightarrow> good x"
  shows "\<forall> x. trueOfThing x \<longleftrightarrow> good x"

proof -
  have truth: "\<forall>x. being x \<longleftrightarrow> trueOfThing x"
    by (rule truth_and_being_are_convertible[where knowable=knowable]) (use assms in auto)+
  have goodness: "\<forall>x. being x \<longleftrightarrow> good x"
    by (rule convertibility_of_good_and_being[where actual=actual and perfect=perfect and appetible=appetible]) (use assms in auto)+
  from truth goodness show ?thesis by blast
qed

lemma signifying_courage_in_action_can_be_a_consequence_distinct_from_what_is_intended_for_its_own_sake:
  fixes primaryEnd :: "'a \<Rightarrow> 'g"
    and manifests :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and bravery disclosure :: "'g"
    and act :: "'a"
  assumes "primaryEnd act = bravery"
    "manifests act disclosure"
    "bravery \<noteq> disclosure"
  shows "manifests act disclosure \<and> primaryEnd act \<noteq> disclosure"
  using assms by blast

lemma the_truth_of_a_life_concerns_conformity_to_its_rule_while_truthfulness_intends_a_sign_to_another:
  fixes conformsToDivineLaw intendsManifestation :: "'a \<Rightarrow> bool"
    and righteousAct :: "'a"
  assumes "conformsToDivineLaw righteousAct"
    "\<not> intendsManifestation righteousAct"
  shows "\<not> (\<forall> a. conformsToDivineLaw a \<longrightarrow> intendsManifestation a)"
  using assms by blast

lemma simplicity_excludes_a_mismatch_between_the_intended_and_professed_end:
  fixes professes intends :: "'a \<Rightarrow> 'g"
    and duplicity :: "'a \<Rightarrow> bool"
    and candid :: "'a"
  assumes "professes candid = intends candid"
    "\<forall> a. duplicity a \<longrightarrow> professes a \<noteq> intends a"
  shows "\<not> duplicity candid"
  using assms by blast

end
