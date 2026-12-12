theory Signs_Of_Sanctification_And_The_Order_Of_Their_Objects
  imports Lombard_Eucharistic_Signs_And_Participation_Arguments Lombard_Institution_And_Prefiguration_Arguments Aquinas_TertiaSacramentalSigns The_Scope_Times_And_Recipients_Of_Judgment
begin

lemma an_analogy_between_naming_medicine_and_naming_a_sacrament_would_yield_causality_only_if_the_names_had_the_same_relation_to_their_end:
  fixes medicine rite :: "'n"
    and efficient :: "'n \<Rightarrow> bool"
  assumes "efficient medicine"
    "efficient medicine \<longrightarrow> efficient rite"
  shows "efficient rite"
  using assms by blast

lemma a_name_taken_from_holiness_as_end_does_not_require_each_thing_named_to_be_an_efficient_cause:
  fixes sign :: "'e"
    and orderedToHoly producesHoly :: "'e \<Rightarrow> bool"
  assumes "orderedToHoly sign"
    "\<not> producesHoly sign"
  shows "\<not> (\<forall> x. orderedToHoly x \<longrightarrow> producesHoly x)"
  using assms by blast

lemma a_hidden_reality_itself_would_fail_the_sensible_sign_criterion_if_it_were_presented_as_the_sign:
  fixes secret :: "'e"
    and offersAppearance sensibleSign :: "'e \<Rightarrow> bool"
  assumes "\<not> offersAppearance secret"
    "\<forall> e. sensibleSign e \<longrightarrow> offersAppearance e"
  shows "\<not> sensibleSign secret"
  using assms by blast

lemma the_holy_secret_and_the_sign_directing_us_to_it_need_not_be_signs_in_the_same_sense:
  fixes rite secret :: "'e"
    and signifies :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and sacred :: "'e \<Rightarrow> bool"
  assumes "signifies rite secret"
    "sacred secret"
    "\<not> (\<exists> x. signifies secret x)"
  shows "(\<exists> x. signifies rite x \<and> sacred x) \<and> rite \<noteq> secret"
proof -
  have prior: "(\<exists>x. signifies rite x \<and> sacred x) \<and> (sacred secret \<and> \<not> (\<exists>x. signifies secret x \<and> sacred x)) \<and> rite \<noteq> secret" by (rule a_sacramental_sign_can_name_a_sacred_reality_without_making_every_sacred_reality_a_sign_in_that_use[where rite=rite and mystery=secret and signifies=signifies and sacred=sacred, OF assms(1-3)])
  from prior show ?thesis by blast
qed

lemma the_canonical_use_of_sacrament_for_an_oath_would_exclude_a_sign_definition_if_every_use_were_univocal:
  fixes oath :: "'e"
    and named sacramentalSign :: "'e \<Rightarrow> bool"
  assumes "named oath"
    "\<not> sacramentalSign oath"
  shows "\<not> (\<forall> e. named e \<longrightarrow> sacramentalSign e)"
  using assms by blast

lemma an_oath_can_invoke_the_same_sacred_referent_that_a_rite_signifies_under_a_different_relation:
  fixes oath rite holy :: "'e"
    and invokes signifies :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "invokes oath holy"
    "signifies rite holy"
    "oath \<noteq> rite"
  shows "\<exists> h. invokes oath h \<and> signifies rite h \<and> oath \<noteq> rite"
  using assms by blast

lemma augustines_visible_sacrifice_is_an_instance_of_a_sacred_sign_of_the_invisible_sacrifice:
  fixes outward inward :: "'e"
    and visible invisible :: "'e \<Rightarrow> bool"
    and signifies :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "visible outward"
    "invisible inward"
    "signifies outward inward"
  shows "\<exists> s t. visible s \<and> invisible t \<and> signifies s t"
  using assms by blast

lemma the_sensible_creature_signifying_divine_wisdom_provides_a_counterexample_to_the_unrestricted_definition:
  fixes creature :: "'e"
    and signifiesHoly sacrament :: "'e \<Rightarrow> bool"
  assumes "signifiesHoly creature"
    "\<not> sacrament creature"
  shows "\<not> (\<forall> e. signifiesHoly e \<longrightarrow> sacrament e)"
  using assms by blast

lemma signifying_what_is_sacred_in_itself_and_signifying_it_as_sanctifying_us_have_different_extensions:
  fixes creature :: "'e"
    and signifiesHoly signifiesAsSanctifying :: "'e \<Rightarrow> bool"
  assumes "signifiesHoly creature"
    "\<not> signifiesAsSanctifying creature"
  shows "(\<exists> e. signifiesHoly e \<and> \<not> signifiesAsSanctifying e) \<and> \<not> (\<forall> e. signifiesHoly e \<longrightarrow> signifiesAsSanctifying e)"
  using assms by blast

lemma the_typology_of_the_older_law_does_not_make_every_prefiguring_deed_a_sacrament:
  fixes deed :: "'e"
    and prefigures sacrament :: "'e \<Rightarrow> bool"
  assumes "prefigures deed"
    "\<not> sacrament deed"
  shows "\<not> (\<forall> e. prefigures e \<longrightarrow> sacrament e)"
  using assms by blast

lemma the_paschal_lamb_qualifies_under_the_aspect_of_the_offering_through_which_humans_are_sanctified:
  fixes lamb :: "'r"
    and passion :: "'e"
    and signifies :: "'r \<Rightarrow> 'e \<Rightarrow> bool"
    and sanctifies holy :: "'e \<Rightarrow> bool"
  assumes "signifies lamb passion"
    "sanctifies passion"
    "\<forall> e. sanctifies e \<longrightarrow> holy e"
  shows "\<exists> e. signifies lamb e \<and> holy e \<and> sanctifies e"
  by (rule the_object_of_a_sacramental_sign_is_holy_as_sanctifying[where rite=lamb and effect=passion and signifies=signifies and sanctifies=sanctifies and holy=holy, OF assms(1-3)])

lemma a_sign_used_in_a_christian_rite_can_fall_outside_the_technical_class_of_sacraments:
  fixes sprinkling :: "'r"
    and sacredSign enumerated :: "'r \<Rightarrow> bool"
  assumes "sacredSign sprinkling"
    "\<not> enumerated sprinkling"
  shows "\<not> (\<forall> r. sacredSign r \<longrightarrow> enumerated r)"
  using assms by blast

lemma a_preparation_for_holiness_can_be_signified_without_the_completion_of_holiness_being_signified:
  fixes preparatory :: "'r"
    and indicatesDisposition indicatesCompletion sacrament :: "'r \<Rightarrow> bool"
  assumes "indicatesDisposition preparatory"
    "\<not> indicatesCompletion preparatory"
    "\<forall> r. sacrament r \<longrightarrow> indicatesCompletion r"
  shows "indicatesDisposition preparatory \<and> \<not> sacrament preparatory"
  using assms by blast

lemma convertibility_yields_the_broad_classification_only_if_the_definition_is_given_without_a_restriction_of_respect:
  fixes signOfHoly sacrament :: "'r \<Rightarrow> bool"
  assumes "\<forall> r. sacrament r \<longleftrightarrow> signOfHoly r"
  shows "\<forall> r. signOfHoly r \<longrightarrow> sacrament r"
  using assms by blast

lemma a_prohibition_of_ambiguity_would_require_a_single_referent_if_every_plural_signification_were_ambiguous:
  fixes rite :: "'r"
    and hasMany ambiguous :: "'r \<Rightarrow> bool"
  assumes "\<not> ambiguous rite"
    "\<forall> r. hasMany r \<longrightarrow> ambiguous r"
  shows "\<not> hasMany rite"
  using assms by blast

lemma one_ordered_composition_can_include_two_distinct_signified_components_without_two_unrelated_meanings:
  fixes cause effect :: "'e"
    and orderTerm :: "'w"
    and denotes :: "'e \<Rightarrow> bool"
    and orderOf :: "'e \<Rightarrow> 'w"
  assumes "denotes cause"
    "denotes effect"
    "cause \<noteq> effect"
    "orderOf cause = orderTerm"
    "orderOf effect = orderTerm"
  shows "(\<exists> a b. a \<noteq> b \<and> denotes a \<and> denotes b) \<and> orderOf cause = orderOf effect"
  using assms by metis

lemma a_unique_sanctifying_cause_would_entail_a_unique_signified_object_if_all_its_objects_were_causes_in_that_sense:
  fixes passion :: "'referent"
    and denoted causal :: "'referent \<Rightarrow> bool"
  assumes "\<forall> referent. denoted referent \<longrightarrow> causal referent"
    "\<forall> referent. causal referent \<longrightarrow> referent = passion"
  shows "\<forall> referent. denoted referent \<longrightarrow> referent = passion"
  using assms by blast

lemma signifying_the_passion_under_its_sanctifying_description_also_indicates_its_effect:
  fixes passion grace :: "'referent"
    and signifies :: "'referent \<Rightarrow> bool"
    and causes :: "'referent \<Rightarrow> 'referent \<Rightarrow> bool"
  assumes "signifies passion"
    "causes passion grace"
    "\<forall> c e. signifies c \<longrightarrow> causes c e \<longrightarrow> signifies e"
    "passion \<noteq> grace"
  shows "\<exists> c e. c \<noteq> e \<and> signifies c \<and> signifies e"
  using assms by blast

lemma the_final_end_would_be_the_only_object_if_perfection_always_referred_only_to_the_last_end:
  fixes life :: "'referent"
    and signifies finalEnd :: "'referent \<Rightarrow> bool"
  assumes "\<forall> x. signifies x \<longrightarrow> finalEnd x"
    "\<forall> x. finalEnd x \<longrightarrow> x = life"
  shows "\<forall> x. signifies x \<longrightarrow> x = life"
  using assms by blast

lemma present_formal_perfection_and_future_final_perfection_can_both_be_objects_of_one_sign:
  fixes grace glory :: "'referent"
    and signifies :: "'referent \<Rightarrow> bool"
  assumes "signifies grace"
    "signifies glory"
    "grace \<noteq> glory"
  shows "(signifies grace \<and> signifies glory) \<and> \<not> (\<forall> x. signifies x \<longrightarrow> x = glory)"
  using assms by blast

lemma the_altar_signifies_both_the_personal_body_and_the_ecclesial_body_as_two_distinguishable_referents:
  fixes body unity :: "'e"
    and signifies contains :: "'e \<Rightarrow> bool"
  assumes "signifies body"
    "contains body"
    "signifies unity"
    "\<not> contains unity"
  shows "\<exists> a b. a \<noteq> b \<and> signifies a \<and> signifies b"
proof -
  have pair: "(signifies body \<and> contains body) \<and> (signifies unity \<and> \<not> contains unity) \<and> body \<noteq> unity" by (rule the_body_received_and_the_unity_signified_are_distinguished_by_sacramental_containment[where body=body and unity=unity and signifies=signifies and contains=contains, OF assms(1-4)])
  from pair show ?thesis by blast
qed

lemma intellectual_knowledge_as_an_effect_of_demonstration_supplies_an_intelligible_sign_in_the_broader_sense:
  fixes knowledge demonstration :: "'e"
    and effectOf signOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and sensible :: "'e \<Rightarrow> bool"
  assumes "effectOf knowledge demonstration"
    "\<forall> a b. effectOf a b \<longrightarrow> signOf a b"
    "\<not> sensible knowledge"
  shows "signOf knowledge demonstration \<and> \<not> sensible knowledge"
  using assms by blast

lemma a_derived_intelligible_sign_can_point_to_its_cause_after_being_made_known_by_a_sensible_sign:
  fixes visible effect cause :: "'e"
    and makesKnown :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and mediated :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "makesKnown visible effect"
    "makesKnown effect cause"
    "\<forall> a b c. makesKnown a b \<longrightarrow> makesKnown b c \<longrightarrow> mediated a c"
  shows "(\<exists> b. makesKnown visible b \<and> makesKnown b cause) \<and> mediated visible cause"
  using assms by blast

lemma worship_in_spirit_would_exclude_bodily_things_if_all_objects_of_use_in_worship_had_to_be_spirit_in_themselves:
  fixes water :: "'e"
    and spiritual usedInWorship :: "'e \<Rightarrow> bool"
  assumes "\<not> spiritual water"
    "\<forall> e. usedInWorship e \<longrightarrow> spiritual e"
  shows "\<not> usedInWorship water"
  using assms by blast

lemma a_sensible_element_can_be_ordered_to_worship_through_what_it_signifies:
  fixes water good :: "'e"
    and signifies :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and spiritual servesWorship :: "'e \<Rightarrow> bool"
  assumes "signifies water good"
    "spiritual good"
    "\<forall> s referent. signifies s referent \<longrightarrow> spiritual referent \<longrightarrow> servesWorship s"
    "\<not> spiritual water"
  shows "servesWorship water \<and> water \<noteq> good"
  using assms by metis

lemma a_low_ranked_sensible_good_would_be_dispensable_in_every_role_if_its_natural_value_exhausted_its_ritual_role:
  fixes element :: "'e"
    and lesser neededInRite :: "'e \<Rightarrow> bool"
  assumes "lesser element"
    "\<forall> e. lesser e \<longrightarrow> \<not> neededInRite e"
  shows "\<not> neededInRite element"
  using assms by blast

lemma the_natural_value_of_a_sensible_thing_does_not_fix_the_value_of_the_spiritual_good_for_which_it_stands:
  fixes element grace :: "'e"
    and signifies :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and higher :: "'e \<Rightarrow> bool"
  assumes "signifies element grace"
    "higher grace"
    "\<not> higher element"
  shows "(\<exists> s referent. signifies s referent \<and> higher referent \<and> \<not> higher s) \<and> element \<noteq> grace"
  using assms by metis

lemma the_element_in_augustines_account_of_baptism_is_a_sensible_element_of_the_sign:
  fixes baptism :: "'r"
    and water :: "'e"
    and sensible :: "'e \<Rightarrow> bool"
    and uses :: "'r \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "uses baptism water"
    "sensible water"
  shows "\<exists> e. uses baptism e \<and> sensible e"
  using assms by blast

end
