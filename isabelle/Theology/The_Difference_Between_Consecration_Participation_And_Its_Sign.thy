theory The_Difference_Between_Consecration_Participation_And_Its_Sign
  imports The_Fruit_Of_The_Vine_And_The_Sign_Of_The_Joined_People
begin

lemma the_cyprianic_analogy_moves_from_bread_to_wine_only_if_each_mixture_has_the_same_constitutive_status:
  fixes bread wine :: "'m"
    and constitutive :: "'m \<Rightarrow> bool"
  assumes "constitutive bread"
    "constitutive bread \<longrightarrow> constitutive wine"
  shows "constitutive wine"
  using assms by blast

lemma an_obligatory_mixture_can_be_omitted_in_a_valid_case_although_it_remains_obligatory:
  fixes omission :: "'c"
    and valid mixed required :: "'c \<Rightarrow> bool"
  assumes "valid omission"
    "\<not> mixed omission"
    "required omission"
  shows "required omission \<and> \<not> (\<forall> c. valid c \<longrightarrow> mixed c)"
  by (rule the_duty_to_mix_water_with_wine_is_distinct_from_nullity_after_an_ignorant_omission[where omission=omission and valid=valid and mixed=mixed and required=required, OF assms(1-3)])

lemma two_things_witnessed_in_the_passion_have_equal_necessity_only_if_their_ritual_signs_inherit_the_same_status:
  fixes blood water :: "'m"
    and witnessed necessary :: "'m \<Rightarrow> bool"
  assumes "witnessed blood \<and> witnessed water"
    "necessary blood"
    "\<forall> x y. witnessed x \<longrightarrow> witnessed y \<longrightarrow> necessary x \<longrightarrow> necessary y"
  shows "necessary water"
  using assms by blast

lemma the_memorial_may_distinguish_the_suffering_represented_and_the_cleansing_effect_signified_by_the_water:
  fixes blood water :: "'m"
    and cameFromSide signifiesCleansing requiredOnItsOwn :: "'m \<Rightarrow> bool"
  assumes "cameFromSide blood \<and> cameFromSide water"
    "requiredOnItsOwn blood"
    "signifiesCleansing water \<and> \<not> requiredOnItsOwn water"
  shows "cameFromSide water \<and> signifiesCleansing water \<and> \<not> (\<forall> m. cameFromSide m \<longrightarrow> requiredOnItsOwn m) \<and> blood \<noteq> water"
  using assms by metis

lemma an_established_preference_for_real_water_would_imply_necessity_only_if_custom_tracked_validity_alone:
  fixes rose :: "'w"
    and customAllows couldBePresent :: "'w \<Rightarrow> bool"
  assumes "\<not> customAllows rose"
    "\<forall> w. couldBePresent w \<longrightarrow> customAllows w"
  shows "\<not> couldBePresent rose"
  using assms by blast

lemma the_constraint_on_the_material_of_bread_differs_from_the_fittingness_of_the_water_added_to_the_chalice:
  fixes cup loaf :: "'r"
    and rosePresent canBeValid conforms :: "'r \<Rightarrow> bool"
  assumes "rosePresent cup \<and> canBeValid cup \<and> \<not> conforms cup"
    "rosePresent loaf"
    "\<forall> r. r = loaf \<longrightarrow> rosePresent r \<longrightarrow> \<not> canBeValid r"
  shows "(canBeValid cup \<and> \<not> conforms cup) \<and> \<not> canBeValid loaf \<and> \<not> (\<forall> r. rosePresent r \<longrightarrow> \<not> canBeValid r)"
  using assms by blast

lemma the_scholastic_application_of_cyprians_pardon_to_omitted_water_does_not_allow_a_cup_without_wine:
  fixes omission waterOnly :: "'c"
    and valid mixed required hasWine :: "'c \<Rightarrow> bool"
  assumes "valid omission"
    "\<not> mixed omission"
    "required omission"
    "\<forall> c. valid c \<longrightarrow> hasWine c"
    "\<not> hasWine waterOnly"
  shows "(required omission \<and> \<not> (\<forall> c. valid c \<longrightarrow> mixed c)) \<and> \<not> valid waterOnly"
  by (rule the_reported_exception_for_an_ignorant_omission_of_water_does_not_make_water_alone_sufficient[where accidentalWineOnly=omission and waterOnly=waterOnly and valid=valid and mixed=mixed and required=required and containsWine=hasWine, OF assms(1-5)])

lemma the_sign_of_subsequent_participation_has_a_different_scope_from_a_condition_of_completion_in_consecration:
  fixes reserve :: "'m"
    and consecrated used complete :: "'m \<Rightarrow> bool"
    and signOfUseNecessary :: "bool"
  assumes "consecrated reserve"
    "\<not> used reserve"
    "\<forall> m. consecrated m \<longrightarrow> complete m"
    "signOfUseNecessary \<longrightarrow> (\<forall> m. complete m \<longrightarrow> used m)"
  shows "(complete reserve \<and> \<not> used reserve) \<and> \<not> signOfUseNecessary"
proof -
  have prior: "(complete reserve \<and> \<not> used reserve) \<and> \<not> (\<forall>m. complete m \<longrightarrow> used m)"
    by (rule unapplied_eucharistic_matter_can_fall_under_a_consecration_although_unused_water_is_outside_the_baptismal_washing[where reserve=reserve and consecrated=consecrated and used=used and completed=complete, OF assms(1-3)])
  from prior assms(4) show ?thesis by blast
qed

lemma the_visibility_of_water_in_john_would_require_visibility_in_the_final_mixture_only_under_a_temporal_sign_rule:
  fixes cup :: "'c"
    and dulySignifies visibleAfter ample :: "'c \<Rightarrow> bool"
  assumes "dulySignifies cup"
    "\<forall> c. dulySignifies c \<longrightarrow> visibleAfter c"
    "\<forall> c. visibleAfter c \<longrightarrow> ample c"
  shows "ample cup"
  using assms by blast

lemma water_perceptible_when_added_can_fulfill_a_sign_without_being_separately_perceptible_afterward:
  fixes cup :: "'c"
    and seenWhenAdded identifiableAfter signifies :: "'c \<Rightarrow> bool"
  assumes "seenWhenAdded cup"
    "\<not> identifiableAfter cup"
    "\<forall> c. seenWhenAdded c \<longrightarrow> signifies c"
  shows "signifies cup \<and> \<not> (\<forall> c. signifies c \<longrightarrow> identifiableAfter c)"
  using assms by blast

lemma treating_a_thing_no_longer_separately_present_as_never_added_makes_its_addition_pointless:
  fixes cup :: "'c"
    and staysSeparate everAdded proper :: "'c \<Rightarrow> bool"
  assumes "\<not> staysSeparate cup"
    "\<forall> c. everAdded c \<longrightarrow> staysSeparate c"
    "\<forall> c. proper c \<longrightarrow> everAdded c"
  shows "\<not> proper cup"
  using assms by blast

lemma an_addition_followed_by_incorporation_signifies_something_an_omission_cannot_show:
  fixes mixed omitted :: "'c"
    and added incorporated signifiesUnion :: "'c \<Rightarrow> bool"
  assumes "added mixed \<and> incorporated mixed"
    "\<not> added omitted"
    "\<forall> c. signifiesUnion c \<longleftrightarrow> added c \<and> incorporated c"
  shows "signifiesUnion mixed \<and> \<not> signifiesUnion omitted"
  using assms by blast

lemma a_rule_of_sufficient_amount_alone_would_treat_a_prior_bulk_addition_as_an_addition_at_the_celebration:
  fixes barrel :: "'c"
    and hasSomeWater satisfiesSign :: "'c \<Rightarrow> bool"
  assumes "hasSomeWater barrel"
    "\<forall> c. hasSomeWater c \<longrightarrow> satisfiesSign c"
  shows "satisfiesSign barrel"
  using assms by blast

lemma the_same_material_presence_can_lack_the_sign_if_the_addition_did_not_occur_in_the_celebration:
  fixes barrel :: "'c"
    and hasSomeWater addedAtCelebration satisfiesSign :: "'c \<Rightarrow> bool"
  assumes "hasSomeWater barrel"
    "\<not> addedAtCelebration barrel"
    "\<forall> c. satisfiesSign c \<longrightarrow> addedAtCelebration c"
  shows "(hasSomeWater barrel \<and> \<not> satisfiesSign barrel) \<and> \<not> (\<forall> c. hasSomeWater c \<longrightarrow> satisfiesSign c)"
  using assms by blast

lemma the_decretal_rejects_predominant_water_as_contrary_to_the_received_order_of_the_two_ingredients:
  fixes caseGiven :: "'c"
    and waterGreater wineGreater conforms :: "'c \<Rightarrow> bool"
  assumes "waterGreater caseGiven"
    "\<forall> c. waterGreater c \<longrightarrow> \<not> wineGreater c"
    "\<forall> c. conforms c \<longrightarrow> wineGreater c"
  shows "\<not> conforms caseGiven"
  using assms by blast

lemma excluding_separately_remaining_water_and_a_separate_consecration_leaves_the_account_of_absorption_before_conversion:
  fixes remaining separateTerm absorption distinctConsecration christOnly :: "bool"
  assumes "remaining \<or> separateTerm \<or> absorption"
    "christOnly"
    "remaining \<longrightarrow> \<not> christOnly"
    "separateTerm \<longrightarrow> distinctConsecration"
    "\<not> distinctConsecration"
  shows "absorption \<and> \<not> remaining \<and> \<not> separateTerm"
  using assms by blast

end
