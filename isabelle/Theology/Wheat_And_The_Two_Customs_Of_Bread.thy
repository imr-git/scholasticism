theory Wheat_And_The_Two_Customs_Of_Bread
  imports Aquinas_TertiaConfirmationAndEucharist The_Ends_Of_The_Eucharistic_Matter_And_The_Question_Of_Quantity
begin

lemma hard_barley_at_the_feeding_favors_barley_only_with_a_rule_selecting_eucharistic_matter:
  fixes barley :: "'f"
    and usedAtFeeding harsh preferred :: "'f \<Rightarrow> bool"
  assumes "usedAtFeeding barley"
    "harsh barley"
    "\<forall> f. usedAtFeeding f \<longrightarrow> harsh f \<longrightarrow> preferred f"
  shows "preferred barley"
  using assms by blast

lemma both_readings_of_the_barley_husk_can_refer_to_an_earlier_dispensation:
  fixes selected law people :: "'m"
    and figuresEarlier identifiesNewMatter :: "'m \<Rightarrow> bool"
  assumes "selected = law \<or> selected = people"
    "figuresEarlier law"
    "figuresEarlier people"
    "\<forall> x. figuresEarlier x \<longrightarrow> \<not> identifiesNewMatter x"
  shows "figuresEarlier selected \<and> \<not> identifiesNewMatter selected"
  using assms by metis

lemma like_appearance_can_establish_the_same_grain_only_if_appearance_identifies_species:
  fixes grain wheat :: "'g"
    and shape :: "'g \<Rightarrow> 's"
    and species :: "'g \<Rightarrow> 'k"
  assumes "shape grain = shape wheat"
    "\<forall> x y. shape x = shape y \<longrightarrow> species x = species y"
  shows "species grain = species wheat"
  using assms by blast

lemma a_shared_outline_can_signify_kinship_without_identifying_the_kind_of_grain:
  fixes dog wolf :: "'o"
    and outline :: "'o \<Rightarrow> 's"
    and kind :: "'o \<Rightarrow> 'k"
  assumes "outline dog = outline wolf"
    "kind dog \<noteq> kind wolf"
  shows "\<not> (\<forall> x y. outline x = outline y \<longrightarrow> kind x = kind y)"
  using assms by blast

lemma treating_every_admixture_as_species_change_would_disqualify_each_ordinary_mixed_loaf:
  fixes common mixed retainsWheatKind :: "'f \<Rightarrow> bool"
  assumes "\<forall> x. common x \<longrightarrow> mixed x"
    "\<forall> x. mixed x \<longrightarrow> \<not> retainsWheatKind x"
  shows "\<forall> x. common x \<longrightarrow> \<not> retainsWheatKind x"
  using assms by blast

lemma minor_admixture_and_species_change_fall_on_different_sides_of_the_material_requirement:
  fixes slight extensive :: "'f"
    and wheatBread properMatter :: "'f \<Rightarrow> bool"
  assumes "wheatBread slight"
    "\<not> wheatBread extensive"
    "\<forall> f. wheatBread f \<longrightarrow> properMatter f"
    "\<forall> f. properMatter f \<longrightarrow> wheatBread f"
  shows "properMatter slight \<and> \<not> properMatter extensive"
proof
  show "properMatter slight" using assms(1,3) by blast
  show "\<not> properMatter extensive" by (rule a_loaf_of_another_grain_fails_the_specified_species_of_matter[where loaf=extensive and wheatBread=wheatBread and properMatter=properMatter, OF assms(2,4)])
qed

lemma a_report_about_corrupted_bread_conflicts_with_the_species_requirement_if_every_alteration_changes_kind:
  fixes loaf :: "'b"
    and altered breadKind validMatter :: "'b \<Rightarrow> bool"
  assumes "altered loaf"
    "\<forall> x. altered x \<longrightarrow> \<not> breadKind x"
    "validMatter loaf"
  shows "\<not> (\<forall> x. validMatter x \<longrightarrow> breadKind x)"
  using assms by blast

lemma the_kind_can_remain_in_changed_bread_even_when_the_use_of_it_is_irreverent:
  fixes altered destroyed :: "'f"
    and breadKind validMatter usedIrreverently :: "'f \<Rightarrow> bool"
  assumes "breadKind altered"
    "usedIrreverently altered"
    "\<not> breadKind destroyed"
    "\<forall> x. breadKind x \<longleftrightarrow> validMatter x"
  shows "(validMatter altered \<and> usedIrreverently altered) \<and> \<not> validMatter destroyed \<and> \<not> (\<forall> x. validMatter x \<longrightarrow> \<not> usedIrreverently x)"
  using assms by blast

lemma the_dying_grain_in_john_supplies_a_likeness_for_the_eucharistic_bread:
  fixes wheatGrain :: "'e"
    and christComparedTo breadFits :: "'e \<Rightarrow> bool"
  assumes "christComparedTo wheatGrain"
    "\<forall> x. christComparedTo x \<longrightarrow> breadFits x"
  shows "christComparedTo wheatGrain \<and> breadFits wheatGrain"
  using assms by blast

lemma a_supper_wholly_outside_the_period_of_unleavened_bread_would_escape_its_legal_requirement:
  fixes evening :: "'t"
    and withinObservance unleavenedRequired :: "'t \<Rightarrow> bool"
  assumes "\<not> withinObservance evening"
    "\<forall> t. unleavenedRequired t \<longrightarrow> withinObservance t"
  shows "\<not> unleavenedRequired evening"
  using assms by blast

lemma the_supper_can_precede_the_festive_day_and_belong_to_the_observance_during_which_leaven_is_removed:
  fixes meal :: "'t"
    and beforeDay observance evening :: "'t \<Rightarrow> bool"
  assumes "evening meal"
    "\<forall> t. evening t \<longrightarrow> beforeDay t"
    "\<forall> t. evening t \<longrightarrow> observance t"
  shows "(beforeDay meal \<and> observance meal) \<and> \<not> (\<forall> t. beforeDay t \<longrightarrow> \<not> observance t)"
  by (rule the_same_evening_can_precede_a_festive_day_by_one_reckoning_and_begin_its_observance_by_another[where meal=meal and beforeFestiveDay=beforeDay and partOfObservance=observance and isPrecedingEvening=evening, OF assms(1-3)])

lemma a_prohibition_of_an_earlier_ceremony_reaches_the_new_rite_only_if_material_resemblance_identifies_the_observance:
  fixes supper :: "'a"
    and usesUnleavened observesEarlier lawful :: "'a \<Rightarrow> bool"
  assumes "usesUnleavened supper"
    "\<forall> a. usesUnleavened a \<longrightarrow> observesEarlier a"
    "\<forall> a. observesEarlier a \<longrightarrow> \<not> lawful a"
  shows "\<not> lawful supper"
  using assms by blast

lemma prior_uses_of_both_forms_of_bread_prevent_material_similarity_from_selecting_one_church_for_the_charge:
  fixes latin greek :: "'a"
    and hasEarlierParallel intendsEarlierCeremony :: "'a \<Rightarrow> bool"
  assumes "hasEarlierParallel latin \<and> hasEarlierParallel greek"
    "\<not> intendsEarlierCeremony latin"
  shows "(hasEarlierParallel latin \<and> hasEarlierParallel greek) \<and> \<not> (\<forall> a. hasEarlierParallel a \<longrightarrow> intendsEarlierCeremony a)"
  using assms by blast

lemma the_image_of_charity_yields_a_preference_if_a_rite_of_charity_must_select_that_image:
  fixes leaven :: "'m"
    and signifiesFervor preferredForCharity :: "'m \<Rightarrow> bool"
  assumes "signifiesFervor leaven"
    "\<forall> m. signifiesFervor m \<longrightarrow> preferredForCharity m"
  shows "preferredForCharity leaven"
  using assms by blast

lemma leavens_effect_and_what_aquinas_calls_its_kind_furnish_different_significations:
  fixes effect kindGround :: "'g"
    and charity corruption :: "'s"
    and meaning :: "'g \<Rightarrow> 's"
  assumes "meaning effect = charity"
    "meaning kindGround = corruption"
    "charity \<noteq> corruption"
  shows "effect \<noteq> kindGround"
  using assms by metis

lemma the_water_temperature_analogy_requires_that_the_two_accidents_have_the_same_relevance:
  fixes warmth leaven :: "'a"
    and requiresDistinction :: "'a \<Rightarrow> bool"
  assumes "\<not> requiresDistinction warmth"
    "requiresDistinction leaven \<longrightarrow> requiresDistinction warmth"
  shows "\<not> requiresDistinction leaven"
  using assms by blast

lemma further_corruption_can_destroy_the_matter_although_a_sound_leavened_loaf_is_bread:
  fixes sound destroyed :: "'f"
    and breadKind validMatter :: "'f \<Rightarrow> bool"
  assumes "breadKind sound"
    "\<not> breadKind destroyed"
    "\<forall> f. breadKind f \<longleftrightarrow> validMatter f"
  shows "validMatter sound \<and> \<not> validMatter destroyed"
  using assms by blast

lemma discipline_in_the_decretal_is_consistent_with_the_possibility_of_eastern_celebration:
  fixes cited eastern :: "'c"
    and usesLeaven sanctioned possible :: "'c \<Rightarrow> bool"
  assumes "usesLeaven cited \<and> sanctioned cited"
    "usesLeaven eastern \<and> possible eastern"
  shows "(usesLeaven cited \<and> sanctioned cited) \<and> \<not> (\<forall> c. usesLeaven c \<longrightarrow> \<not> possible c)"
  using assms by blast

lemma the_two_churches_can_require_different_customs_while_each_bread_remains_possible_matter:
  fixes risen flat :: "'b"
    and wheatBread possible latinUses greekUses :: "'b \<Rightarrow> bool"
  assumes "wheatBread risen"
    "wheatBread flat"
    "\<forall> b. wheatBread b \<longrightarrow> possible b"
    "latinUses flat \<and> \<not> latinUses risen"
    "greekUses risen \<and> \<not> greekUses flat"
  shows "(possible risen \<and> possible flat) \<and> \<not> (\<forall> b. possible b \<longrightarrow> latinUses b) \<and> \<not> (\<forall> b. possible b \<longrightarrow> greekUses b)"
proof -
  have both: "possible risen \<and> possible flat"
    by (rule leavening_custom_and_the_kind_of_bread_are_distinct_conditions[where leavened=risen and unleavened=flat and wheatBread=wheatBread and possibleMatter=possible, OF assms(1-3)])
  from both assms(4,5) show ?thesis by blast
qed

end
