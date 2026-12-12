theory The_Multiplicity_And_Offices_Of_Ceremonial_Precepts
  imports The_Names_The_Supper_And_The_Three_Respects_Of_Prefiguration Sacramental_Power_From_The_Passion_And_The_Faith_Of_The_Fathers Preparations_For_Worship_And_The_Changing_Reference_Of_Figures
begin

lemma pauls_one_god_and_one_lord_prohibit_multiple_figures_only_if_a_common_end_determines_a_unique_means:
  fixes first second :: "'r"
    and endOfRite :: "'r \<Rightarrow> 'g"
    and commonEnd :: "'g"
  assumes "endOfRite first = commonEnd"
    "endOfRite second = commonEnd"
    "\<forall> a b. endOfRite a = endOfRite b \<longrightarrow> a = b"
  shows "first = second"
  using assms by metis

lemma one_end_can_require_several_remedies_if_each_alone_lacks_something_needed_for_the_whole:
  fixes first second :: "'r"
    and a b :: "'n"
    and provides :: "'r \<Rightarrow> 'n \<Rightarrow> bool"
  assumes "provides first a \<and> \<not> provides first b"
    "provides second b \<and> \<not> provides second a"
  shows "first \<noteq> second \<and> (provides first a \<and> provides second b) \<and> \<not> (provides first a \<and> provides first b) \<and> \<not> (provides second a \<and> provides second b)"
  using assms by metis

lemma peters_complaint_about_a_burden_excludes_many_rules_only_if_every_foreseeable_occasion_of_transgression_defeats_the_purpose_of_law:
  fixes code :: "'l"
    and burdensome occasionOfFault promotesWelfare fitsLaw :: "'l \<Rightarrow> bool"
  assumes "burdensome code"
    "\<forall> l. burdensome l \<longrightarrow> occasionOfFault l"
    "\<forall> l. occasionOfFault l \<longrightarrow> \<not> promotesWelfare l"
    "\<forall> l. fitsLaw l \<longrightarrow> promotesWelfare l"
  shows "\<not> fitsLaw code"
  using assms by blast

lemma permitting_exposure_to_a_lesser_transgression_does_not_entail_approving_it_when_the_arrangement_guards_against_a_graver_one:
  fixes code :: "'l"
    and lesser greater :: "'f"
    and risk guardsAgainst :: "'l \<Rightarrow> 'f \<Rightarrow> bool"
    and approved :: "'f \<Rightarrow> bool"
  assumes "risk code lesser"
    "guardsAgainst code greater"
    "\<not> approved lesser"
    "lesser \<noteq> greater"
  shows "(\<exists> f g. f \<noteq> g \<and> risk code f \<and> guardsAgainst code g) \<and> \<not> (\<forall> f. risk code f \<longrightarrow> approved f)"
  using assms by blast

lemma the_appeal_to_john_against_many_external_rites_assumes_that_the_number_of_rules_measures_the_volume_of_bodily_worship:
  fixes code :: "'l"
    and preparesForSpirit reducesExternal hasManyRules :: "'l \<Rightarrow> bool"
  assumes "preparesForSpirit code"
    "\<forall> l. preparesForSpirit l \<longrightarrow> reducesExternal l"
    "\<forall> l. hasManyRules l \<longrightarrow> \<not> reducesExternal l"
  shows "\<not> hasManyRules code"
  using assms by blast

lemma restricting_where_and_by_whom_sacrifice_is_offered_reduces_the_scope_of_practice_while_preserving_an_authorized_case:
  fixes sanctuary otherSite :: "'s"
    and priest otherMinister :: "'m"
    and allowed :: "'s \<Rightarrow> 'm \<Rightarrow> bool"
  assumes "allowed sanctuary priest"
    "\<forall> s m. allowed s m \<longrightarrow> s = sanctuary"
    "\<forall> s m. allowed s m \<longrightarrow> m = priest"
    "otherSite \<noteq> sanctuary \<and> otherMinister \<noteq> priest"
  shows "allowed sanctuary priest \<and> \<not> allowed otherSite priest \<and> \<not> allowed sanctuary otherMinister \<and> \<not> (\<forall> s m. allowed s m)"
  using assms by blast

lemma the_shared_mention_of_many_laws_in_hosea_survives_the_difference_between_the_summas_inward_wording_and_the_vulgates_possessive:
  fixes summa vulgate isaiah :: "'w"
    and plural inwardWord possessiveWord :: "'w \<Rightarrow> bool"
  assumes "plural summa \<and> inwardWord summa"
    "plural vulgate \<and> possessiveWord vulgate \<and> \<not> inwardWord vulgate"
    "plural isaiah \<and> possessiveWord isaiah"
  shows "(plural summa \<and> plural vulgate \<and> plural isaiah) \<and> (possessiveWord vulgate \<and> possessiveWord isaiah) \<and> summa \<noteq> vulgate \<and> \<not> (\<forall> w. plural w \<longrightarrow> inwardWord w)"
  using assms by metis

lemma diverse_benefits_of_one_christ_and_the_need_to_teach_and_restrain_different_hearers_give_independent_reasons_for_multiple_rites:
  fixes first second :: "'r"
    and benefit :: "'r \<Rightarrow> 'b"
    and ultimate :: "'r \<Rightarrow> 'e"
    and christ :: "'e"
    and restrains teaches :: "'r \<Rightarrow> bool"
  assumes "benefit first \<noteq> benefit second"
    "ultimate first = christ \<and> ultimate second = christ"
    "restrains first \<and> teaches second"
  shows "(first \<noteq> second \<and> ultimate first = ultimate second) \<and> (\<exists> a b. restrains a \<and> teaches b \<and> a \<noteq> b)"
proof -
  note distinct = one_mystery_can_call_for_multiple_figures[where depictedBenefit=benefit and riteA=first and riteB=second, OF assms(1)]
  from distinct assms(2,3) show ?thesis by metis
qed

lemma the_christological_purpose_of_every_rite_reduces_all_to_sacrifices_only_if_its_only_possible_referent_is_christs_oblation:
  fixes ceremonial figuresChrist sacrificial :: "'r \<Rightarrow> bool"
  assumes "\<forall> r. ceremonial r \<longrightarrow> figuresChrist r"
    "\<forall> r. figuresChrist r \<longrightarrow> sacrificial r"
  shows "\<forall> r. ceremonial r \<longrightarrow> sacrificial r"
  using assms by blast

lemma aarons_consecration_can_belong_to_christian_prefiguration_even_though_the_minister_being_consecrated_is_not_the_sacrificial_offering:
  fixes aaron :: "'p"
    and invested servesCult figuresPassion offeredAsVictim :: "'p \<Rightarrow> bool"
  assumes "invested aaron"
    "\<forall> p. invested p \<longrightarrow> servesCult p"
    "\<forall> p. servesCult p \<longrightarrow> figuresPassion p"
    "\<not> offeredAsVictim aaron"
  shows "(servesCult aaron \<and> figuresPassion aaron) \<and> \<not> (\<forall> p. figuresPassion p \<longrightarrow> offeredAsVictim p)"
proof -
  note aaron_case = aarons_consecration_in_vestments_can_signify_the_passion_through_its_order_to_worship[where aaron=aaron and invested=invested and servesCult=servesCult and figuresPassion=figuresPassion, OF assms(1-3)]
  from aaron_case assms(4) show ?thesis by blast
qed

lemma the_overlap_of_sacrament_and_sacrifice_in_the_eucharist_entails_their_overlap_in_every_old_offering_only_if_the_relation_transfers_across_the_two_laws:
  fixes oldRite supper :: "'r"
    and foreshadows :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and sacrifice sacrament :: "'r \<Rightarrow> bool"
  assumes "sacrifice oldRite \<and> foreshadows oldRite supper"
    "sacrifice supper \<and> sacrament supper"
    "\<forall> a b. sacrifice a \<longrightarrow> foreshadows a b \<longrightarrow> sacrifice b \<longrightarrow> sacrament b \<longrightarrow> sacrament a"
  shows "sacrament oldRite"
  using assms by blast

lemma the_sacrifice_containing_the_author_of_sanctification_can_be_a_sacrament_while_an_older_offering_can_figure_him_without_containing_him:
  fixes supper oldOffering :: "'r"
    and passion :: "'e"
    and christ :: "'p"
    and represents :: "'r \<Rightarrow> 'e \<Rightarrow> bool"
    and contains :: "'r \<Rightarrow> 'p \<Rightarrow> bool"
    and offered :: "'p \<Rightarrow> bool"
    and sacrifice victim sacrament :: "'r \<Rightarrow> bool"
  assumes "represents supper passion"
    "contains supper christ"
    "offered christ"
    "\<forall> r. represents r passion \<longrightarrow> sacrifice r"
    "\<forall> r p. contains r p \<longrightarrow> offered p \<longrightarrow> victim r"
    "\<forall> r. contains r christ \<longrightarrow> sacrament r"
    "represents oldOffering passion \<and> \<not> contains oldOffering christ"
  shows "(sacrifice supper \<and> victim supper \<and> sacrament supper) \<and> (represents oldOffering passion \<and> \<not> contains oldOffering christ) \<and> oldOffering \<noteq> supper"
proof -
  note names = the_term_sacrifice_can_name_a_represented_event_while_victim_names_the_christ_contained[where rite=supper and passion=passion and christ=christ and represents=represents and contains=contains and offered=offered and calledSacrifice=sacrifice and calledVictim=victim, OF assms(1-5)]
  from names assms(2,6,7) show ?thesis by metis
qed

lemma the_alternative_verbs_for_the_tabernacle_vessels_support_their_dedication_without_making_each_vessel_a_sacrificial_offering:
  fixes vessel offering :: "'r"
    and dedicated sacred instrument sacrificed :: "'r \<Rightarrow> bool"
  assumes "dedicated vessel \<and> instrument vessel"
    "sacrificed offering"
    "\<forall> r. dedicated r \<longrightarrow> sacred r"
    "\<forall> r. instrument r \<longrightarrow> \<not> sacrificed r"
  shows "(sacred vessel \<and> \<not> sacrificed vessel) \<and> vessel \<noteq> offering \<and> \<not> (\<forall> r. sacred r \<longrightarrow> sacrificed r)"
  using assms by metis

lemma sacred_in_the_common_sense_applies_to_offerings_and_sacraments_while_the_narrow_class_can_be_reserved_for_the_remaining_instruments:
  fixes vessel offering :: "'r"
    and sacred sacrifice sacrament narrowSacred :: "'r \<Rightarrow> bool"
  assumes "sacred vessel \<and> \<not> sacrifice vessel \<and> \<not> sacrament vessel"
    "sacrifice offering \<and> sacred offering"
    "\<forall> r. narrowSacred r \<longleftrightarrow> sacred r \<and> \<not> sacrifice r \<and> \<not> sacrament r"
  shows "(narrowSacred vessel \<and> sacred offering \<and> \<not> narrowSacred offering) \<and> \<not> (\<forall> r. sacred r \<longrightarrow> narrowSacred r)"
  using assms by blast

lemma the_command_to_observe_all_the_ordinances_supports_a_wide_verbal_use_without_identifying_every_ordinance_with_the_named_class_of_observances:
  fixes requiresObservance command technicalObservance :: "'r \<Rightarrow> bool"
  assumes "\<forall> r. command r \<longrightarrow> requiresObservance r"
    "\<forall> r. requiresObservance r \<longrightarrow> technicalObservance r"
  shows "\<forall> r. command r \<longrightarrow> technicalObservance r"
  using assms by blast

lemma customs_of_food_and_clothing_can_belong_to_worship_by_the_fitness_of_the_people_while_differing_from_implements_immediately_used_in_the_cult:
  fixes diet vessel :: "'r"
    and conditionsPeople directlyUsedForCult ceremonial :: "'r \<Rightarrow> bool"
  assumes "conditionsPeople diet \<and> \<not> directlyUsedForCult diet"
    "directlyUsedForCult vessel"
    "\<forall> r. conditionsPeople r \<longrightarrow> ceremonial r"
  shows "(ceremonial diet \<and> \<not> directlyUsedForCult diet) \<and> diet \<noteq> vessel \<and> \<not> (\<forall> r. ceremonial r \<longrightarrow> directlyUsedForCult r)"
  using assms by metis

lemma a_festival_or_gift_unclassified_under_the_four_heads_would_refute_exhaustiveness_if_it_really_belonged_to_none_of_them:
  fixes feast :: "'r"
    and ceremony covered :: "'r \<Rightarrow> bool"
  assumes "ceremony feast"
    "\<not> covered feast"
  shows "\<not> (\<forall> r. ceremony r \<longrightarrow> covered r)"
  using assms by blast

lemma the_determined_time_of_an_offering_and_the_gift_offered_to_god_are_classified_through_different_roles:
  fixes feast gift :: "'r"
    and appointedTime offeredToGod countedSacred countedWithSacrifice :: "'r \<Rightarrow> bool"
  assumes "appointedTime feast"
    "offeredToGod gift"
    "\<forall> r. appointedTime r \<longrightarrow> countedSacred r"
    "\<forall> r. offeredToGod r \<longrightarrow> countedWithSacrifice r"
  shows "countedSacred feast \<and> countedWithSacrifice gift"
  using assms by blast

lemma the_four_scriptural_uses_of_ceremony_provide_witnesses_for_offering_consecration_instrument_and_observance:
  fixes bull anointing vessel conduct :: "'r"
    and ceremony offering consecration instrument observance :: "'r \<Rightarrow> bool"
  assumes "ceremony bull \<and> offering bull"
    "ceremony anointing \<and> consecration anointing"
    "ceremony vessel \<and> instrument vessel"
    "ceremony conduct \<and> observance conduct"
  shows "(\<exists> r. ceremony r \<and> offering r) \<and> (\<exists> r. ceremony r \<and> consecration r) \<and> (\<exists> r. ceremony r \<and> instrument r) \<and> (\<exists> r. ceremony r \<and> observance r)"
  using assms by blast

end
