theory The_Names_The_Supper_And_The_Three_Respects_Of_Prefiguration
  imports Lombard_Fraction_Sacrifice_And_Minister_Arguments The_Necessary_Unity_And_The_Child_Before_The_First_Communion
begin

lemma one_referent_forces_one_name_only_if_naming_is_injective:
  fixes communion sacrifice :: "'n"
    and rite :: "'r"
    and names :: "'n \<Rightarrow> 'r"
  assumes "names communion = rite"
    "names sacrifice = rite"
    "\<forall> x y. names x = names y \<longrightarrow> x = y"
  shows "communion = sacrifice"
  using assms by metis

lemma different_effects_can_ground_two_names_for_one_and_the_same_rite:
  fixes communion viaticum :: "'n"
    and rite :: "'r"
    and names :: "'n \<Rightarrow> 'r"
    and ground :: "'n \<Rightarrow> 'f"
  assumes "names communion = rite"
    "names viaticum = rite"
    "ground communion \<noteq> ground viaticum"
  shows "names communion = names viaticum \<and> communion \<noteq> viaticum"
  using assms by metis

lemma a_property_common_to_another_rite_cannot_uniquely_identify_the_eucharist:
  fixes eucharist other :: "'r"
    and grantsGrace :: "'r \<Rightarrow> bool"
  assumes "other \<noteq> eucharist"
    "grantsGrace eucharist \<and> grantsGrace other"
  shows "\<not> (\<forall> r. grantsGrace r \<longrightarrow> r = eucharist)"
  using assms by blast

lemma the_title_good_grace_can_belong_eminently_to_the_rite_in_which_the_source_of_grace_is_received:
  fixes increase christ :: "'g"
    and received graceEffect sourceOfGrace :: "'g \<Rightarrow> bool"
  assumes "received increase"
    "graceEffect increase"
    "received christ"
    "sourceOfGrace christ"
    "\<forall> g. sourceOfGrace g \<longrightarrow> \<not> graceEffect g"
  shows "increase \<noteq> christ \<and> (\<exists> x. received x \<and> graceEffect x) \<and> \<not> (\<forall> x. received x \<longrightarrow> graceEffect x)"
  by (rule receiving_the_source_of_grace_as_well_as_its_increase_exceeds_an_effect_only_account[where increase=increase and christ=christ and received=received and aGraceEffect=graceEffect and sourceOfGrace=sourceOfGrace, OF assms(1-5)])

lemma an_objection_to_the_title_sacrifice_extends_to_victim_if_the_two_titles_have_identical_warrants:
  fixes rite :: "'r"
    and rightlySacrifice rightlyVictim :: "'r \<Rightarrow> bool"
  assumes "\<not> rightlySacrifice rite"
    "\<forall> r. rightlyVictim r \<longrightarrow> rightlySacrifice r"
  shows "\<not> rightlyVictim rite"
  using assms by blast

lemma the_term_sacrifice_can_name_a_represented_event_while_victim_names_the_christ_contained:
  fixes rite :: "'r"
    and passion :: "'e"
    and christ :: "'p"
    and represents :: "'r \<Rightarrow> 'e \<Rightarrow> bool"
    and contains :: "'r \<Rightarrow> 'p \<Rightarrow> bool"
    and offered :: "'p \<Rightarrow> bool"
    and calledSacrifice calledVictim :: "'r \<Rightarrow> bool"
  assumes "represents rite passion"
    "contains rite christ"
    "offered christ"
    "\<forall> r. represents r passion \<longrightarrow> calledSacrifice r"
    "\<forall> r p. contains r p \<longrightarrow> offered p \<longrightarrow> calledVictim r"
  shows "calledSacrifice rite \<and> calledVictim rite"
  using assms by blast

lemma several_customary_names_have_a_positive_warrant_on_the_premise_assigning_authority_to_the_faithfuls_usage:
  fixes communion viaticum :: "'n"
    and used warranted :: "'n \<Rightarrow> bool"
  assumes "used communion \<and> used viaticum"
    "\<forall> n. used n \<longrightarrow> warranted n"
  shows "warranted communion \<and> warranted viaticum"
  using assms by blast

lemma aristotles_identity_of_the_nourishing_and_constitutive_source_reaches_identity_of_rites_only_under_a_further_rule:
  fixes baptism eucharist :: "'r"
    and source :: "'r \<Rightarrow> 's"
  assumes "source baptism = source eucharist"
    "\<forall> x y. source x = source y \<longrightarrow> x = y"
  shows "baptism = eucharist"
  using assms by blast

lemma regeneration_and_nourishment_can_share_christ_as_source_while_differing_in_the_mode_of_reception:
  fixes baptism eucharist :: "'r"
    and christ :: "'s"
    and source :: "'r \<Rightarrow> 's"
    and mode :: "'r \<Rightarrow> 'm"
  assumes "source baptism = christ"
    "source eucharist = christ"
    "mode baptism \<noteq> mode eucharist"
  shows "source baptism = source eucharist \<and> baptism \<noteq> eucharist"
  using assms by metis

lemma christs_headship_over_the_fathers_implies_an_earlier_eucharist_only_if_headship_requires_contemporaneous_sacramental_presence:
  fixes fathers :: "'t"
    and hasMembers riteInstituted :: "'t \<Rightarrow> bool"
  assumes "hasMembers fathers"
    "\<forall> t. hasMembers t \<longrightarrow> riteInstituted t"
  shows "riteInstituted fathers"
  using assms by blast

lemma a_figure_of_the_future_passion_can_precede_the_incarnation_although_a_sacrament_containing_the_incarnate_one_cannot:
  fixes early :: "'t"
    and prefigures incarnate containsIncarnate :: "'t \<Rightarrow> bool"
  assumes "prefigures early"
    "\<not> incarnate early"
    "\<forall> t. containsIncarnate t \<longrightarrow> incarnate t"
  shows "(prefigures early \<and> \<not> containsIncarnate early) \<and> \<not> (\<forall> t. prefigures t \<longrightarrow> containsIncarnate t)"
  using assms by blast

lemma a_past_reference_would_make_the_supper_too_early_if_institution_itself_had_to_be_a_recollection:
  fixes supper :: "'t"
    and eventPast mayRecall mayInstitute :: "'t \<Rightarrow> bool"
  assumes "\<not> eventPast supper"
    "\<forall> t. mayRecall t \<longrightarrow> eventPast t"
    "\<forall> t. mayInstitute t \<longrightarrow> mayRecall t"
  shows "\<not> mayInstitute supper"
  using assms by blast

lemma an_instruction_at_the_supper_can_appoint_a_later_memorial_of_an_event_still_future_at_its_institution:
  fixes supper later :: "'t"
    and instituted commemorates passionPast :: "'t \<Rightarrow> bool"
  assumes "instituted supper"
    "\<not> passionPast supper"
    "commemorates later"
    "\<forall> t. commemorates t \<longrightarrow> passionPast t"
  shows "(instituted supper \<and> \<not> commemorates supper) \<and> passionPast later"
  using assms by blast

lemma a_postresurrection_first_institution_of_baptism_creates_the_chronological_objection_only_if_reception_order_controls_institution_order:
  fixes supper :: "'t"
    and baptismInstituted eucharistInstituted :: "'t \<Rightarrow> bool"
  assumes "\<not> baptismInstituted supper"
    "\<forall> t. eucharistInstituted t \<longrightarrow> baptismInstituted t"
  shows "\<not> eucharistInstituted supper"
  using assms by blast

lemma practice_in_judea_supplies_the_second_reply_to_dating_first_institution_from_the_resurrection_commission:
  fixes judea commission :: "'t"
    and practiced binding :: "'t \<Rightarrow> bool"
  assumes "practiced judea"
    "\<not> binding judea"
    "binding commission"
  shows "(practiced judea \<and> binding commission) \<and> \<not> (\<forall> t. practiced t \<longrightarrow> binding t)"
  by (rule early_practice_and_the_later_precept_for_all_nations_can_be_true_of_one_rite[where before=judea and after=commission and practiced=practiced and globallyBinding=binding, OF assms(1-3)])

lemma the_dating_of_the_institution_has_positive_warrant_if_mark_sevens_evaluation_applies_to_this_deed_of_christ:
  fixes institution :: "'a"
    and doneByChrist fitting :: "'a \<Rightarrow> bool"
  assumes "doneByChrist institution"
    "\<forall> a. doneByChrist a \<longrightarrow> fitting a"
  shows "\<exists> a. doneByChrist a \<and> fitting a"
  using assms by blast

lemma repeated_sacramental_commemoration_after_the_departure_can_be_directed_to_one_once_offered_christ:
  fixes first later :: "'m"
    and passion :: "'e"
    and represents :: "'m \<Rightarrow> 'e"
  assumes "first \<noteq> later"
    "represents first = passion"
    "represents later = passion"
  shows "\<not> (\<forall> x y. represents x = represents y \<longrightarrow> x = y)"
  by (rule repeated_acts_of_commemoration_do_not_entail_repeated_historical_immolations[where first=first and second=later and cross=passion and represents=represents, OF assms(1-3)])

lemma a_figure_supplying_bread_and_wine_can_be_primary_if_express_likeness_of_materials_sets_the_standard:
  fixes melchizedek :: "'f"
    and resemblesMatter suppliesTitle foremost :: "'f \<Rightarrow> bool"
  assumes "resemblesMatter melchizedek"
    "suppliesTitle melchizedek"
    "\<forall> x. resemblesMatter x \<longrightarrow> suppliesTitle x \<longrightarrow> foremost x"
  shows "foremost melchizedek"
  using assms by blast

lemma the_sea_followed_by_manna_furnishes_a_sequence_figure_matching_baptism_before_eucharistic_food:
  fixes crossing manna baptism meal :: "'s"
    and prefigures :: "'s \<Rightarrow> 's"
    and before :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "before crossing manna"
    "\<forall> a b. before a b \<longrightarrow> before (prefigures a) (prefigures b)"
    "prefigures crossing = baptism"
    "prefigures manna = meal"
  shows "before baptism meal"
  by (rule the_order_of_sea_and_manna_supports_the_order_of_regeneration_and_eucharistic_food[where crossing=crossing and manna=manna and baptism=baptism and food=meal and prefigures=prefigures and before=before, OF assms(1-4)])

lemma the_high_priests_entry_into_the_sanctuary_can_rank_first_when_the_sole_comparison_is_entry_into_heaven:
  fixes expiation :: "'f"
    and depictsEntry comparisonForemost foremostOverall :: "'f \<Rightarrow> bool"
  assumes "depictsEntry expiation"
    "\<forall> f. depictsEntry f \<longrightarrow> comparisonForemost f"
    "\<forall> f. comparisonForemost f \<longrightarrow> foremostOverall f"
  shows "foremostOverall expiation"
  using assms by blast

lemma pauls_identification_of_christ_as_passover_grounds_the_transition_from_immolation_to_the_eating_of_the_feast:
  fixes passover :: "'f"
    and indicatesChrist warrantsFeast :: "'f \<Rightarrow> bool"
  assumes "indicatesChrist passover"
    "\<forall> f. indicatesChrist f \<longrightarrow> warrantsFeast f"
  shows "indicatesChrist passover \<and> warrantsFeast passover"
  using assms by blast

lemma a_figure_can_be_foremost_in_coverage_without_being_foremost_in_each_individual_respect:
  fixes lamb breadOffer manna :: "'f"
    and sign sacrifice effect :: "'f \<Rightarrow> bool"
    and preferredMaterial preferredEffect :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "sign lamb"
    "sacrifice lamb"
    "effect lamb"
    "preferredMaterial breadOffer lamb"
    "preferredEffect manna lamb"
  shows "(sign lamb \<and> sacrifice lamb \<and> effect lamb) \<and> (\<exists> f. preferredMaterial f lamb) \<and> (\<exists> f. preferredEffect f lamb) \<and> \<not> (\<forall> f. \<not> preferredMaterial f lamb)"
  using assms by blast

end
