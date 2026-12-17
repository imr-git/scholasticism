theory Support_Ownership_And_The_Scope_Of_Observance
  imports The_Sabbath_As_Moral_Command_And_Sign_Disputed Contemplation_And_The_Public_Life_Of_Christ
begin

lemma the_middle_petition_of_proverbs_excludes_chosen_poverty_only_if_the_same_measure_is_best_in_every_vocation:
  fixes moderate poor :: "'s"
    and suitable :: "'s \<Rightarrow> bool"
  assumes "poor \<noteq> moderate"
    "\<forall> s. suitable s \<longrightarrow> s = moderate"
  shows "\<not> suitable poor"
  using assms by blast

lemma the_danger_that_moves_proverbs_to_avoid_want_does_not_supply_the_same_reason_against_voluntary_poverty:
  fixes christ :: "'p"
    and choosesPoverty triesToEscape dangerFromEscape :: "'p \<Rightarrow> bool"
  assumes "choosesPoverty christ"
    "\<forall> p. choosesPoverty p \<longrightarrow> \<not> triesToEscape p"
    "\<forall> p. dangerFromEscape p \<longrightarrow> triesToEscape p"
  shows "\<not> dangerFromEscape christ \<and> \<not> (\<forall> p. choosesPoverty p \<longrightarrow> dangerFromEscape p)"
  using assms by blast

lemma equality_of_diet_and_dress_implies_equality_of_possessions_only_if_ownership_is_inferred_from_use:
  fixes christ neighbor :: "'p"
    and useOfNecessities :: "'p \<Rightarrow> 'u"
    and holdings :: "'p \<Rightarrow> 'w"
  assumes "useOfNecessities christ = useOfNecessities neighbor"
    "\<forall> p q. useOfNecessities p = useOfNecessities q \<longrightarrow> holdings p = holdings q"
  shows "holdings christ = holdings neighbor"
  using assms by blast

lemma the_gifts_reported_by_luke_can_supply_daily_necessities_without_ownership_of_revenue_producing_wealth:
  fixes provision :: "'g"
    and donated granted usable :: "'g \<Rightarrow> bool"
    and personallyOwnsWealth :: "bool"
  assumes "donated provision"
    "\<forall> g. donated g \<longrightarrow> granted g"
    "\<forall> g. granted g \<longrightarrow> usable g"
    "\<not> personallyOwnsWealth"
  shows "(usable provision \<and> \<not> personallyOwnsWealth) \<and> \<not> ((\<exists> g. usable g) \<longrightarrow> personallyOwnsWealth)"
proof -
  have daily: "usable provision" by (rule a_gift_for_support_may_be_used_according_to_the_donors_grant[where donatedForSupport=donated and grantedToCommunity=granted and mayUseForSupport=usable and alms=provision, OF assms(1-3)])
  with assms(4) show ?thesis by blast
qed

lemma pauls_exhortation_to_humility_among_the_rich_excludes_a_poor_exemplar_only_under_an_exclusive_model_of_humility:
  fixes exemplar :: "'p"
    and rich supremeExample :: "'p \<Rightarrow> bool"
  assumes "\<not> rich exemplar"
    "\<forall> p. supremeExample p \<longrightarrow> rich p"
  shows "\<not> supremeExample exemplar"
  using assms by blast

lemma choice_of_an_unprivileged_condition_can_evidence_humility_where_external_deprivation_alone_does_not:
  fixes christ constrained :: "'p"
    and poor voluntary evidence :: "'p \<Rightarrow> bool"
  assumes "poor christ \<and> voluntary christ"
    "poor constrained \<and> \<not> voluntary constrained"
    "\<forall> p. evidence p \<longleftrightarrow> poor p \<and> voluntary p"
  shows "(evidence christ \<and> \<not> evidence constrained) \<and> \<not> (\<forall> p. poor p \<longrightarrow> evidence p)"
  using assms by blast

lemma jeromes_reading_of_the_lodging_saying_distinguishes_shelter_provided_by_another_from_a_house_of_ones_own:
  fixes christ :: "'p"
    and receivesShelter ownsHouse :: "'p \<Rightarrow> bool"
  assumes "receivesShelter christ \<and> \<not> ownsHouse christ"
  shows "(\<exists> p. receivesShelter p \<and> \<not> ownsHouse p) \<and> \<not> (\<forall> p. receivesShelter p \<longrightarrow> ownsHouse p)"
  using assms by blast

lemma the_report_of_a_sabbath_cure_implies_transgression_only_under_an_unqualified_prohibition_of_work:
  fixes cure :: "'a"
    and sabbathWork forbidden :: "'a \<Rightarrow> bool"
  assumes "sabbathWork cure"
    "\<forall> a. sabbathWork a \<longrightarrow> forbidden a"
  shows "forbidden cure"
  using assms by blast

lemma the_sabbath_purpose_of_divine_worship_permits_a_bodily_act_that_displays_the_cure_without_license_for_every_work:
  fixes bed forbiddenAct :: "'a"
    and worship bodily contrary :: "'a \<Rightarrow> bool"
  assumes "worship bed"
    "bodily bed"
    "\<forall> a. worship a \<longrightarrow> \<not> contrary a"
    "bodily forbiddenAct \<and> contrary forbiddenAct"
  shows "(\<exists> a. bodily a \<and> \<not> contrary a) \<and> \<not> (\<forall> a. bodily a \<longrightarrow> \<not> contrary a)"
proof -
  have lawful: "\<exists> a. bodily a \<and> \<not> contrary a" by (rule work_that_directly_constitutes_divine_service_is_consistent_with_the_end_of_sabbath_rest[where servesWorship=worship and bodilyWork=bodily and contraryToSabbathEnd=contrary and sacredService=bed, OF assms(1,2,3)])
  with assms(4) show ?thesis by blast
qed

lemma matthews_exclusion_of_defilement_by_food_conflicts_with_leviticus_only_if_the_two_predications_have_one_sense:
  fixes food :: "'f"
    and rituallyUnclean defilesSoul :: "'f \<Rightarrow> bool"
  assumes "rituallyUnclean food"
    "\<not> defilesSoul food"
  shows "\<not> (\<forall> f. rituallyUnclean f \<longrightarrow> defilesSoul f)"
  using assms by blast

lemma the_lamb_and_pig_share_natural_goodness_while_their_significations_differ_under_the_law:
  fixes lamb pig :: "'f"
    and naturallyGood signifiesUnclean :: "'f \<Rightarrow> bool"
  assumes "naturallyGood lamb \<and> naturallyGood pig"
    "\<not> signifiesUnclean lamb \<and> signifiesUnclean pig"
  shows "((naturallyGood lamb \<and> \<not> signifiesUnclean lamb) \<and> naturallyGood pig \<and> signifiesUnclean pig) \<and> \<not> (\<forall> f. signifiesUnclean f \<longrightarrow> \<not> naturallyGood f)"
  using assms by blast

lemma consent_to_the_harvesting_of_grain_implies_consent_to_transgression_only_if_the_act_was_unlawful:
  fixes plucking :: "'a"
    and permits unlawful consentsToWrong :: "'a \<Rightarrow> bool"
  assumes "permits plucking"
    "unlawful plucking"
    "\<forall> a. permits a \<longrightarrow> unlawful a \<longrightarrow> consentsToWrong a"
  shows "consentsToWrong plucking"
  using assms by blast

lemma the_cases_of_david_and_the_hungry_disciples_distinguish_an_ordinary_restriction_from_transgression_under_necessity:
  fixes bread grain :: "'a"
    and ordinarilyRestricted neededForHunger transgresses :: "'a \<Rightarrow> bool"
  assumes "ordinarilyRestricted bread \<and> neededForHunger bread"
    "ordinarilyRestricted grain \<and> neededForHunger grain"
    "\<forall> a. ordinarilyRestricted a \<longrightarrow> neededForHunger a \<longrightarrow> \<not> transgresses a"
  shows "(\<not> transgresses bread \<and> \<not> transgresses grain) \<and> \<not> (\<forall> a. ordinarilyRestricted a \<longrightarrow> transgresses a)"
  using assms by blast

lemma chrysostoms_two_senses_of_fulfillment_allow_faith_to_accomplish_what_observance_of_the_letter_could_not:
  fixes christ :: "'p"
    and observesPrecepts bringsJustification :: "'p \<Rightarrow> bool"
    and letterSuffices :: "bool"
  assumes "observesPrecepts christ"
    "bringsJustification christ"
    "\<not> letterSuffices"
  shows "(observesPrecepts christ \<and> bringsJustification christ \<and> \<not> letterSuffices) \<and> \<not> (\<not> letterSuffices \<longrightarrow> \<not> observesPrecepts christ)"
  using assms by blast

end
