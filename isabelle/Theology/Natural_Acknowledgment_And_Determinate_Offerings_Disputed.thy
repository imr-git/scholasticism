theory Natural_Acknowledgment_And_Determinate_Offerings_Disputed
  imports Recipients_Gestures_And_Places_Of_Adoration_Disputed Moral_Human_Legislation Sacrifice_And_Signs
begin

lemma melchizedeks_bread_and_wine_show_a_difference_in_the_matter_of_offerings:
  fixes material :: "'c \<Rightarrow> 'm"
    and firstCommunity otherCommunity :: "'c"
  assumes "material firstCommunity \<noteq> material otherCommunity"
  shows "\<not> (\<forall> c d. material c = material d)"
  using assms by blast

lemma silence_about_isaacs_offering_would_establish_nonobservance_only_if_every_observance_were_reported:
  fixes offered explicitlyRecorded :: "'p \<Rightarrow> bool"
    and isaac :: "'p"
  assumes "\<not> explicitlyRecorded isaac"
    "\<forall> p. offered p \<longrightarrow> explicitlyRecorded p"
  shows "\<not> offered isaac"
  using assms by blast

lemma conventional_selection_of_a_sign_cannot_by_itself_exclude_a_natural_need_for_signification:
  fixes conventionallyChosen servesNaturalExpression :: "'s \<Rightarrow> bool"
    and spokenSign :: "'s"
  assumes "conventionallyChosen spokenSign"
    "servesNaturalExpression spokenSign"
  shows "\<not> (\<forall> s. conventionallyChosen s \<longrightarrow> \<not> servesNaturalExpression s)"
  using assms by blast

lemma the_contrarys_claim_of_universality_concerns_some_offering_in_each_community:
  fixes offeredBy :: "'c \<Rightarrow> 's \<Rightarrow> bool"
    and communityOne communityTwo :: "'c"
  assumes "\<forall> c. \<exists> s. offeredBy c s"
  shows "(\<exists> s. offeredBy communityOne s) \<and> (\<exists> s. offeredBy communityTwo s)"
  using assms by blast

lemma the_general_law_of_offering_leaves_the_positive_determination_of_a_particular_rite_open:
  fixes admissible selected :: "'s \<Rightarrow> bool"
    and x y :: "'s"
  assumes "admissible x \<and> admissible y"
    "selected x \<and> \<not> selected y"
  shows "x \<noteq> y \<and> \<not> (\<forall> s. admissible s \<longrightarrow> selected s)"
  using assms by (rule a_general_requirement_can_leave_several_determinations_open)

lemma a_narrative_selecting_events_for_their_special_significance_need_not_record_every_observance:
  fixes occurs recorded hasSpecialNarrativeRole :: "'a \<Rightarrow> bool"
    and routineObservance :: "'a"
  assumes "occurs routineObservance"
    "\<not> hasSpecialNarrativeRole routineObservance"
    "\<forall> a. recorded a \<longrightarrow> hasSpecialNarrativeRole a"
  shows "\<exists> a. occurs a \<and> \<not> recorded a"
  using assms by blast

lemma different_conventional_words_can_realize_a_single_work_of_expressing_thought:
  fixes signifies :: "'w \<Rightarrow> 'c"
    and firstWord secondWord :: "'w"
    and thought :: "'c"
  assumes "firstWord \<noteq> secondWord"
    "signifies firstWord = thought"
    "signifies secondWord = thought"
  shows "\<exists> x y. x \<noteq> y \<and> signifies x = signifies y"
  using assms by metis

lemma participation_in_the_divine_nature_licenses_sacrifice_to_saints_only_if_it_transmits_the_same_honor:
  fixes participatesInDivineNature dueSacrifice :: "'p \<Rightarrow> bool"
    and saint :: "'p"
  assumes "participatesInDivineNature saint"
    "\<forall> p. participatesInDivineNature p \<longrightarrow> dueSacrifice p"
  shows "dueSacrifice saint"
  using assms by blast

lemma the_comparison_with_royal_gifts_assumes_price_alone_ranks_every_kind_of_honor:
  fixes cost symbolicRank :: "'a \<Rightarrow> nat"
    and sacrifice royalGift :: "'a"
  assumes "cost sacrifice < cost royalGift"
    "\<forall> a b. cost a < cost b \<longrightarrow> symbolicRank a < symbolicRank b"
  shows "symbolicRank sacrifice < symbolicRank royalGift"
  using assms by blast

lemma the_altar_objection_identifies_the_saint_commemorated_with_the_offerings_recipient:
  fixes commemorates addressedTo :: "'a \<Rightarrow> 'p"
    and altarOffering :: "'a"
    and saint :: "'p"
  assumes "commemorates altarOffering = saint"
    "\<forall> a. addressedTo a = commemorates a"
  shows "addressedTo altarOffering = saint"
  using assms by metis

lemma the_exodus_citation_restricts_the_lawful_recipient_of_sacrifice_in_the_law_under_discussion:
  fixes permittedRecipient :: "'p \<Rightarrow> bool"
    and god another :: "'p"
  assumes "\<forall> p. permittedRecipient p \<longrightarrow> p = god"
    "another \<noteq> god"
  shows "\<not> permittedRecipient another"
  using assms by blast

lemma sharing_the_name_of_divinity_by_participation_does_not_establish_equality_of_honor:
  fixes participates equalInExcellence dueEqualHonor :: "'p \<Rightarrow> bool"
    and saint :: "'p"
  assumes "participates saint"
    "\<not> equalInExcellence saint"
    "\<forall> p. dueEqualHonor p \<longrightarrow> equalInExcellence p"
  shows "participates saint \<and> \<not> dueEqualHonor saint"
  using assms by blast

lemma the_price_of_the_material_and_the_unique_honor_signified_are_separate_aspects_of_an_offering:
  fixes price :: "'a \<Rightarrow> nat"
    and signification :: "'a \<Rightarrow> 'k"
    and one other :: "'a"
  assumes "price one = price other"
    "signification one \<noteq> signification other"
  shows "\<not> (\<forall> a b. price a = price b \<longrightarrow> signification a = signification b)"
  using assms by blast

lemma a_memorial_of_a_martyr_can_offer_thanks_to_god_for_the_martyrs_victory:
  fixes commemorates givesThanksTo :: "'a \<Rightarrow> 'p"
    and observance :: "'a"
    and martyr god :: "'p"
  assumes "commemorates observance = martyr"
    "givesThanksTo observance = god"
    "martyr \<noteq> god"
  shows "commemorates observance \<noteq> givesThanksTo observance"
  using assms by metis

end
