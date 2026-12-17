theory Works_Of_The_Religious
  imports Religious_Profession
begin

lemma profession_leaves_the_question_of_jurisdiction_to_a_further_authorization:
  fixes professed commissioned authorized :: "'p \<Rightarrow> bool"
    and minister :: "'p"
  assumes "professed minister"
    "commissioned minister"
    "\<forall> p. commissioned p \<longrightarrow> authorized p"
  shows "\<exists> p. professed p \<and> authorized p"
  using assms by blast

lemma temporal_business_can_be_undertaken_for_a_neighbors_necessary_good:
  fixes necessaryForNeighbor servesCharity privateProfit :: "'a \<Rightarrow> bool"
    and undertaking :: "'a"
  assumes "necessaryForNeighbor undertaking"
    "\<forall> a. necessaryForNeighbor a \<longrightarrow> servesCharity a"
    "\<not> privateProfit undertaking"
  shows "\<exists> a. servesCharity a \<and> \<not> privateProfit a"
  using assms by blast

lemma the_necessity_of_manual_labor_can_turn_on_the_absence_of_other_support:
  fixes lacksOtherSupport mustSecureFood obligedToWork :: "'p \<Rightarrow> bool"
    and religious layperson :: "'p"
  assumes "lacksOtherSupport religious \<and> mustSecureFood religious"
    "lacksOtherSupport layperson \<and> mustSecureFood layperson"
    "\<forall> p. lacksOtherSupport p \<longrightarrow> mustSecureFood p \<longrightarrow> obligedToWork p"
  shows "obligedToWork religious \<and> obligedToWork layperson"
  using assms by blast

lemma a_gift_for_support_may_be_used_according_to_the_donors_grant:
  fixes donatedForSupport grantedToCommunity mayUseForSupport :: "'g \<Rightarrow> bool"
    and alms :: "'g"
  assumes "donatedForSupport alms"
    "\<forall> g. donatedForSupport g \<longrightarrow> grantedToCommunity g"
    "\<forall> g. grantedToCommunity g \<longrightarrow> mayUseForSupport g"
  shows "mayUseForSupport alms"
  using assms by blast

lemma the_humiliation_of_asking_does_not_exclude_a_lawful_purpose:
  fixes humbleExterior supportsNecessaryStudy permissible :: "'a \<Rightarrow> bool"
    and request :: "'a"
  assumes "humbleExterior request"
    "supportsNecessaryStudy request"
    "\<forall> a. supportsNecessaryStudy a \<longrightarrow> permissible a"
  shows "\<exists> a. humbleExterior a \<and> permissible a"
  using assms by blast

lemma the_same_poor_clothing_can_express_different_moral_dispositions:
  fixes plainDress humbleMotive miserlyMotive :: "'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "plainDress first \<and> humbleMotive first"
    "plainDress second \<and> miserlyMotive second"
    "\<forall> a. miserlyMotive a \<longrightarrow> \<not> humbleMotive a"
  shows "(\<exists> a. plainDress a \<and> humbleMotive a) \<and> \<not> (\<forall> a. plainDress a \<longrightarrow> humbleMotive a)"
  using assms by blast

end
