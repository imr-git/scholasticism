theory Aquinas_TertiaSacramentalMinistry
  imports Aquinas_TertiaSacramentalSigns
begin

lemma different_external_ministers_can_belong_to_one_principal_interior_agency:
  fixes minister rite :: "'e"
    and god :: "'f"
    and actsThrough :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and instrumentOf :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "actsThrough god minister"
      "actsThrough god rite"
      "(\<forall> x y. actsThrough x y \<longrightarrow> instrumentOf y x)"
  shows "instrumentOf minister god \<and> instrumentOf rite god"
  using assms by blast

lemma the_institutor_of_an_efficacious_sign_must_supply_its_instrumental_power:
  fixes god alleged :: "'e"
    and institutesSacrament sourceOfItsPower :: "'e \<Rightarrow> bool"
  assumes "institutesSacrament alleged"
      "(\<forall> x. institutesSacrament x \<longrightarrow> sourceOfItsPower x)"
      "(\<forall> x. sourceOfItsPower x \<longrightarrow> x = god)"
  shows "alleged = god"
  using assms by blast

lemma the_same_person_has_principal_authority_and_instrumental_efficacy_in_different_respects:
  fixes christ :: "'e"
    and humanity divinity :: "'f"
    and principallyActs instrumentallyActs :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "principallyActs christ divinity"
      "instrumentallyActs christ humanity"
  shows "(\<exists> x. principallyActs x divinity \<and> instrumentallyActs x humanity)"
  using assms by blast

lemma uncommunicable_authority_is_distinct_from_a_communicable_power_of_excellence:
  fixes authority excellence :: "'e"
    and couldBeCommunicated :: "'e \<Rightarrow> bool"
  assumes "\<not> couldBeCommunicated authority"
      "couldBeCommunicated excellence"
  shows "authority \<noteq> excellence"
  using assms by metis

lemma instrumental_efficacy_does_not_require_the_ministers_personal_goodness:
  fixes minister :: "'e"
    and executesRite goodness valid :: "'e \<Rightarrow> bool"
  assumes "executesRite minister"
      "\<not> goodness minister"
      "(\<forall> x. executesRite x \<longrightarrow> valid x)"
  shows "valid minister \<and> \<not> goodness minister"
  using assms by blast

lemma a_valid_ministerial_act_can_still_be_gravely_unfitting_for_the_agent:
  fixes minister :: "'e"
    and actsUnworthily validMinistry profanesSacred :: "'e \<Rightarrow> bool"
  assumes "actsUnworthily minister"
      "validMinistry minister"
      "(\<forall> x. actsUnworthily x \<longrightarrow> profanesSacred x)"
  shows "validMinistry minister \<and> profanesSacred minister"
  using assms by blast

lemma extraordinary_angelic_ministry_does_not_redefine_the_ordinary_human_office:
  fixes angel :: "'e"
    and exceptionallyCommissioned ordinarilyAuthorized :: "'e \<Rightarrow> bool"
  assumes "exceptionallyCommissioned angel"
      "\<not> ordinarilyAuthorized angel"
  shows "\<not> ((\<forall> x. exceptionallyCommissioned x \<longrightarrow> ordinarilyAuthorized x))"
  using assms by blast

lemma an_outward_washing_with_several_uses_requires_determination_to_this_rite:
  fixes washing :: "'e"
    and intendsChurchAct otherPurposeOnly baptismalAct :: "'e \<Rightarrow> bool"
  assumes "otherPurposeOnly washing"
      "(\<forall> x. otherPurposeOnly x \<longrightarrow> \<not> intendsChurchAct x)"
      "(\<forall> x. baptismalAct x \<longrightarrow> intendsChurchAct x)"
  shows "\<not> baptismalAct washing"
  using assms by blast

lemma personal_unbelief_need_not_remove_the_intention_required_of_a_minister:
  fixes minister :: "'e"
    and personallyBelieves intendsChurchAct otherConditions valid :: "'e \<Rightarrow> bool"
  assumes "\<not> personallyBelieves minister"
      "intendsChurchAct minister"
      "otherConditions minister"
      "(\<forall> x. intendsChurchAct x \<longrightarrow> otherConditions x \<longrightarrow> valid x)"
  shows "valid minister \<and> \<not> personallyBelieves minister"
  using assms by blast

lemma an_evil_further_purpose_can_follow_a_valid_sacramental_intention:
  fixes minister :: "'e"
    and intendsChurchRite furtherEvilPurpose valid culpable :: "'e \<Rightarrow> bool"
  assumes "intendsChurchRite minister"
      "furtherEvilPurpose minister"
      "(\<forall> x. intendsChurchRite x \<longrightarrow> valid x)"
      "(\<forall> x. furtherEvilPurpose x \<longrightarrow> culpable x)"
  shows "valid minister \<and> culpable minister"
  using assms by blast

datatype sacramental_office = baptismOffice | confirmationOffice | eucharistOffice | penanceOffice | anointingOffice | orderOffice | marriageOffice

lemma the_five_personal_and_two_communal_offices_exhaust_the_given_classification:
  fixes office :: "sacramental_office"
    and personal communal :: "sacramental_office \<Rightarrow> bool"
  assumes "personal baptismOffice"
      "personal confirmationOffice"
      "personal eucharistOffice"
      "personal penanceOffice"
      "personal anointingOffice"
      "communal orderOffice"
      "communal marriageOffice"
  shows "personal office \<or> communal office"
  using assms by (cases office) auto

lemma generation_precedes_growth_and_growth_precedes_the_perfection_of_an_end:
  fixes baptism confirmation eucharist :: "'e"
    and beforeByNature :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "beforeByNature baptism confirmation"
      "beforeByNature confirmation eucharist"
      "(\<forall> x y z. beforeByNature x y \<longrightarrow> beforeByNature y z \<longrightarrow> beforeByNature x z)"
  shows "beforeByNature baptism eucharist"
  using assms by blast

lemma the_highest_sacrament_as_end_need_not_be_the_first_in_reception:
  fixes baptism eucharist :: "'e"
    and orderedTo receivedBefore :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "orderedTo baptism eucharist"
      "receivedBefore baptism eucharist"
      "(\<forall> x y. receivedBefore x y \<longrightarrow> \<not> receivedBefore y x)"
  shows "orderedTo baptism eucharist \<and> \<not> receivedBefore eucharist baptism"
  using assms by blast

lemma necessity_for_a_community_is_distinct_from_necessity_for_each_member:
  fixes community individual :: "'e"
    and sustainsPropagation individuallyNecessary :: "'e \<Rightarrow> bool"
  assumes "sustainsPropagation community"
      "\<not> individuallyNecessary individual"
  shows "((\<exists> x. sustainsPropagation x)) \<and> \<not> ((\<forall> x. individuallyNecessary x))"
  using assms by blast

end
