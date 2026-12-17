theory Aquinas_SupplementMinistersOfAnointing
  imports Aquinas_SupplementEffectsOfAnointing
begin

lemma the_hearing_of_a_laypersons_prayer_yields_ministerial_authority_only_if_accepted_prayer_suffices:
  fixes petitioner :: "'e"
    and lay prayerAccepted mayAdminister :: "'e \<Rightarrow> bool"
  assumes "lay petitioner \<and> prayerAccepted petitioner"
      "(\<forall> x. prayerAccepted x \<longrightarrow> mayAdminister x)"
  shows "(\<exists> x. lay x \<and> mayAdminister x)"
  using assms by blast

lemma the_reported_anointing_by_genevieve_has_sacramental_force_only_if_every_healing_anointing_is_sacramental:
  fixes genevieve :: "'e"
    and lay usesOilForHealing administersSacrament :: "'e \<Rightarrow> bool"
  assumes "lay genevieve \<and> usesOilForHealing genevieve"
      "(\<forall> x. usesOilForHealing x \<longrightarrow> administersSacrament x)"
  shows "(\<exists> x. lay x \<and> administersSacrament x)"
  using assms by blast

lemma a_ministerial_power_to_remit_is_required_on_the_contrarys_account_of_the_effect:
  fixes person :: "'e"
    and lay remissionOffice administers :: "'e \<Rightarrow> bool"
  assumes "lay person"
      "(\<forall> x. lay x \<longrightarrow> \<not> remissionOffice x)"
      "(\<forall> x. administers x \<longrightarrow> remissionOffice x)"
  shows "\<not> administers person"
  using assms by blast

lemma a_heard_private_petition_does_not_itself_establish_public_authority_to_pray_in_the_churchs_person:
  fixes petitioner :: "'e"
    and heardPrivately speaksForChurch :: "'e \<Rightarrow> bool"
  assumes "heardPrivately petitioner"
      "\<not> speaksForChurch petitioner"
  shows "\<not> ((\<forall> x. heardPrivately x \<longrightarrow> speaksForChurch x))"
  using assms by blast

lemma a_healing_attributed_to_charism_and_devotion_is_not_in_itself_evidence_of_a_sacramental_administration:
  fixes reportedAct :: "'e"
    and bodilyHealing sacramentalAct :: "'e \<Rightarrow> bool"
  assumes "bodilyHealing reportedAct"
      "\<not> sacramentalAct reportedAct"
  shows "\<not> ((\<forall> x. bodilyHealing x \<longrightarrow> sacramentalAct x))"
  using assms by blast

lemma a_purgative_office_would_suffice_if_the_rite_were_wholly_within_the_purgative_order:
  fixes deacon :: "'e"
    and rite :: "'f"
    and purgativeOffice :: "'e \<Rightarrow> bool"
    and purelyPurgative :: "'f \<Rightarrow> bool"
    and canAdminister :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "purgativeOffice deacon"
      "purelyPurgative rite"
      "(\<forall> x r. purgativeOffice x \<longrightarrow> purelyPurgative r \<longrightarrow> canAdminister x r)"
  shows "canAdminister deacon rite"
  using assms by blast

lemma the_example_of_lawrence_transfers_from_baptism_only_if_permission_follows_dignity_across_rites:
  fixes lawrence :: "'e"
    and baptism oilRite :: "'f"
    and higher :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and mayAdminister :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "mayAdminister lawrence baptism"
      "higher baptism oilRite"
      "(\<forall> x r s. mayAdminister x r \<longrightarrow> higher r s \<longrightarrow> mayAdminister x s)"
  shows "mayAdminister lawrence oilRite"
  using assms by blast

lemma the_presbyters_summoned_in_james_provide_positive_evidence_for_a_priestly_ministry:
  fixes minister :: "'e"
    and summonedInJames presbyter :: "'e \<Rightarrow> bool"
  assumes "summonedInJames minister"
      "(\<forall> x. summonedInJames x \<longrightarrow> presbyter x)"
  shows "(\<exists> x. summonedInJames x \<and> presbyter x)"
  using assms by blast

lemma purgation_by_grace_requires_the_illuminative_ministry_on_the_articles_account:
  fixes deacon :: "'e"
    and administers illuminative purgativeOnly :: "'e \<Rightarrow> bool"
  assumes "purgativeOnly deacon"
      "(\<forall> x. purgativeOnly x \<longrightarrow> \<not> illuminative x)"
      "(\<forall> x. administers x \<longrightarrow> illuminative x)"
  shows "\<not> administers deacon"
  using assms the_dionysian_deacon_has_no_ordinary_illuminative_ministry by metis

lemma emergency_baptism_and_anointing_can_differ_in_the_required_ordinary_office:
  fixes deacon :: "'e"
    and baptism anointing :: "'f"
    and mayInNecessity ordinary :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "mayInNecessity deacon baptism"
      "\<not> ordinary deacon anointing"
      "(\<forall> x. mayInNecessity x anointing \<longrightarrow> ordinary x anointing)"
  shows "mayInNecessity deacon baptism \<and> \<not> mayInNecessity deacon anointing"
  using assms by blast

lemma confirmation_and_anointing_share_an_action_without_thereby_sharing_an_exclusive_minister:
  fixes confirmation anointing :: "'e"
    and usesOil episcopalOnly :: "'e \<Rightarrow> bool"
  assumes "usesOil confirmation \<and> usesOil anointing"
      "episcopalOnly confirmation"
      "(\<forall> x y. usesOil x \<longrightarrow> usesOil y \<longrightarrow> episcopalOnly x \<longrightarrow> episcopalOnly y)"
  shows "episcopalOnly anointing"
  using assms by blast

lemma a_comparison_by_final_causality_transfers_powers_only_if_the_offices_follow_the_same_order:
  fixes priest :: "'e"
    and mayConsecrate mayUse :: "'e \<Rightarrow> bool"
  assumes "\<not> mayConsecrate priest"
      "(\<forall> x. mayUse x \<longrightarrow> mayConsecrate x)"
  shows "\<not> mayUse priest"
  using assms by blast

lemma a_patient_beyond_the_bishops_reach_requires_a_distinct_minister_if_all_patients_are_to_be_visited:
  fixes bishop :: "'e"
    and patient :: "'f"
    and reaches :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "\<not> reaches bishop patient"
      "(\<forall> p. (\<exists> x. reaches x p))"
  shows "(\<exists> x. x \<noteq> bishop \<and> reaches x patient)"
  using assms by metis

lemma a_rite_without_a_character_does_not_share_the_confirmation_case_that_marks_a_higher_status:
  fixes confirmation anointing :: "'e"
    and confersCharacter :: "'e \<Rightarrow> bool"
  assumes "confersCharacter confirmation"
      "\<not> confersCharacter anointing"
  shows "confirmation \<noteq> anointing"
  using assms by blast

lemma priority_as_an_end_and_priority_as_an_efficient_source_can_run_in_opposite_directions:
  fixes use preparation :: "'e"
    and higherAsEnd higherAsAgent :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "higherAsEnd use preparation"
      "higherAsAgent preparation use"
      "(\<forall> x y. higherAsAgent x y \<longrightarrow> \<not> higherAsAgent y x)"
  shows "higherAsEnd use preparation \<and> \<not> higherAsAgent use preparation"
  using assms by blast

end
