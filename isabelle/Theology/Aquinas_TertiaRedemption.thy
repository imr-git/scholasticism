theory Aquinas_TertiaRedemption
  imports Aquinas_TertiaPassion
begin

lemma the_heads_work_can_merit_for_those_united_to_the_head:
  fixes christ member :: "'e"
    and headOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and hasGracedMerit :: "'e \<Rightarrow> bool"
    and meritsFor :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "headOf christ member"
      "hasGracedMerit christ"
      "(\<forall> x y. headOf x y \<longrightarrow> hasGracedMerit x \<longrightarrow> meritsFor x y)"
  shows "meritsFor christ member"
  using assms by blast

lemma an_offering_in_excess_of_the_debt_is_at_least_sufficient_for_satisfaction:
  fixes gift offense :: "nat"
  assumes "offense < gift"
  shows "offense \<le> gift \<and> gift \<noteq> offense"
  using assms by auto

lemma the_one_offerer_can_also_be_the_offering:
  fixes christ father :: "'e"
    and offersTo :: "'e \<Rightarrow> 'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "offersTo christ christ father"
  shows "(\<exists> giver gift. giver = gift \<and> offersTo giver gift father)"
  using assms by blast

lemma a_price_that_discharges_the_obligation_grounds_the_name_redemption:
  fixes person :: "'e"
    and pricePaid debtDischarged redeemed :: "'e \<Rightarrow> bool"
  assumes "pricePaid person"
      "(\<forall> x. pricePaid x \<longrightarrow> debtDischarged x)"
      "(\<forall> x. debtDischarged x \<longrightarrow> redeemed x)"
  shows "redeemed person"
  using assms by blast

lemma the_immediate_giver_of_the_price_is_distinct_from_the_principal_source:
  fixes christ father price :: "'e"
    and givesAsPrice empowers :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "givesAsPrice christ price"
      "empowers father christ"
  shows "(\<exists> giver. empowers father giver \<and> givesAsPrice giver price)"
  using assms by blast

lemma an_instrumental_saving_effect_depends_on_the_principal_agent:
  fixes divinity humanity salvation :: "'e"
    and moves produces :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "moves divinity humanity"
      "produces humanity salvation"
      "(\<forall> x y e. moves x y \<longrightarrow> produces y e \<longrightarrow> produces x e)"
  shows "produces divinity salvation \<and> produces humanity salvation"
  using assms by blast

lemma manifest_love_can_remove_a_fault_by_stirring_up_charity:
  fixes believer :: "'e"
    and apprehendsPassion awakenedCharity remission :: "'e \<Rightarrow> bool"
  assumes "apprehendsPassion believer"
      "(\<forall> x. apprehendsPassion x \<longrightarrow> awakenedCharity x)"
      "(\<forall> x. awakenedCharity x \<longrightarrow> remission x)"
  shows "remission believer"
  using assms by blast

lemma an_execution_without_debt_undermines_the_claim_used_to_hold_debtors:
  fixes christ :: "'e"
    and possessedDebt punished deathWithoutDebt :: "'e \<Rightarrow> bool"
  assumes "\<not> possessedDebt christ"
      "punished christ"
      "(\<forall> x. punished x \<longrightarrow> \<not> possessedDebt x \<longrightarrow> deathWithoutDebt x)"
  shows "deathWithoutDebt christ"
  using assms by blast

lemma penal_liability_can_be_removed_by_satisfaction_or_by_removal_of_its_ground:
  fixes person :: "'e"
    and satisfaction offenseRemitted stillLiable :: "'e \<Rightarrow> bool"
  assumes "satisfaction person \<or> offenseRemitted person"
      "(\<forall> x. satisfaction x \<longrightarrow> \<not> stillLiable x)"
      "(\<forall> x. offenseRemitted x \<longrightarrow> \<not> stillLiable x)"
  shows "\<not> stillLiable person"
  using assms by blast

lemma reconciliation_by_removing_offense_and_by_a_pleasing_offering_can_coincide:
  fixes person :: "'e"
    and offenseRemoved joinedToOffering reconciled :: "'e \<Rightarrow> bool"
  assumes "offenseRemoved person"
      "joinedToOffering person"
      "(\<forall> x. offenseRemoved x \<longrightarrow> joinedToOffering x \<longrightarrow> reconciled x)"
  shows "reconciled person"
  using assms by blast

lemma removal_of_both_barriers_makes_the_gate_open_under_the_stated_definition:
  fixes person :: "'e"
    and commonBar personalBar access :: "'e \<Rightarrow> bool"
  assumes "\<not> commonBar person"
      "\<not> personalBar person"
      "(\<forall> x. \<not> commonBar x \<longrightarrow> \<not> personalBar x \<longrightarrow> access x)"
  shows "access person"
  using assms by blast

lemma opposed_humiliation_and_exaltation_can_be_paired_by_respect:
  fixes christ :: "'e"
    and ordeal honor :: "'f"
    and bears awarded :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and corresponding :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "bears christ ordeal"
      "(\<forall> x y. bears x y \<longrightarrow> corresponding y honor \<longrightarrow> awarded x honor)"
      "corresponding ordeal honor"
  shows "awarded christ honor"
  using assms by blast

lemma dying_and_rising_can_jointly_attest_the_truth_of_restored_life:
  fixes christ :: "'e"
    and trulyDied rises witnessesResurrection :: "'e \<Rightarrow> bool"
  assumes "trulyDied christ"
      "rises christ"
      "(\<forall> x. trulyDied x \<longrightarrow> rises x \<longrightarrow> witnessesResurrection x)"
  shows "witnessesResurrection christ"
  using assms by blast

lemma the_reason_for_retaining_the_assumed_flesh_does_not_cease_at_death:
  fixes body :: "'e"
    and unitedByGrace giftRevoked remainsUnited :: "'e \<Rightarrow> bool"
  assumes "unitedByGrace body"
      "\<not> giftRevoked body"
      "(\<forall> x. unitedByGrace x \<longrightarrow> \<not> giftRevoked x \<longrightarrow> remainsUnited x)"
  shows "remainsUnited body"
  using assms by blast

lemma separation_of_soul_and_body_does_not_prevent_each_from_remaining_united_to_the_word:
  fixes soul body word :: "'e"
    and unitedTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> unitedTo soul body"
      "unitedTo soul word"
      "unitedTo body word"
  shows "\<not> unitedTo soul body \<and> (\<exists> x. unitedTo soul x \<and> unitedTo body x)"
  using assms by blast

lemma death_excludes_actual_human_composition_during_the_interval:
  fixes interval :: "'e"
    and soulInformsBody humanWithoutQualification :: "'e \<Rightarrow> bool"
  assumes "\<not> soulInformsBody interval"
      "(\<forall> t. humanWithoutQualification t \<longrightarrow> soulInformsBody t)"
  shows "\<not> humanWithoutQualification interval"
  using assms by blast

lemma one_hypostasis_can_persist_across_the_loss_of_living_organization:
  fixes living dead :: "'e"
    and hypostasis :: "'e \<Rightarrow> 'f"
    and animated :: "'e \<Rightarrow> bool"
  assumes "hypostasis living = hypostasis dead"
      "animated living"
      "\<not> animated dead"
  shows "hypostasis living = hypostasis dead \<and> living \<noteq> dead"
  using assms by metis

lemma the_passage_into_death_and_the_state_of_separation_have_different_causal_descriptions:
  fixes dying dead :: "'e"
    and bearsSuffering privation instrumentallyEffective :: "'e \<Rightarrow> bool"
  assumes "bearsSuffering dying"
      "privation dead"
      "(\<forall> x. bearsSuffering x \<longrightarrow> instrumentallyEffective x)"
  shows "instrumentallyEffective dying \<and> privation dead"
  using assms by blast

lemma burial_as_a_sign_of_real_death_can_also_figure_baptism:
  fixes burial :: "'e"
    and indicatesDeath baptismalFigure :: "'e \<Rightarrow> bool"
  assumes "indicatesDeath burial"
      "baptismalFigure burial"
  shows "(\<exists> x. indicatesDeath x \<and> baptismalFigure x)"
  using assms by blast

lemma devotion_and_attestation_can_both_qualify_the_act_of_burial:
  fixes burial :: "'e"
    and witnessesDeath showsDevotion :: "'e \<Rightarrow> bool"
  assumes "witnessesDeath burial"
      "showsDevotion burial"
  shows "(\<exists> x. witnessesDeath x \<and> showsDevotion x)"
  using assms by blast

lemma real_death_does_not_entail_the_putrefaction_that_normally_follows:
  fixes body :: "'e"
    and dead putrefies :: "'e \<Rightarrow> bool"
  assumes "dead body"
      "\<not> putrefies body"
  shows "\<not> ((\<forall> x. dead x \<longrightarrow> putrefies x))"
  using assms by blast

lemma one_whole_day_and_two_nights_are_distinguished_from_three_whole_days:
  fixes wholeDays nights :: "nat"
  assumes "wholeDays = 1"
      "nights = 2"
  shows "wholeDays < 3 \<and> wholeDays + nights = 3"
  using assms by simp

end
