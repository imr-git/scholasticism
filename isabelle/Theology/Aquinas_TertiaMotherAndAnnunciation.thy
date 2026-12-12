theory Aquinas_TertiaMotherAndAnnunciation
  imports Personal_Union
begin

lemma a_special_prenatal_privilege_is_inferred_by_comparison_with_the_precursors:
  fixes mary jeremiah :: "'e"
    and prenatalGrace :: "'e \<Rightarrow> bool"
    and greaterPrivilege :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "prenatalGrace jeremiah"
      "greaterPrivilege mary jeremiah"
      "(\<forall> x y. greaterPrivilege x y \<longrightarrow> prenatalGrace y \<longrightarrow> prenatalGrace x)"
  shows "prenatalGrace mary"
  using assms by blast

lemma sanctification_in_the_stated_sense_requires_a_rational_subject:
  fixes beforeAnimation :: "'e"
    and rationalSubject receivesSanctifyingGrace :: "'e \<Rightarrow> bool"
  assumes "\<not> rationalSubject beforeAnimation"
      "(\<forall> s. receivesSanctifyingGrace s \<longrightarrow> rationalSubject s)"
  shows "\<not> receivesSanctifyingGrace beforeAnimation"
  using assms by blast

lemma restraint_of_a_disposition_and_its_removal_are_distinct:
  fixes early later :: "'e"
    and dispositionPresent issuesInFault removed :: "'e \<Rightarrow> bool"
  assumes "dispositionPresent early"
      "\<not> issuesInFault early"
      "removed later"
      "(\<forall> x. removed x \<longrightarrow> \<not> dispositionPresent x)"
  shows "(dispositionPresent early \<and> \<not> issuesInFault early) \<and> \<not> dispositionPresent later"
  using assms by blast

lemma the_preparation_for_divine_motherhood_excludes_actual_fault_in_the_proposed_account:
  fixes mary :: "'e"
    and chosenMother fittinglyPrepared commitsActualFault :: "'e \<Rightarrow> bool"
  assumes "chosenMother mary"
      "(\<forall> x. chosenMother x \<longrightarrow> fittinglyPrepared x)"
      "(\<forall> x. fittinglyPrepared x \<longrightarrow> \<not> commitsActualFault x)"
  shows "\<not> commitsActualFault mary"
  using assms by blast

lemma proximity_to_christ_as_source_of_grace_orders_the_compared_participations:
  fixes mary other :: "'e"
    and closerToChrist fullerGrace :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "closerToChrist mary other"
      "(\<forall> x y. closerToChrist x y \<longrightarrow> fullerGrace x y)"
  shows "fullerGrace mary other"
  using assms by blast

lemma a_prenatal_sign_requires_interpretation_before_it_can_establish_sanctification:
  fixes john :: "'e"
    and prenatalSign expresslyPromisedSpirit propheticGrace sanctified :: "'e \<Rightarrow> bool"
  assumes "prenatalSign john"
      "expresslyPromisedSpirit john"
      "(\<forall> x. prenatalSign x \<longrightarrow> expresslyPromisedSpirit x \<longrightarrow> propheticGrace x)"
      "(\<forall> x. propheticGrace x \<longrightarrow> sanctified x)"
  shows "sanctified john"
  using assms by blast

lemma the_exemplar_of_spiritual_birth_unites_a_virginal_source_and_a_real_birth:
  fixes birth :: "'e"
    and virginal bodilyBirth signifiesEcclesialBirth :: "'e \<Rightarrow> bool"
  assumes "virginal birth"
      "bodilyBirth birth"
      "(\<forall> x. virginal x \<longrightarrow> bodilyBirth x \<longrightarrow> signifiesEcclesialBirth x)"
  shows "signifiesEcclesialBirth birth"
  using assms by blast

lemma the_restorer_of_integrity_is_fittingly_born_without_impairing_maternal_integrity:
  fixes birth :: "'e"
    and missionOfHealing honorsMother fittinglyPreservesIntegrity :: "'e \<Rightarrow> bool"
  assumes "missionOfHealing birth"
      "honorsMother birth"
      "(\<forall> x. missionOfHealing x \<longrightarrow> honorsMother x \<longrightarrow> fittinglyPreservesIntegrity x)"
  shows "fittinglyPreservesIntegrity birth"
  using assms by blast

lemma an_exclusive_dedication_is_inconsistent_with_the_proposed_subsequent_use:
  fixes mary :: "'e"
    and dedicatedExclusively subsequentIntercourse :: "'e \<Rightarrow> bool"
  assumes "dedicatedExclusively mary"
      "(\<forall> x. dedicatedExclusively x \<longrightarrow> \<not> subsequentIntercourse x)"
  shows "\<not> subsequentIntercourse mary"
  using assms by blast

lemma a_prior_desire_and_a_later_joint_vow_are_compatible:
  fixes earlier later :: "'e"
    and desiresVirginity unconditionalVow jointVow :: "'e \<Rightarrow> bool"
  assumes "desiresVirginity earlier"
      "\<not> unconditionalVow earlier"
      "jointVow later"
      "(\<forall> x. jointVow x \<longrightarrow> unconditionalVow x)"
  shows "(desiresVirginity earlier \<and> \<not> unconditionalVow earlier) \<and> unconditionalVow later"
  using assms by blast

lemma virginity_and_betrothal_can_jointly_honor_two_states:
  fixes mary :: "'e"
    and virgin betrothed honorsVirginity honorsMarriage :: "'e \<Rightarrow> bool"
  assumes "virgin mary"
      "betrothed mary"
      "(\<forall> x. virgin x \<longrightarrow> honorsVirginity x)"
      "(\<forall> x. betrothed x \<longrightarrow> honorsMarriage x)"
  shows "honorsVirginity mary \<and> honorsMarriage mary"
  using assms by blast

lemma a_real_conjugal_bond_can_exist_without_its_subsequent_bodily_exercise:
  fixes marriage :: "'e"
    and joinedInConsent trueBond consummated :: "'e \<Rightarrow> bool"
  assumes "joinedInConsent marriage"
      "(\<forall> x. joinedInConsent x \<longrightarrow> trueBond x)"
      "\<not> consummated marriage"
  shows "trueBond marriage \<and> \<not> consummated marriage"
  using assms by blast

lemma announcing_a_mission_allows_understanding_to_precede_voluntary_assent:
  fixes mary :: "'e"
    and receivesMessage understandsMission ableToAssentKnowingly :: "'e \<Rightarrow> bool"
  assumes "receivesMessage mary"
      "(\<forall> x. receivesMessage x \<longrightarrow> understandsMission x)"
      "(\<forall> x. understandsMission x \<longrightarrow> ableToAssentKnowingly x)"
  shows "ableToAssentKnowingly mary"
  using assms by blast

lemma angelic_mediation_connects_the_sender_to_the_recipient:
  fixes god angel mary :: "'e"
    and sendsAnnouncer bearsMessageTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "sendsAnnouncer god angel"
      "bearsMessageTo angel mary"
  shows "(\<exists> messenger. sendsAnnouncer god messenger \<and> bearsMessageTo messenger mary)"
  using assms by blast

lemma a_visible_annunciation_fits_the_news_of_a_visible_incarnation:
  fixes apparition :: "'e"
    and perceptible announcesBodilyAdvent fittingSign :: "'e \<Rightarrow> bool"
  assumes "perceptible apparition"
      "announcesBodilyAdvent apparition"
      "(\<forall> x. perceptible x \<longrightarrow> announcesBodilyAdvent x \<longrightarrow> fittingSign x)"
  shows "fittingSign apparition"
  using assms by blast

lemma the_order_of_the_announcement_prepares_the_final_assent:
  fixes greeting instruction assurance :: "'e"
    and precedes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "precedes greeting instruction"
      "precedes instruction assurance"
      "(\<forall> x y z. precedes x y \<longrightarrow> precedes y z \<longrightarrow> precedes x z)"
  shows "precedes greeting assurance"
  using assms by blast

end
