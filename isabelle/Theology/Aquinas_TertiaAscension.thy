theory Aquinas_TertiaAscension
  imports Aquinas_TertiaRising
begin

lemma a_glorified_body_is_assigned_a_place_fitting_its_condition:
  fixes christ :: "'e"
    and heaven :: "'f"
    and glorious :: "'e \<Rightarrow> bool"
    and fits :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and appropriateEnd :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "glorious christ"
      "fits heaven christ"
      "(\<forall> x p. glorious x \<longrightarrow> fits p x \<longrightarrow> appropriateEnd x p)"
  shows "appropriateEnd christ heaven"
  using assms by blast

lemma the_nature_that_ascends_and_the_power_by_which_it_ascends_can_differ:
  fixes humanity divinity :: "'e"
    and undergoesLocalMotion sourceOfPower :: "'e \<Rightarrow> bool"
  assumes "undergoesLocalMotion humanity"
      "sourceOfPower divinity"
      "\<not> undergoesLocalMotion divinity"
  shows "undergoesLocalMotion humanity \<and> sourceOfPower divinity \<and> \<not> undergoesLocalMotion divinity"
  using assms by blast

lemma the_power_of_the_glorified_soul_provides_an_intrinsic_cause_of_bodily_ascent:
  fixes body :: "'e"
    and obedientToSoul soulWillsAscent canAscendByOwnPower :: "'e \<Rightarrow> bool"
  assumes "obedientToSoul body"
      "soulWillsAscent body"
      "(\<forall> x. obedientToSoul x \<longrightarrow> soulWillsAscent x \<longrightarrow> canAscendByOwnPower x)"
  shows "canAscendByOwnPower body"
  using assms by blast

lemma the_rank_of_christian_glory_enters_the_claim_of_heavenly_precedence:
  fixes christ other :: "'e"
    and exceedsInGlory aboveInPlace :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "exceedsInGlory christ other"
      "(\<forall> x y. exceedsInGlory x y \<longrightarrow> aboveInPlace x y)"
  shows "aboveInPlace christ other"
  using assms by blast

lemma superiority_over_spiritual_creatures_belongs_to_the_personal_union:
  fixes christ angel :: "'e"
    and graceOfUnion :: "'e \<Rightarrow> bool"
    and exceedsCreatureInDignity :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and creature :: "'e \<Rightarrow> bool"
  assumes "graceOfUnion christ"
      "creature angel"
      "(\<forall> x y. graceOfUnion x \<longrightarrow> creature y \<longrightarrow> exceedsCreatureInDignity x y)"
  shows "exceedsCreatureInDignity christ angel"
  using assms by blast

lemma the_heads_entry_gives_the_members_a_reason_for_hope:
  fixes head member :: "'e"
    and entersGlory :: "'e \<Rightarrow> bool"
    and unitedTo hopesToFollow :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "entersGlory head"
      "unitedTo member head"
      "(\<forall> x y. unitedTo x y \<longrightarrow> entersGlory y \<longrightarrow> hopesToFollow x y)"
  shows "hopesToFollow member head"
  using assms by blast

lemma sitting_can_name_stability_and_judicial_authority:
  fixes christ :: "'e"
    and stableInGlory judicialPower saidToSit :: "'e \<Rightarrow> bool"
  assumes "stableInGlory christ"
      "judicialPower christ"
      "(\<forall> x. stableInGlory x \<longrightarrow> judicialPower x \<longrightarrow> saidToSit x)"
  shows "saidToSit christ"
  using assms by blast

lemma an_order_of_origin_is_compatible_with_equality_of_divine_nature:
  fixes father son :: "'e"
    and natureOf :: "'e \<Rightarrow> 'f"
    and fromPerson :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "fromPerson son father"
      "natureOf son = natureOf father"
  shows "(\<exists> x y. fromPerson x y \<and> natureOf x = natureOf y)"
  using assms by blast

lemma honor_of_the_assumed_humanity_follows_the_identity_of_its_personal_bearer:
  fixes word incarnate :: "'e"
    and receivesDivineHonor :: "'e \<Rightarrow> bool"
  assumes "incarnate = word"
      "receivesDivineHonor word"
  shows "receivesDivineHonor incarnate"
  using assms by metis

lemma a_unique_personal_prerogative_cannot_be_distributed_to_every_blessed_creature:
  fixes christ other :: "'e"
    and sitsAtRightHand :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. sitsAtRightHand x \<longrightarrow> x = christ)"
      "other \<noteq> christ"
  shows "\<not> sitsAtRightHand other"
  using assms by blast

lemma truth_justice_and_jurisdiction_jointly_qualify_a_judge:
  fixes son :: "'e"
    and knowsTruth just hasAuthority qualifiedToJudge :: "'e \<Rightarrow> bool"
  assumes "knowsTruth son"
      "just son"
      "hasAuthority son"
      "(\<forall> x. knowsTruth x \<longrightarrow> just x \<longrightarrow> hasAuthority x \<longrightarrow> qualifiedToJudge x)"
  shows "qualifiedToJudge son"
  using assms by blast

lemma a_visible_judge_can_be_seen_without_all_witnesses_seeing_the_divine_essence:
  fixes witness :: "'e"
    and seesHumanForm seesDivineEssence :: "'e \<Rightarrow> bool"
  assumes "seesHumanForm witness"
      "\<not> seesDivineEssence witness"
  shows "\<not> ((\<forall> x. seesHumanForm x \<longrightarrow> seesDivineEssence x))"
  using assms by blast

lemma justice_can_award_judicial_power_by_merit_in_addition_to_a_prior_title:
  fixes christ :: "'e"
    and entitledByUnion meritsOffice possessesOffice :: "'e \<Rightarrow> bool"
  assumes "entitledByUnion christ"
      "meritsOffice christ"
      "(\<forall> x. meritsOffice x \<longrightarrow> possessesOffice x)"
  shows "entitledByUnion christ \<and> possessesOffice christ"
  using assms by blast

lemma authority_over_a_human_end_includes_deeds_ordered_to_that_end:
  fixes christ :: "'e"
    and deed :: "'f"
    and hasAuthorityOverEnd :: "'e \<Rightarrow> bool"
    and relatesToHumanEnd :: "'f \<Rightarrow> bool"
    and judges :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "hasAuthorityOverEnd christ"
      "relatesToHumanEnd deed"
      "(\<forall> x d. hasAuthorityOverEnd x \<longrightarrow> relatesToHumanEnd d \<longrightarrow> judges x d)"
  shows "judges christ deed"
  using assms by blast

lemma events_not_yet_complete_can_prevent_a_final_public_assessment_of_their_effects:
  fixes deed :: "'e"
    and effectsPending completeAssessment finalJudgmentOfEffects :: "'e \<Rightarrow> bool"
  assumes "effectsPending deed"
      "(\<forall> x. effectsPending x \<longrightarrow> \<not> completeAssessment x)"
      "(\<forall> x. finalJudgmentOfEffects x \<longrightarrow> completeAssessment x)"
  shows "\<not> finalJudgmentOfEffects deed"
  using assms by blast

lemma judgment_of_angelic_ministry_and_original_angelic_retribution_have_different_respects:
  fixes christ :: "'e"
    and judgesMinistryAsMan assignsOriginalRewardAsWord :: "'e \<Rightarrow> bool"
  assumes "judgesMinistryAsMan christ"
      "assignsOriginalRewardAsWord christ"
  shows "(\<exists> x. judgesMinistryAsMan x \<and> assignsOriginalRewardAsWord x)"
  using assms by blast

end
