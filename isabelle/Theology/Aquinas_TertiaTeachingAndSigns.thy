theory Aquinas_TertiaTeachingAndSigns
  imports Aquinas_TertiaBaptismAndTemptation
begin

lemma priority_in_the_proclamation_is_compatible_with_a_later_universal_mission:
  fixes israel nations :: "'e"
    and preachedToInitially preachedToLater :: "'e \<Rightarrow> bool"
  assumes "preachedToInitially israel"
      "preachedToLater nations"
      "\<not> preachedToInitially nations"
  shows "((\<exists> x. preachedToInitially x)) \<and> ((\<exists> y. preachedToLater y \<and> \<not> preachedToInitially y))"
  using assms by blast

lemma private_offense_is_insufficient_to_defeat_a_teaching_required_for_the_common_good:
  fixes teaching :: "'e"
    and requiredForCommonSalvation causesOffense shouldOmit :: "'e \<Rightarrow> bool"
  assumes "requiredForCommonSalvation teaching"
      "causesOffense teaching"
      "(\<forall> x. requiredForCommonSalvation x \<longrightarrow> \<not> shouldOmit x)"
  shows "causesOffense teaching \<and> \<not> shouldOmit teaching"
  using assms by blast

lemma limited_initial_instruction_can_serve_an_intention_of_public_disclosure:
  fixes disciples crowd :: "'e"
    and initiallyTaught transmitsTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and teaching :: "'e"
  assumes "initiallyTaught teaching disciples"
      "transmitsTo disciples crowd"
  shows "(\<exists> intermediaries. initiallyTaught teaching intermediaries \<and> transmitsTo intermediaries crowd)"
  using assms by blast

lemma a_teacher_can_reach_later_readers_through_the_writing_of_disciples:
  fixes christ disciple reader :: "'e"
    and teaches writesFor :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "teaches christ disciple"
      "writesFor disciple reader"
  shows "(\<exists> x. teaches christ x \<and> writesFor x reader)"
  using assms by blast

lemma a_sign_can_support_teaching_whose_object_exceeds_a_human_demonstration:
  fixes sign :: "'e"
    and teaching :: "'f"
    and attests :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and beyondNaturalDemonstration :: "'f \<Rightarrow> bool"
  assumes "attests sign teaching"
      "beyondNaturalDemonstration teaching"
  shows "(\<exists> t. beyondNaturalDemonstration t \<and> (\<exists> s. attests s t))"
  using assms by blast

lemma instrumental_human_action_does_not_displace_the_principal_divine_cause:
  fixes humanAct divinePower miracle :: "'e"
    and instrumentOf produces :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "instrumentOf humanAct divinePower"
      "produces divinePower miracle"
      "(\<forall> x y z. instrumentOf x y \<longrightarrow> produces y z \<longrightarrow> produces x z)"
  shows "produces humanAct miracle \<and> produces divinePower miracle"
  using assms by blast

lemma public_signs_confirm_a_public_teaching_when_both_are_present:
  fixes infancy ministry :: "'e"
    and teachingIsPublic signsFittingForTeaching :: "'e \<Rightarrow> bool"
  assumes "\<not> teachingIsPublic infancy"
      "teachingIsPublic ministry"
      "(\<forall> x. signsFittingForTeaching x \<longleftrightarrow> teachingIsPublic x)"
  shows "\<not> signsFittingForTeaching infancy \<and> signsFittingForTeaching ministry"
  using assms by blast

lemma the_kind_manner_and_teaching_of_a_sign_are_distinct_sources_of_testimony:
  fixes sign :: "'e"
    and exceedsCreatedPower worksByOwnAuthority confirmsDivineTeaching warrantsTestimony :: "'e \<Rightarrow> bool"
  assumes "exceedsCreatedPower sign"
      "worksByOwnAuthority sign"
      "confirmsDivineTeaching sign"
      "(\<forall> x. exceedsCreatedPower x \<longrightarrow> worksByOwnAuthority x \<longrightarrow> confirmsDivineTeaching x \<longrightarrow> warrantsTestimony x)"
  shows "warrantsTestimony sign"
  using assms by blast

lemma a_liberation_can_signify_a_wider_victory_than_the_particular_case:
  fixes liberation :: "'e"
    and removesDemonicOppression manifestsVictory :: "'e \<Rightarrow> bool"
  assumes "removesDemonicOppression liberation"
      "(\<forall> x. removesDemonicOppression x \<longrightarrow> manifestsVictory x)"
  shows "manifestsVictory liberation"
  using assms by blast

lemma a_sign_in_the_heavens_tests_the_scope_of_the_creators_power:
  fixes star earth :: "'e"
    and celestial terrestrial subjectToDivinePower :: "'e \<Rightarrow> bool"
  assumes "celestial star \<and> subjectToDivinePower star"
      "terrestrial earth \<and> subjectToDivinePower earth"
  shows "((\<exists> x. celestial x \<and> subjectToDivinePower x)) \<and> ((\<exists> x. terrestrial x \<and> subjectToDivinePower x))"
  using assms by blast

lemma a_particular_bodily_healing_can_be_a_sign_of_a_universal_spiritual_end:
  fixes work :: "'e"
    and recipient :: "'f"
    and healsBodily :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and signifiesSpiritualSalvation :: "'e \<Rightarrow> bool"
  assumes "healsBodily work recipient"
      "(\<forall> act person. healsBodily act person \<longrightarrow> signifiesSpiritualSalvation act)"
  shows "((\<exists> x. healsBodily work x)) \<and> signifiesSpiritualSalvation work"
  using assms by blast

lemma works_in_nonrational_creation_extend_the_visible_range_of_a_sign:
  fixes human tree :: "'e"
    and rational affectedBySign :: "'e \<Rightarrow> bool"
  assumes "rational human \<and> affectedBySign human"
      "\<not> rational tree \<and> affectedBySign tree"
  shows "((\<exists> x. rational x \<and> affectedBySign x)) \<and> ((\<exists> y. \<not> rational y \<and> affectedBySign y))"
  using assms by blast

lemma a_foreseen_good_can_sustain_endurance_of_a_difficult_means:
  fixes disciple :: "'e"
    and glimpsesGlory desiresEnd canEndurePath :: "'e \<Rightarrow> bool"
  assumes "glimpsesGlory disciple"
      "(\<forall> x. glimpsesGlory x \<longrightarrow> desiresEnd x)"
      "(\<forall> x. desiresEnd x \<longrightarrow> canEndurePath x)"
  shows "canEndurePath disciple"
  using assms by blast

lemma a_temporary_manifestation_of_brightness_need_not_be_a_permanent_bodily_gift:
  fixes appearance :: "'e"
    and genuineGloriousLight permanentlyInheres :: "'e \<Rightarrow> bool"
  assumes "genuineGloriousLight appearance"
      "\<not> permanentlyInheres appearance"
  shows "\<not> ((\<forall> x. genuineGloriousLight x \<longrightarrow> permanentlyInheres x))"
  using assms by blast

lemma witnesses_from_before_and_after_the_incarnation_support_one_testimony:
  fixes moses peter :: "'e"
    and representsEarlier representsLater witness :: "'e \<Rightarrow> bool"
  assumes "representsEarlier moses \<and> witness moses"
      "representsLater peter \<and> witness peter"
  shows "((\<exists> x. representsEarlier x \<and> witness x)) \<and> ((\<exists> y. representsLater y \<and> witness y))"
  using assms by blast

lemma the_same_natural_sonship_can_ground_adoption_in_grace_and_in_glory:
  fixes baptism mountain :: "'e"
    and manifestsNaturalSonship graceSign glorySign :: "'e \<Rightarrow> bool"
  assumes "manifestsNaturalSonship baptism \<and> graceSign baptism"
      "manifestsNaturalSonship mountain \<and> glorySign mountain"
  shows "((\<exists> x. manifestsNaturalSonship x \<and> graceSign x)) \<and> ((\<exists> y. manifestsNaturalSonship y \<and> glorySign y))"
  using assms by blast

end
