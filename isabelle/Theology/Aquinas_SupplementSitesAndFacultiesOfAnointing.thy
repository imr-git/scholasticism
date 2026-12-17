theory Aquinas_SupplementSitesAndFacultiesOfAnointing
  imports Aquinas_SupplementEligibilityForAnointing
begin

lemma the_presence_of_the_soul_throughout_the_body_requires_anointing_everywhere_only_under_a_spatial_transfer_rule:
  fixes soulPresent requiresAnointing :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. soulPresent p)"
      "(\<forall> p. soulPresent p \<longrightarrow> requiresAnointing p)"
  shows "(\<forall> p. requiresAnointing p)"
  using assms by blast

lemma a_general_fever_demands_treatment_at_every_affected_site_only_if_each_site_requires_local_application:
  fixes affected applyThere :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. affected p)"
      "(\<forall> p. affected p \<longrightarrow> applyThere p)"
  shows "(\<forall> p. applyThere p)"
  using assms by blast

lemma whole_body_immersion_supports_whole_body_anointing_only_if_material_extent_transfers_between_signs:
  fixes wetInBaptism oiledInAnointing :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. wetInBaptism p)"
      "(\<forall> p. wetInBaptism p \<longrightarrow> oiledInAnointing p)"
  shows "(\<forall> p. oiledInAnointing p)"
  using assms by blast

lemma a_part_outside_the_prescribed_sites_refutes_whole_body_application_in_the_received_rite:
  fixes otherPart :: "'e"
    and rituallyAnointed prescribedSite :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. rituallyAnointed p \<longrightarrow> prescribedSite p)"
      "\<not> prescribedSite otherPart"
  shows "\<not> ((\<forall> p. rituallyAnointed p))"
  using assms by blast

lemma presence_by_essence_and_localization_of_a_power_need_not_be_coextensive:
  fixes otherPart :: "'e"
    and soulByEssence organOfRelevantPower :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. soulByEssence p)"
      "\<not> organOfRelevantPower otherPart"
  shows "\<not> ((\<forall> p. soulByEssence p \<longrightarrow> organOfRelevantPower p))"
  using assms by blast

lemma a_diseases_origin_and_its_affected_region_can_give_different_locations_for_treatment:
  fixes origin other :: "'e"
    and affected siteOfApplication :: "'e \<Rightarrow> bool"
  assumes "affected origin \<and> affected other"
      "siteOfApplication origin \<and> \<not> siteOfApplication other"
  shows "siteOfApplication origin \<and> \<not> ((\<forall> p. affected p \<longrightarrow> siteOfApplication p))"
  using assms by blast

lemma the_contact_rule_for_washing_does_not_carry_over_to_a_remedy_addressed_to_an_origin:
  fixes otherPart :: "'e"
    and washed cleanByWashing treatedByOil healedByRemedy :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. cleanByWashing p \<longrightarrow> washed p)"
      "healedByRemedy otherPart \<and> \<not> treatedByOil otherPart"
  shows "((\<forall> p. cleanByWashing p \<longrightarrow> washed p)) \<and> \<not> ((\<forall> p. healedByRemedy p \<longrightarrow> treatedByOil p))"
  using assms by blast

lemma placing_every_immediate_root_in_the_heart_would_require_anointing_there_under_the_medical_analogy:
  fixes heart :: "'e"
    and immediateRoot shouldAnoint :: "'e \<Rightarrow> bool"
  assumes "immediateRoot heart"
      "(\<forall> p. immediateRoot p \<longrightarrow> shouldAnoint p)"
  shows "shouldAnoint heart"
  using assms by blast

lemma the_head_anointing_of_entrants_yields_a_parallel_for_departure_only_if_the_same_good_requires_the_same_sign:
  fixes entrant departing :: "'e"
    and needsPurity anointsHead :: "'e \<Rightarrow> bool"
  assumes "needsPurity entrant \<and> needsPurity departing"
      "anointsHead entrant"
      "(\<forall> x y. needsPurity x \<longrightarrow> needsPurity y \<longrightarrow> anointsHead x \<longrightarrow> anointsHead y)"
  shows "anointsHead departing"
  using assms by blast

lemma a_site_associated_with_strong_desire_enters_the_objection_through_a_greatest_intensity_rule:
  fixes site :: "'e"
    and strongDesire appropriateSite :: "'e \<Rightarrow> bool"
  assumes "strongDesire site"
      "(\<forall> p. strongDesire p \<longrightarrow> appropriateSite p)"
  shows "appropriateSite site"
  using assms by blast

lemma the_use_of_a_member_in_a_wrong_act_extends_anointing_to_all_such_members_only_under_an_unqualified_rule:
  fixes feet other :: "'e"
    and instrumentOfAction receivesAnointing :: "'e \<Rightarrow> bool"
  assumes "instrumentOfAction feet \<and> instrumentOfAction other"
      "receivesAnointing feet"
      "(\<forall> p q. instrumentOfAction p \<longrightarrow> instrumentOfAction q \<longrightarrow> receivesAnointing p \<longrightarrow> receivesAnointing q)"
  shows "receivesAnointing other"
  using assms by blast

datatype site_of_anointing = EyeSite | EarSite | NostrilSite | MouthSite | HandSite | FootSite | LoinSite
datatype custom_of_anointing = SensesAlone | WithFeet | WithFeetAndLoins

fun sensory_site where
  "sensory_site FootSite = False" | "sensory_site LoinSite = False" | "sensory_site _ = True"
fun observed_site where
  "observed_site c FootSite = (c \<noteq> SensesAlone)" |
  "observed_site c LoinSite = (c = WithFeetAndLoins)" | "observed_site c _ = True"

lemma the_common_sites_are_exactly_the_five_sensory_organs_across_the_reported_customs:
  "(\<forall>c. observed_site c s) \<longleftrightarrow> sensory_site s"
proof
  assume "\<forall>c. observed_site c s"
  then have "observed_site SensesAlone s" by simp
  then show "sensory_site s" by (cases s) auto
next
  assume "sensory_site s"
  then show "\<forall>c. observed_site c s" by (cases s) auto
qed

lemma a_remote_source_of_the_whole_body_does_not_replace_the_sensory_origin_of_an_image_in_thought:
  fixes thought :: "'e"
    and involvesImage hasSensoryOrigin :: "'e \<Rightarrow> bool"
  assumes "involvesImage thought"
      "(\<forall> x. involvesImage x \<longrightarrow> hasSensoryOrigin x)"
  shows "hasSensoryOrigin thought"
  using assms by blast

lemma a_site_of_possible_defilement_can_mark_purification_without_being_the_site_used_to_mark_initial_acquisition:
  fixes site :: "'e"
    and associatedWithDefilement markedAtDeparture markedAtEntry :: "'e \<Rightarrow> bool"
  assumes "associatedWithDefilement site"
      "(\<forall> p. associatedWithDefilement p \<longrightarrow> markedAtDeparture p)"
      "\<not> markedAtEntry site"
  shows "markedAtDeparture site \<and> \<not> markedAtEntry site"
  using assms by blast

lemma a_site_connected_with_appetite_can_be_customary_without_becoming_the_primary_cognitive_root:
  fixes loins :: "'e"
    and usedBySome appetitiveSite primaryCognitiveRoot :: "'e \<Rightarrow> bool"
  assumes "usedBySome loins"
      "appetitiveSite loins"
      "(\<forall> p. appetitiveSite p \<longrightarrow> \<not> primaryCognitiveRoot p)"
  shows "usedBySome loins \<and> \<not> primaryCognitiveRoot loins"
  using assms by blast

lemma an_exception_for_ritual_decorum_defeats_a_rule_covering_every_bodily_instrument_of_action:
  fixes excludedPart :: "'e"
    and instrumentOfAction anointed :: "'e \<Rightarrow> bool"
  assumes "instrumentOfAction excludedPart"
      "\<not> anointed excludedPart"
  shows "\<not> ((\<forall> p. instrumentOfAction p \<longrightarrow> anointed p))"
  using assms by blast

lemma absence_of_a_member_prevents_the_rite_only_if_the_designated_site_is_absolutely_required:
  fixes person :: "'e"
    and part :: "'f"
    and hasPart :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and eligible :: "'e \<Rightarrow> bool"
  assumes "\<not> hasPart person part"
      "(\<forall> x. eligible x \<longrightarrow> hasPart x part)"
  shows "\<not> eligible person"
  using assms by blast

lemma lack_of_outward_fault_through_sight_excludes_the_sign_only_under_an_exclusively_outward_reading_of_the_words:
  fixes person :: "'e"
    and outwardVisualFault receivesEyeAnointing :: "'e \<Rightarrow> bool"
  assumes "\<not> outwardVisualFault person"
      "(\<forall> x. receivesEyeAnointing x \<longrightarrow> outwardVisualFault x)"
  shows "\<not> receivesEyeAnointing person"
  using assms by blast

lemma retaining_eligibility_under_physical_loss_keeps_the_required_parts_of_the_rite_in_scope:
  fixes person :: "'e"
    and requiredSite :: "'f \<Rightarrow> bool"
    and eligible :: "'e \<Rightarrow> bool"
    and owesSite :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "eligible person"
      "(\<forall> x p. eligible x \<longrightarrow> requiredSite p \<longrightarrow> owesSite x p)"
  shows "(\<forall> p. requiredSite p \<longrightarrow> owesSite person p)"
  using assms by blast

end
