theory Adam_The_Davidic_Promise_And_The_Two_Kinds_Of_Descent
  imports Lombard_Sanctification_And_Divine_Agency_Arguments Bodily_Vision_Inquiry_And_Assent_At_The_Annunciation
begin

lemma a_contrast_of_heavenly_and_earthly_origin_excludes_shared_matter_only_if_both_descriptions_answer_the_material_question:
  fixes heavenly earthlyMatter :: "'p \<Rightarrow> bool"
    and christ :: "'p"
  assumes "heavenly christ"
    "\<forall> p. heavenly p \<longrightarrow> \<not> earthlyMatter p"
  shows "\<not> earthlyMatter christ"
  using assms by blast

lemma an_earthly_bodily_origin_can_accompany_the_heavenly_agency_to_which_paul_refers:
  fixes materialEarthly powerFromHeaven calledHeavenly :: "'p \<Rightarrow> bool"
    and christ :: "'p"
  assumes "materialEarthly christ"
    "powerFromHeaven christ"
    "\<forall> p. powerFromHeaven p \<longrightarrow> calledHeavenly p"
  shows "(materialEarthly christ \<and> calledHeavenly christ) \<and> \<not> (\<forall> p. calledHeavenly p \<longrightarrow> \<not> materialEarthly p)"
  using assms by blast

lemma the_proposal_of_earth_in_place_of_descended_matter_depends_on_choosing_every_detail_by_the_greatest_wonder:
  fixes moreWonderful preferred :: "'m \<Rightarrow> 'm \<Rightarrow> bool"
    and earth human :: "'m"
  assumes "moreWonderful earth human"
    "\<forall> a b. moreWonderful a b \<longrightarrow> preferred a b"
  shows "preferred earth human"
  using assms by blast

lemma the_incarnation_as_an_article_of_faith_is_evaluated_by_its_redemptive_end_without_a_rule_maximizing_public_wonder:
  fixes believed confirms manifest servesHealing fitting :: "'e \<Rightarrow> bool"
    and embodiment sign :: "'e"
  assumes "believed embodiment \<and> \<not> manifest embodiment"
    "confirms sign"
    "\<forall> e. confirms e \<longrightarrow> manifest e"
    "servesHealing embodiment"
    "\<forall> e. servesHealing e \<longrightarrow> fitting e"
  shows "fitting embodiment \<and> \<not> (\<forall> e. believed e \<longrightarrow> manifest e)"
proof -
  have prior: "manifest sign \<and> \<not> (\<forall>e. believed e \<longrightarrow> manifest e)" by (rule an_event_proposed_as_an_object_of_faith_need_not_have_the_publicity_required_of_a_sign_confirming_faith[where objectOfFaith=believed and confirms=confirms and publiclyManifest=manifest and birth=embodiment and sign=sign, OF assms(1-3)])
  from prior assms(4,5) show ?thesis by blast
qed

lemma taking_every_material_descendant_to_share_in_adams_fault_would_exclude_every_material_link_to_the_sinless_christ:
  fixes descended contracts :: "'p \<Rightarrow> bool"
    and christ :: "'p"
  assumes "\<not> contracts christ"
    "\<forall> p. descended p \<longrightarrow> contracts p"
  shows "\<not> descended christ"
  using assms by blast

lemma a_common_bodily_lineage_does_not_in_aquinass_account_transmit_fault_apart_from_the_further_manner_of_origin:
  fixes material seminal inherits :: "'p \<Rightarrow> bool"
    and christ :: "'p"
  assumes "material christ"
    "\<not> seminal christ"
    "\<forall> p. inherits p \<longrightarrow> seminal p"
  shows "(material christ \<and> \<not> inherits christ) \<and> \<not> (\<forall> p. material p \<longrightarrow> inherits p)"
  using assms by blast

lemma the_descent_named_in_hebrews_extends_from_abraham_to_adam_by_transitivity_of_lineage:
  fixes descends :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and christ abraham adam :: "'p"
  assumes "descends christ abraham"
    "descends abraham adam"
    "\<forall> x y z. descends x y \<longrightarrow> descends y z \<longrightarrow> descends x z"
  shows "descends christ adam"
  using assms by blast

lemma faustuss_objection_turns_a_genealogy_ending_with_joseph_into_an_exclusive_condition_for_davidic_origin:
  fixes davidic generatedByJoseph :: "'p \<Rightarrow> bool"
    and christ :: "'p"
  assumes "\<not> generatedByJoseph christ"
    "\<forall> p. davidic p \<longrightarrow> generatedByJoseph p"
  shows "\<not> davidic christ"
  using assms by blast

lemma augustines_answer_to_faustus_allows_matthews_marital_genealogy_and_davidic_flesh_received_through_mary:
  fixes davidic listed fromMale :: "'p \<Rightarrow> bool"
    and mother :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and mary joseph christ :: "'p"
  assumes "davidic mary \<and> davidic joseph"
    "listed joseph"
    "mother mary christ"
    "\<forall> p c. davidic p \<longrightarrow> mother p c \<longrightarrow> davidic c"
    "\<not> fromMale christ"
  shows "(listed joseph \<and> davidic christ) \<and> \<not> (\<forall> p. davidic p \<longrightarrow> fromMale p)"
proof -
  have written: "(listed joseph \<and> davidic joseph) \<and> davidic christ" by (rule a_davidic_mother_can_transmit_descent_to_her_child_without_a_second_descent_through_joseph[where davidic=davidic and listed=listed and mother=mother and mary=mary and joseph=joseph and jesus=christ, OF assms(1-4)])
  have maternal: "davidic mary" using assms(1) by blast
  have transfer: "\<forall>c p. mother p c \<longrightarrow> davidic p \<longrightarrow> davidic c" using assms(4) by blast
  have prior: "davidic christ \<and> \<not> (\<forall>p. davidic p \<longrightarrow> fromMale p)"
    by (rule davidic_material_descent_is_compatible_with_absence_of_a_human_father_at_conception[where mary=mary and child=christ and davidic=davidic and fromMaleSeed=fromMale and takesFlesh="\<lambda>c p. mother p c", OF maternal assms(3) transfer assms(5)])
  from written prior show ?thesis by blast
qed

lemma the_kinship_of_mary_and_elizabeth_would_exclude_davidic_descent_only_given_an_exclusivity_of_families:
  fixes relatedToAaron davidic :: "'p \<Rightarrow> bool"
    and mary :: "'p"
  assumes "relatedToAaron mary"
    "\<forall> p. relatedToAaron p \<longrightarrow> \<not> davidic p"
  shows "\<not> davidic mary"
  using assms by blast

lemma intermarriage_makes_connection_to_the_priestly_line_compatible_with_descent_from_the_royal_line:
  fixes parent :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and royal priestly relatedRoyal relatedPriestly :: "'p \<Rightarrow> bool"
    and person father mother :: "'p"
  assumes "parent father person \<and> parent mother person"
    "royal father \<and> priestly mother"
    "\<forall> p c. royal p \<longrightarrow> parent p c \<longrightarrow> relatedRoyal c"
    "\<forall> p c. priestly p \<longrightarrow> parent p c \<longrightarrow> relatedPriestly c"
  shows "(relatedRoyal person \<and> relatedPriestly person) \<and> \<not> (\<forall> p. relatedPriestly p \<longrightarrow> \<not> relatedRoyal p)"
  using assms by blast

lemma the_jechoniah_objection_requires_christ_to_occupy_the_same_kind_of_throne_that_jeremiah_excludes:
  fixes descendant takesThrone :: "'p \<Rightarrow> bool"
    and christ :: "'p"
  assumes "takesThrone christ"
    "\<forall> p. descendant p \<longrightarrow> \<not> takesThrone p"
  shows "\<not> descendant christ"
  using assms by blast

lemma the_absence_of_a_temporal_successor_to_jechoniah_need_not_exclude_descendants_or_the_kingship_professed_in_john:
  fixes descendant worldlyKing reigns :: "'p \<Rightarrow> bool"
    and christ :: "'p"
  assumes "descendant christ"
    "\<forall> p. descendant p \<longrightarrow> \<not> worldlyKing p"
    "reigns christ"
  shows "(descendant christ \<and> reigns christ \<and> \<not> worldlyKing christ) \<and> \<not> (\<forall> p. reigns p \<longrightarrow> worldlyKing p)"
  using assms by blast

lemma the_pauline_qualification_according_to_the_flesh_assigns_davidic_descent_to_the_human_origin:
  fixes namedOfDavidsSeed bodilyDescent :: "'p \<Rightarrow> bool"
    and christ :: "'p"
  assumes "namedOfDavidsSeed christ"
    "\<forall> p. namedOfDavidsSeed p \<longrightarrow> bodilyDescent p"
  shows "bodilyDescent christ"
  using assms by blast

end
