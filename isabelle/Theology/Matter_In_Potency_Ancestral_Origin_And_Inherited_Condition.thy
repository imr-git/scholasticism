theory Matter_In_Potency_Ancestral_Origin_And_Inherited_Condition
  imports Legal_Filiation_The_Evangelists_Lists_And_Bodily_Presence
begin

lemma taking_flesh_from_the_virgin_requires_material_already_flesh_only_under_a_premise_of_unchanged_form:
  fixes source alreadyFlesh blood :: "'m \<Rightarrow> bool"
    and matter :: "'m"
  assumes "source matter"
    "\<forall> m. source m \<longrightarrow> alreadyFlesh m"
    "\<forall> m. alreadyFlesh m \<longrightarrow> \<not> blood m"
  shows "\<not> blood matter"
  using assms by blast

lemma matter_potentially_flesh_can_account_for_the_result_without_removal_of_an_actual_integral_part:
  fixes ableToBecomeFlesh integral removableWithoutLoss :: "'m \<Rightarrow> bool"
    and matter part :: "'m"
  assumes "ableToBecomeFlesh matter \<and> \<not> integral matter"
    "integral part"
    "\<forall> m. integral m \<longrightarrow> \<not> removableWithoutLoss m"
  shows "(ableToBecomeFlesh matter \<and> \<not> integral matter) \<and> \<not> removableWithoutLoss part"
  using assms by blast

lemma using_eves_formation_to_identify_the_material_of_the_incarnation_requires_the_same_material_in_both_miracles:
  fixes miraculous fromBone :: "'e \<Rightarrow> bool"
    and eve christ :: "'e"
  assumes "miraculous eve \<and> fromBone eve"
    "miraculous christ"
    "\<forall> a b. miraculous a \<longrightarrow> miraculous b \<longrightarrow> fromBone a \<longrightarrow> fromBone b"
  shows "fromBone christ"
  using assms by blast

lemma adams_special_status_as_a_principle_of_human_nature_prevents_the_rib_example_from_determining_marys_material_contribution:
  fixes materialProvided specialReserve :: "'p \<Rightarrow> bool"
    and adam mary :: "'p"
  assumes "materialProvided adam \<and> specialReserve adam"
    "materialProvided mary \<and> \<not> specialReserve mary"
  shows "(materialProvided adam \<and> materialProvided mary) \<and> \<not> (\<forall> p. materialProvided p \<longrightarrow> specialReserve p)"
  using assms by blast

lemma sharing_the_human_species_requires_the_same_material_preparation_only_if_the_mode_of_preparation_is_fixed_by_species:
  fixes species :: "'b \<Rightarrow> 's"
    and usualPreparation :: "'b \<Rightarrow> bool"
    and christ other :: "'b"
  assumes "species christ = species other"
    "usualPreparation other"
    "\<forall> a b. species a = species b \<longrightarrow> usualPreparation b \<longrightarrow> usualPreparation a"
  shows "usualPreparation christ"
  using assms by blast

lemma the_difference_between_matter_prepared_for_a_form_and_what_is_discarded_limits_the_objections_comparison:
  fixes prepared discarded furnished :: "'m \<Rightarrow> bool"
    and source residue :: "'m"
  assumes "prepared source \<and> furnished source"
    "discarded residue"
    "\<forall> m. discarded m \<longrightarrow> \<not> prepared m"
  shows "(furnished source \<and> prepared source) \<and> \<not> prepared residue"
  using assms by blast

lemma damascenes_description_joins_maternal_origin_and_rational_animation_in_the_same_assumed_flesh:
  fixes receivedFromMary rationallyAnimated :: "'b \<Rightarrow> bool"
    and flesh :: "'b"
  assumes "receivedFromMary flesh \<and> rationallyAnimated flesh"
  shows "\<exists> b. receivedFromMary b \<and> rationallyAnimated b"
  using assms by blast

lemma augustines_reference_to_bodily_substance_implies_a_designated_parcel_in_adam_only_on_a_stronger_reading_of_in:
  fixes bodilyOrigin designatedParcel :: "'p \<Rightarrow> bool"
    and ancestor :: "'p"
  assumes "bodilyOrigin ancestor"
    "\<forall> p. bodilyOrigin p \<longrightarrow> designatedParcel p"
  shows "designatedParcel ancestor"
  using assms by blast

lemma ancestral_preparation_can_explain_a_material_origin_without_forming_this_body_by_the_ancestors_immediate_agency:
  fixes ancestralCause immediateAgent materialStored :: "'p \<Rightarrow> bool"
    and adam :: "'p"
  assumes "ancestralCause adam"
    "\<not> immediateAgent adam"
    "\<not> materialStored adam"
  shows "(ancestralCause adam \<and> \<not> immediateAgent adam) \<and> \<not> (\<forall> p. ancestralCause p \<longrightarrow> materialStored p)"
  using assms by blast

lemma the_phrase_seed_of_david_does_not_by_its_grammar_identify_a_numerically_permanent_piece_of_matter:
  fixes namedSeed permanentParcel :: "'p \<Rightarrow> bool"
    and david :: "'p"
  assumes "namedSeed david"
    "\<forall> p. namedSeed p \<longrightarrow> permanentParcel p"
  shows "permanentParcel david"
  using assms by blast

lemma mary_can_mediate_davidic_descent_without_transmitting_a_permanent_parcel_from_david:
  fixes child mary david :: "'p"
    and descended sameParcel :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "descended child mary"
    "descended mary david"
    "\<forall> x y z. descended x y \<longrightarrow> descended y z \<longrightarrow> descended x z"
    "\<not> sameParcel child david"
  shows "(descended child mary \<and> descended child david) \<and> \<not> sameParcel child david"
proof -
  have prior: "descended child david \<and> \<not> sameParcel child david" by (rule mediated_descent_need_not_preserve_a_designated_portion_of_matter[where christ=child and mary=mary and ancestor=david and descendsFrom=descended and containsSameParcel=sameParcel, OF assms])
  from assms(1) prior show ?thesis by blast
qed

lemma the_objector_makes_a_permanent_piece_of_matter_a_necessary_condition_of_human_kinship:
  fixes humanKin sameMatter :: "'p \<Rightarrow> bool"
    and child :: "'p"
  assumes "humanKin child"
    "\<forall> p. humanKin p \<longrightarrow> sameMatter p"
  shows "sameMatter child"
  using assms by blast

lemma a_difference_of_remote_material_source_does_not_defeat_kinship_grounded_in_species_and_proximate_origin:
  fixes commonSpecies proximate sameRemote kin :: "'p \<Rightarrow> bool"
    and child :: "'p"
  assumes "commonSpecies child"
    "proximate child"
    "\<not> sameRemote child"
    "\<forall> p. commonSpecies p \<longrightarrow> proximate p \<longrightarrow> kin p"
  shows "kin child \<and> \<not> (\<forall> p. kin p \<longrightarrow> sameRemote p)"
  using assms by blast

lemma augustines_asymmetry_of_ancestral_presence_allows_a_property_to_be_ruled_out_by_the_comparison_with_other_descendants:
  fixes inChrist inOthers :: "'m \<Rightarrow> bool"
    and asParcel :: "'m"
  assumes "\<forall> m. inChrist m \<longrightarrow> inOthers m"
    "\<not> inOthers asParcel"
  shows "\<not> inChrist asParcel"
  using assms by blast

end
