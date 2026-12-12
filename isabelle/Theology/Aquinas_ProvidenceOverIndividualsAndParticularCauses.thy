theory Aquinas_ProvidenceOverIndividualsAndParticularCauses
  imports Aquinas_PrudentCommandAndTheOrderToAnEnd
begin

lemma chance_would_be_excluded_if_an_event_provided_for_in_any_respect_could_not_be_accidental_in_any_respect:
  fixes meeting :: "'kind"
    and fortuitous provided :: "'kind \<Rightarrow> bool"
  assumes "fortuitous meeting"
    "\<forall> e. provided e \<longrightarrow> \<not> fortuitous e"
  shows "\<not> (\<forall> e. provided e)"
  using assms by auto

lemma an_unprevented_harm_requires_a_limit_of_power_or_of_care_only_if_everywise_provider_prevents_every_harm_in_its_charge:
  fixes evilEvent :: "'kind"
    and prevented preventable caredFor :: "'kind \<Rightarrow> bool"
  assumes "\<not> prevented evilEvent"
    "\<forall> e. caredFor e \<longrightarrow> preventable e \<longrightarrow> prevented e"
  shows "\<not> preventable evilEvent \<or> \<not> caredFor evilEvent"
  using assms(2)[rule_format,of evilEvent] assms(1) by blast

lemma a_necessary_event_would_be_outside_providence_if_all_provision_had_the_object_of_human_deliberation:
  fixes event :: "'kind"
    and necessary deliberable provided :: "'kind \<Rightarrow> bool"
  assumes "necessary event"
    "\<forall> e. necessary e \<longrightarrow> \<not> deliberable e"
    "\<forall> e. provided e \<longrightarrow> deliberable e"
  shows "\<not> provided event"
  using assms by auto

lemma the_expressions_left_to_ones_own_counsel_and_given_over_to_desire_exclude_providence_only_under_a_common_reading_of_leaving:
  fixes chooser wrongdoer :: "'kind"
    and selfCounsel permittedFault leftUnruled :: "'kind \<Rightarrow> bool"
  assumes "selfCounsel chooser"
    "permittedFault wrongdoer"
    "\<forall> p. selfCounsel p \<longrightarrow> leftUnruled p"
    "\<forall> p. permittedFault p \<longrightarrow> leftUnruled p"
  shows "leftUnruled chooser \<and> leftUnruled wrongdoer"
  using assms by auto

lemma the_argument_from_the_oxen_excludes_irrational_creatures_only_with_a_generalization_of_the_negative:
  fixes ox :: "'kind"
    and animal governed :: "'kind \<Rightarrow> bool"
  assumes "animal ox"
    "\<not> governed ox"
    "\<forall> x. animal x \<longrightarrow> (governed x \<longrightarrow> governed ox)"
  shows "(\<forall> x. animal x \<longrightarrow> \<not> governed x) \<and> \<not> (\<forall> x. governed x)"
  using assms by auto

lemma wisdoms_reach_to_both_extremes_combines_with_its_ordering_of_all_to_include_the_least:
  fixes least :: "'kind"
    and existsAsCreature ordered governed :: "'kind \<Rightarrow> bool"
  assumes "existsAsCreature least"
    "\<forall> x. existsAsCreature x \<longrightarrow> ordered x"
    "\<forall> x. ordered x \<longrightarrow> governed x"
  shows "ordered least \<and> governed least"
  using assms by auto

lemma the_causality_of_both_species_and_individuals_extends_providence_to_this_perishable_creature:
  fixes thisAnimal :: "'kind"
    and singular creature caused ordered :: "'kind \<Rightarrow> bool"
  assumes "singular thisAnimal"
    "\<forall> x. singular x \<longrightarrow> creature x"
    "\<forall> x. creature x \<longrightarrow> caused x"
    "\<forall> x. caused x \<longrightarrow> ordered x"
  shows "ordered thisAnimal \<and> \<not> (\<forall> x. singular x \<longrightarrow> \<not> ordered x)"
  using singulars_fall_under_providence[where singular=singular and creature=creature and caused=caused and orderedToEnd=ordered, OF assms(2-4)] assms(1) by blast

lemma a_species_level_rule_and_exceptional_provision_for_humans_leave_open_which_individual_animal_encounters_are_provided:
  fixes traveler spider :: "'kind"
    and individual animal intellectuallyShares particularCare :: "'kind \<Rightarrow> bool"
  assumes "individual traveler \<and> intellectuallyShares traveler"
    "individual spider \<and> animal spider \<and> \<not> intellectuallyShares spider"
    "\<forall> x. individual x \<longrightarrow> (particularCare x \<longleftrightarrow> intellectuallyShares x)"
  shows "particularCare traveler \<and> \<not> particularCare spider \<and> \<not> (\<forall> x. individual x \<longrightarrow> particularCare x)"
  using assms by auto

lemma a_product_known_singularly_falls_within_the_makers_art_when_the_knowledge_is_productive:
  fixes individual :: "'kind"
    and known inCreativeArt ordered :: "'kind \<Rightarrow> bool"
  assumes "known individual"
    "\<forall> x. known x \<longrightarrow> inCreativeArt x"
    "\<forall> x. inCreativeArt x \<longrightarrow> ordered x"
  shows "inCreativeArt individual \<and> ordered individual"
  using assms by auto

lemma a_particular_cause_can_be_impeded_by_another_inside_the_range_of_the_universal_cause:
  fixes interruption :: "'person"
    and occurs localAim universalOrder :: "'person \<Rightarrow> bool"
    and finite included :: "'kind \<Rightarrow> bool"
    and produces :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "occurs interruption \<and> \<not> localAim interruption"
    "\<forall> x. occurs x \<longrightarrow> (\<exists> c. finite c \<and> produces c x)"
    "\<forall> c. finite c \<longrightarrow> included c"
    "\<forall> c x. included c \<longrightarrow> produces c x \<longrightarrow> universalOrder x"
  shows "\<not> localAim interruption \<and> universalOrder interruption"
  using an_interfering_natural_cause_remains_within_a_universal_cause_that_includes_every_particular_cause[where event=interruption and occurs=occurs and withinOrder=universalOrder and particular=finite and withinUniversal=included and produces=produces, OF assms(2-4)] assms(1) by blast

lemma the_two_servants_can_meet_at_one_destination_without_either_foreseeing_the_meeting:
  fixes first second :: "'person"
    and meetingPlace :: "'kind"
    and destination :: "'person \<Rightarrow> 'kind"
    and expectsMeeting :: "'person \<Rightarrow> bool"
  assumes "destination first = meetingPlace \<and> destination second = meetingPlace"
    "\<not> expectsMeeting first \<and> \<not> expectsMeeting second"
  shows "destination first = destination second \<and> \<not> expectsMeeting first \<and> \<not> expectsMeeting second"
  using assms by auto

lemma permitting_the_occasion_of_a_good_need_not_make_the_fault_itself_a_good_to_be_chosen:
  fixes persecution :: "'person"
    and patience :: "'kind"
    and occasions :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and goodFruit :: "'kind \<Rightarrow> bool"
    and goodInItself :: "'person \<Rightarrow> bool"
  assumes "occasions persecution patience"
    "goodFruit patience"
    "\<not> goodInItself persecution"
  shows "\<not> (\<forall> a. (\<exists> f. occasions a f \<and> goodFruit f) \<longrightarrow> goodInItself a)"
  using the_patience_of_martyrs_can_be_a_good_fruit_of_persecution_without_conferring_goodness_on_the_persecution[where persecution=persecution and patience=patience and occasions=occasions and goodFruit=goodFruit and goodInItself=goodInItself, OF assms] by blast

lemma people_may_use_a_necessary_natural_order_that_the_creator_itself_establishes:
  fixes law :: "'kind"
    and usedByArt institutedByHuman institutedByCreator underProvidence :: "'kind \<Rightarrow> bool"
  assumes "usedByArt law \<and> \<not> institutedByHuman law"
    "institutedByCreator law"
    "\<forall> a. institutedByCreator a \<longrightarrow> underProvidence a"
  shows "underProvidence law \<and> \<not> (\<forall> a. underProvidence a \<longrightarrow> institutedByHuman a)"
  using assms by auto

lemma the_created_power_of_self_direction_can_be_causally_dependent_in_its_very_exercise:
  fixes chooser wrongdoer :: "'kind"
    and deliberates dependsOnFirst sustained sparedFromFault :: "'kind \<Rightarrow> bool"
  assumes "deliberates chooser"
    "\<forall> p. deliberates p \<longrightarrow> dependsOnFirst p"
    "\<not> sparedFromFault wrongdoer"
    "sustained wrongdoer"
  shows "(deliberates chooser \<and> dependsOnFirst chooser) \<and> \<not> (\<forall> p. \<not> sparedFromFault p \<longrightarrow> \<not> sustained p)"
  using assms by auto

lemma the_governance_of_an_individual_ox_does_not_imply_imputability_to_blame_or_reward:
  fixes ox :: "'kind"
    and governed free imputable :: "'kind \<Rightarrow> bool"
  assumes "governed ox"
    "\<not> free ox"
    "\<forall> x. imputable x \<longrightarrow> free x"
  shows "governed ox \<and> \<not> imputable ox \<and> \<not> (\<forall> x. governed x \<longrightarrow> imputable x)"
  using assms by auto

end
