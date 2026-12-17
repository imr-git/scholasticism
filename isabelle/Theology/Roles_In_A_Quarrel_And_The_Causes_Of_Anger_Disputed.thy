theory Roles_In_A_Quarrel_And_The_Causes_Of_Anger_Disputed
  imports Fidelity_And_Festal_Rest_Disputed Charity_And_Strife Moral_Anger_Effects
begin

lemma the_objection_from_isidore_moves_from_a_permissible_disputation_to_strife_through_an_assimilation_of_the_terms:
  fixes disputation rixa wrongful :: "'a \<Rightarrow> bool"
    and exchange :: "'a"
  assumes "disputation exchange"
    "\<not> wrongful exchange"
    "\<forall> a. disputation a \<longrightarrow> rixa a"
  shows "\<exists> a. rixa a \<and> \<not> wrongful a"
  using assms by blast

lemma the_objection_about_isaacs_servants_relies_on_assigning_the_disputed_action_to_his_household:
  fixes quarrel imputedToHousehold wrongful :: "'a \<Rightarrow> bool"
    and disputeAtWell :: "'a"
  assumes "quarrel disputeAtWell \<and> imputedToHousehold disputeAtWell"
    "\<forall> a. imputedToHousehold a \<longrightarrow> \<not> wrongful a"
  shows "\<exists> a. quarrel a \<and> \<not> wrongful a"
  using assms by blast

lemma an_exception_in_a_wider_class_supports_an_exception_in_a_subclass_only_when_an_instance_falls_in_both:
  fixes broadConflict privateQuarrel permissible :: "'a \<Rightarrow> bool"
    and caseAtIssue :: "'a"
  assumes "broadConflict caseAtIssue \<and> permissible caseAtIssue"
    "privateQuarrel caseAtIssue"
  shows "\<exists> a. privateQuarrel a \<and> permissible a"
  using assms by blast

lemma the_reading_of_galatians_applies_the_exclusion_language_to_strife_counted_among_the_works_of_the_flesh:
  fixes strifeAsCondemned excludes mortal :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. strifeAsCondemned a \<longrightarrow> excludes a"
    "\<forall> a. excludes a \<longrightarrow> mortal a"
  shows "\<forall> a. strifeAsCondemned a \<longrightarrow> mortal a"
  using assms by blast

lemma isidores_description_adds_dispositions_and_initiative_to_the_shared_feature_of_contradiction:
  fixes contradicts delightsInDispute habituallyQuarrels :: "'a \<Rightarrow> bool"
    and disagreement :: "'a"
  assumes "contradicts disagreement"
    "\<not> delightsInDispute disagreement"
    "\<forall> a. habituallyQuarrels a \<longrightarrow> delightsInDispute a"
  shows "contradicts disagreement \<and> \<not> habituallyQuarrels disagreement"
  using assms by blast

lemma being_the_recipient_of_a_quarrel_over_isaacs_well_does_not_assign_the_initiators_intention_to_the_servants:
  fixes involved intendsInjustice :: "'p \<Rightarrow> bool"
    and servant :: "'p"
  assumes "involved servant"
    "\<not> intendsInjustice servant"
  shows "\<not> (\<forall> p. involved p \<longrightarrow> intendsInjustice p)"
  using assms by (rule a_common_outward_description_does_not_identify_each_partys_intention)

lemma a_private_quarrel_lacks_the_public_capacity_presupposed_by_the_objectors_comparison:
  fixes privateQuarrel hasPublicCapacity meetsPublicDescription :: "'a \<Rightarrow> bool"
    and quarrel :: "'a"
  assumes "privateQuarrel quarrel"
    "\<forall> a. privateQuarrel a \<longrightarrow> \<not> hasPublicCapacity a"
    "\<forall> a. meetsPublicDescription a \<longrightarrow> hasPublicCapacity a"
  shows "\<not> meetsPublicDescription quarrel"
  using assms by blast

lemma the_objection_from_james_assigns_the_source_to_desire_and_treats_the_two_appetitive_faculties_as_exclusive_explanations:
  fixes fromDesire fromAnger :: "'a \<Rightarrow> bool"
    and quarrel :: "'a"
  assumes "fromDesire quarrel"
    "\<forall> a. fromDesire a \<longrightarrow> \<not> fromAnger a"
  shows "\<not> fromAnger quarrel"
  using assms by blast

lemma the_objection_from_boasting_relates_vainglory_to_quarrels_through_the_effect_of_self_exaltation:
  fixes boast occasionsWrangling occasionsStrife :: "'a \<Rightarrow> bool"
    and selfExaltation :: "'a"
  assumes "boast selfExaltation"
    "\<forall> a. boast a \<longrightarrow> occasionsWrangling a"
    "\<forall> a. occasionsWrangling a \<longrightarrow> occasionsStrife a"
  shows "occasionsStrife selfExaltation"
  using assms by blast

lemma the_inference_from_the_fools_lips_to_the_absence_of_anger_requires_distinct_dispositions_to_exclude_one_another:
  fixes foolish provokesStrife angry :: "'p \<Rightarrow> bool"
    and speaker :: "'p"
  assumes "foolish speaker"
    "\<forall> p. foolish p \<longrightarrow> provokesStrife p"
    "\<forall> p. foolish p \<longrightarrow> \<not> angry p"
  shows "provokesStrife speaker \<and> \<not> angry speaker"
  using assms by blast

lemma the_objection_relates_envy_to_strife_through_hatred_as_an_intermediate_source:
  fixes causalAncestor :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and envy hatred strife :: "'v"
  assumes "causalAncestor envy hatred"
    "causalAncestor hatred strife"
    "\<forall> x y z. causalAncestor x y \<longrightarrow> causalAncestor y z \<longrightarrow> causalAncestor x z"
  shows "causalAncestor envy strife"
  using assms by blast

lemma the_objection_connects_vainglory_to_strife_through_a_preexisting_intention_to_divide:
  fixes remoteSource :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and vainglory discord strife :: "'v"
  assumes "remoteSource vainglory discord"
    "remoteSource discord strife"
    "\<forall> x y z. remoteSource x y \<longrightarrow> remoteSource y z \<longrightarrow> remoteSource x z"
  shows "remoteSource vainglory strife"
  using assms by blast

lemma gregory_and_proverbs_supply_a_genealogy_and_a_description_of_the_angry_persons_tendency:
  fixes rootOfStrife associatedWithQuarrels :: "'v \<Rightarrow> bool"
    and anger :: "'v"
  assumes "rootOfStrife anger"
    "associatedWithQuarrels anger"
  shows "\<exists> v. rootOfStrife v \<and> associatedWithQuarrels v"
  using assms by blast

lemma the_remote_root_in_desire_and_the_immediate_source_in_anger_are_compatible:
  fixes rootedIn :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and immediate :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and strife anger desire :: "'v"
  assumes "immediate strife anger"
    "rootedIn anger desire"
    "\<forall> x y z. immediate x y \<longrightarrow> rootedIn y z \<longrightarrow> rootedIn x z"
  shows "immediate strife anger \<and> rootedIn strife desire"
  using assms by blast

lemma the_effect_of_boasting_can_be_mediated_by_an_appraisal_of_personal_injury:
  fixes readAsInjury provokesAnger occasionsQuarrel :: "'e \<Rightarrow> bool"
    and boast :: "'e"
  assumes "readAsInjury boast"
    "\<forall> e. readAsInjury e \<longrightarrow> provokesAnger e"
    "\<forall> e. provokesAnger e \<longrightarrow> occasionsQuarrel e"
  shows "occasionsQuarrel boast"
  using assms by blast

lemma angers_interference_with_the_exercise_of_judgment_explains_its_resemblance_to_folly:
  fixes disturbed sensoryImpediment judgesFreely :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "disturbed person"
    "\<forall> p. disturbed p \<longrightarrow> sensoryImpediment p"
    "\<forall> p. judgesFreely p \<longrightarrow> \<not> sensoryImpediment p"
  shows "\<not> judgesFreely person"
  using assms by (rule anger_can_disturb_judgment_indirectly)

lemma occasional_quarreling_from_hatred_leaves_its_formal_object_distinct_from_the_object_of_anger:
  fixes asEvil asRedress withoutQualification :: "'a \<Rightarrow> bool"
    and hatred anger :: "'a"
  assumes "asEvil hatred"
    "asRedress anger"
    "\<forall> a. asEvil a \<longrightarrow> withoutQualification a"
    "\<forall> a. asRedress a \<longrightarrow> \<not> withoutQualification a"
  shows "hatred \<noteq> anger"
  using assms by (rule hatred_and_anger_differ_in_formal_reason)

lemma a_remote_intention_to_produce_discord_does_not_determine_the_direct_source_of_every_intermediate_act:
  fixes directsToEnd elicits :: "'a \<Rightarrow> 'v"
    and act :: "'a"
    and vainglory anger :: "'v"
  assumes "directsToEnd act = vainglory"
    "elicits act = anger"
    "vainglory \<noteq> anger"
  shows "directsToEnd act \<noteq> elicits act"
  using assms by metis

end
