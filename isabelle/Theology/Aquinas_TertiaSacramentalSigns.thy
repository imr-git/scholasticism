theory Aquinas_TertiaSacramentalSigns
  imports Aquinas_TertiaAscension
begin

lemma predication_by_relation_to_holiness_includes_a_specific_sign_relation:
  fixes rite reality :: "'e"
    and signifies orderedToHoly :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and holy :: "'e \<Rightarrow> bool"
  assumes "signifies rite reality"
      "holy reality"
      "(\<forall> x y. signifies x y \<longrightarrow> holy y \<longrightarrow> orderedToHoly x y)"
  shows "(\<exists> y. holy y \<and> orderedToHoly rite y)"
  using assms by blast

lemma the_object_of_a_sacramental_sign_is_holy_as_sanctifying:
  fixes rite :: "'e"
    and effect :: "'f"
    and signifies :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and sanctifies holy :: "'f \<Rightarrow> bool"
  assumes "signifies rite effect"
      "sanctifies effect"
      "(\<forall> x. sanctifies x \<longrightarrow> holy x)"
  shows "(\<exists> x. signifies rite x \<and> holy x \<and> sanctifies x)"
  using assms by blast

lemma one_sacrament_refers_to_cause_present_effect_and_final_end:
  fixes rite :: "'e"
    and passion grace glory :: "'f"
    and signifies :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "signifies rite passion"
      "signifies rite grace"
      "signifies rite glory"
  shows "(\<exists> s. signifies s passion \<and> signifies s grace \<and> signifies s glory)"
  using assms by blast

lemma instruction_suited_to_human_knowing_begins_with_a_sensible_sign:
  fixes rite :: "'e"
    and ordinaryHumanSign sensible conveysSpiritualGood :: "'e \<Rightarrow> bool"
  assumes "ordinaryHumanSign rite"
      "(\<forall> x. ordinaryHumanSign x \<longrightarrow> sensible x)"
      "conveysSpiritualGood rite"
  shows "sensible rite \<and> conveysSpiritualGood rite"
  using assms by blast

lemma institution_determines_the_material_of_a_sign_with_a_divinely_assigned_effect:
  fixes rite :: "'e"
    and water :: "'f"
    and institutedMatter properMatter :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "institutedMatter rite water"
      "(\<forall> x y. institutedMatter x y \<longrightarrow> properMatter x y)"
  shows "(\<exists> material. properMatter rite material)"
  using assms by blast

lemma words_can_specify_one_of_several_possible_meanings_of_one_material_sign:
  fixes water :: "'e"
    and cleansing cooling :: "'f"
    and suggests specifies :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "suggests water cleansing"
      "suggests water cooling"
      "specifies water cleansing"
      "cleansing \<noteq> cooling"
  shows "((\<exists> x y. suggests water x \<and> suggests water y \<and> x \<noteq> y)) \<and> specifies water cleansing"
  using assms by blast

lemma if_words_determine_the_species_a_change_of_that_determination_changes_the_rite:
  fixes first second :: "'e"
    and signification :: "'e \<Rightarrow> 'f"
    and sameSacramentalSpecies :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "signification first \<noteq> signification second"
      "(\<forall> x y. sameSacramentalSpecies x y \<longrightarrow> signification x = signification y)"
  shows "\<not> sameSacramentalSpecies first second"
  using assms by blast

lemma a_verbal_change_preserving_intended_meaning_differs_from_a_substantial_change:
  fixes incidental substantial :: "'e"
    and preservesMeaning aimsAtChurchRite validChange :: "'e \<Rightarrow> bool"
  assumes "preservesMeaning incidental \<and> aimsAtChurchRite incidental"
      "\<not> preservesMeaning substantial"
      "(\<forall> x. preservesMeaning x \<longrightarrow> aimsAtChurchRite x \<longrightarrow> validChange x)"
      "(\<forall> x. validChange x \<longrightarrow> preservesMeaning x)"
  shows "validChange incidental \<and> \<not> validChange substantial"
  using assms by blast

lemma a_sensible_remedy_can_address_both_human_cognition_and_habituation:
  fixes sign :: "'e"
    and accessibleThroughSenses directsBodilyPractice fitsHumanNeed :: "'e \<Rightarrow> bool"
  assumes "accessibleThroughSenses sign"
      "directsBodilyPractice sign"
      "(\<forall> x. accessibleThroughSenses x \<longrightarrow> directsBodilyPractice x \<longrightarrow> fitsHumanNeed x)"
  shows "fitsHumanNeed sign"
  using assms by blast

lemma an_orderly_state_without_an_injury_has_no_need_of_a_remedy_as_remedy:
  fixes innocence :: "'e"
    and injured needsHealingSacrament :: "'e \<Rightarrow> bool"
  assumes "\<not> injured innocence"
      "(\<forall> x. needsHealingSacrament x \<longrightarrow> injured x)"
  shows "\<not> needsHealingSacrament innocence"
  using assms by blast

lemma faith_in_a_future_savior_can_be_expressed_through_a_prospective_sign:
  fixes fathers :: "'e"
    and promise :: "'f"
    and trustsFuture signifiesFaithBy :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "trustsFuture fathers promise"
      "(\<forall> x y. trustsFuture x y \<longrightarrow> signifiesFaithBy x y)"
  shows "(\<exists> x. trustsFuture fathers x \<and> signifiesFaithBy fathers x)"
  using assms by blast

lemma prospective_and_retrospective_reference_distinguish_two_signs_of_one_event:
  fixes earlier later :: "'e"
    and christEvent :: "'f"
    and anticipates recalls :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "anticipates earlier christEvent"
      "recalls later christEvent"
  shows "(\<exists> x. anticipates earlier x \<and> recalls later x)"
  using assms by blast

lemma a_sacrament_specific_help_can_add_a_determination_to_grace_in_common:
  fixes person :: "'e"
    and sacramentalEnd :: "'f"
    and hasGrace :: "'e \<Rightarrow> bool"
    and assistedToward :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "hasGrace person"
      "assistedToward person sacramentalEnd"
  shows "(\<exists> x. hasGrace x \<and> assistedToward x sacramentalEnd)"
  using assms by blast

lemma the_same_rite_can_contain_grace_as_sign_and_as_instrument:
  fixes rite :: "'e"
    and grace :: "'f"
    and signifies instrumentallyCauses :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "signifies rite grace"
      "instrumentallyCauses rite grace"
  shows "(\<exists> x. signifies x grace \<and> instrumentallyCauses x grace)"
  using assms by blast

lemma an_instrumental_power_can_be_exercised_without_being_a_permanent_natural_form:
  fixes instrument :: "'e"
    and movedByPrincipal actsInstrumentally permanentOwnForm :: "'e \<Rightarrow> bool"
  assumes "movedByPrincipal instrument"
      "(\<forall> x. movedByPrincipal x \<longrightarrow> actsInstrumentally x)"
      "\<not> permanentOwnForm instrument"
  shows "actsInstrumentally instrument \<and> \<not> permanentOwnForm instrument"
  using assms by blast

lemma a_joined_instrument_mediates_action_on_a_separate_instrument:
  fixes divinity humanity rite :: "'e"
    and moves :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "moves divinity humanity"
      "moves humanity rite"
  shows "(\<exists> intermediary. moves divinity intermediary \<and> moves intermediary rite)"
  using assms by blast

lemma faith_can_reach_a_future_event_without_an_earlier_external_rite_being_its_instrument:
  fixes oldRite :: "'e"
    and signifiesFuturePassion instrumentalEffectFromPastPassion :: "'e \<Rightarrow> bool"
  assumes "signifiesFuturePassion oldRite"
      "(\<forall> x. signifiesFuturePassion x \<longrightarrow> \<not> instrumentalEffectFromPastPassion x)"
  shows "\<not> instrumentalEffectFromPastPassion oldRite"
  using assms by blast

lemma a_distinctive_mark_can_designate_a_person_for_divine_worship:
  fixes believer :: "'e"
    and publiclyMarked appointedToCult :: "'e \<Rightarrow> bool"
  assumes "publiclyMarked believer"
      "(\<forall> x. publiclyMarked x \<longrightarrow> appointedToCult x)"
  shows "(\<exists> x. publiclyMarked x \<and> appointedToCult x)"
  using assms by blast

lemma receiving_and_giving_in_worship_are_two_uses_of_a_spiritual_power:
  fixes recipient minister :: "'e"
    and canReceive canConfer spiritualPower :: "'e \<Rightarrow> bool"
  assumes "canReceive recipient"
      "canConfer minister"
      "(\<forall> x. canReceive x \<or> canConfer x \<longrightarrow> spiritualPower x)"
  shows "spiritualPower recipient \<and> spiritualPower minister"
  using assms by blast

lemma participation_in_christian_worship_points_to_the_priesthood_of_its_head:
  fixes believer :: "'e"
    and hasCharacter deputedToChristianCult participatesInChristsPriesthood :: "'e \<Rightarrow> bool"
  assumes "hasCharacter believer"
      "(\<forall> x. hasCharacter x \<longrightarrow> deputedToChristianCult x)"
      "(\<forall> x. deputedToChristianCult x \<longrightarrow> participatesInChristsPriesthood x)"
  shows "participatesInChristsPriesthood believer"
  using assms by blast

lemma an_operative_designation_belongs_to_the_power_from_which_the_act_proceeds:
  fixes character :: "'e"
    and faculty :: "'f"
    and ordersToOperation :: "'e \<Rightarrow> bool"
    and subjectForOperativeMark :: "'f \<Rightarrow> bool"
    and seatedIn :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "ordersToOperation character"
      "subjectForOperativeMark faculty"
      "(\<forall> x f. ordersToOperation x \<longrightarrow> subjectForOperativeMark f \<longrightarrow> seatedIn x f)"
  shows "seatedIn character faculty"
  using assms by blast

lemma a_permanent_priesthood_and_an_incorruptible_subject_ground_indelibility:
  fixes mark :: "'e"
    and derivesFromEternalPriesthood subjectPersists indelible :: "'e \<Rightarrow> bool"
  assumes "derivesFromEternalPriesthood mark"
      "subjectPersists mark"
      "(\<forall> x. derivesFromEternalPriesthood x \<longrightarrow> subjectPersists x \<longrightarrow> indelible x)"
  shows "indelible mark"
  using assms by blast

lemma the_three_sacramental_designations_are_distinguished_by_their_offices:
  fixes baptism confirmation orders :: "'e"
    and deputesForWorship imprints :: "'e \<Rightarrow> bool"
  assumes "deputesForWorship baptism"
      "deputesForWorship confirmation"
      "deputesForWorship orders"
      "(\<forall> x. deputesForWorship x \<longrightarrow> imprints x)"
  shows "imprints baptism \<and> imprints confirmation \<and> imprints orders"
  using assms by blast

end
