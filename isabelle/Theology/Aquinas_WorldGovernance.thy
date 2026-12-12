theory Aquinas_WorldGovernance
  imports Aquinas_Paradise
begin

lemma creation_by_the_highest_good_entails_direction_to_completion:
  fixes creature :: "'e"
    and producedByGood orderedToCompletion governed :: "'e \<Rightarrow> bool"
  assumes "producedByGood creature"
      "(\<forall> x. producedByGood x \<longrightarrow> orderedToCompletion x)"
      "(\<forall> x. orderedToCompletion x \<longrightarrow> governed x)"
  shows "governed creature"
  using assms by blast

lemma the_universal_final_good_transcends_created_goods:
  fixes finalGood :: "'e"
    and created participates goodByEssence :: "'e \<Rightarrow> bool"
  assumes "goodByEssence finalGood"
      "(\<forall> x. created x \<longrightarrow> participates x)"
      "(\<forall> x. participates x \<longrightarrow> \<not> goodByEssence x)"
  shows "\<not> created finalGood"
  using assms by blast

lemma a_plurality_of_coordinators_requires_unity_of_direction:
  fixes agents :: "'e"
    and concordant coordinatedByOne pluralGovernance :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. pluralGovernance x \<longrightarrow> concordant x)"
      "(\<forall> x. concordant x \<longrightarrow> coordinatedByOne x)"
      "pluralGovernance agents"
  shows "coordinatedByOne agents"
  using assms by blast

lemma conservation_and_communication_of_goodness_are_distinct_effects:
  fixes creature neighbor :: "'e"
    and remainsGood communicates imitatesBeingGood imitatesCausingGood :: "'e \<Rightarrow> bool"
    and movesToGood :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "remainsGood creature"
      "movesToGood creature neighbor"
      "(\<forall> x. remainsGood x \<longrightarrow> imitatesBeingGood x)"
      "(\<forall> x y. movesToGood x y \<longrightarrow> communicates x)"
      "(\<forall> x. communicates x \<longrightarrow> imitatesCausingGood x)"
  shows "imitatesBeingGood creature \<and> imitatesCausingGood creature"
  using assms by blast

lemma every_created_being_falls_within_the_order_to_the_divine_good:
  fixes created orderedToGood governed :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. created x \<longrightarrow> orderedToGood x)"
      "(\<forall> x. orderedToGood x \<longrightarrow> governed x)"
  shows "\<not> ((\<exists> x. created x \<and> \<not> governed x))"
  using assms by blast

lemma immediate_providence_and_delegated_execution_are_compatible:
  fixes pupil neighbor :: "'e"
    and directlyPlanned instructed teacherFor :: "'e \<Rightarrow> bool"
    and guides :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x. directlyPlanned x)"
      "instructed pupil"
      "(\<forall> x. instructed x \<longrightarrow> teacherFor x)"
      "(\<forall> x. teacherFor x \<longrightarrow> guides x neighbor)"
  shows "directlyPlanned neighbor \<and> guides pupil neighbor"
  using assms by blast

lemma an_event_outside_one_particular_order_can_remain_in_universal_order:
  fixes event :: "'e"
    and particularOrder other :: "'f"
    and within :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and universal :: "'e \<Rightarrow> bool"
  assumes "\<not> within event particularOrder"
      "within event other"
      "(\<forall> e c. within e c \<longrightarrow> universal e)"
  shows "\<not> within event particularOrder \<and> universal event"
  using assms by blast

lemma voluntary_pursuit_of_a_good_presupposes_the_universal_order:
  fixes action :: "'e"
    and freelyChosen seeksApparentGood takesPartInOrder :: "'e \<Rightarrow> bool"
  assumes "freelyChosen action"
      "(\<forall> x. freelyChosen x \<longrightarrow> seeksApparentGood x)"
      "(\<forall> x. seeksApparentGood x \<longrightarrow> takesPartInOrder x)"
  shows "takesPartInOrder action"
  using assms by blast

lemma participated_existence_requires_continued_causation:
  fixes creature :: "'e"
    and participates existsNow dependsNow :: "'e \<Rightarrow> bool"
    and sourceActive :: "'e \<Rightarrow> bool"
  assumes "participates creature"
      "existsNow creature"
      "(\<forall> x. participates x \<longrightarrow> existsNow x \<longrightarrow> dependsNow x)"
      "(\<forall> x. dependsNow x \<longrightarrow> sourceActive x)"
  shows "sourceActive creature"
  using assms by blast

lemma secondary_preservation_presupposes_the_first_preserving_cause:
  fixes first secondary effect :: "'e"
    and conserves :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and sustaining :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "conserves secondary effect"
      "sustaining first secondary"
      "(\<forall> x y z. sustaining x y \<longrightarrow> conserves y z \<longrightarrow> conserves x z)"
  shows "conserves first effect \<and> conserves secondary effect"
  using assms by blast

lemma withdrawal_of_the_gift_of_being_would_leave_no_subsisting_effect:
  fixes creature :: "'e"
    and existsNow sustained :: "'e \<Rightarrow> bool"
    and canWithdraw :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. existsNow x \<longrightarrow> sustained x)"
      "canWithdraw creature"
  shows "canWithdraw creature \<and> (\<not> sustained creature \<longrightarrow> \<not> existsNow creature)"
  using assms by blast

lemma natural_corruption_and_supernatural_manifestation_do_not_entail_annihilation:
  fixes annihilated naturalAnnihilation extraordinaryAnnihilation :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. annihilated x \<longrightarrow> naturalAnnihilation x \<or> extraordinaryAnnihilation x)"
      "(\<forall> x. \<not> naturalAnnihilation x)"
      "(\<forall> x. \<not> extraordinaryAnnihilation x)"
  shows "\<not> ((\<exists> x. annihilated x))"
  using assms by blast

lemma the_creator_can_actualize_the_passive_potency_of_matter:
  fixes god :: "'e"
    and matter :: "'f"
    and produces holdsPowerOver canActualize :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "produces god matter"
      "(\<forall> x m. produces x m \<longrightarrow> holdsPowerOver x m)"
      "(\<forall> x m. holdsPowerOver x m \<longrightarrow> canActualize x m)"
  shows "canActualize god matter"
  using assms by blast

lemma giving_form_includes_disposing_for_and_following_upon_form:
  fixes god :: "'e"
    and body :: "'f"
    and canGiveForm canDispose canMoveAccordingToForm :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "canGiveForm god body"
      "(\<forall> x b. canGiveForm x b \<longrightarrow> canDispose x b)"
      "(\<forall> x b. canGiveForm x b \<longrightarrow> canMoveAccordingToForm x b)"
  shows "canDispose god body \<and> canMoveAccordingToForm god body"
  using assms by blast

lemma giving_intellectual_power_and_species_moves_the_created_intellect:
  fixes god :: "'e"
    and mind :: "'f"
    and givesLight impressesSpecies movesIntellect :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "givesLight god mind"
      "impressesSpecies god mind"
      "(\<forall> x m. givesLight x m \<longrightarrow> impressesSpecies x m \<longrightarrow> movesIntellect x m)"
  shows "movesIntellect god mind"
  using assms by blast

lemma movement_of_the_will_as_object_and_as_intrinsic_inclination:
  fixes god :: "'e"
    and universalGood causesAppetite movesAsObject movesWithin :: "'e \<Rightarrow> bool"
  assumes "universalGood god"
      "causesAppetite god"
      "(\<forall> x. universalGood x \<longrightarrow> movesAsObject x)"
      "(\<forall> x. causesAppetite x \<longrightarrow> movesWithin x)"
  shows "movesAsObject god \<and> movesWithin god"
  using assms by blast

lemma operative_secondary_causality_depends_on_a_sustained_power:
  fixes god agent :: "'e"
    and effect :: "'f"
    and actsOn :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and suppliesPower :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and actsThrough :: "'e \<Rightarrow> 'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "actsOn agent effect"
      "suppliesPower god agent"
      "(\<forall> x y e. suppliesPower x y \<longrightarrow> actsOn y e \<longrightarrow> actsThrough x y e)"
  shows "actsOn agent effect \<and> actsThrough god agent effect"
  using assms by blast

lemma an_effect_can_exceed_the_order_of_secondary_causes:
  fixes effect :: "'e"
    and withinCustom producedByFirst withinDivineOrder :: "'e \<Rightarrow> bool"
  assumes "\<not> withinCustom effect"
      "producedByFirst effect"
      "(\<forall> e. producedByFirst e \<longrightarrow> withinDivineOrder e)"
  shows "\<not> withinCustom effect \<and> withinDivineOrder effect"
  using assms by blast

lemma the_same_eclipse_can_be_wonderful_to_one_observer:
  fixes observer astronomer :: "'e"
    and eclipse :: "'f"
    and sees knowsCause wonders :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "sees observer eclipse"
      "\<not> knowsCause observer eclipse"
      "knowsCause astronomer eclipse"
      "(\<forall> x e. sees x e \<longrightarrow> \<not> knowsCause x e \<longrightarrow> wonders x e)"
      "(\<forall> x e. knowsCause x e \<longrightarrow> \<not> wonders x e)"
  shows "wonders observer eclipse \<and> \<not> wonders astronomer eclipse"
  using assms by blast

lemma unusual_mode_of_restoration_differs_from_an_impossible_natural_effect:
  fixes cure :: "'e"
    and naturalEffect ordinaryMode exceedsInMode exceedsInSubstance :: "'e \<Rightarrow> bool"
  assumes "naturalEffect cure"
      "\<not> ordinaryMode cure"
      "(\<forall> x. naturalEffect x \<longrightarrow> \<not> ordinaryMode x \<longrightarrow> exceedsInMode x)"
      "(\<forall> x. exceedsInSubstance x \<longrightarrow> \<not> naturalEffect x)"
  shows "exceedsInMode cure \<and> \<not> exceedsInSubstance cure"
  using assms by blast

end
