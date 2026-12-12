theory Substances31
  imports Main
begin

text \<open>The question is whether what a creature actually is differs in reality from its existing. Suárez
  tests the proposed difference against creation, continued existence, and the possibility that
  the creature never exists.\<close>

text \<open>DM XXXI.1, paragraphs 11--13.\<close>
theorem compare_actual_essence_with_actual_existence:
  fixes ActualEssenceOf ActualExistenceOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and e a x :: 'a
  assumes essence_identity: "ActualEssenceOf e x \<longrightarrow> e = x"
      and existence_identity: "ActualExistenceOf a x \<longrightarrow> a = x"
      and actual_nature: "ActualEssenceOf e x"
      and actual_existence: "ActualExistenceOf a x"
  shows "e = a"
  using assms by (metis)

text \<open>DM XXXI.1, paragraphs 12--13.\<close>
theorem possible_essence_is_not_a_second_actual_entity:
  fixes ActuallyExistsAt :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and n a w :: 'a
  assumes nature_unrealized: "\<not> ActuallyExistsAt n w"
      and entity_exists: "ActuallyExistsAt a w"
  shows "n \<noteq> a \<and> \<not> (ActuallyExistsAt n w \<and> ActuallyExistsAt a w)"
  using assms by (metis)

text \<open>DM XXXI.2, paragraphs 1--4, 7--11.\<close>
theorem possible_essence_before_production:
  fixes ActuallyOutsideCause CanBeProduced IntelligibleAsPossible :: "'a \<Rightarrow> bool"
    and ProducedBy :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and x :: 'a
  assumes actuality_requires_origin: "ActuallyOutsideCause x \<longrightarrow> (\<exists> a. ProducedBy x a)"
      and no_production: "\<not> (\<exists> a. ProducedBy x a)"
      and possible_is_intelligible: "CanBeProduced x \<longrightarrow> IntelligibleAsPossible x"
      and producibility: "CanBeProduced x"
  shows "(\<not> ActuallyOutsideCause x) \<and> IntelligibleAsPossible x"
  using assms by blast

text \<open>DM XXXI.2, paragraphs 7--11.\<close>
theorem eternal_connections_without_an_existing_subject:
  fixes HumanAt AnimalAt :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and t :: 'a
  assumes essential_inclusion: "\<forall> x w. HumanAt x w \<longrightarrow> AnimalAt x w"
      and no_current_instances: "\<not> (\<exists> x. HumanAt x t)"
  shows "(\<forall> x. HumanAt x t \<longrightarrow> AnimalAt x t) \<and> \<not> (\<exists> x. HumanAt x t \<and> AnimalAt x t)"
  using assms by blast

text \<open>DM XXXI.3, paragraphs 1--8.\<close>
theorem potentiality_has_no_prior_actual_substrate:
  fixes MerelyPossibleAt ActuallyRealAt ProducedAt :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and x t u :: 'a
  assumes mere_possibility_excludes_actuality: "MerelyPossibleAt x t \<longrightarrow> \<not> ActuallyRealAt x t"
      and production_realizes: "ProducedAt x u \<longrightarrow> ActuallyRealAt x u"
      and potential_stage: "MerelyPossibleAt x t"
      and produced_stage: "ProducedAt x u"
  shows "(\<not> ActuallyRealAt x t) \<and> ActuallyRealAt x u \<and> t \<noteq> u"
  using assms by (metis)

text \<open>DM XXXI.3, paragraphs 1--8.\<close>
theorem potential_and_actual_are_not_two_actual_parts:
  fixes MerelyPossibleAt ActuallyRealAt :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and ActualConstituentAt :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and e w :: 'a
  assumes potential_stage: "MerelyPossibleAt e w"
      and mere_possibility_excludes_actuality: "\<forall> x t. MerelyPossibleAt x t \<longrightarrow> \<not> ActuallyRealAt x t"
      and actual_parts_exist: "\<forall> x y t. ActualConstituentAt x y t \<longrightarrow> ActuallyRealAt x t"
  shows "\<not> (\<exists> y. ActualConstituentAt e y w)"
  using assms by blast

text \<open>DM XXXI.4, paragraphs 2--7.\<close>
theorem the_intrinsic_act_is_existence:
  fixes ConstitutesActualEssence ActuallyExistsInVirtueOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and a e x :: 'a
  assumes identity_with_entity: "ConstitutesActualEssence a x \<longrightarrow> a = x"
      and actuality_in_its_own_right: "ConstitutesActualEssence a x \<longrightarrow> ActuallyExistsInVirtueOf x a"
      and uniqueness_of_existence: "\<forall> k. ActuallyExistsInVirtueOf x k \<longrightarrow> k = e"
      and actual_constitution: "ConstitutesActualEssence a x"
  shows "a = x \<and> a = e"
  using assms by (metis)

text \<open>DM XXXI.5, paragraphs 1--7, 11--15.\<close>
theorem no_further_existential_act:
  fixes ActualEssence ActuallyExistsAsAnEffect :: "'a \<Rightarrow> bool"
    and NeededToConferExistence :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and x :: 'a
  assumes actual_essence_exists: "ActualEssence x \<longrightarrow> ActuallyExistsAsAnEffect x"
      and supplement_requires_absence: "\<forall> a. NeededToConferExistence a x \<longrightarrow> \<not> ActuallyExistsAsAnEffect x"
      and actual_essence: "ActualEssence x"
  shows "ActuallyExistsAsAnEffect x \<and> \<not> (\<exists> a. NeededToConferExistence a x)"
  using assms by blast

text \<open>DM XXXI.5, paragraphs 4--7.\<close>
theorem subsistence_is_not_the_formal_act_of_existing:
  fixes SubsistsInAnotherSubject ActuallyExists SubsistsInOwnRight :: "'a \<Rightarrow> bool"
    and n :: 'a
  assumes subsistence_in_another: "SubsistsInAnotherSubject n"
      and existence_without_own_subsistence: "\<forall> x. SubsistsInAnotherSubject x \<longrightarrow> ActuallyExists x \<and> \<not> SubsistsInOwnRight x"
  shows "\<not> (\<forall> x. ActuallyExists x \<longleftrightarrow> SubsistsInOwnRight x)"
  using assms by blast

text \<open>DM XXXI.6, paragraphs 1--2, 9--14, 21--24.\<close>
theorem distinct_accounts_of_one_actuality:
  fixes RepresentsWhatSomethingIs AssertsActuality AbstractsFromExistence :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and e a x c :: 'a
  assumes essence_identity: "e = x"
      and existence_identity: "a = x"
      and grasps_nature: "RepresentsWhatSomethingIs c x"
      and leaves_existence_open: "\<not> AssertsActuality c x"
      and abstraction_condition: "\<forall> k. RepresentsWhatSomethingIs k x \<longrightarrow> \<not> AssertsActuality k x \<longrightarrow> AbstractsFromExistence k x"
  shows "e = a \<and> (\<exists> k. AbstractsFromExistence k x)"
  using assms by (metis)

text \<open>DM XXXI.6, paragraphs 2, 9--11.\<close>
theorem no_distinct_thing_or_mode_gives_first_actuality:
  fixes DistinctEntityAddedTo PresupposesExistingBearer DistinctModeOf
      AlreadyActualInAbstractionFrom WhatConstitutesExistenceOf FirstMakesActual
      :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and e :: 'a
  assumes added_entity_requires_bearer: "\<forall> m. DistinctEntityAddedTo m e \<longrightarrow> PresupposesExistingBearer m e"
      and mode_requires_bearer: "\<forall> m. DistinctModeOf m e \<longrightarrow> PresupposesExistingBearer m e"
      and bearer_prior: "\<forall> m. PresupposesExistingBearer m e \<longrightarrow> AlreadyActualInAbstractionFrom e m"
      and first_actuality_condition: "\<forall> m. WhatConstitutesExistenceOf m e \<longrightarrow> FirstMakesActual m e"
      and priority_excludes_presupposition: "\<forall> m. FirstMakesActual m e \<longrightarrow> \<not> AlreadyActualInAbstractionFrom e m"
  shows "\<not> (\<exists> m. (DistinctEntityAddedTo m e \<or> DistinctModeOf m e) \<and> WhatConstitutesExistenceOf m e)"
  using assms by blast

text \<open>DM XXXI.7, paragraphs 2--8.\<close>
theorem existence_follows_the_category_of_the_thing:
  fixes ActualBeingOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and Substantial Accidental :: "'a \<Rightarrow> bool"
    and x e :: 'a
  assumes identity_with_entity: "ActualBeingOf e x \<longrightarrow> e = x"
      and existence_of_subject: "ActualBeingOf e x"
  shows "(Substantial e \<longleftrightarrow> Substantial x) \<and> (Accidental e \<longleftrightarrow> Accidental x)"
  using assms by (metis)

text \<open>DM XXXI.8, paragraphs 2--3, 7, 11--14.\<close>
theorem intrinsic_causes_of_composite_existence:
  fixes ActualExistenceOf FormalPrincipleOf MaterialPrincipleOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and w e f m :: 'a
  assumes identity_with_whole: "ActualExistenceOf e w \<longrightarrow> e = w"
      and existence_of_whole: "ActualExistenceOf e w"
      and constituting_form: "FormalPrincipleOf f w"
      and constituting_matter: "MaterialPrincipleOf m w"
  shows "FormalPrincipleOf f e \<and> MaterialPrincipleOf m e"
  using assms by (metis)

text \<open>DM XXXI.8, paragraphs 11--14.\<close>
theorem form_does_not_cause_its_own_proper_being:
  fixes FormallyCauses :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and f e w :: 'a
  assumes forms_own_existence: "e = f"
      and formal_causation: "FormallyCauses f w"
      and constitution_irreflexive: "\<forall> x y. FormallyCauses x y \<longrightarrow> x \<noteq> y"
  shows "FormallyCauses f w \<and> \<not> FormallyCauses f e"
  using assms by (metis)

text \<open>DM XXXI.9, paragraphs 5--6, 18--25.\<close>
theorem secondary_agents_give_existence:
  fixes Generates DirectlyProduces ExistenceOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and CoactsInProductionBy :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and a x e g :: 'a
  assumes generation_produces: "Generates a x \<longrightarrow> DirectlyProduces a x"
      and generation: "Generates a x"
      and identity_with_entity: "ExistenceOf e x \<longrightarrow> e = x"
      and existence_of_effect: "ExistenceOf e x"
      and divine_cooperation: "\<forall> y. DirectlyProduces a y \<longrightarrow> CoactsInProductionBy g a y"
  shows "DirectlyProduces a e \<and> CoactsInProductionBy g a e"
  using assms by (metis)

text \<open>DM XXXI.10, paragraphs 7--8, 12--20.\<close>
theorem existence_and_exercised_causality:
  fixes Exercises :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and ActuallyExists :: "'a \<Rightarrow> bool"
    and ExistenceOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and a e x k :: 'a
  assumes exercise_requires_existence: "Exercises a k x \<longrightarrow> ActuallyExists a"
      and activity: "Exercises a k x"
      and identity_with_entity: "ExistenceOf e a \<longrightarrow> e = a"
      and existence_of_cause: "ExistenceOf e a"
  shows "ActuallyExists a \<and> Exercises e k x"
  using assms by (metis)

text \<open>DM XXXI.11, paragraphs 2--9, 17--25, 29--35.\<close>
theorem structure_of_existence_tracks_structure_of_entity:
  fixes ActualExistenceOf RealConstituent :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and Simple :: "'a \<Rightarrow> bool"
    and x e :: 'a
  assumes existence_identity: "ActualExistenceOf e x \<longrightarrow> e = x"
      and actual_existence: "ActualExistenceOf e x"
  shows "(\<forall> p. RealConstituent p e \<longleftrightarrow> RealConstituent p x) \<and> (Simple e \<longleftrightarrow> Simple x)"
  using assms by (metis)

text \<open>DM XXXI.11, paragraphs 23--30.\<close>
theorem a_separated_accident_has_proper_existence:
  fixes HasActualityAt SameActualExistence :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and a s w :: 'a
  assumes accident_remains: "HasActualityAt a w"
      and bearer_absent: "\<not> HasActualityAt s w"
      and identity_requires_coexistence: "\<forall> x y. SameActualExistence x y \<longrightarrow> (\<forall> v. HasActualityAt x v \<longleftrightarrow> HasActualityAt y v)"
  shows "\<not> SameActualExistence a s"
  using assms by blast

text \<open>DM XXXI.12, paragraphs 2--12, 15--30, 34--47.\<close>
theorem inseparability_and_annihilation:
  fixes ActualEssenceAndExistence SustainedInExistenceIn :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and PossibleEssence :: "'a \<Rightarrow> bool"
    and e a w :: 'a
  assumes identity_condition: "ActualEssenceAndExistence e a \<longrightarrow> e = a"
      and actual_essence_and_existence: "ActualEssenceAndExistence e a"
      and conservation_ceases: "\<not> SustainedInExistenceIn e w"
      and nature_still_possible: "PossibleEssence e"
  shows "(\<forall> v. SustainedInExistenceIn e v \<longleftrightarrow> SustainedInExistenceIn a v) \<and> (\<not> SustainedInExistenceIn a w \<and> PossibleEssence e)"
  using assms by (metis)

text \<open>DM XXXI.12, paragraphs 15--28, 34--45.\<close>
theorem one_person_with_created_human_existence:
  fixes HumanExistence PersonallySustainedIn :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and CreatedActuality :: "'a \<Rightarrow> bool"
    and n w e a :: 'a
  assumes human_existence: "HumanExistence e n"
      and created_human_actuality: "\<forall> x. HumanExistence x n \<longrightarrow> CreatedActuality x"
      and uncreated_actuality: "\<not> CreatedActuality a"
      and personal_support: "PersonallySustainedIn n w"
  shows "PersonallySustainedIn n w \<and> e \<noteq> a"
  using assms by (metis)

text \<open>DM XXXI.13, paragraphs 7--12, 23--29.\<close>
theorem ground_of_composition_of_reason:
  fixes ActualEssenceOf ActualExistenceOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and ReceivesExistence NatureCanBeConsideredWithoutAssumingExistence :: "'a \<Rightarrow> bool"
    and x e a :: 'a
  assumes essence_identity: "ActualEssenceOf e x \<longrightarrow> e = x"
      and existence_identity: "ActualExistenceOf a x \<longrightarrow> a = x"
      and actual_nature: "ActualEssenceOf e x"
      and actual_existence: "ActualExistenceOf a x"
      and receptivity_allows_abstraction: "ReceivesExistence x \<longrightarrow> NatureCanBeConsideredWithoutAssumingExistence x"
      and received_existence: "ReceivesExistence x"
  shows "e = a \<and> NatureCanBeConsideredWithoutAssumingExistence x"
  using assms by (metis)

text \<open>DM XXXI.13, paragraphs 23--29.\<close>
theorem concrete_composition_and_abstraction:
  fixes RealModeOf ConcreteConstituent :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and x e a :: 'a
  assumes essence_identity: "e = x"
      and existence_identity: "a = x"
      and distinct_mode: "\<exists> m. RealModeOf m x \<and> m \<noteq> x"
      and modes_are_constituents: "\<forall> m. RealModeOf m x \<longrightarrow> ConcreteConstituent m x"
  shows "(e = a) \<and> (\<exists> m. ConcreteConstituent m x \<and> m \<noteq> e)"
  using assms by (metis)

text \<open>DM XXXI.13, paragraphs 24--27.\<close>
theorem real_composition_in_concrete_creatures:
  fixes ConcreteCreatedBeing Substance Accident :: "'a \<Rightarrow> bool"
    and SubstantialModeOfExistence AccidentalModeOfExistence RealMode :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and x :: 'a
  assumes division_by_category: "ConcreteCreatedBeing x \<longrightarrow> Substance x \<or> Accident x"
      and concrete_creature: "ConcreteCreatedBeing x"
      and substantial_case: "Substance x \<longrightarrow> (\<exists> m. SubstantialModeOfExistence m x \<and> m \<noteq> x)"
      and accidental_case: "Accident x \<longrightarrow> (\<exists> m. AccidentalModeOfExistence m x \<and> m \<noteq> x)"
      and substantial_mode: "\<forall> m. SubstantialModeOfExistence m x \<longrightarrow> RealMode m x"
      and accidental_mode: "\<forall> m. AccidentalModeOfExistence m x \<longrightarrow> RealMode m x"
  shows "\<exists> m. RealMode m x \<and> m \<noteq> x"
  using assms by (metis)

text \<open>DM XXXI.14, paragraphs 2--10.\<close>
theorem dependence_in_being_and_operation:
  fixes Creature :: "'a \<Rightarrow> bool"
    and DependsForExistenceOn RequiresContinuedSupportFrom Operates :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and RequiresCausalCooperation :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and g x :: 'a
  assumes creation_requires_origin: "Creature x \<longrightarrow> DependsForExistenceOn x g"
      and received_being_needs_support: "DependsForExistenceOn x g \<longrightarrow> RequiresContinuedSupportFrom x g"
      and activity_requires_cooperation: "\<forall> e. Creature x \<longrightarrow> Operates x e \<longrightarrow> RequiresCausalCooperation g x e"
      and created_subject: "Creature x"
  shows "RequiresContinuedSupportFrom x g \<and> (\<forall> e. Operates x e \<longrightarrow> RequiresCausalCooperation g x e)"
  using assms by blast

text \<open>DM XXXI.14, paragraphs 2--7.\<close>
theorem withdrawal_and_obediential_subjection:
  fixes ExistsAt CanCoherentlyReceive WithinDivinePower :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and SustainedInExistenceByAt :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and Contradictory :: "'a \<Rightarrow> bool"
    and g x w :: 'a
  assumes ongoing_dependence: "\<forall> v. ExistsAt x v \<longrightarrow> SustainedInExistenceByAt x g v"
      and support_withdrawn: "\<not> SustainedInExistenceByAt x g w"
      and coherent_reception: "\<forall> e. CanCoherentlyReceive x e \<longrightarrow> WithinDivinePower g e"
      and contradictory_effect_excluded: "\<forall> e. WithinDivinePower g e \<longrightarrow> \<not> Contradictory e"
  shows "(\<not> ExistsAt x w) \<and> (\<forall> e. CanCoherentlyReceive x e \<longrightarrow> \<not> Contradictory e)"
  using assms by blast

end
