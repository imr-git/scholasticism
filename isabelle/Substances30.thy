theory Substances30
  imports Main
begin

text \<open>Grant the earlier conclusion that there is an independent first cause. Which attributes follow,
  and how far can a finite knower understand them?\<close>

text \<open>DM XXX.1, paragraphs 1--6, 8--12.\<close>
theorem perfections_formally_or_eminently:
  fixes PositivePerfection :: "'a \<Rightarrow> bool"
    and CanConferPerfection HasPerfectionInTheSameForm HasPerfectionInAHigherWay :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and g :: 'a
  assumes scope_of_power: "\<forall> p. PositivePerfection p \<longrightarrow> CanConferPerfection g p"
      and causal_adequacy: "\<forall> p. CanConferPerfection g p \<longrightarrow> HasPerfectionInTheSameForm g p \<or> HasPerfectionInAHigherWay g p"
  shows "\<forall> p. PositivePerfection p \<longrightarrow> HasPerfectionInTheSameForm g p \<or> HasPerfectionInAHigherWay g p"
  using assms by blast

text \<open>DM XXX.1, paragraphs 7--12.\<close>
theorem creaturely_mode_does_not_transfer:
  fixes HasPerfectionInTheSameForm HasPerfectionInAHigherWay :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and HasImperfection :: "'a \<Rightarrow> bool"
    and g p :: 'a
  assumes alternatives: "HasPerfectionInTheSameForm g p \<or> HasPerfectionInAHigherWay g p"
      and same_form_would_limit: "HasPerfectionInTheSameForm g p \<longrightarrow> HasImperfection g"
      and no_defect: "\<not> HasImperfection g"
  shows "HasPerfectionInAHigherWay g p"
  using assms by blast

text \<open>DM XXX.2, paragraphs 13--18, 20--25.\<close>
theorem no_principle_of_limitation:
  fixes FiniteInPerfection :: "'a \<Rightarrow> bool"
    and LimitsAsGiver LimitsAsRecipient :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and g :: 'a
  assumes possible_limits: "FiniteInPerfection g \<longrightarrow> (\<exists> y. LimitsAsGiver y g) \<or> (\<exists> y. LimitsAsRecipient y g)"
      and no_limiting_giver: "\<forall> y. \<not> LimitsAsGiver y g"
      and no_receptive_limit: "\<forall> y. \<not> LimitsAsRecipient y g"
  shows "\<not> FiniteInPerfection g"
  using assms by blast

text \<open>DM XXX.2, paragraphs 3--15.\<close>
theorem duration_alone_does_not_measure_intensity:
  fixes CanContinueOperation HasPowerOfBoundedDegree HasPowerOfUnlimitedDegree :: "'a \<Rightarrow> bool"
    and a :: 'a
  assumes continuing_activity: "CanContinueOperation a"
      and bounded_power: "HasPowerOfBoundedDegree a"
      and unlimited_excludes_bound: "\<forall> x. HasPowerOfUnlimitedDegree x \<longrightarrow> \<not> HasPowerOfBoundedDegree x"
  shows "\<not> (\<forall> x. CanContinueOperation x \<longrightarrow> HasPowerOfUnlimitedDegree x)"
  using assms by blast

text \<open>DM XXX.3, paragraphs 1--7.\<close>
theorem pure_act_and_simplicity:
  fixes ConstituentOf CanAcquireDetermination LacksPerfection :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and DependsOnParts :: "'a \<Rightarrow> bool"
    and g :: 'a
  assumes parts_entail_dependence: "(\<exists> p. ConstituentOf p g) \<longrightarrow> DependsOnParts g"
      and independent_of_parts: "\<not> DependsOnParts g"
      and receptivity_requires_absence: "(\<exists> a. CanAcquireDetermination g a) \<longrightarrow> (\<exists> p. LacksPerfection g p)"
      and no_missing_perfection: "\<forall> p. \<not> LacksPerfection g p"
  shows "(\<not> (\<exists> p. ConstituentOf p g)) \<and> \<not> (\<exists> a. CanAcquireDetermination g a)"
  using assms by blast

text \<open>DM XXX.4, paragraphs 1--15, 28--35.\<close>
theorem substantial_compositions_excluded:
  fixes SubstantialPart DependsOn ProperGenusOf LimitsEssence :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and g :: 'a
  assumes parts_entail_dependence: "\<forall> x. SubstantialPart x g \<longrightarrow> DependsOn g x"
      and independence: "\<forall> x. \<not> DependsOn g x"
      and genus_imposes_limit: "\<forall> k. ProperGenusOf k g \<longrightarrow> LimitsEssence k g"
      and no_essential_limit: "\<forall> k. \<not> LimitsEssence k g"
  shows "(\<forall> x. \<not> SubstantialPart x g) \<and> (\<forall> k. \<not> ProperGenusOf k g)"
  using assms by blast

text \<open>DM XXX.4, paragraphs 2--10, 13--15.\<close>
theorem nature_and_personality_under_natural_reason:
  fixes RealConstitutionByUnion ReceivesEssentialBeingFrom :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and CausesEssentialUnion :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and p n :: 'a
  assumes composition_requires_unification: "RealConstitutionByUnion p n \<longrightarrow> (\<exists> a. CausesEssentialUnion a p n)"
      and unification_implies_dependence: "\<forall> a. CausesEssentialUnion a p n \<longrightarrow> ReceivesEssentialBeingFrom p a"
      and no_essential_dependence: "\<forall> a. \<not> ReceivesEssentialBeingFrom p a"
  shows "\<not> RealConstitutionByUnion p n"
  using assms by blast

text \<open>DM XXX.5, paragraphs 1--5.\<close>
theorem no_accidental_composition:
  fixes IntrinsicAccident Receives CanReceiveFurtherDetermination :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and g :: 'a
  assumes accidents_are_received: "\<forall> a. IntrinsicAccident a g \<longrightarrow> Receives g a"
      and reception_requires_capacity: "\<forall> a. Receives g a \<longrightarrow> CanReceiveFurtherDetermination g a"
      and no_receptive_capacity: "\<forall> a. \<not> CanReceiveFurtherDetermination g a"
  shows "\<not> (\<exists> a. IntrinsicAccident a g)"
  using assms by blast

text \<open>DM XXX.5, paragraphs 1--5.\<close>
theorem extrinsic_denominations_and_intrinsic_accidents:
  fixes NewRelationalDescriptionOf IntrinsicallyReceivedIn IntrinsicAccidentOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and g d :: 'a
  assumes relational_change: "NewRelationalDescriptionOf d g"
      and no_internal_reception: "\<not> IntrinsicallyReceivedIn d g"
      and intrinsic_properties_are_received: "\<forall> x y. IntrinsicAccidentOf x y \<longrightarrow> IntrinsicallyReceivedIn x y"
  shows "NewRelationalDescriptionOf d g \<and> \<not> IntrinsicAccidentOf d g"
  using assms by blast

text \<open>DM XXX.6, paragraphs 2--10, 14--20.\<close>
theorem absolute_attributes_are_essential:
  fixes NonrelationalDivineAttribute InEssence SameReality :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and PurePerfection :: "'a \<Rightarrow> bool"
    and g :: 'a
  assumes attributes_are_pure: "\<forall> a. NonrelationalDivineAttribute a g \<longrightarrow> PurePerfection a"
      and essential_perfections: "\<forall> a. PurePerfection a \<longrightarrow> InEssence a g"
      and essential_identity: "\<forall> a. InEssence a g \<longrightarrow> SameReality a g"
  shows "\<forall> a. NonrelationalDivineAttribute a g \<longrightarrow> InEssence a g \<and> SameReality a g"
  using assms by blast

text \<open>DM XXX.6, paragraphs 5--10.\<close>
theorem real_identity_does_not_suffice_for_essential_inclusion:
  fixes SameReality SharesEssence BearsPersonalRelation EssentialTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and e r p :: 'a
  assumes identity_in_reality: "SameReality r e"
      and shared_essence: "SharesEssence p e"
      and relation_absent: "\<not> BearsPersonalRelation p r"
      and essential_features_are_shared: "EssentialTo r e \<longrightarrow> (\<forall> x. SharesEssence x e \<longrightarrow> BearsPersonalRelation x r)"
  shows "SameReality r e \<and> \<not> EssentialTo r e"
  using assms by blast

text \<open>DM XXX.7, paragraphs 3, 16--24, 28--39, 48--52.\<close>
theorem immensity_and_presence:
  fixes ActualCreature PossiblePlace :: "'a \<Rightarrow> bool"
    and DirectlySustainsExistenceOf PresentTo CanActThere CanBePresentUnchanged :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and g :: 'a
  assumes immediate_conservation: "\<forall> x. ActualCreature x \<longrightarrow> DirectlySustainsExistenceOf g x"
      and conservation_entails_presence: "\<forall> x. DirectlySustainsExistenceOf g x \<longrightarrow> PresentTo g x"
      and possible_action: "\<forall> l. PossiblePlace l \<longrightarrow> CanActThere g l"
      and presence_without_change: "\<forall> l. CanActThere g l \<longrightarrow> CanBePresentUnchanged g l"
  shows "(\<forall> x. ActualCreature x \<longrightarrow> PresentTo g x) \<and> (\<forall> l. PossiblePlace l \<longrightarrow> CanBePresentUnchanged g l)"
  using assms by blast

text \<open>DM XXX.7, paragraphs 28--39.\<close>
theorem intrinsic_presence_beyond_actual_bodies:
  fixes CouldCreateAt AlreadyIntrinsicallyPresentAt HasRealContactAt BodyAt :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and g l :: 'a
  assumes possible_creation: "CouldCreateAt g l"
      and existing_capacity_for_presence: "\<forall> x p. CouldCreateAt x p \<longrightarrow> AlreadyIntrinsicallyPresentAt x p"
      and contact_requires_body: "\<forall> x p. HasRealContactAt x p \<longrightarrow> (\<exists> b. BodyAt b p)"
      and unoccupied_location: "\<not> (\<exists> b. BodyAt b l)"
  shows "AlreadyIntrinsicallyPresentAt g l \<and> \<not> HasRealContactAt g l"
  using assms by blast

text \<open>DM XXX.8, paragraphs 1--5, 8--10.\<close>
theorem immutability_and_eternity:
  fixes IntrinsicChange ReceptiveTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and NecessarilyContinuesToExist Eternal :: "'a \<Rightarrow> bool"
    and g :: 'a
  assumes change_requires_reception: "\<forall> a. IntrinsicChange g a \<longrightarrow> ReceptiveTo g a"
      and no_receptive_capacity: "\<forall> a. \<not> ReceptiveTo g a"
      and necessary_duration: "NecessarilyContinuesToExist g"
      and criterion_for_eternity: "NecessarilyContinuesToExist g \<longrightarrow> (\<not> (\<exists> a. IntrinsicChange g a)) \<longrightarrow> Eternal g"
  shows "(\<not> (\<exists> a. IntrinsicChange g a)) \<and> Eternal g"
  using assms by blast

text \<open>DM XXX.9, paragraphs 32--44, 50--61.\<close>
theorem free_termination_without_intrinsic_change:
  fixes IntrinsicActInScenario ChoiceInScenarioIncludes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and u v a c :: 'a
  assumes act_in_each_case: "\<forall> w. IntrinsicActInScenario w a"
      and chosen_in_one_case: "ChoiceInScenarioIncludes u c"
      and omitted_in_other_case: "\<not> ChoiceInScenarioIncludes v c"
      and unique_intrinsic_act: "\<forall> w x. IntrinsicActInScenario w x \<longrightarrow> x = a"
  shows "(IntrinsicActInScenario u a \<and> IntrinsicActInScenario v a) \<and> (ChoiceInScenarioIncludes u c \<and> \<not> ChoiceInScenarioIncludes v c) \<and> (\<forall> x y. IntrinsicActInScenario u x \<longrightarrow> IntrinsicActInScenario v y \<longrightarrow> x = y)"
  using assms by (metis)

text \<open>DM XXX.9, paragraphs 45--61.\<close>
theorem revision_would_require_an_imperfection:
  fixes ReversesDecreeInSameCircumstance :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and DefectiveJudgment PerfectWisdom :: "'a \<Rightarrow> bool"
    and CouldHaveDecreedOtherwise :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and g d :: 'a
  assumes revision_implies_defect: "\<forall> t u. ReversesDecreeInSameCircumstance g d t u \<longrightarrow> DefectiveJudgment g"
      and perfect_judgment: "PerfectWisdom g"
      and wisdom_excludes_defect: "\<forall> x. PerfectWisdom x \<longrightarrow> \<not> DefectiveJudgment x"
      and alternative_was_possible: "CouldHaveDecreedOtherwise g d"
  shows "CouldHaveDecreedOtherwise g d \<and> \<not> (\<exists> t u. ReversesDecreeInSameCircumstance g d t u)"
  using assms by blast

text \<open>DM XXX.10, paragraphs 5--14.\<close>
theorem numerical_unity_of_the_divine_essence:
  fixes LimitDistinguishingNatureOf LimitDifferentiatingInstanceOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and a b :: 'a
  assumes grounds_of_difference: "a \<noteq> b \<longrightarrow> (\<exists> k. LimitDistinguishingNatureOf k a) \<or> (\<exists> k. LimitDifferentiatingInstanceOf k b)"
      and no_distinguishing_limit: "\<forall> k. \<not> LimitDistinguishingNatureOf k a"
      and no_individuating_limit: "\<forall> k. \<not> LimitDifferentiatingInstanceOf k b"
  shows "a = b"
  using assms by (metis)

text \<open>DM XXX.11, paragraphs 2--7, 40--46.\<close>
theorem limits_of_natural_vision:
  fixes BodilyVisible Sensible CreatedIntellect :: "'a \<Rightarrow> bool"
    and NaturallySeesEssence HasNaturalCapacityForDirectKnowledgeOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and g :: 'a
  assumes sight_requires_sensible_object: "BodilyVisible g \<longrightarrow> Sensible g"
      and beyond_the_senses: "\<not> Sensible g"
      and vision_requires_capacity: "\<forall> i. NaturallySeesEssence i g \<longrightarrow> HasNaturalCapacityForDirectKnowledgeOf i g"
      and finite_capacity_limit: "\<forall> i. CreatedIntellect i \<longrightarrow> \<not> HasNaturalCapacityForDirectKnowledgeOf i g"
  shows "(\<not> BodilyVisible g) \<and> (\<forall> i. CreatedIntellect i \<longrightarrow> \<not> NaturallySeesEssence i g)"
  using assms by blast

text \<open>DM XXX.11, paragraphs 40--46.\<close>
theorem supernatural_vision_preserves_the_natural_limit:
  fixes SeesThroughDivinelyGivenCapacity Sees HasAdequateNaturalCapacityFor NaturallySees :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and i g :: 'a
  assumes given_capacity: "SeesThroughDivinelyGivenCapacity i g"
      and given_capacity_enables_vision: "\<forall> x y. SeesThroughDivinelyGivenCapacity x y \<longrightarrow> Sees x y"
      and natural_capacity_absent: "\<not> HasAdequateNaturalCapacityFor i g"
      and natural_vision_requires_capacity: "NaturallySees i g \<longrightarrow> HasAdequateNaturalCapacityFor i g"
  shows "Sees i g \<and> \<not> NaturallySees i g"
  using assms by blast

text \<open>DM XXX.12, paragraphs 1--7, 10--12.\<close>
theorem comprehension_and_quiddity:
  fixes Comprehends GraspsEverythingIntelligibleIn KnowsEssenceFromEffects AdequateLikeness :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and i g :: 'a
  assumes comprehension_requires_adequacy: "Comprehends i g \<longrightarrow> GraspsEverythingIntelligibleIn i g"
      and finite_capacity_limit: "\<not> GraspsEverythingIntelligibleIn i g"
      and inference_requires_representation: "KnowsEssenceFromEffects i g \<longrightarrow> (\<exists> e. AdequateLikeness e g)"
      and no_adequate_effect: "\<forall> e. \<not> AdequateLikeness e g"
  shows "(\<not> Comprehends i g) \<and> \<not> KnowsEssenceFromEffects i g"
  using assms by blast

text \<open>DM XXX.13, paragraphs 2--10.\<close>
theorem ineffability_relative_to_created_speech:
  fixes FullyExpressesTo ConveysTo :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and FullyRepresentsNatureOf RefersThroughPartialConcept :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and i g w :: 'a
  assumes communication_requires_concept: "\<forall> w. FullyExpressesTo w g i \<longrightarrow> (\<exists> c. ConveysTo w c i \<and> FullyRepresentsNatureOf c g)"
      and limit_on_communication: "\<forall> w c. ConveysTo w c i \<longrightarrow> \<not> FullyRepresentsNatureOf c g"
      and successful_reference: "RefersThroughPartialConcept w g"
  shows "(\<forall> w. \<not> FullyExpressesTo w g i) \<and> RefersThroughPartialConcept w g"
  using assms by blast

text \<open>DM XXX.14, paragraphs 2--4, 7--17.\<close>
theorem self_sufficient_intellectual_life:
  fixes UnderstandsItself EngagesInIntellectualActivity FullyActualWithoutReceptivePotential
      IntellectualInItsVeryNature SupremeGood
      :: "'a \<Rightarrow> bool"
    and NeedsForCompleteHappiness :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and g :: 'a
  assumes self_knowledge: "UnderstandsItself g"
      and understanding_is_living: "\<forall> x. UnderstandsItself x \<longrightarrow> EngagesInIntellectualActivity x"
      and simplicity_of_understanding: "\<forall> x. EngagesInIntellectualActivity x \<longrightarrow> FullyActualWithoutReceptivePotential x \<longrightarrow> IntellectualInItsVeryNature x"
      and no_unrealized_capacity: "FullyActualWithoutReceptivePotential g"
      and self_sufficiency: "\<forall> x. SupremeGood x \<longrightarrow> \<not> (\<exists> y. NeedsForCompleteHappiness x y)"
      and supreme_goodness: "SupremeGood g"
  shows "IntellectualInItsVeryNature g \<and> \<not> (\<exists> y. NeedsForCompleteHappiness g y)"
  using assms by blast

text \<open>DM XXX.15, paragraphs 3--7, 16--22, 29--34.\<close>
theorem one_knowledge_of_possibles_and_actuals:
  fixes PossibleCreature WillActuallyOccur PresentToEternity :: "'a \<Rightarrow> bool"
    and WithinPower KnownAsPossible KnownByVision :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and g :: 'a
  assumes power_covers_possibles: "\<forall> x. PossibleCreature x \<longrightarrow> WithinPower g x"
      and power_is_known: "\<forall> x. WithinPower g x \<longrightarrow> KnownAsPossible g x"
      and future_is_present: "\<forall> x. WillActuallyOccur x \<longrightarrow> PresentToEternity x"
      and eternal_presence_is_known: "\<forall> x. PresentToEternity x \<longrightarrow> KnownByVision g x"
  shows "(\<forall> x. PossibleCreature x \<longrightarrow> KnownAsPossible g x) \<and> (\<forall> x. WillActuallyOccur x \<longrightarrow> KnownByVision g x)"
  using assms by blast

text \<open>DM XXX.15, paragraphs 29--34.\<close>
theorem foreknowledge_preserves_contingency:
  fixes WillOccur PresentToEternity CertainlyKnown ImmediateCausesMayOmit NecessitatedByProximateCause :: "'a \<Rightarrow> bool"
    and e :: 'a
  assumes event_occurs: "WillOccur e"
      and eternal_presence: "\<forall> x. WillOccur x \<longrightarrow> PresentToEternity x"
      and certainty: "\<forall> x. PresentToEternity x \<longrightarrow> CertainlyKnown x"
      and proximate_alternative: "ImmediateCausesMayOmit e"
      and necessitation_excludes_alternative: "\<forall> x. NecessitatedByProximateCause x \<longrightarrow> \<not> ImmediateCausesMayOmit x"
  shows "CertainlyKnown e \<and> \<not> NecessitatedByProximateCause e"
  using assms by blast

text \<open>DM XXX.15, paragraphs 10--16, 32--35.\<close>
theorem one_science_under_distinct_concepts:
  fixes IntrinsicActOfDivineUnderstanding RepresentsAsActual RepresentsAsPossible :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and g e v p c :: 'a
  assumes identity_of_divine_understanding: "\<forall> a. IntrinsicActOfDivineUnderstanding a g \<longrightarrow> a = e"
      and actual_knowledge: "IntrinsicActOfDivineUnderstanding v g"
      and possible_knowledge: "IntrinsicActOfDivineUnderstanding p g"
      and represented_as_actual: "RepresentsAsActual v c"
      and represented_as_possible: "RepresentsAsPossible p c"
  shows "v = p \<and> (RepresentsAsActual v c \<and> RepresentsAsPossible v c)"
  using assms by (metis)

text \<open>DM XXX.16, paragraphs 4--19, 25--37, 60--69.\<close>
theorem necessary_self_love_and_free_creaturely_objects:
  fixes SupremeGood Creature :: "'a \<Rightarrow> bool"
    and NecessarilyLoves RequiredForCompleteHappinessOf NecessarilyWillsProduction :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and g :: 'a
  assumes supreme_goodness: "SupremeGood g"
      and necessary_self_love: "\<forall> x. SupremeGood x \<longrightarrow> NecessarilyLoves x x"
      and no_creature_required: "\<forall> c. Creature c \<longrightarrow> \<not> RequiredForCompleteHappinessOf c g"
      and necessity_requires_good: "\<forall> c. Creature c \<longrightarrow> NecessarilyWillsProduction g c \<longrightarrow> RequiredForCompleteHappinessOf c g"
  shows "NecessarilyLoves g g \<and> (\<forall> c. Creature c \<longrightarrow> \<not> NecessarilyWillsProduction g c)"
  using assms by blast

text \<open>DM XXX.16, paragraphs 52--69.\<close>
theorem one_will_under_distinct_virtue_descriptions:
  fixes FullyActualWithoutReceptivePotential :: "'a \<Rightarrow> bool"
    and AcquiredDispositionIn PassiveReception VirtuousActOfWillOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and g v :: 'a
  assumes no_unrealized_capacity: "FullyActualWithoutReceptivePotential g"
      and acquisition_requires_reception: "\<forall> x. AcquiredDispositionIn x g \<longrightarrow> PassiveReception g x"
      and pure_act_excludes_reception: "\<forall> x. FullyActualWithoutReceptivePotential g \<longrightarrow> \<not> PassiveReception g x"
      and virtuous_choice: "VirtuousActOfWillOf v g"
  shows "VirtuousActOfWillOf v g \<and> \<not> (\<exists> x. AcquiredDispositionIn x g)"
  using assms by blast

text \<open>DM XXX.17, paragraphs 3--8, 10, 24--26, 32--34, 51.\<close>
theorem scope_of_active_power:
  fixes CoherentlyProducibleEffect Contradictory :: "'a \<Rightarrow> bool"
    and WithinActivePower EffectOfEfficientContributionAlone :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and g :: 'a
  assumes scope_of_power: "\<forall> e. CoherentlyProducibleEffect e \<longrightarrow> WithinActivePower g e"
      and producible_effects: "\<forall> c e. EffectOfEfficientContributionAlone c e \<longrightarrow> CoherentlyProducibleEffect e"
      and contradiction_excluded: "\<forall> e. WithinActivePower g e \<longrightarrow> \<not> Contradictory e"
  shows "(\<forall> c e. EffectOfEfficientContributionAlone c e \<longrightarrow> WithinActivePower g e) \<and> (\<forall> e. Contradictory e \<longrightarrow> \<not> WithinActivePower g e)"
  using assms by blast

text \<open>DM XXX.17, paragraphs 24--26, 32--34.\<close>
theorem general_omnipotence_and_casewise_judgment:
  fixes CoherentlyProducibleEffect :: "'a \<Rightarrow> bool"
    and CanProduce CanDecidePossibilityOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and DeducesPowerByGeneralRule :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and g i e :: 'a
  assumes scope_of_power: "\<forall> x. CoherentlyProducibleEffect x \<longrightarrow> CanProduce g x"
      and undecided_case: "\<not> CanDecidePossibilityOf i e"
      and application_requires_possibility: "\<forall> x. DeducesPowerByGeneralRule i g x \<longrightarrow> CanDecidePossibilityOf i x"
  shows "(\<forall> x. CoherentlyProducibleEffect x \<longrightarrow> CanProduce g x) \<and> \<not> DeducesPowerByGeneralRule i g e"
  using assms by blast

end
