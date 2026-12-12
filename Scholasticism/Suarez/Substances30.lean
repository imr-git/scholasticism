/-! Disputation XXX.

Grant the earlier conclusion that there is an independent first cause. Which attributes follow, and
how far can a finite knower understand them?

Section arguments and Latin references are indexed in docs/suarez/substances.md. -/

namespace Suarez.DMXXX

/-- DM XXX.1, §§1–6, 8–12. -/
theorem perfections_formally_or_eminently {α : Type u}
    (PositivePerfection : α → Prop)
    (CanConferPerfection HasPerfectionInTheSameForm HasPerfectionInAHigherWay : α → α → Prop)
    (g : α)
    (scope_of_power : ∀ p, PositivePerfection p → CanConferPerfection g p)
    (causal_adequacy : ∀ p, CanConferPerfection g p → HasPerfectionInTheSameForm g p ∨ HasPerfectionInAHigherWay g p) :
    ∀ p, PositivePerfection p → HasPerfectionInTheSameForm g p ∨ HasPerfectionInAHigherWay g p := by
  exact fun p hp => causal_adequacy p (scope_of_power p hp)

/-- DM XXX.1, §§7–12. -/
theorem creaturely_mode_does_not_transfer {α : Type u}
    (HasPerfectionInTheSameForm HasPerfectionInAHigherWay : α → α → Prop)
    (HasImperfection : α → Prop)
    (g p : α)
    (alternatives : HasPerfectionInTheSameForm g p ∨ HasPerfectionInAHigherWay g p)
    (same_form_would_limit : HasPerfectionInTheSameForm g p → HasImperfection g)
    (no_defect : ¬ HasImperfection g) :
    HasPerfectionInAHigherWay g p := by
  exact alternatives.elim (fun form => (no_defect (same_form_would_limit form)).elim) id

/-- DM XXX.2, §§13–18, 20–25. -/
theorem no_principle_of_limitation {α : Type u}
    (FiniteInPerfection : α → Prop)
    (LimitsAsGiver LimitsAsRecipient : α → α → Prop)
    (g : α)
    (possible_limits : FiniteInPerfection g → (∃ y, LimitsAsGiver y g) ∨ (∃ y, LimitsAsRecipient y g))
    (no_limiting_giver : ∀ y, ¬ LimitsAsGiver y g)
    (no_receptive_limit : ∀ y, ¬ LimitsAsRecipient y g) :
    ¬ FiniteInPerfection g := by
  intro finite
  cases possible_limits finite with
  | inl giver => obtain ⟨y, h⟩ := giver; exact no_limiting_giver y h
  | inr recipient => obtain ⟨y, h⟩ := recipient; exact no_receptive_limit y h

/-- DM XXX.2, §§3–15. -/
theorem duration_alone_does_not_measure_intensity {α : Type u}
    (CanContinueOperation HasPowerOfBoundedDegree HasPowerOfUnlimitedDegree : α → Prop)
    (a : α)
    (continuing_activity : CanContinueOperation a)
    (bounded_power : HasPowerOfBoundedDegree a)
    (unlimited_excludes_bound : ∀ x, HasPowerOfUnlimitedDegree x → ¬ HasPowerOfBoundedDegree x) :
    ¬ (∀ x, CanContinueOperation x → HasPowerOfUnlimitedDegree x) := by
  exact fun measure => unlimited_excludes_bound a (measure a continuing_activity) bounded_power

/-- DM XXX.3, §§1–7. -/
theorem pure_act_and_simplicity {α : Type u}
    (ConstituentOf CanAcquireDetermination LacksPerfection : α → α → Prop)
    (DependsOnParts : α → Prop)
    (g : α)
    (parts_entail_dependence : (∃ p, ConstituentOf p g) → DependsOnParts g)
    (independent_of_parts : ¬ DependsOnParts g)
    (receptivity_requires_absence : (∃ a, CanAcquireDetermination g a) → (∃ p, LacksPerfection g p))
    (no_missing_perfection : ∀ p, ¬ LacksPerfection g p) :
    (¬ (∃ p, ConstituentOf p g)) ∧ ¬ (∃ a, CanAcquireDetermination g a) := by
  refine ⟨fun parts => independent_of_parts (parts_entail_dependence parts), ?_⟩
  intro potency
  obtain ⟨p, lack⟩ := receptivity_requires_absence potency
  exact no_missing_perfection p lack

/-- DM XXX.4, §§1–15, 28–35. -/
theorem substantial_compositions_excluded {α : Type u}
    (SubstantialPart DependsOn ProperGenusOf LimitsEssence : α → α → Prop)
    (g : α)
    (parts_entail_dependence : ∀ x, SubstantialPart x g → DependsOn g x)
    (independence : ∀ x, ¬ DependsOn g x)
    (genus_imposes_limit : ∀ k, ProperGenusOf k g → LimitsEssence k g)
    (no_essential_limit : ∀ k, ¬ LimitsEssence k g) :
    (∀ x, ¬ SubstantialPart x g) ∧ (∀ k, ¬ ProperGenusOf k g) := by
  exact ⟨fun x h => independence x (parts_entail_dependence x h), fun k h => no_essential_limit k (genus_imposes_limit k h)⟩

/-- DM XXX.4, §§2–10, 13–15. -/
theorem nature_and_personality_under_natural_reason {α : Type u}
    (RealConstitutionByUnion ReceivesEssentialBeingFrom : α → α → Prop)
    (CausesEssentialUnion : α → α → α → Prop)
    (p n : α)
    (composition_requires_unification : RealConstitutionByUnion p n → (∃ a, CausesEssentialUnion a p n))
    (unification_implies_dependence : ∀ a, CausesEssentialUnion a p n → ReceivesEssentialBeingFrom p a)
    (no_essential_dependence : ∀ a, ¬ ReceivesEssentialBeingFrom p a) :
    ¬ RealConstitutionByUnion p n := by
  exact fun h => (composition_requires_unification h).elim (fun a cause => no_essential_dependence a (unification_implies_dependence a cause))

/-- DM XXX.5, §§1–5. -/
theorem no_accidental_composition {α : Type u}
    (IntrinsicAccident Receives CanReceiveFurtherDetermination : α → α → Prop)
    (g : α)
    (accidents_are_received : ∀ a, IntrinsicAccident a g → Receives g a)
    (reception_requires_capacity : ∀ a, Receives g a → CanReceiveFurtherDetermination g a)
    (no_receptive_capacity : ∀ a, ¬ CanReceiveFurtherDetermination g a) :
    ¬ (∃ a, IntrinsicAccident a g) := by
  intro h
  obtain ⟨a, ha⟩ := h
  exact no_receptive_capacity a (reception_requires_capacity a (accidents_are_received a ha))

/-- DM XXX.5, §§1–5. -/
theorem extrinsic_denominations_and_intrinsic_accidents {α : Type u}
    (NewRelationalDescriptionOf IntrinsicallyReceivedIn IntrinsicAccidentOf : α → α → Prop)
    (g d : α)
    (relational_change : NewRelationalDescriptionOf d g)
    (no_internal_reception : ¬ IntrinsicallyReceivedIn d g)
    (intrinsic_properties_are_received : ∀ x y, IntrinsicAccidentOf x y → IntrinsicallyReceivedIn x y) :
    NewRelationalDescriptionOf d g ∧ ¬ IntrinsicAccidentOf d g := by
  exact ⟨relational_change, fun h => no_internal_reception (intrinsic_properties_are_received d g h)⟩

/-- DM XXX.6, §§2–10, 14–20. -/
theorem absolute_attributes_are_essential {α : Type u}
    (NonrelationalDivineAttribute InEssence SameReality : α → α → Prop)
    (PurePerfection : α → Prop)
    (g : α)
    (attributes_are_pure : ∀ a, NonrelationalDivineAttribute a g → PurePerfection a)
    (essential_perfections : ∀ a, PurePerfection a → InEssence a g)
    (essential_identity : ∀ a, InEssence a g → SameReality a g) :
    ∀ a, NonrelationalDivineAttribute a g → InEssence a g ∧ SameReality a g := by
  intro a attr
  have essential := essential_perfections a (attributes_are_pure a attr)
  exact ⟨essential, essential_identity a essential⟩

/-- DM XXX.6, §§5–10. -/
theorem real_identity_does_not_suffice_for_essential_inclusion {α : Type u}
    (SameReality SharesEssence BearsPersonalRelation EssentialTo : α → α → Prop)
    (e r p : α)
    (identity_in_reality : SameReality r e)
    (shared_essence : SharesEssence p e)
    (relation_absent : ¬ BearsPersonalRelation p r)
    (essential_features_are_shared : EssentialTo r e → (∀ x, SharesEssence x e → BearsPersonalRelation x r)) :
    SameReality r e ∧ ¬ EssentialTo r e := by
  exact ⟨identity_in_reality, fun essential => relation_absent (essential_features_are_shared essential p shared_essence)⟩

/-- DM XXX.7, §§3, 16–24, 28–39, 48–52. -/
theorem immensity_and_presence {α : Type u}
    (ActualCreature PossiblePlace : α → Prop)
    (DirectlySustainsExistenceOf PresentTo CanActThere CanBePresentUnchanged : α → α → Prop)
    (g : α)
    (immediate_conservation : ∀ x, ActualCreature x → DirectlySustainsExistenceOf g x)
    (conservation_entails_presence : ∀ x, DirectlySustainsExistenceOf g x → PresentTo g x)
    (possible_action : ∀ l, PossiblePlace l → CanActThere g l)
    (presence_without_change : ∀ l, CanActThere g l → CanBePresentUnchanged g l) :
    (∀ x, ActualCreature x → PresentTo g x) ∧ (∀ l, PossiblePlace l → CanBePresentUnchanged g l) := by
  exact ⟨fun x h => conservation_entails_presence x (immediate_conservation x h), fun l h => presence_without_change l (possible_action l h)⟩

/-- DM XXX.7, §§28–39. -/
theorem intrinsic_presence_beyond_actual_bodies {α : Type u}
    (CouldCreateAt AlreadyIntrinsicallyPresentAt HasRealContactAt BodyAt : α → α → Prop)
    (g l : α)
    (possible_creation : CouldCreateAt g l)
    (existing_capacity_for_presence : ∀ x p, CouldCreateAt x p → AlreadyIntrinsicallyPresentAt x p)
    (contact_requires_body : ∀ x p, HasRealContactAt x p → (∃ b, BodyAt b p))
    (unoccupied_location : ¬ (∃ b, BodyAt b l)) :
    AlreadyIntrinsicallyPresentAt g l ∧ ¬ HasRealContactAt g l := by
  exact ⟨existing_capacity_for_presence g l possible_creation, fun h => unoccupied_location (contact_requires_body g l h)⟩

/-- DM XXX.8, §§1–5, 8–10. -/
theorem immutability_and_eternity {α : Type u}
    (IntrinsicChange ReceptiveTo : α → α → Prop)
    (NecessarilyContinuesToExist Eternal : α → Prop)
    (g : α)
    (change_requires_reception : ∀ a, IntrinsicChange g a → ReceptiveTo g a)
    (no_receptive_capacity : ∀ a, ¬ ReceptiveTo g a)
    (necessary_duration : NecessarilyContinuesToExist g)
    (criterion_for_eternity : NecessarilyContinuesToExist g → (¬ (∃ a, IntrinsicChange g a)) → Eternal g) :
    (¬ (∃ a, IntrinsicChange g a)) ∧ Eternal g := by
  have still : ¬ (∃ a, IntrinsicChange g a) := fun ⟨a, ha⟩ => no_receptive_capacity a (change_requires_reception a ha)
  exact ⟨still, criterion_for_eternity necessary_duration still⟩

/-- DM XXX.9, §§32–44, 50–61. -/
theorem free_termination_without_intrinsic_change {α : Type u}
    (IntrinsicActInScenario ChoiceInScenarioIncludes : α → α → Prop)
    (u v a c : α)
    (act_in_each_case : ∀ w, IntrinsicActInScenario w a)
    (chosen_in_one_case : ChoiceInScenarioIncludes u c)
    (omitted_in_other_case : ¬ ChoiceInScenarioIncludes v c)
    (unique_intrinsic_act : ∀ w x, IntrinsicActInScenario w x → x = a) :
    (IntrinsicActInScenario u a ∧ IntrinsicActInScenario v a) ∧ (ChoiceInScenarioIncludes u c ∧ ¬ ChoiceInScenarioIncludes v c) ∧ (∀ x y, IntrinsicActInScenario u x → IntrinsicActInScenario v y → x = y) := by
  exact ⟨⟨act_in_each_case u, act_in_each_case v⟩, ⟨chosen_in_one_case, omitted_in_other_case⟩, fun x y hx hy => (unique_intrinsic_act u x hx).trans (unique_intrinsic_act v y hy).symm⟩

/-- DM XXX.9, §§45–61. -/
theorem revision_would_require_an_imperfection {α : Type u}
    (ReversesDecreeInSameCircumstance : α → α → α → α → Prop)
    (DefectiveJudgment PerfectWisdom : α → Prop)
    (CouldHaveDecreedOtherwise : α → α → Prop)
    (g d : α)
    (revision_implies_defect : ∀ t u, ReversesDecreeInSameCircumstance g d t u → DefectiveJudgment g)
    (perfect_judgment : PerfectWisdom g)
    (wisdom_excludes_defect : ∀ x, PerfectWisdom x → ¬ DefectiveJudgment x)
    (alternative_was_possible : CouldHaveDecreedOtherwise g d) :
    CouldHaveDecreedOtherwise g d ∧ ¬ (∃ t u, ReversesDecreeInSameCircumstance g d t u) := by
  exact ⟨alternative_was_possible, fun ⟨t,u,revision⟩ => wisdom_excludes_defect g perfect_judgment (revision_implies_defect t u revision)⟩

/-- DM XXX.10, §§5–14. -/
theorem numerical_unity_of_the_divine_essence {α : Type u}
    (LimitDistinguishingNatureOf LimitDifferentiatingInstanceOf : α → α → Prop)
    (a b : α)
    (grounds_of_difference : a ≠ b → (∃ k, LimitDistinguishingNatureOf k a) ∨ (∃ k, LimitDifferentiatingInstanceOf k b))
    (no_distinguishing_limit : ∀ k, ¬ LimitDistinguishingNatureOf k a)
    (no_individuating_limit : ∀ k, ¬ LimitDifferentiatingInstanceOf k b) :
    a = b := by
  apply Classical.byContradiction
  intro distinct
  cases grounds_of_difference distinct with
  | inl left => obtain ⟨k, hk⟩ := left; exact no_distinguishing_limit k hk
  | inr right => obtain ⟨k, hk⟩ := right; exact no_individuating_limit k hk

/-- DM XXX.11, §§2–7, 40–46. -/
theorem limits_of_natural_vision {α : Type u}
    (BodilyVisible Sensible CreatedIntellect : α → Prop)
    (NaturallySeesEssence HasNaturalCapacityForDirectKnowledgeOf : α → α → Prop)
    (g : α)
    (sight_requires_sensible_object : BodilyVisible g → Sensible g)
    (beyond_the_senses : ¬ Sensible g)
    (vision_requires_capacity : ∀ i, NaturallySeesEssence i g → HasNaturalCapacityForDirectKnowledgeOf i g)
    (finite_capacity_limit : ∀ i, CreatedIntellect i → ¬ HasNaturalCapacityForDirectKnowledgeOf i g) :
    (¬ BodilyVisible g) ∧ (∀ i, CreatedIntellect i → ¬ NaturallySeesEssence i g) := by
  exact ⟨fun visible => beyond_the_senses (sight_requires_sensible_object visible), fun i created vision => finite_capacity_limit i created (vision_requires_capacity i vision)⟩

/-- DM XXX.11, §§40–46. -/
theorem supernatural_vision_preserves_the_natural_limit {α : Type u}
    (SeesThroughDivinelyGivenCapacity Sees HasAdequateNaturalCapacityFor NaturallySees : α → α → Prop)
    (i g : α)
    (given_capacity : SeesThroughDivinelyGivenCapacity i g)
    (given_capacity_enables_vision : ∀ x y, SeesThroughDivinelyGivenCapacity x y → Sees x y)
    (natural_capacity_absent : ¬ HasAdequateNaturalCapacityFor i g)
    (natural_vision_requires_capacity : NaturallySees i g → HasAdequateNaturalCapacityFor i g) :
    Sees i g ∧ ¬ NaturallySees i g := by
  exact ⟨given_capacity_enables_vision i g given_capacity, fun h => natural_capacity_absent (natural_vision_requires_capacity h)⟩

/-- DM XXX.12, §§1–7, 10–12. -/
theorem comprehension_and_quiddity {α : Type u}
    (Comprehends GraspsEverythingIntelligibleIn KnowsEssenceFromEffects AdequateLikeness : α → α → Prop)
    (i g : α)
    (comprehension_requires_adequacy : Comprehends i g → GraspsEverythingIntelligibleIn i g)
    (finite_capacity_limit : ¬ GraspsEverythingIntelligibleIn i g)
    (inference_requires_representation : KnowsEssenceFromEffects i g → (∃ e, AdequateLikeness e g))
    (no_adequate_effect : ∀ e, ¬ AdequateLikeness e g) :
    (¬ Comprehends i g) ∧ ¬ KnowsEssenceFromEffects i g := by
  exact ⟨fun h => finite_capacity_limit (comprehension_requires_adequacy h), fun h => (inference_requires_representation h).elim (fun e he => no_adequate_effect e he)⟩

/-- DM XXX.13, §§2–10. -/
theorem ineffability_relative_to_created_speech {α : Type u}
    (FullyExpressesTo ConveysTo : α → α → α → Prop)
    (FullyRepresentsNatureOf RefersThroughPartialConcept : α → α → Prop)
    (i g w : α)
    (communication_requires_concept : ∀ w, FullyExpressesTo w g i → (∃ c, ConveysTo w c i ∧ FullyRepresentsNatureOf c g))
    (limit_on_communication : ∀ w c, ConveysTo w c i → ¬ FullyRepresentsNatureOf c g)
    (successful_reference : RefersThroughPartialConcept w g) :
    (∀ w, ¬ FullyExpressesTo w g i) ∧ RefersThroughPartialConcept w g := by
  refine ⟨?_, successful_reference⟩
  intro word speaks
  obtain ⟨c, given, adequate⟩ := communication_requires_concept word speaks
  exact limit_on_communication word c given adequate

/-- DM XXX.14, §§2–4, 7–17. -/
theorem self_sufficient_intellectual_life {α : Type u}
    (UnderstandsItself EngagesInIntellectualActivity FullyActualWithoutReceptivePotential
      IntellectualInItsVeryNature SupremeGood
      : α → Prop)
    (NeedsForCompleteHappiness : α → α → Prop)
    (g : α)
    (self_knowledge : UnderstandsItself g)
    (understanding_is_living : ∀ x, UnderstandsItself x → EngagesInIntellectualActivity x)
    (simplicity_of_understanding : ∀ x, EngagesInIntellectualActivity x →
      FullyActualWithoutReceptivePotential x → IntellectualInItsVeryNature x)
    (no_unrealized_capacity : FullyActualWithoutReceptivePotential g)
    (self_sufficiency : ∀ x, SupremeGood x → ¬ (∃ y, NeedsForCompleteHappiness x y))
    (supreme_goodness : SupremeGood g) :
    IntellectualInItsVeryNature g ∧ ¬ (∃ y, NeedsForCompleteHappiness g y) := by
  exact ⟨simplicity_of_understanding g (understanding_is_living g self_knowledge) no_unrealized_capacity, self_sufficiency g supreme_goodness⟩

/-- DM XXX.15, §§3–7, 16–22, 29–34. -/
theorem one_knowledge_of_possibles_and_actuals {α : Type u}
    (PossibleCreature WillActuallyOccur PresentToEternity : α → Prop)
    (WithinPower KnownAsPossible KnownByVision : α → α → Prop)
    (g : α)
    (power_covers_possibles : ∀ x, PossibleCreature x → WithinPower g x)
    (power_is_known : ∀ x, WithinPower g x → KnownAsPossible g x)
    (future_is_present : ∀ x, WillActuallyOccur x → PresentToEternity x)
    (eternal_presence_is_known : ∀ x, PresentToEternity x → KnownByVision g x) :
    (∀ x, PossibleCreature x → KnownAsPossible g x) ∧ (∀ x, WillActuallyOccur x → KnownByVision g x) := by
  exact ⟨fun x hx => power_is_known x (power_covers_possibles x hx), fun x hx => eternal_presence_is_known x (future_is_present x hx)⟩

/-- DM XXX.15, §§29–34. -/
theorem foreknowledge_preserves_contingency {α : Type u}
    (WillOccur PresentToEternity CertainlyKnown ImmediateCausesMayOmit NecessitatedByProximateCause : α → Prop)
    (e : α)
    (event_occurs : WillOccur e)
    (eternal_presence : ∀ x, WillOccur x → PresentToEternity x)
    (certainty : ∀ x, PresentToEternity x → CertainlyKnown x)
    (proximate_alternative : ImmediateCausesMayOmit e)
    (necessitation_excludes_alternative : ∀ x, NecessitatedByProximateCause x → ¬ ImmediateCausesMayOmit x) :
    CertainlyKnown e ∧ ¬ NecessitatedByProximateCause e := by
  exact ⟨certainty e (eternal_presence e event_occurs), fun h => necessitation_excludes_alternative e h proximate_alternative⟩

/-- DM XXX.15, §§10–16, 32–35. -/
theorem one_science_under_distinct_concepts {α : Type u}
    (IntrinsicActOfDivineUnderstanding RepresentsAsActual RepresentsAsPossible : α → α → Prop)
    (g e v p c : α)
    (identity_of_divine_understanding : ∀ a, IntrinsicActOfDivineUnderstanding a g → a = e)
    (actual_knowledge : IntrinsicActOfDivineUnderstanding v g)
    (possible_knowledge : IntrinsicActOfDivineUnderstanding p g)
    (represented_as_actual : RepresentsAsActual v c)
    (represented_as_possible : RepresentsAsPossible p c) :
    v = p ∧ (RepresentsAsActual v c ∧ RepresentsAsPossible v c) := by
  have eq := (identity_of_divine_understanding v actual_knowledge).trans (identity_of_divine_understanding p possible_knowledge).symm
  exact ⟨eq,represented_as_actual,eq ▸ represented_as_possible⟩

/-- DM XXX.16, §§4–19, 25–37, 60–69. -/
theorem necessary_self_love_and_free_creaturely_objects {α : Type u}
    (SupremeGood Creature : α → Prop)
    (NecessarilyLoves RequiredForCompleteHappinessOf NecessarilyWillsProduction : α → α → Prop)
    (g : α)
    (supreme_goodness : SupremeGood g)
    (necessary_self_love : ∀ x, SupremeGood x → NecessarilyLoves x x)
    (no_creature_required : ∀ c, Creature c → ¬ RequiredForCompleteHappinessOf c g)
    (necessity_requires_good : ∀ c, Creature c → NecessarilyWillsProduction g c → RequiredForCompleteHappinessOf c g) :
    NecessarilyLoves g g ∧ (∀ c, Creature c → ¬ NecessarilyWillsProduction g c) := by
  exact ⟨necessary_self_love g supreme_goodness, fun c hc hw => no_creature_required c hc (necessity_requires_good c hc hw)⟩

/-- DM XXX.16, §§52–69. -/
theorem one_will_under_distinct_virtue_descriptions {α : Type u}
    (FullyActualWithoutReceptivePotential : α → Prop)
    (AcquiredDispositionIn PassiveReception VirtuousActOfWillOf : α → α → Prop)
    (g v : α)
    (no_unrealized_capacity : FullyActualWithoutReceptivePotential g)
    (acquisition_requires_reception : ∀ x, AcquiredDispositionIn x g → PassiveReception g x)
    (pure_act_excludes_reception : ∀ x, FullyActualWithoutReceptivePotential g → ¬ PassiveReception g x)
    (virtuous_choice : VirtuousActOfWillOf v g) :
    VirtuousActOfWillOf v g ∧ ¬ (∃ x, AcquiredDispositionIn x g) := by
  exact ⟨virtuous_choice, fun ⟨x,hx⟩ => pure_act_excludes_reception x no_unrealized_capacity (acquisition_requires_reception x hx)⟩

/-- DM XXX.17, §§3–8, 10, 24–26, 32–34, 51. -/
theorem scope_of_active_power {α : Type u}
    (CoherentlyProducibleEffect Contradictory : α → Prop)
    (WithinActivePower EffectOfEfficientContributionAlone : α → α → Prop)
    (g : α)
    (scope_of_power : ∀ e, CoherentlyProducibleEffect e → WithinActivePower g e)
    (producible_effects : ∀ c e, EffectOfEfficientContributionAlone c e → CoherentlyProducibleEffect e)
    (contradiction_excluded : ∀ e, WithinActivePower g e → ¬ Contradictory e) :
    (∀ c e, EffectOfEfficientContributionAlone c e → WithinActivePower g e) ∧ (∀ e, Contradictory e → ¬ WithinActivePower g e) := by
  exact ⟨fun c e h => scope_of_power e (producible_effects c e h), fun e h can => contradiction_excluded e can h⟩

/-- DM XXX.17, §§24–26, 32–34. -/
theorem general_omnipotence_and_casewise_judgment {α : Type u}
    (CoherentlyProducibleEffect : α → Prop)
    (CanProduce CanDecidePossibilityOf : α → α → Prop)
    (DeducesPowerByGeneralRule : α → α → α → Prop)
    (g i e : α)
    (scope_of_power : ∀ x, CoherentlyProducibleEffect x → CanProduce g x)
    (undecided_case : ¬ CanDecidePossibilityOf i e)
    (application_requires_possibility : ∀ x, DeducesPowerByGeneralRule i g x → CanDecidePossibilityOf i x) :
    (∀ x, CoherentlyProducibleEffect x → CanProduce g x) ∧ ¬ DeducesPowerByGeneralRule i g e := by
  exact ⟨scope_of_power, fun h => undecided_case (application_requires_possibility e h)⟩

end Suarez.DMXXX
