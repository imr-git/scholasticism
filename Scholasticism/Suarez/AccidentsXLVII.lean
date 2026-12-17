import Batteries.Tactic.Classical
import Aesop

namespace Suarez.Accidents

/-- DM XLVII.1 §§11–15. Two objects can cease to be equal because only one of them changes. Whether they
    are equal is independent of anyone’s comparing them. These two observations motivate a category of
    mind-independent relations distinct from the intrinsic condition of either object alone. -/
theorem dm_47_1_real_relative_denomination {Bearer : Type u} {State : Type v}
    (fixedByIntrinsicState independentOfComparison groundedInRelatedObjects bearsObjectiveRelation
        requiresRelationalCategory : Bearer → Prop)
    (sameIntrinsicState counterpartChanged changedRelationalTruth : Bearer → State → State → Prop)
    (x : Bearer)
    (before after : State)
    (stable_intrinsic_state : sameIntrinsicState x before after)
    (comparison_depends_on_counterpart : counterpartChanged x before after → changedRelationalTruth x before
        after)
    (counterpart_changes : counterpartChanged x before after)
    (intrinsic_sufficiency_test : fixedByIntrinsicState x → (sameIntrinsicState x before after → ¬
        changedRelationalTruth x before after))
    (mind_independent_ground : independentOfComparison x ∧ groundedInRelatedObjects x)
    (ground_makes_true : groundedInRelatedObjects x ∧ independentOfComparison x → bearsObjectiveRelation x)
    (categorical_test : bearsObjectiveRelation x ∧ ¬ fixedByIntrinsicState x → requiresRelationalCategory x)
    : (changedRelationalTruth x before after ∧ ¬ fixedByIntrinsicState x) ∧ (requiresRelationalCategory x) := by
  classical
  aesop

/-- DM XLVII.2 §§12–18, 23–25. If one of two related things ceases to exist, the other can lose the
    relation while retaining the same intrinsic condition. That would be hard to explain if a separable
    positive feature of it had been destroyed. Suárez therefore favors a conceptual distinction between
    relation and ground that has a basis in the objects. -/
theorem dm_47_2_loss_without_added_mode {Relation : Type u}
    (counterpartCeases relationCeases groundChangesIntrinsically distinctFeatureOfGround
        groundAndCounterpartExist bearsObjectiveRelation noAdditionalIntrinsicFeature
        conceptualDistinctionWithRealBasis : Relation → Prop)
    (r : Relation)
    (loss_of_counterpart : counterpartCeases r → relationCeases r)
    (ground_persists : counterpartCeases r → ¬ groundChangesIntrinsically r)
    (loss_of_intrinsic_feature : distinctFeatureOfGround r ∧ relationCeases r → groundChangesIntrinsically r)
    (relation_grounded : groundAndCounterpartExist r → bearsObjectiveRelation r)
    (conceptual_distinction : bearsObjectiveRelation r ∧ noAdditionalIntrinsicFeature r →
        conceptualDistinctionWithRealBasis r)
    : (counterpartCeases r → relationCeases r ∧ ¬ distinctFeatureOfGround r) ∧ (groundAndCounterpartExist r ∧
        noAdditionalIntrinsicFeature r → conceptualDistinctionWithRealBasis r) := by
  classical
  aesop

/-- DM XLVII.3 §§4–13. A relational expression can describe something whose nature is intrinsic.
    Conversely, some things essentially depend on something else even though this dependence belongs to
    another category. Grammatical form alone cannot tell which metaphysical category applies. -/
theorem dm_47_3_relative_in_speech {Item : Type u}
    (relativeExpression intrinsicByDefinition categoricalRelation essentiallyInvolvesAnother : Item → Prop)
    (x : Item)
    (descriptive_counterexample : relativeExpression x ∧ intrinsicByDefinition x)
    (real_relation_requires_reference : categoricalRelation x → essentiallyInvolvesAnother x)
    (intrinsic_definition : intrinsicByDefinition x → ¬ essentiallyInvolvesAnother x)
    : relativeExpression x ∧ ¬ categoricalRelation x := by
  classical
  aesop

/-- DM XLVII.4 §§9–15, 19–21. Given the appropriate ground and an existing counterpart, a relation in
    the strict category simply connects the two. An action’s dependence on its source helps constitute
    the effect’s production. This explains how action can be essentially relational while belonging to
    its own category. -/
theorem dm_47_4_pure_reference {Feature : Type u}
    (categorical merelyRelates partlyConstitutesProduction actionDependence essentiallyRefers
        groundAndSuitableCounterpart relationObtains needsFurtherProductiveAction : Feature → Prop)
    (r : Feature)
    (bare_relation : categorical r → merelyRelates r)
    (constitutive_dependence : partlyConstitutesProduction r → ¬ merelyRelates r)
    (production_requires_source : actionDependence r → partlyConstitutesProduction r ∧ essentiallyRefers r)
    (sufficient_ground : groundAndSuitableCounterpart r → relationObtains r)
    (no_extra_cause : relationObtains r → ¬ needsFurtherProductiveAction r)
    : (actionDependence r → essentiallyRefers r ∧ ¬ categorical r) ∧ (groundAndSuitableCounterpart r → ¬
        needsFurtherProductiveAction r) := by
  classical
  aesop

/-- DM XLVII.5 §§4–7, 10–13. An object stands in a categorical relation only when it actually relates to
    another object. A fully suitable ground can persist while the counterpart is absent. Suitability for
    a relation therefore falls short of a particular instance of that relation. -/
theorem dm_47_5_actual_reference {Feature : Type u} {Bearer : Type v}
    (categorical : Feature → Prop)
    (counterpartExists suitableGround : Bearer → Prop)
    (currentlyRefers : Feature → Bearer → Bearer → Prop)
    (r : Feature)
    (s t : Bearer)
    (actual_relation : categorical r → currentlyRefers r s t)
    (requires_counterpart : currentlyRefers r s t → counterpartExists t)
    (ground_without_counterpart : suitableGround s ∧ ¬ counterpartExists t)
    : suitableGround s ∧ ¬ categorical r := by
  classical
  aesop

/-- DM XLVII.6 §§2–6. A particular simple relation has a real bearer. Relations borne by disjoint
    subjects consequently cannot be one numerically identical feature. Which subject is related in the
    first instance depends on where the relevant ground is found. -/
theorem dm_47_6_subject_of_relation {Feature : Type u} {Bearer : Type v}
    (realCategoricalRelation bearerDependentFeature : Feature → Prop)
    (existingBearer : Bearer → Prop)
    (inheresIn : Feature → Bearer → Prop)
    (sameParticularFeature : Feature → Feature → Prop)
    (disjointSubjects : Bearer → Bearer → Prop)
    (indirectlyQualifies : Feature → Bearer → Prop)
    (borneBy : Bearer → Bearer → Prop)
    (r : Feature)
    (a : Bearer)
    (v : Feature)
    (b : Bearer)
    (w : Feature)
    (s : Bearer)
    (distinct_bearers : inheresIn r a ∧ inheresIn v b)
    (unique_bearer : sameParticularFeature r v → (inheresIn r a ∧ inheresIn v b → ¬ disjointSubjects a b))
    (subjects_disjoint : disjointSubjects a b)
    (relation_is_feature : realCategoricalRelation w → bearerDependentFeature w)
    (actual_bearer : bearerDependentFeature w → (∃ t, existingBearer t ∧ inheresIn w t))
    (indirect_attribution : indirectlyQualifies w s → (∃ t, inheresIn w t ∧ borneBy t s))
    : ¬ sameParticularFeature r v ∧ (realCategoricalRelation w → (∃ t, existingBearer t ∧ inheresIn w t)) ∧
        (indirectlyQualifies w s → (∃ t, borneBy t s)) := by
  classical
  aesop

/-- DM XLVII.7 §§1–7, 12–14. The ground of a relation must be something real about its bearer. Two
    objects of one substantial kind can resemble each other precisely in kind. In that case the objects
    themselves provide the proximate ground for the resemblance. -/
theorem dm_47_7_foundation_may_be_substance {Entity : Type u}
    (sameSubstantialKind shareAnObjectiveFeature distinctSubstances groundsLikeness
        sufficientGroundForResemblance : Entity → Entity → Prop)
    (a b : Entity)
    (common_kind : sameSubstantialKind a b → shareAnObjectiveFeature a b)
    (objective_agreement : shareAnObjectiveFeature a b ∧ distinctSubstances a b → groundsLikeness a b)
    (ground_is_sufficient : groundsLikeness a b → sufficientGroundForResemblance a b)
    : sameSubstantialKind a b ∧ distinctSubstances a b → sufficientGroundForResemblance a b := by
  classical
  aesop

/-- DM XLVII.8 §§1, 6–14. A categorical relation requires an existing counterpart, even though that
    counterpart is external to the relational feature in its bearer. If the counterpart ceases to exist,
    the relation ceases too. The bearer’s intrinsic basis for it can survive. -/
theorem dm_47_8_dependence_on_existing_term {Entity : Type u}
    (existsAsTerm preserved : Entity → Prop)
    (realRelationBetween actualReference : Entity → Entity → Prop)
    (f t : Entity)
    (relation_requires_reference : realRelationBetween f t → actualReference f t)
    (reference_requires_existence : actualReference f t → existsAsTerm t)
    (preserved_ground_absent_counterpart : preserved f ∧ ¬ existsAsTerm t)
    : preserved f ∧ ¬ realRelationBetween f t := by
  classical
  aesop

/-- DM XLVII.9 §§3–6. A real relation requires a real distinction between its ground and its counterpart
    under the descriptions at issue. Relations of origin may require distinct individual bearers, as in
    the case of a son. Taking something to be identical to itself gives a conceptual comparison. -/
theorem dm_47_9_real_otherness {Entity : Type u}
    (realRelation distinctInReality individualOriginatesFrom proceedsFrom distinctIndividualBearers : Entity
        → Entity → Prop)
    (f t : Entity)
    (real_distinction : realRelation f t → distinctInReality f t)
    (identity_excludes_distinction : (f = t) → ¬ distinctInReality f t)
    (dependence_of_origin : individualOriginatesFrom f t → proceedsFrom f t)
    (distinct_individuals : proceedsFrom f t → distinctIndividualBearers f t)
    : ((f = t) → ¬ realRelation f t) ∧ (individualOriginatesFrom f t → distinctIndividualBearers f t) := by
  classical
  aesop

/-- DM XLVII.10 §§2–4, 12–16. Suárez distinguishes three immediate grounds for relations. Objects can
    agree in number or kind, stand to each other as agent and recipient, or count as a measure and what
    conforms to it. Classification turns on what grounds the particular relation. -/
theorem dm_47_10_three_proximate_grounds {Relation : Type u}
    (objectiveRelation agreementInKindOrNumber agentRecipientOrder conformityToStandard groundedInAgreement
        groundedInCausalRoles groundedInConformity : Relation → Prop)
    (r : Relation)
    (division_of_grounds : objectiveRelation r → agreementInKindOrNumber r ∨ agentRecipientOrder r ∨
        conformityToStandard r)
    (agreement_ground : agreementInKindOrNumber r → groundedInAgreement r)
    (causal_ground : agentRecipientOrder r → groundedInCausalRoles r)
    (standard_ground : conformityToStandard r → groundedInConformity r)
    : objectiveRelation r → groundedInAgreement r ∨ groundedInCausalRoles r ∨ groundedInConformity r := by
  classical
  aesop

/-- DM XLVII.11 §§10–21. Distinct things can resemble one another by belonging to the same species or to
    a broader kind. Agreement in species already entails agreement in the broader kind. One need not
    posit a second particular relation for that entailment. -/
theorem dm_47_11_generic_and_specific_likeness {Bearer : Type u}
    (sameSpecificKind sameBroaderKind distinctSubjects groundsLikeness : Bearer → Bearer → Prop)
    (a b : Bearer)
    (species_entails_genus : sameSpecificKind a b → sameBroaderKind a b)
    (agreement_grounds_likeness : sameBroaderKind a b ∧ distinctSubjects a b → groundsLikeness a b)
    : sameSpecificKind a b ∧ distinctSubjects a b → sameBroaderKind a b ∧ groundsLikeness a b := by
  classical
  aesop

/-- DM XLVII.12 §§2–6, 9–14. A past event can ground a present relation. Having fathered a child grounds
    present fatherhood toward that child while both exist. The historical fact survives the child’s
    death. Capacities, too, can ground relations when suitable counterparts exist. -/
theorem dm_47_12_generation_and_paternity {Individual : Type u}
    (childExists : Individual → Prop)
    (hasFathered currentlyFatherOf parentAndChildExist : Individual → Individual → Prop)
    (f c : Individual)
    (past_generation : hasFathered f c)
    (present_relation_requires_both : currentlyFatherOf f c ↔ hasFathered f c ∧ parentAndChildExist f c)
    (child_exists_if_both_do : parentAndChildExist f c → childExists c)
    : (parentAndChildExist f c → currentlyFatherOf f c) ∧ (¬ childExists c → hasFathered f c ∧ ¬
        currentlyFatherOf f c) := by
  classical
  aesop

/-- DM XLVII.13 §§7–9. Suárez follows the common account on which knowledge bears a real relation of
    conformity to its object. The object serves as its measure in the sense that it determines what
    would count as getting it right. Nobody has to perform a separate act of measurement. -/
theorem dm_47_13_measurement_as_conformity {Judgment : Type u} {Object : Type v}
    (deliberatelyUsedToMeasure : Object → Prop)
    (knowledgeOf accuratelyRepresents objectSetsAccuracyStandard : Judgment → Object → Prop)
    (k : Judgment)
    (obj : Object)
    (accuracy_condition : knowledgeOf k obj → accuratelyRepresents k obj)
    (object_sets_standard : accuratelyRepresents k obj → objectSetsAccuracyStandard k obj)
    (no_deliberate_measurement : ¬ deliberatelyUsedToMeasure obj)
    : knowledgeOf k obj → objectSetsAccuracyStandard k obj ∧ ¬ deliberatelyUsedToMeasure obj := by
  classical
  aesop

/-- DM XLVII.14 §§5–8. Suárez prefers to group loving with knowing. The object supplies a standard for a
    response, through its goodness in one case and its truth in the other. A relation considered instead
    in terms of causal influence belongs with powers in a suitably broad sense. -/
theorem dm_47_14_appetition_in_third_genus {Entity : Type u}
    (loveOf answersToObjectsGoodness objectSetsStandard contributesCausallyTo relatedByCausalRole : Entity →
        Entity → Prop)
    (a obj c e : Entity)
    (love_answers_to_value : loveOf a obj → answersToObjectsGoodness a obj)
    (value_sets_standard : answersToObjectsGoodness a obj → objectSetsStandard a obj)
    (causal_order : contributesCausallyTo c e → relatedByCausalRole c e)
    : (loveOf a obj → objectSetsStandard a obj) ∧ (contributesCausallyTo c e → relatedByCausalRole c e) := by
  classical
  aesop

/-- DM XLVII.15 §§8–14, 22–29. Knowing an object can ground a real relation in the knower even when
    being known adds no real relation in the object. Suárez finds this asymmetry throughout relations of
    conformity to a measure and also in the creature’s dependence on God. -/
theorem dm_47_15_asymmetric_real_relations {Entity : Type u}
    (knowledgeOf realReference objectiveConverseRelation creatureDependsOn realInBothDirections : Entity →
        Entity → Prop)
    (k obj c g : Entity)
    (intentional_asymmetry : knowledgeOf k obj → realReference k obj ∧ ¬ objectiveConverseRelation obj k)
    (causal_asymmetry : creatureDependsOn c g → realReference c g ∧ ¬ objectiveConverseRelation g c)
    (mutuality_criterion : ∀ u v, realInBothDirections u v ↔ realReference u v ∧ objectiveConverseRelation v u)
    : (knowledgeOf k obj → ¬ realInBothDirections k obj) ∧ (creatureDependsOn c g → ¬ realInBothDirections c
        g) := by
  classical
  aesop

/-- DM XLVII.16 §§6–14, 18–21, 28–34. A relation that runs only one way can have an existing object in
    which there is no corresponding relational feature. Even when both directions are real, an intrinsic
    feature of the counterpart can serve as the endpoint. Its converse relational description then
    accompanies that feature. -/
theorem dm_47_16_absolute_ground_as_terminus {Entity : Type u}
    (oneWayRelation existingCounterpart converseExists converseRequiredForCounterpart
        twoWayWithIntrinsicGround intrinsicFeatureIsCounterpart : Entity → Entity → Prop)
    (r t : Entity)
    (one_way_relation : oneWayRelation r t → existingCounterpart r t ∧ ¬ converseExists t r)
    (converse_requirement : converseRequiredForCounterpart r t → converseExists t r)
    (ground_in_mutual_case : twoWayWithIntrinsicGround r t → existingCounterpart r t ∧
        intrinsicFeatureIsCounterpart t r)
    : (oneWayRelation r t → existingCounterpart r t ∧ ¬ converseRequiredForCounterpart r t) ∧
        (twoWayWithIntrinsicGround r t → intrinsicFeatureIsCounterpart t r) := by
  classical
  aesop

/-- DM XLVII.17 §§3–11, 16–20, 27–28. One father with two sons bears two independently variable
    relations. One son can cease to exist while the father’s relation to the other persists. Different
    particular relations can therefore have the same bearer and the same kind of ground. -/
theorem dm_47_17_one_father_two_terms {Entity : Type u}
    (categoricalRelation merelyRelates hasClassifyingGround unityGround powerGround measureGround : Entity →
        Prop)
    (fatherhoodExistsAt sameRelationalInstance : Entity → Entity → Prop)
    (first after second w : Entity)
    (first_relation_persists : fatherhoodExistsAt first after)
    (second_relation_ceases : ¬ fatherhoodExistsAt second after)
    (identity_preserves_existence : sameRelationalInstance first second → (fatherhoodExistsAt first after ↔
        fatherhoodExistsAt second after))
    (relational_ground : categoricalRelation w → merelyRelates w ∧ hasClassifyingGround w)
    (division_of_grounds : hasClassifyingGround w → unityGround w ∨ powerGround w ∨ measureGround w)
    : (¬ sameRelationalInstance first second) ∧ (categoricalRelation w → merelyRelates w ∧ (unityGround w ∨
        powerGround w ∨ measureGround w)) := by
  classical
  aesop

/-- DM XLVII.18 §§2–6. Reversing the terms of a true relational claim yields the corresponding converse
    description. It does not follow that both bearers acquire relational features. Likeness can vary as
    its ground varies. A fixed ratio such as double stays fixed, and a relation considered simply as a
    relation has no contrary of its own. -/
theorem dm_47_18_conversion_without_mutuality {Entity : Type u}
    (variesInLikeness variesInFoundation strictlyRelationalAsSuch merelyRelates hasIntrinsicContrary : Entity
        → Prop)
    (realKnowledgeOf knownBy objectiveConverseRelation : Entity → Entity → Prop)
    (k obj r w : Entity)
    (converse_predication : realKnowledgeOf k obj → knownBy obj k ∧ ¬ objectiveConverseRelation obj k)
    (variation_in_ground : variesInLikeness r → variesInFoundation r)
    (purely_relational : strictlyRelationalAsSuch w → merelyRelates w)
    (no_intrinsic_contrary : merelyRelates w → ¬ hasIntrinsicContrary w)
    : ((realKnowledgeOf k obj → knownBy obj k ∧ ¬ objectiveConverseRelation obj k) ∧ (¬ variesInFoundation r
        → ¬ variesInLikeness r)) ∧ (strictlyRelationalAsSuch w → ¬ hasIntrinsicContrary w) := by
  classical
  aesop

/-- XLVII.1 §§11–15. Any predicate of a fixed intrinsic profile has the same truth value
    in both states. Equality with a changing counterpart can violate that condition. -/
theorem relational_truth_exceeds_intrinsic_profile
    {Bearer : Type u} {State : Type v} {Profile : Type w}
    (profile : State → Bearer → Profile) (related : State → Bearer → Bearer → Prop)
    {before after : State} {subject counterpart : Bearer}
    (unchanged : profile before subject = profile after subject)
    (initially : related before subject counterpart)
    (subsequently : ¬ related after subject counterpart) :
    ¬ ∃ predicate : Profile → Prop, ∀ state,
      related state subject counterpart ↔ predicate (profile state subject) := by
  rintro ⟨predicate, characterizes⟩
  have atFirst := (characterizes before).mp initially
  rw [unchanged] at atFirst
  exact subsequently ((characterizes after).mpr atFirst)

/-- A bearer has a feature of a given kind if some particular of that kind belongs to it. -/
def bearsFeatureOfKind {Feature : Type u} {Bearer : Type v}
    (bearerOf : Feature → Bearer) (kind : Feature → Prop) (subject : Bearer) : Prop :=
  ∃ f, bearerOf f = subject ∧ kind f

/-- XLVII.6 §§2–6. For simple features with a unique bearer, two bearers can satisfy
    one predicate through numerically distinct instances of the same kind. -/
theorem shared_predicate_and_distinct_instances {Feature : Type u} {Bearer : Type v}
    (bearerOf : Feature → Bearer) (kind : Feature → Prop)
    {first second : Feature} (firstOfKind : kind first) (secondOfKind : kind second)
    (separateBearers : bearerOf first ≠ bearerOf second) :
    bearsFeatureOfKind bearerOf kind (bearerOf first) ∧
    bearsFeatureOfKind bearerOf kind (bearerOf second) ∧ first ≠ second ∧
    ¬ ∃ f, bearerOf f = bearerOf first ∧ bearerOf f = bearerOf second := by
  refine ⟨⟨first, rfl, firstOfKind⟩, ⟨second, rfl, secondOfKind⟩, ?_, ?_⟩
  · exact fun same => separateBearers (congrArg bearerOf same)
  · rintro ⟨f, atFirst, atSecond⟩
    exact separateBearers (atFirst.symm.trans atSecond)

/-- XLVII.1, 4–5, 8. Fix a subject and a counterpart. On states in which the
    subject has the appropriate ground, a predicate of its intrinsic profile
    characterizes the relation exactly when counterpart existence is constant
    across states sharing that profile. -/
theorem relation_determined_on_grounded_profiles_iff
    {State : Type u} {Profile : Type v}
    (profile : State → Profile) (ground : Profile → Prop)
    (counterpart related : State → Prop)
    (sufficientGround : ∀ s, ground (profile s) → counterpart s → related s)
    (existingCounterpart : ∀ s, related s → counterpart s) :
    (∃ predicate : Profile → Prop, ∀ s, ground (profile s) →
      (related s ↔ predicate (profile s))) ↔
    ∀ s t, ground (profile s) → profile s = profile t →
      (counterpart s ↔ counterpart t) := by
  have atGround (s : State) (h : ground (profile s)) : related s ↔ counterpart s :=
    ⟨existingCounterpart s, sufficientGround s h⟩
  constructor
  · rintro ⟨predicate, characterizes⟩ s t grounded same
    have grounded' : ground (profile t) := same ▸ grounded
    calc
      counterpart s ↔ related s := (atGround s grounded).symm
      _ ↔ predicate (profile s) := characterizes s grounded
      _ ↔ predicate (profile t) := by rw [same]
      _ ↔ related t := (characterizes t grounded').symm
      _ ↔ counterpart t := atGround t grounded'
  · intro invariant
    refine ⟨fun p => ∃ t, profile t = p ∧ counterpart t, ?_⟩
    intro s grounded
    constructor
    · exact fun holds => ⟨s, rfl, existingCounterpart s holds⟩
    · rintro ⟨t, same, present⟩
      exact sufficientGround s grounded ((invariant s t grounded same.symm).mpr present)

/-- With the ground present in both states, let the counterpart exist exactly
    in state true. The two laws above can take any prescribed truth values
    while both the ground and this pattern of existence stay fixed. -/
theorem relation_laws_independent_on_two_states (sufficiency necessity : Prop) :
    ∃ related : Bool → Prop,
      ((∀ s, s = true → related s) ↔ sufficiency) ∧
      ((∀ s, related s → s = true) ↔ necessity) := by
  classical
  refine ⟨fun s => if s then sufficiency else ¬ necessity, ?_, ?_⟩
  · constructor
    · intro law
      simpa using law true rfl
    · rintro sufficient s rfl
      simpa using sufficient
  · constructor
    · intro law
      by_contra fails
      have impossible := law false (by simpa using fails)
      cases impossible
    · intro necessary s holds
      cases s with
      | false => exact False.elim ((by simpa using holds : ¬ necessity) necessary)
      | true => rfl

end Suarez.Accidents
