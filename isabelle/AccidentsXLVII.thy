theory AccidentsXLVII
  imports Main
begin

text \<open>DM XLVII.1, paragraphs 11–15. Two objects can cease to be equal because only one of them
    changes. Whether they are equal is independent of anyone’s comparing them. These two observations
    motivate a category of mind-independent relations distinct from the intrinsic condition of either
    object alone.\<close>
lemma dm_47_1_real_relative_denomination:
  fixes fixedByIntrinsicState independentOfComparison groundedInRelatedObjects bearsObjectiveRelation
        requiresRelationalCategory :: "'bearer \<Rightarrow> bool"
    and sameIntrinsicState counterpartChanged changedRelationalTruth :: "'bearer \<Rightarrow> 'state \<Rightarrow> 'state \<Rightarrow> bool"
    and x :: "'bearer"
    and before after :: "'state"
  assumes stable_intrinsic_state: "sameIntrinsicState x before after"
    and comparison_depends_on_counterpart: "counterpartChanged x before after \<longrightarrow> changedRelationalTruth x
        before after"
    and counterpart_changes: "counterpartChanged x before after"
    and intrinsic_sufficiency_test: "fixedByIntrinsicState x \<longrightarrow> (sameIntrinsicState x before after \<longrightarrow> \<not>
        changedRelationalTruth x before after)"
    and mind_independent_ground: "independentOfComparison x \<and> groundedInRelatedObjects x"
    and ground_makes_true: "groundedInRelatedObjects x \<and> independentOfComparison x \<longrightarrow> bearsObjectiveRelation x"
    and categorical_test: "bearsObjectiveRelation x \<and> \<not> fixedByIntrinsicState x \<longrightarrow> requiresRelationalCategory
        x"
  shows "(changedRelationalTruth x before after \<and> \<not> fixedByIntrinsicState x) \<and> (requiresRelationalCategory x)"
  using assms by blast

text \<open>DM XLVII.2, paragraphs 12–18, 23–25. If one of two related things ceases to exist, the other
    can lose the relation while retaining the same intrinsic condition. That would be hard to explain if
    a separable positive feature of it had been destroyed. Suárez therefore favors a conceptual
    distinction between relation and ground that has a basis in the objects.\<close>
lemma dm_47_2_loss_without_added_mode:
  fixes counterpartCeases relationCeases groundChangesIntrinsically distinctFeatureOfGround
        groundAndCounterpartExist bearsObjectiveRelation noAdditionalIntrinsicFeature
        conceptualDistinctionWithRealBasis :: "'relation \<Rightarrow> bool"
    and r :: "'relation"
  assumes loss_of_counterpart: "counterpartCeases r \<longrightarrow> relationCeases r"
    and ground_persists: "counterpartCeases r \<longrightarrow> \<not> groundChangesIntrinsically r"
    and loss_of_intrinsic_feature: "distinctFeatureOfGround r \<and> relationCeases r \<longrightarrow> groundChangesIntrinsically
        r"
    and relation_grounded: "groundAndCounterpartExist r \<longrightarrow> bearsObjectiveRelation r"
    and conceptual_distinction: "bearsObjectiveRelation r \<and> noAdditionalIntrinsicFeature r \<longrightarrow>
        conceptualDistinctionWithRealBasis r"
  shows "(counterpartCeases r \<longrightarrow> relationCeases r \<and> \<not> distinctFeatureOfGround r) \<and> (groundAndCounterpartExist
        r \<and> noAdditionalIntrinsicFeature r \<longrightarrow> conceptualDistinctionWithRealBasis r)"
  using assms by blast

text \<open>DM XLVII.3, paragraphs 4–13. A relational expression can describe something whose nature is
    intrinsic. Conversely, some things essentially depend on something else even though this dependence
    belongs to another category. Grammatical form alone cannot tell which metaphysical category applies.\<close>
lemma dm_47_3_relative_in_speech:
  fixes relativeExpression intrinsicByDefinition categoricalRelation essentiallyInvolvesAnother :: "'item \<Rightarrow>
        bool"
    and x :: "'item"
  assumes descriptive_counterexample: "relativeExpression x \<and> intrinsicByDefinition x"
    and real_relation_requires_reference: "categoricalRelation x \<longrightarrow> essentiallyInvolvesAnother x"
    and intrinsic_definition: "intrinsicByDefinition x \<longrightarrow> \<not> essentiallyInvolvesAnother x"
  shows "relativeExpression x \<and> \<not> categoricalRelation x"
  using assms by blast

text \<open>DM XLVII.4, paragraphs 9–15, 19–21. Given the appropriate ground and an existing
    counterpart, a relation in the strict category simply connects the two. An action’s dependence on
    its source helps constitute the effect’s production. This explains how action can be essentially
    relational while belonging to its own category.\<close>
lemma dm_47_4_pure_reference:
  fixes categorical merelyRelates partlyConstitutesProduction actionDependence essentiallyRefers
        groundAndSuitableCounterpart relationObtains needsFurtherProductiveAction :: "'feature \<Rightarrow> bool"
    and r :: "'feature"
  assumes bare_relation: "categorical r \<longrightarrow> merelyRelates r"
    and constitutive_dependence: "partlyConstitutesProduction r \<longrightarrow> \<not> merelyRelates r"
    and production_requires_source: "actionDependence r \<longrightarrow> partlyConstitutesProduction r \<and> essentiallyRefers r"
    and sufficient_ground: "groundAndSuitableCounterpart r \<longrightarrow> relationObtains r"
    and no_extra_cause: "relationObtains r \<longrightarrow> \<not> needsFurtherProductiveAction r"
  shows "(actionDependence r \<longrightarrow> essentiallyRefers r \<and> \<not> categorical r) \<and> (groundAndSuitableCounterpart r \<longrightarrow> \<not>
        needsFurtherProductiveAction r)"
  using assms by blast

text \<open>DM XLVII.5, paragraphs 4–7, 10–13. An object stands in a categorical relation only when it
    actually relates to another object. A fully suitable ground can persist while the counterpart is
    absent. Suitability for a relation therefore falls short of a particular instance of that relation.\<close>
lemma dm_47_5_actual_reference:
  fixes categorical :: "'feature \<Rightarrow> bool"
    and counterpartExists suitableGround :: "'bearer \<Rightarrow> bool"
    and currentlyRefers :: "'feature \<Rightarrow> 'bearer \<Rightarrow> 'bearer \<Rightarrow> bool"
    and r :: "'feature"
    and s t :: "'bearer"
  assumes actual_relation: "categorical r \<longrightarrow> currentlyRefers r s t"
    and requires_counterpart: "currentlyRefers r s t \<longrightarrow> counterpartExists t"
    and ground_without_counterpart: "suitableGround s \<and> \<not> counterpartExists t"
  shows "suitableGround s \<and> \<not> categorical r"
  using assms by blast

text \<open>DM XLVII.6, paragraphs 2–6. A particular simple relation has a real bearer. Relations borne
    by disjoint subjects consequently cannot be one numerically identical feature. Which subject is
    related in the first instance depends on where the relevant ground is found.\<close>
lemma dm_47_6_subject_of_relation:
  fixes realCategoricalRelation bearerDependentFeature :: "'feature \<Rightarrow> bool"
    and existingBearer :: "'bearer \<Rightarrow> bool"
    and inheresIn :: "'feature \<Rightarrow> 'bearer \<Rightarrow> bool"
    and sameParticularFeature :: "'feature \<Rightarrow> 'feature \<Rightarrow> bool"
    and disjointSubjects :: "'bearer \<Rightarrow> 'bearer \<Rightarrow> bool"
    and indirectlyQualifies :: "'feature \<Rightarrow> 'bearer \<Rightarrow> bool"
    and borneBy :: "'bearer \<Rightarrow> 'bearer \<Rightarrow> bool"
    and r :: "'feature"
    and a :: "'bearer"
    and v :: "'feature"
    and b :: "'bearer"
    and w :: "'feature"
    and s :: "'bearer"
  assumes distinct_bearers: "inheresIn r a \<and> inheresIn v b"
    and unique_bearer: "sameParticularFeature r v \<longrightarrow> (inheresIn r a \<and> inheresIn v b \<longrightarrow> \<not> disjointSubjects a b)"
    and subjects_disjoint: "disjointSubjects a b"
    and relation_is_feature: "realCategoricalRelation w \<longrightarrow> bearerDependentFeature w"
    and actual_bearer: "bearerDependentFeature w \<longrightarrow> (\<exists>t. existingBearer t \<and> inheresIn w t)"
    and indirect_attribution: "indirectlyQualifies w s \<longrightarrow> (\<exists>t. inheresIn w t \<and> borneBy t s)"
  shows "\<not> sameParticularFeature r v \<and> (realCategoricalRelation w \<longrightarrow> (\<exists>t. existingBearer t \<and> inheresIn w t)) \<and>
        (indirectlyQualifies w s \<longrightarrow> (\<exists>t. borneBy t s))"
  using assms by blast

text \<open>DM XLVII.7, paragraphs 1–7, 12–14. The ground of a relation must be something real about its
    bearer. Two objects of one substantial kind can resemble each other precisely in kind. In that case
    the objects themselves provide the proximate ground for the resemblance.\<close>
lemma dm_47_7_foundation_may_be_substance:
  fixes sameSubstantialKind shareAnObjectiveFeature distinctSubstances groundsLikeness
        sufficientGroundForResemblance :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and a b :: "'a"
  assumes common_kind: "sameSubstantialKind a b \<longrightarrow> shareAnObjectiveFeature a b"
    and objective_agreement: "shareAnObjectiveFeature a b \<and> distinctSubstances a b \<longrightarrow> groundsLikeness a b"
    and ground_is_sufficient: "groundsLikeness a b \<longrightarrow> sufficientGroundForResemblance a b"
  shows "sameSubstantialKind a b \<and> distinctSubstances a b \<longrightarrow> sufficientGroundForResemblance a b"
  using assms by blast

text \<open>DM XLVII.8, paragraphs 1, 6–14. A categorical relation requires an existing counterpart,
    even though that counterpart is external to the relational feature in its bearer. If the counterpart
    ceases to exist, the relation ceases too. The bearer’s intrinsic basis for it can survive.\<close>
lemma dm_47_8_dependence_on_existing_term:
  fixes existsAsTerm preserved :: "'a \<Rightarrow> bool"
    and realRelationBetween actualReference :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and f t :: "'a"
  assumes relation_requires_reference: "realRelationBetween f t \<longrightarrow> actualReference f t"
    and reference_requires_existence: "actualReference f t \<longrightarrow> existsAsTerm t"
    and preserved_ground_absent_counterpart: "preserved f \<and> \<not> existsAsTerm t"
  shows "preserved f \<and> \<not> realRelationBetween f t"
  using assms by blast

text \<open>DM XLVII.9, paragraphs 3–6. A real relation requires a real distinction between its ground
    and its counterpart under the descriptions at issue. Relations of origin may require distinct
    individual bearers, as in the case of a son. Taking something to be identical to itself gives a
    conceptual comparison.\<close>
lemma dm_47_9_real_otherness:
  fixes realRelation distinctInReality individualOriginatesFrom proceedsFrom distinctIndividualBearers :: "'a
        \<Rightarrow> 'a \<Rightarrow> bool"
    and f t :: "'a"
  assumes real_distinction: "realRelation f t \<longrightarrow> distinctInReality f t"
    and identity_excludes_distinction: "(f = t) \<longrightarrow> \<not> distinctInReality f t"
    and dependence_of_origin: "individualOriginatesFrom f t \<longrightarrow> proceedsFrom f t"
    and distinct_individuals: "proceedsFrom f t \<longrightarrow> distinctIndividualBearers f t"
  shows "((f = t) \<longrightarrow> \<not> realRelation f t) \<and> (individualOriginatesFrom f t \<longrightarrow> distinctIndividualBearers f t)"
  using assms by blast

text \<open>DM XLVII.10, paragraphs 2–4, 12–16. Suárez distinguishes three immediate grounds for
    relations. Objects can agree in number or kind, stand to each other as agent and recipient, or count
    as a measure and what conforms to it. Classification turns on what grounds the particular relation.\<close>
lemma dm_47_10_three_proximate_grounds:
  fixes objectiveRelation agreementInKindOrNumber agentRecipientOrder conformityToStandard
        groundedInAgreement groundedInCausalRoles groundedInConformity :: "'relation \<Rightarrow> bool"
    and r :: "'relation"
  assumes division_of_grounds: "objectiveRelation r \<longrightarrow> agreementInKindOrNumber r \<or> agentRecipientOrder r \<or>
        conformityToStandard r"
    and agreement_ground: "agreementInKindOrNumber r \<longrightarrow> groundedInAgreement r"
    and causal_ground: "agentRecipientOrder r \<longrightarrow> groundedInCausalRoles r"
    and standard_ground: "conformityToStandard r \<longrightarrow> groundedInConformity r"
  shows "objectiveRelation r \<longrightarrow> groundedInAgreement r \<or> groundedInCausalRoles r \<or> groundedInConformity r"
  using assms by blast

text \<open>DM XLVII.11, paragraphs 10–21. Distinct things can resemble one another by belonging to the
    same species or to a broader kind. Agreement in species already entails agreement in the broader
    kind. One need not posit a second particular relation for that entailment.\<close>
lemma dm_47_11_generic_and_specific_likeness:
  fixes sameSpecificKind sameBroaderKind distinctSubjects groundsLikeness :: "'bearer \<Rightarrow> 'bearer \<Rightarrow> bool"
    and a b :: "'bearer"
  assumes species_entails_genus: "sameSpecificKind a b \<longrightarrow> sameBroaderKind a b"
    and agreement_grounds_likeness: "sameBroaderKind a b \<and> distinctSubjects a b \<longrightarrow> groundsLikeness a b"
  shows "sameSpecificKind a b \<and> distinctSubjects a b \<longrightarrow> sameBroaderKind a b \<and> groundsLikeness a b"
  using assms by blast

text \<open>DM XLVII.12, paragraphs 2–6, 9–14. A past event can ground a present relation. Having
    fathered a child grounds present fatherhood toward that child while both exist. The historical fact
    survives the child’s death. Capacities, too, can ground relations when suitable counterparts exist.\<close>
lemma dm_47_12_generation_and_paternity:
  fixes childExists :: "'individual \<Rightarrow> bool"
    and hasFathered currentlyFatherOf parentAndChildExist :: "'individual \<Rightarrow> 'individual \<Rightarrow> bool"
    and f c :: "'individual"
  assumes past_generation: "hasFathered f c"
    and present_relation_requires_both: "currentlyFatherOf f c \<longleftrightarrow> hasFathered f c \<and> parentAndChildExist f c"
    and child_exists_if_both_do: "parentAndChildExist f c \<longrightarrow> childExists c"
  shows "(parentAndChildExist f c \<longrightarrow> currentlyFatherOf f c) \<and> (\<not> childExists c \<longrightarrow> hasFathered f c \<and> \<not>
        currentlyFatherOf f c)"
  using assms by blast

text \<open>DM XLVII.13, paragraphs 7–9. Suárez follows the common account on which knowledge bears a
    real relation of conformity to its object. The object serves as its measure in the sense that it
    determines what would count as getting it right. Nobody has to perform a separate act of
    measurement.\<close>
lemma dm_47_13_measurement_as_conformity:
  fixes deliberatelyUsedToMeasure :: "'object \<Rightarrow> bool"
    and knowledgeOf accuratelyRepresents objectSetsAccuracyStandard :: "'judgment \<Rightarrow> 'object \<Rightarrow> bool"
    and k :: "'judgment"
    and obj :: "'object"
  assumes accuracy_condition: "knowledgeOf k obj \<longrightarrow> accuratelyRepresents k obj"
    and object_sets_standard: "accuratelyRepresents k obj \<longrightarrow> objectSetsAccuracyStandard k obj"
    and no_deliberate_measurement: "\<not> deliberatelyUsedToMeasure obj"
  shows "knowledgeOf k obj \<longrightarrow> objectSetsAccuracyStandard k obj \<and> \<not> deliberatelyUsedToMeasure obj"
  using assms by blast

text \<open>DM XLVII.14, paragraphs 5–8. Suárez prefers to group loving with knowing. The object
    supplies a standard for a response, through its goodness in one case and its truth in the other. A
    relation considered instead in terms of causal influence belongs with powers in a suitably broad
    sense.\<close>
lemma dm_47_14_appetition_in_third_genus:
  fixes loveOf answersToObjectsGoodness objectSetsStandard contributesCausallyTo relatedByCausalRole :: "'a \<Rightarrow>
        'a \<Rightarrow> bool"
    and a obj c e :: "'a"
  assumes love_answers_to_value: "loveOf a obj \<longrightarrow> answersToObjectsGoodness a obj"
    and value_sets_standard: "answersToObjectsGoodness a obj \<longrightarrow> objectSetsStandard a obj"
    and causal_order: "contributesCausallyTo c e \<longrightarrow> relatedByCausalRole c e"
  shows "(loveOf a obj \<longrightarrow> objectSetsStandard a obj) \<and> (contributesCausallyTo c e \<longrightarrow> relatedByCausalRole c e)"
  using assms by blast

text \<open>DM XLVII.15, paragraphs 8–14, 22–29. Knowing an object can ground a real relation in the
    knower even when being known adds no real relation in the object. Suárez finds this asymmetry
    throughout relations of conformity to a measure and also in the creature’s dependence on God.\<close>
lemma dm_47_15_asymmetric_real_relations:
  fixes knowledgeOf realReference objectiveConverseRelation creatureDependsOn realInBothDirections :: "'a \<Rightarrow>
        'a \<Rightarrow> bool"
    and k obj c g :: "'a"
  assumes intentional_asymmetry: "knowledgeOf k obj \<longrightarrow> realReference k obj \<and> \<not> objectiveConverseRelation obj k"
    and causal_asymmetry: "creatureDependsOn c g \<longrightarrow> realReference c g \<and> \<not> objectiveConverseRelation g c"
    and mutuality_criterion: "\<forall>u v. realInBothDirections u v \<longleftrightarrow> realReference u v \<and> objectiveConverseRelation
        v u"
  shows "(knowledgeOf k obj \<longrightarrow> \<not> realInBothDirections k obj) \<and> (creatureDependsOn c g \<longrightarrow> \<not> realInBothDirections
        c g)"
  using assms by blast

text \<open>DM XLVII.16, paragraphs 6–14, 18–21, 28–34. A relation that runs only one way can have an
    existing object in which there is no corresponding relational feature. Even when both directions are
    real, an intrinsic feature of the counterpart can serve as the endpoint. Its converse relational
    description then accompanies that feature.\<close>
lemma dm_47_16_absolute_ground_as_terminus:
  fixes oneWayRelation existingCounterpart converseExists converseRequiredForCounterpart
        twoWayWithIntrinsicGround intrinsicFeatureIsCounterpart :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and r t :: "'a"
  assumes one_way_relation: "oneWayRelation r t \<longrightarrow> existingCounterpart r t \<and> \<not> converseExists t r"
    and converse_requirement: "converseRequiredForCounterpart r t \<longrightarrow> converseExists t r"
    and ground_in_mutual_case: "twoWayWithIntrinsicGround r t \<longrightarrow> existingCounterpart r t \<and>
        intrinsicFeatureIsCounterpart t r"
  shows "(oneWayRelation r t \<longrightarrow> existingCounterpart r t \<and> \<not> converseRequiredForCounterpart r t) \<and>
        (twoWayWithIntrinsicGround r t \<longrightarrow> intrinsicFeatureIsCounterpart t r)"
  using assms by blast

text \<open>DM XLVII.17, paragraphs 3–11, 16–20, 27–28. One father with two sons bears two
    independently variable relations. One son can cease to exist while the father’s relation to the
    other persists. Different particular relations can therefore have the same bearer and the same kind
    of ground.\<close>
lemma dm_47_17_one_father_two_terms:
  fixes categoricalRelation merelyRelates hasClassifyingGround unityGround powerGround measureGround :: "'a \<Rightarrow>
        bool"
    and fatherhoodExistsAt sameRelationalInstance :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first after second w :: "'a"
  assumes first_relation_persists: "fatherhoodExistsAt first after"
    and second_relation_ceases: "\<not> fatherhoodExistsAt second after"
    and identity_preserves_existence: "sameRelationalInstance first second \<longrightarrow> (fatherhoodExistsAt first after
        \<longleftrightarrow> fatherhoodExistsAt second after)"
    and relational_ground: "categoricalRelation w \<longrightarrow> merelyRelates w \<and> hasClassifyingGround w"
    and division_of_grounds: "hasClassifyingGround w \<longrightarrow> unityGround w \<or> powerGround w \<or> measureGround w"
  shows "(\<not> sameRelationalInstance first second) \<and> (categoricalRelation w \<longrightarrow> merelyRelates w \<and> (unityGround w
        \<or> powerGround w \<or> measureGround w))"
  using assms by blast

text \<open>DM XLVII.18, paragraphs 2–6. Reversing the terms of a true relational claim yields the
    corresponding converse description. It does not follow that both bearers acquire relational
    features. Likeness can vary as its ground varies. A fixed ratio such as double stays fixed, and a
    relation considered simply as a relation has no contrary of its own.\<close>
lemma dm_47_18_conversion_without_mutuality:
  fixes variesInLikeness variesInFoundation strictlyRelationalAsSuch merelyRelates hasIntrinsicContrary ::
        "'a \<Rightarrow> bool"
    and realKnowledgeOf knownBy objectiveConverseRelation :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and k obj r w :: "'a"
  assumes converse_predication: "realKnowledgeOf k obj \<longrightarrow> knownBy obj k \<and> \<not> objectiveConverseRelation obj k"
    and variation_in_ground: "variesInLikeness r \<longrightarrow> variesInFoundation r"
    and purely_relational: "strictlyRelationalAsSuch w \<longrightarrow> merelyRelates w"
    and no_intrinsic_contrary: "merelyRelates w \<longrightarrow> \<not> hasIntrinsicContrary w"
  shows "((realKnowledgeOf k obj \<longrightarrow> knownBy obj k \<and> \<not> objectiveConverseRelation obj k) \<and> (\<not> variesInFoundation
        r \<longrightarrow> \<not> variesInLikeness r)) \<and> (strictlyRelationalAsSuch w \<longrightarrow> \<not> hasIntrinsicContrary w)"
  using assms by blast
text \<open>XLVII.1, paragraphs 11–15. Any predicate of a fixed intrinsic profile has
  the same truth value in both states. Equality with a changing counterpart can violate
  that condition.\<close>
theorem relational_truth_exceeds_intrinsic_profile:
  fixes profile :: "'state \<Rightarrow> 'bearer \<Rightarrow> 'profile"
    and related :: "'state \<Rightarrow> 'bearer \<Rightarrow> 'bearer \<Rightarrow> bool"
  assumes unchanged: "profile before subject = profile after subject"
    and initially: "related before subject counterpart"
    and subsequently: "\<not> related after subject counterpart"
  shows "\<not> (\<exists>predicate. \<forall>state.
    related state subject counterpart \<longleftrightarrow> predicate (profile state subject))"
  using assms by metis

text \<open>A bearer has a feature of a given kind if some particular of that kind belongs to it.\<close>
definition bears_feature_of_kind ::
  "('feature \<Rightarrow> 'bearer) \<Rightarrow> ('feature \<Rightarrow> bool) \<Rightarrow> 'bearer \<Rightarrow> bool" where
  "bears_feature_of_kind bearer_of kind subject \<longleftrightarrow> (\<exists>f. bearer_of f = subject \<and> kind f)"

text \<open>XLVII.6, paragraphs 2–6. For simple features with a unique bearer, two
  bearers can satisfy one predicate through numerically distinct instances of the same kind.\<close>
theorem shared_predicate_and_distinct_instances:
  fixes bearer_of :: "'feature \<Rightarrow> 'bearer"
    and kind :: "'feature \<Rightarrow> bool"
  assumes "kind first" "kind second" "bearer_of first \<noteq> bearer_of second"
  shows "bears_feature_of_kind bearer_of kind (bearer_of first) \<and>
    bears_feature_of_kind bearer_of kind (bearer_of second) \<and> first \<noteq> second \<and>
    \<not> (\<exists>f. bearer_of f = bearer_of first \<and> bearer_of f = bearer_of second)"
  using assms unfolding bears_feature_of_kind_def by metis


text \<open>XLVII.1, 4–5, 8. For a fixed subject and counterpart, consider the
  states in which the intrinsic profile provides an appropriate ground.
  A predicate of that profile characterizes the relation exactly when
  counterpart existence is constant among states sharing the profile.\<close>
theorem relation_determined_on_grounded_profiles_iff:
  fixes profile :: "'state \<Rightarrow> 'profile"
    and ground :: "'profile \<Rightarrow> bool"
    and counterpart related :: "'state \<Rightarrow> bool"
  assumes suffices: "\<And>s. ground (profile s) \<Longrightarrow> counterpart s \<Longrightarrow> related s"
    and requires: "\<And>s. related s \<Longrightarrow> counterpart s"
  shows "(\<exists>predicate. \<forall>s. ground (profile s) \<longrightarrow> (related s \<longleftrightarrow> predicate (profile s)))
    \<longleftrightarrow> (\<forall>s t. ground (profile s) \<longrightarrow> profile s = profile t \<longrightarrow>
      (counterpart s \<longleftrightarrow> counterpart t))"
proof
  assume "\<exists>predicate. \<forall>s. ground (profile s) \<longrightarrow> (related s \<longleftrightarrow> predicate (profile s))"
  then obtain predicate where
    characterizes: "\<And>s. ground (profile s) \<Longrightarrow> (related s \<longleftrightarrow> predicate (profile s))"
    by blast
  show "\<forall>s t. ground (profile s) \<longrightarrow> profile s = profile t \<longrightarrow>
    (counterpart s \<longleftrightarrow> counterpart t)" using characterizes requires suffices by metis
next
  assume invariant: "\<forall>s t. ground (profile s) \<longrightarrow> profile s = profile t \<longrightarrow>
    (counterpart s \<longleftrightarrow> counterpart t)"
  show "\<exists>predicate. \<forall>s. ground (profile s) \<longrightarrow> (related s \<longleftrightarrow> predicate (profile s))"
    by (rule exI[of _ "\<lambda>p. \<exists>t. profile t = p \<and> counterpart t"])
       (use invariant requires suffices in metis)
qed

text \<open>Fix a ground present at both Boolean states and a counterpart present
  exactly at True. Varying only the relation realizes all four assignments
  to ground sufficiency and counterpart necessity.\<close>
theorem relation_laws_independent_on_two_states:
  fixes sufficiency necessity :: bool
  shows "\<exists>related :: bool \<Rightarrow> bool.
    ((\<forall>s. s \<longrightarrow> related s) \<longleftrightarrow> sufficiency) \<and>
    ((\<forall>s. related s \<longrightarrow> s) \<longleftrightarrow> necessity)"
  by (rule exI[of _ "\<lambda>s. if s then sufficiency else \<not> necessity"]) auto

end
