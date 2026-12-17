import Scholasticism.Aquinas.TertiaMotherAndAnnunciation

namespace Aquinas.Tertia

/-- ST III.31.1. Descent and the subject matter of the remedy. -/
theorem the_nature_receiving_the_remedy_is_identified_by_its_adamic_descent
    (E : Type)
    (christ adam : E)
    (descendsFrom sharesHumanStock : E → E → Prop)
    (assumesForHealing : E → Prop)
    (descent : descendsFrom christ adam)
    (nature : ∀ x y, descendsFrom x y → sharesHumanStock x y)
    (remedy : assumesForHealing christ)
    : sharesHumanStock christ adam ∧ assumesForHealing christ := ⟨nature christ adam descent, remedy⟩

/-- ST III.31.2. David and Abraham in the opening genealogy. -/
theorem descent_from_david_and_abraham_places_one_subject_under_both_promises
    (E : Type)
    (christ david abraham : E)
    (descendsFrom inPromisedLine : E → E → Prop)
    (royal : descendsFrom christ david)
    (patriarchal : descendsFrom christ abraham)
    (promise : ∀ x y, descendsFrom x y → inPromisedLine x y)
    : inPromisedLine christ david ∧ inPromisedLine christ abraham := ⟨promise christ david royal, promise christ abraham patriarchal⟩

/-- ST III.31.3. The direction of the two genealogies. -/
theorem two_ordered_genealogies_need_not_use_the_same_direction
    (E F : Type)
    (matthew luke : E)
    (firstEntry lastEntry : E → F)
    (christ ancestor : F)
    (descending : firstEntry matthew = ancestor ∧ lastEntry matthew = christ)
    (ascending : firstEntry luke = christ ∧ lastEntry luke = ancestor)
    (endpoints : ancestor ≠ christ)
    : lastEntry matthew = firstEntry luke ∧ firstEntry matthew ≠ firstEntry luke := ⟨descending.2.trans ascending.1.symm, fun h => endpoints (descending.1.symm.trans (h.trans ascending.1))⟩

/-- ST III.31.4. Four combinations in the comparison of origins. -/
theorem the_four_modes_of_origin_include_from_woman_without_man
    (E : Type)
    (adam eve ordinary christ : E)
    (fromMan fromWoman : E → Prop)
    (earth : ¬ fromMan adam ∧ ¬ fromWoman adam)
    (rib : fromMan eve ∧ ¬ fromWoman eve)
    (common : fromMan ordinary ∧ fromWoman ordinary)
    (virgin : ¬ fromMan christ ∧ fromWoman christ)
    : (∃ x, ¬ fromMan x ∧ ¬ fromWoman x) ∧ (∃ x, fromMan x ∧ ¬ fromWoman x) ∧ (∃ x, fromMan x ∧ fromWoman x) ∧ (∃ x, ¬ fromMan x ∧ fromWoman x) := ⟨⟨adam, earth⟩, ⟨eve, rib⟩, ⟨ordinary, common⟩, ⟨christ, virgin⟩⟩

/-- ST III.31.5. The material component in Aquinas’s account. -/
theorem a_maternal_material_contribution_is_distinguished_from_the_active_cause
    (E : Type)
    (material : E)
    (maternallyPrepared fitForConception furnishedForChrist : E → Prop)
    (preparation : maternallyPrepared material)
    (physiology : ∀ x, maternallyPrepared x → fitForConception x)
    (contribution : furnishedForChrist material)
    : fitForConception material ∧ furnishedForChrist material := ⟨physiology material preparation, contribution⟩

/-- ST III.31.6. Common stock and designated matter. -/
theorem mediated_descent_need_not_preserve_a_designated_portion_of_matter
    (E : Type)
    (christ mary ancestor : E)
    (descendsFrom containsSameParcel : E → E → Prop)
    (birth : descendsFrom christ mary)
    (maternalLine : descendsFrom mary ancestor)
    (ancestry : ∀ x y z, descendsFrom x y → descendsFrom y z → descendsFrom x z)
    (material : ¬ containsSameParcel christ ancestor)
    : descendsFrom christ ancestor ∧ ¬ containsSameParcel christ ancestor := ⟨ancestry christ mary ancestor birth maternalLine, material⟩

/-- ST III.31.7. The ancestor’s condition and Christ’s own conception. -/
theorem origin_in_an_ancestor_does_not_establish_an_immune_parcel_in_that_ancestor
    (E : Type)
    (ancestralPart : E → Prop)
    (liable immune : E → Prop)
    (commonCondition : ∀ x, ancestralPart x → liable x)
    (exclusion : ∀ x, liable x → ¬ immune x)
    : ¬ (∃ x, ancestralPart x ∧ immune x) := by
  rintro ⟨part, h, clean⟩
  exact exclusion part (commonCondition part h) clean

/-- ST III.31.8. The tithe of Levi in Abraham. -/
theorem bodily_descent_alone_does_not_make_christ_a_tithe_payer_in_abraham
    (E : Type)
    (christ : E)
    (bodilyDescent seminalDescent tithedInAncestor : E → Prop)
    (line : bodilyDescent christ)
    (mode : ¬ seminalDescent christ)
    (typologicalRule : ∀ x, tithedInAncestor x → seminalDescent x)
    : bodilyDescent christ ∧ ¬ tithedInAncestor christ := ⟨line, fun h => mode (typologicalRule christ h)⟩

/-- ST III.32.1. Common efficient causation and appropriation. -/
theorem appropriation_to_the_spirit_does_not_exclude_the_common_trinitarian_work
    (E : Type)
    (conception : E)
    (commonWork appropriatedToSpirit attributedExclusively : E → Prop)
    (operation : commonWork conception)
    (appropriation : appropriatedToSpirit conception)
    (common : ∀ x, commonWork x → ¬ attributedExclusively x)
    : appropriatedToSpirit conception ∧ ¬ attributedExclusively conception := ⟨appropriation, common conception operation⟩

/-- ST III.32.2. The sense of being conceived of the Holy Spirit. -/
theorem efficiency_and_consubstantiality_can_be_predicated_in_distinct_respects
    (E : Type)
    (spirit body son : E)
    (efficientlyForms consubstantialWith : E → E → Prop)
    (bodyFormed : efficientlyForms spirit body)
    (personalUnity : consubstantialWith son spirit)
    : (∃ x, efficientlyForms spirit x) ∧ consubstantialWith son spirit := ⟨⟨body, bodyFormed⟩, personalUnity⟩

/-- ST III.32.3. The Father’s incommunicable relation. -/
theorem producing_the_assumed_body_does_not_constitute_eternal_paternity
    (E : Type)
    (spirit son : E)
    (formsBody eternalGeneration fatherOf : E → E → Prop)
    (operation : formsBody spirit son)
    (hypostasis : ¬ eternalGeneration spirit son)
    (relation : ∀ x y, fatherOf x y → eternalGeneration x y)
    : formsBody spirit son ∧ ¬ fatherOf spirit son := ⟨operation, fun h => hypostasis (relation spirit son h)⟩

/-- ST III.32.4. Maternal agency in two phases. -/
theorem a_prior_act_of_preparation_is_distinct_from_immediate_efficient_formation
    (E : Type)
    (mary : E)
    (preparedMaterial directlyFormed furnishedMaterial : E → Prop)
    (preparation : preparedMaterial mary)
    (role : ∀ x, preparedMaterial x → furnishedMaterial x)
    (immediateCause : ¬ directlyFormed mary)
    : furnishedMaterial mary ∧ ¬ directlyFormed mary := ⟨role mary preparation, immediateCause⟩

/-- ST III.33.1. The first instant of conception. -/
theorem formation_and_assumption_are_located_at_the_same_first_instant
    (E : Type)
    (firstInstant formation assumption : E)
    (timeOf : E → E)
    (formationTime : timeOf formation = firstInstant)
    (assumptionTime : timeOf assumption = firstInstant)
    : timeOf formation = timeOf assumption := formationTime.trans assumptionTime.symm

/-- ST III.33.2. Assumption through the rational soul. -/
theorem immediate_assumption_of_a_human_body_requires_a_rational_soul_in_that_instant
    (E : Type)
    (firstInstant : E)
    (bodyAssumed rationallyAnimated : E → Prop)
    (assumption : bodyAssumed firstInstant)
    (mediation : ∀ t, bodyAssumed t → rationallyAnimated t)
    : rationallyAnimated firstInstant := mediation firstInstant assumption

/-- ST III.33.3. The exclusion of an antecedent human hypostasis. -/
theorem the_assumed_humanity_does_not_begin_as_an_independent_preexisting_person
    (E : Type)
    (firstInstant : E)
    (personalAssumption independentHypostasis : E → Prop)
    (immediate : personalAssumption firstInstant)
    (unity : ∀ t, personalAssumption t → ¬ independentHypostasis t)
    : ¬ independentHypostasis firstInstant := unity firstInstant immediate

/-- ST III.33.4. Natural in one respect and miraculous in its principal cause. -/
theorem a_natural_material_contribution_is_compatible_with_supernatural_principal_agency
    (E : Type)
    (conception : E)
    (naturalMatter supernaturalAgent miraculousWithoutQualification : E → Prop)
    (matter : naturalMatter conception)
    (agency : supernaturalAgent conception)
    (classification : ∀ x, supernaturalAgent x → miraculousWithoutQualification x)
    : naturalMatter conception ∧ miraculousWithoutQualification conception := ⟨matter, classification conception agency⟩

/-- ST III.34.1. Grace at the first instant. -/
theorem personal_union_at_conception_places_the_fullness_of_grace_there
    (E : Type)
    (firstInstant : E)
    (unitedToWord graceFromUnion : E → Prop)
    (assumption : unitedToWord firstInstant)
    (source : ∀ t, unitedToWord t → graceFromUnion t)
    : graceFromUnion firstInstant := source firstInstant assumption

/-- ST III.34.2. Free choice and the act of what is already perfected. -/
theorem the_operation_of_a_perfected_capacity_need_not_require_successive_formation
    (E : Type)
    (act : E)
    (perfectedIntellectualOperation requiresSuccessiveCompletion : E → Prop)
    (choice : perfectedIntellectualOperation act)
    (metaphysics : ∀ x, perfectedIntellectualOperation x → ¬ requiresSuccessiveCompletion x)
    : ¬ requiresSuccessiveCompletion act := metaphysics act choice

/-- ST III.34.3. Merit at the first instant. -/
theorem graced_free_choice_contributes_the_principle_of_merit
    (E : Type)
    (firstAct : E)
    (proceedsFromGrace freelyTurnsToGod meritorious : E → Prop)
    (sanctification : proceedsFromGrace firstAct)
    (choice : freelyTurnsToGod firstAct)
    (merit : ∀ x, proceedsFromGrace x → freelyTurnsToGod x → meritorious x)
    : meritorious firstAct := merit firstAct sanctification choice

/-- ST III.34.4. Possession of the beatific vision. -/
theorem perfect_grace_in_act_furnishes_the_argument_for_vision_at_conception
    (E : Type)
    (firstInstant : E)
    (gloryLevelGrace graceInAct seesEssence : E → Prop)
    (fullness : gloryLevelGrace firstInstant)
    (operation : graceInAct firstInstant)
    (vision : ∀ t, gloryLevelGrace t → graceInAct t → seesEssence t)
    : seesEssence firstInstant := vision firstInstant fullness operation

end Aquinas.Tertia
