import Scholasticism.Aquinas.RefusalAndRemedyDisputed
import Scholasticism.Aquinas.FaithIntellectualFaults

namespace Aquinas.ExerciseOfIntellectDisputed

/-- II-II.15.1, arg. 1. The objection treats John 9 as excusing intellectual blindness. A universal exclusion of fault follows only if every case has that excusing ground. -/
theorem the_reading_of_john_that_excuses_blindness_requires_the_excusing_kind_of_blindness
    {C : Type}
    (blindness excuses culpable : C → Prop)
    (generalization : ∀ c, blindness c → excuses c)
    (excuseRule : ∀ c, excuses c → ¬ culpable c) :
    ∀ c, blindness c → ¬ culpable c := fun c h => excuseRule c (generalization c h)

/-- II-II.15.1, arg. 2. Taking the blindness of Isaiah 6 as punishment gives the objector a reason to distinguish this case from fault in the same respect. -/
theorem the_isaiah_objection_reasons_from_a_penal_reading_of_the_particular_blindness
    {C : Type}
    (punishment faultInSameRespect : C → Prop)
    (isaiahCase : C)
    (penalReading : punishment isaiahCase)
    (distinction : ∀ c, punishment c → ¬ faultInSameRespect c) :
    ∃ c, punishment c ∧ ¬ faultInSameRespect c := ⟨isaiahCase, penalReading, distinction isaiahCase penalReading⟩

/-- II-II.15.1, arg. 3. The objection joins Augustine’s voluntariness requirement with the delight in light described by Augustine and Ecclesiastes. -/
theorem liking_truth_would_exclude_voluntary_inattention_only_if_it_ruled_out_preferring_something_else
    {P : Type}
    (lovesTruth voluntarilyTurnsAway faultOfInattention : P → Prop)
    (loveOfTruth : ∀ p, lovesTruth p)
    (exclusivePreference : ∀ p, lovesTruth p → ¬ voluntarilyTurnsAway p)
    (voluntariness : ∀ p, faultOfInattention p → voluntarilyTurnsAway p) :
    ∀ p, ¬ faultOfInattention p := fun p h => exclusivePreference p (loveOfTruth p) (voluntariness p h)

/-- II-II.15.1, s. c.. Gregory’s Moralia counts intellectual blindness among the vices said to arise from lust. This is a textual premise about his classification. -/
theorem gregorys_list_supplies_a_vicious_instance_of_what_he_calls_blindness
    {K : Type}
    (namedAsEffectOfLust listedAsVice : K → Prop)
    (blindness : K)
    (genealogy : namedAsEffectOfLust blindness)
    (gregorianList : ∀ k, namedAsEffectOfLust k → listedAsVice k) :
    ∃ k, namedAsEffectOfLust k ∧ listedAsVice k := ⟨blindness, genealogy, gregorianList blindness genealogy⟩

/-- II-II.15.1, ad 1. The reply restricts the excusing sense to a natural defect preventing the relevant act of sight. -/
theorem an_inability_to_attend_removes_the_voluntary_omission_required_for_fault
    {P : Type}
    (ableToAttend omitsVoluntarily culpableOmission : P → Prop)
    (person : P)
    (unable : ¬ ableToAttend person)
    (opportunity : ∀ p, omitsVoluntarily p → ableToAttend p)
    (responsibility : ∀ p, culpableOmission p → omitsVoluntarily p) :
    ¬ culpableOmission person := fun h => unable (opportunity person (responsibility person h))

/-- II-II.15.1, ad 2. Aquinas refers the punishment objection to his second sense, loss of a habitual light additional to rational nature. -/
theorem loss_of_a_superadded_light_can_leave_the_natural_light_of_reason_present
    {P : Type}
    (hasNaturalLight hasSuperaddedLight penalLoss : P → Prop)
    (person : P)
    (nature : hasNaturalLight person)
    (punishment : penalLoss person)
    (loss : ∀ p, penalLoss p → ¬ hasSuperaddedLight p) :
    ∃ p, hasNaturalLight p ∧ ¬ hasSuperaddedLight p := ⟨person, nature, loss person punishment⟩

/-- II-II.15.1, ad 3. The reply distinguishes the goodness of truth considered in itself from a person’s aversion to what interferes with a more loved object. -/
theorem a_preferred_competing_object_can_draw_attention_away_from_a_truth_valued_in_itself
    {P O : Type}
    (prizes attends : P → O → Prop)
    (prefers : P → O → O → Prop)
    (person : P)
    (truth rival : O)
    (lovesTruth : prizes person truth)
    (preference : prefers person rival truth)
    (distraction : ∀ p x y, prefers p x y → ¬ attends p y) :
    ∃ p x, prizes p x ∧ ¬ attends p x := ⟨person, truth, lovesTruth, distraction person rival truth preference⟩

/-- II-II.15.2, arg. 1. The objection invokes one contrary to one and treats two ways of falling short of the gift of understanding as contraries in the same sense. -/
theorem uniqueness_of_every_opposite_would_identify_dullness_and_blindness
    {K : Type}
    (opposed : K → K → Prop)
    (gift dullness blindness : K)
    (gregory : opposed gift dullness)
    (visualAnalogy : opposed gift blindness)
    (uniqueness : ∀ g x y, opposed g x → opposed g y → x = y) :
    dullness = blindness := uniqueness gift dullness blindness gregory visualAnalogy

/-- II-II.15.2, arg. 2. Both are called failures of understanding in the objection. Its proposed identification requires that this description designate only one kind. -/
theorem using_one_broad_description_does_not_by_itself_identify_two_intellectual_defects
    {K : Type}
    (defectiveUnderstanding : K → Prop)
    (dullness blindness : K)
    (dull : defectiveUnderstanding dullness)
    (blind : defectiveUnderstanding blindness)
    (uniqueSense : ∀ x y, defectiveUnderstanding x → defectiveUnderstanding y → x = y) :
    dullness = blindness := uniqueSense dullness blindness dull blind

/-- II-II.15.2, arg. 3. The objector contrasts a natural defect with a voluntary blindness while citing Gregory’s account of dullness as a vice. -/
theorem an_entirely_natural_reading_of_dullness_would_conflict_with_gregorys_vice_classification
    {C : Type}
    (dullness purelyNatural vice : C → Prop)
    (instanceOfVice : C)
    (gregory : dullness instanceOfVice ∧ vice instanceOfVice)
    (naturalDefect : ∀ c, purelyNatural c → ¬ vice c) :
    ¬ (∀ c, dullness c → purelyNatural c) := fun h => naturalDefect instanceOfVice (h instanceOfVice gregory.1) gregory.2

/-- II-II.15.2, s. c.. Gregory assigns gluttony and lust as their respective origins. Reading these as characteristic origins supplies the distinction without assuming that different causes never share an effect. -/
theorem gregory_assigns_different_characteristic_origins_to_the_two_intellectual_defects
    {D C : Type}
    (characteristicOrigin : D → C)
    (dullness blindness : D)
    (gluttony lust : C)
    (firstGenealogy : characteristicOrigin dullness = gluttony)
    (secondGenealogy : characteristicOrigin blindness = lust)
    (distinctOrigins : gluttony ≠ lust) :
    dullness ≠ blindness := fun h => distinctOrigins (firstGenealogy.symm.trans ((congrArg characteristicOrigin h).trans secondGenealogy))

/-- II-II.15.2, ad arg.. Aquinas refers all three objections back to his distinction between failing to grasp altogether and eventually grasping a truth after explanation. -/
theorem the_collective_reply_recovers_a_positive_apprehension_in_a_case_of_difficulty
    {P T : Type}
    (difficult apprehends blindTo : P → T → Prop)
    (person : P)
    (truth : T)
    (difficulty : difficult person truth)
    (eventualGrasp : apprehends person truth)
    (completePrivation : ∀ p t, blindTo p t → ¬ apprehends p t) :
    difficult person truth ∧ ¬ blindTo person truth := Aquinas.FaithIntellectualFaults.a_difficult_apprehension_differs_from_total_blindness difficult apprehends blindTo person truth difficulty eventualGrasp completePrivation

/-- II-II.15.3, arg. 1. In the Retractationes Augustine corrects an overly broad statement in his Soliloquies by observing that many people lacking purity know many truths. -/
theorem augustines_retraction_exhibits_some_true_knowledge_in_someone_without_the_purity_in_question
    {P T : Type}
    (pure : P → Prop)
    (knows : P → T → Prop)
    (person : P)
    (truth : T)
    (counterexample : ¬ pure person)
    (knowledge : knows person truth) :
    ¬ (∀ p t, knows p t → pure p) := fun h => counterexample (h person truth knowledge)

/-- II-II.15.3, arg. 2. The objection concedes no direct alteration of the intellect by flesh and would thereby exclude every bodily impediment. -/
theorem the_objection_from_the_immateriality_of_intellect_needs_a_premise_identifying_impediment_with_direct_alteration
    {C : Type}
    (bodily altersIntellect impedesAct : C → Prop)
    (condition : C)
    (physical : bodily condition)
    (immateriality : ∀ c, bodily c → ¬ altersIntellect c)
    (contestedReduction : ∀ c, impedesAct c → altersIntellect c) :
    ¬ impedesAct condition := fun h => immateriality condition physical (contestedReduction condition h)

/-- II-II.15.3, arg. 3. The objection assumes that whichever vice is closer to the mind does more to obstruct it. -/
theorem the_proximity_objection_transfers_an_order_of_nearness_to_an_order_of_impediment
    {C : Type}
    (nearer obstructsMore : C → C → Prop)
    (spiritual bodily : C)
    (proximity : nearer spiritual bodily)
    (proposedOrder : ∀ c d, nearer c d → obstructsMore c d) :
    obstructsMore spiritual bodily := proposedOrder spiritual bodily proximity

/-- II-II.15.3, s. c.. The two claims reported from the Moralia distinguish a dullness of intellectual sense and a blindness of mind. -/
theorem gregorys_two_genealogies_do_not_require_identifying_their_effects
    {C D : Type}
    (assignedEffect : C → D)
    (gluttony lust : C)
    (dullness blindness : D)
    (gluttonyText : assignedEffect gluttony = dullness)
    (lustText : assignedEffect lust = blindness)
    (distinguishesEffects : dullness ≠ blindness) :
    assignedEffect gluttony ≠ assignedEffect lust := fun h => distinguishesEffects (gluttonyText.symm.trans (h.trans lustText))

/-- II-II.15.3, ad 1. The reply allows true and sometimes subtle reasoning through natural aptitude or an acquired habit while locating the distraction in particular acts. -/
theorem occasional_knowledge_is_compatible_with_an_impediment_on_another_occasion
    {P T : Type}
    (knowsTruth distracted : P → T → Prop)
    (person : P)
    (first later : T)
    (apprehension : knowsTruth person first)
    (distraction : distracted person later)
    (obstruction : ∀ p t, distracted p t → ¬ knowsTruth p t) :
    ∃ p t u, knowsTruth p t ∧ ¬ knowsTruth p u := ⟨person, first, later, apprehension, obstruction person later distraction⟩

/-- II-II.15.3, ad 2. Rather than asserting direct alteration of intellect, Aquinas points back to the explanation through mental occupation with sensible objects. -/
theorem an_impediment_to_using_intellect_can_act_through_competing_attention
    {E : Type}
    (absorbed freeToAbstract studiesIntelligible : E → Prop)
    (episode : E)
    (preoccupation : absorbed episode)
    (capture : ∀ e, absorbed e → ¬ freeToAbstract e)
    (need : ∀ e, studiesIntelligible e → freeToAbstract e) :
    ¬ studiesIntelligible episode := Aquinas.FaithIntellectualFaults.preoccupation_can_impede_intellectual_abstraction absorbed freeToAbstract studiesIntelligible episode preoccupation capture need

/-- II-II.15.3, ad 3. The reply compares the distance to which attention is drawn. It introduces a different comparison from proximity of a cause to the mind. -/
theorem drawing_attention_farther_away_can_reverse_the_proposed_order_of_impediment
    {C : Type}
    (moreRemote drawsFarther obstructsMore : C → C → Prop)
    (bodily spiritual : C)
    (remoteness : moreRemote bodily spiritual)
    (diversion : ∀ c d, moreRemote c d → drawsFarther c d)
    (cost : ∀ c d, drawsFarther c d → obstructsMore c d) :
    obstructsMore bodily spiritual := cost bodily spiritual (diversion bodily spiritual remoteness)

end Aquinas.ExerciseOfIntellectDisputed
