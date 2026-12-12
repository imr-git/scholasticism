import Scholasticism.Aquinas.TertiaTeachingAndSigns

namespace Aquinas.Tertia

/-- ST III.46.1. Necessity relative to the divine ordinance. -/
theorem necessity_under_an_ordinance_does_not_establish_absolute_necessity
    (E : Type)
    (actual alternative : E)
    (ordained passion : E → Prop)
    (actualOrder : ordained actual)
    (fulfilment : ∀ w, ordained w → passion w)
    (otherPossibility : ¬ passion alternative)
    : passion actual ∧ ¬ (∀ w, passion w) := ⟨fulfilment actual actualOrder, fun h => otherPossibility (h alternative)⟩

/-- ST III.46.2. Possibility considered before and after a supposition. -/
theorem alternative_deliverance_is_consistent_with_power_but_not_with_the_same_fixed_decree
    (E : Type)
    (alternative : E)
    (possibleToGod savedByAnotherWay keepsSameDecree passion : E → Prop)
    (power : possibleToGod alternative)
    (otherWay : savedByAnotherWay alternative)
    (exclusivity : ∀ w, savedByAnotherWay w → ¬ passion w)
    (decree : ∀ w, keepsSameDecree w → passion w)
    : possibleToGod alternative ∧ ¬ keepsSameDecree alternative := ⟨power, fun h => exclusivity alternative otherWay (decree alternative h)⟩

/-- ST III.46.3. Comparing the fitness of means to salvation. -/
theorem a_mode_of_deliverance_can_secure_additional_goods_beyond_remission
    (E : Type)
    (passion : E)
    (remits revealsLove teachesVirtue : E → Prop)
    (remission : remits passion)
    (revelation : revealsLove passion)
    (model : teachesVirtue passion)
    : ∃ x, remits x ∧ revealsLove x ∧ teachesVirtue x := ⟨passion, remission, revelation, model⟩

/-- ST III.46.4. The particular fitness assigned to the cross. -/
theorem a_type_and_an_exemplar_can_supply_distinct_grounds_for_the_same_mode_of_death
    (E : Type)
    (cross : E)
    (exemplifiesCourage fulfillsTypes : E → Prop)
    (virtue : exemplifiesCourage cross)
    (figures : fulfillsTypes cross)
    : ∃ x, exemplifiesCourage x ∧ fulfillsTypes x := ⟨cross, virtue, figures⟩

/-- ST III.46.5. Every genus of suffering and every species. -/
theorem suffering_in_each_class_does_not_entail_suffering_every_individual_kind
    (E F : Type)
    (category : E → F)
    (endured : E → Prop)
    (omitted : E)
    (eachClass : ∀ c, ∃ k, category k = c ∧ endured k)
    (exceptionCase : ¬ endured omitted)
    : (∀ c, ∃ k, category k = c ∧ endured k) ∧ ¬ (∀ k, endured k) := ⟨eachClass, fun h => exceptionCase (h omitted)⟩

/-- ST III.46.6. The grounds offered for the intensity of suffering. -/
theorem joint_bodily_and_interior_causes_enter_the_comparison_of_sorrow
    (E : Type)
    (passion : E)
    (acuteBodilyPain intenseInteriorSorrow noMitigation : E → Prop)
    (body : acuteBodilyPain passion)
    (will : intenseInteriorSorrow passion)
    (unrestricted : noMitigation passion)
    : ∃ x, acuteBodilyPain x ∧ intenseInteriorSorrow x ∧ noMitigation x := ⟨passion, body, will, unrestricted⟩

/-- ST III.46.7. In what sense the whole soul suffers. -/
theorem suffering_through_a_common_subject_does_not_imply_each_powers_object_is_painful
    (E : Type)
    (higher lower : E)
    (affectedInSubject affectedInOwnObject : E → Prop)
    (wholeSubject : ∀ p, affectedInSubject p)
    (contemplation : ¬ affectedInOwnObject higher)
    (sensoryPain : affectedInOwnObject lower)
    : affectedInSubject higher ∧ ¬ affectedInOwnObject higher ∧ affectedInOwnObject lower := ⟨wholeSubject higher, contemplation, sensoryPain⟩

/-- ST III.46.8. Beatific fruition during the Passion. -/
theorem higher_fruition_and_lower_suffering_can_coexist_in_one_subject
    (E : Type)
    (christ : E)
    (higherFruition lowerPain lowerPainImpedesFruition : E → Prop)
    (enjoyment : higherFruition christ)
    (passion : lowerPain christ)
    (separatedOperations : ¬ lowerPainImpedesFruition christ)
    : higherFruition christ ∧ lowerPain christ ∧ ¬ lowerPainImpedesFruition christ := ⟨enjoyment, passion, separatedOperations⟩

/-- ST III.46.9. The time of the Passion. -/
theorem the_chosen_time_of_suffering_follows_the_previously_attributed_voluntary_order
    (E : Type)
    (occasion : E)
    (subjectToVoluntaryChoice fittinglyOrdained rightTime : E → Prop)
    (voluntary : subjectToVoluntaryChoice occasion)
    (providence : ∀ x, subjectToVoluntaryChoice x → fittinglyOrdained x)
    (temporal : ∀ x, fittinglyOrdained x → rightTime x)
    : rightTime occasion := temporal occasion (providence occasion voluntary)

/-- ST III.46.10. The place of the Passion. -/
theorem a_single_providential_principle_can_apply_to_the_time_and_the_place
    (E : Type)
    (time place : E)
    (divinelyDisposed fitting : E → Prop)
    (temporal : divinelyDisposed time)
    (geographic : divinelyDisposed place)
    (order : ∀ x, divinelyDisposed x → fitting x)
    : fitting time ∧ fitting place := ⟨order time temporal, order place geographic⟩

/-- ST III.46.11. Between two other condemned men. -/
theorem the_same_external_placement_can_bear_opposed_intentions
    (E : Type)
    (enemies providence : E)
    (concernSameEvent intendsDisgrace signifiesJudgment : E → Prop)
    (human : concernSameEvent enemies ∧ intendsDisgrace enemies)
    (divine : concernSameEvent providence ∧ signifiesJudgment providence)
    : (∃ x, concernSameEvent x ∧ intendsDisgrace x) ∧ (∃ y, concernSameEvent y ∧ signifiesJudgment y) := ⟨⟨enemies, human⟩, ⟨providence, divine⟩⟩

/-- ST III.46.12. Who suffers and according to which nature. -/
theorem the_one_person_can_suffer_in_one_nature_while_the_other_is_impassible
    (E F : Type)
    (word : E)
    (humanity divinity : F)
    (suffersIn : E → F → Prop)
    (impassible : F → Prop)
    (flesh : suffersIn word humanity)
    (divineNature : impassible divinity)
    (definition : ∀ x n, suffersIn x n → ¬ impassible n)
    : (∃ n, suffersIn word n) ∧ ¬ suffersIn word divinity := ⟨⟨humanity, flesh⟩, fun h => definition word divinity h divineNature⟩

/-- ST III.47.1. Voluntary death and its direct perpetrators. -/
theorem voluntary_nonprevention_and_direct_infliction_have_different_agents
    (E : Type)
    (aggressor christ : E)
    (directlyInflicts mayPrevent freelyDoesNotPrevent : E → Prop)
    (infliction : directlyInflicts aggressor)
    (power : mayPrevent christ)
    (acceptance : freelyDoesNotPrevent christ)
    : (∃ x, directlyInflicts x) ∧ (∃ y, mayPrevent y ∧ freelyDoesNotPrevent y) := ⟨⟨aggressor, infliction⟩, ⟨christ, power, acceptance⟩⟩

/-- ST III.47.2. Obedience in the work of restoration. -/
theorem an_act_of_obedience_can_answer_the_disobedience_at_issue_in_restoration
    (E : Type)
    (firstAdam christ : E)
    (disobeys obeys repairsDisobedience : E → Prop)
    (fall : disobeys firstAdam)
    (obedience : obeys christ)
    (restoration : ∀ x y, disobeys x → obeys y → repairsDisobedience y)
    : repairsDisobedience christ := restoration firstAdam christ fall obedience

/-- ST III.47.3. The senses of being handed over by the Father. -/
theorem the_fathers_delivery_and_the_sons_consent_can_hold_together
    (E : Type)
    (event : E)
    (foreordained graceMovesWill freelyAccepted notShielded : E → Prop)
    (purpose : foreordained event)
    (charity : graceMovesWill event)
    (consent : ∀ x, graceMovesWill x → freelyAccepted x)
    (exposure : notShielded event)
    : foreordained event ∧ freelyAccepted event ∧ notShielded event := ⟨purpose, consent event charity, exposure⟩

/-- ST III.47.4. Aquinas’s interpretation of the sequence in the Passion narratives. -/
theorem the_sources_narrative_sequence_and_its_typological_reading_are_distinct
    (E : Type)
    (initial later : E)
    (narrativelyPrecedes figurativelyPrecedes : E → E → Prop)
    (events : narrativelyPrecedes initial later)
    (exegesis : ∀ x y, narrativelyPrecedes x y → figurativelyPrecedes x y)
    : figurativelyPrecedes initial later := exegesis initial later events

/-- ST III.47.5. The scope of the knowledge Aquinas attributes to participants. -/
theorem recognition_of_one_title_and_knowledge_of_divinity_are_distinct_claims
    (E : Type)
    (agent : E)
    (recognizesMessiah knowsDivinity : E → Prop)
    (readingOfNarrative : recognizesMessiah agent)
    (lack : ¬ knowsDivinity agent)
    : ¬ (∀ x, recognizesMessiah x → knowsDivinity x) := fun h => lack (h agent readingOfNarrative)

/-- ST III.47.6. Culpability under different epistemic conditions. -/
theorem deliberately_maintained_ignorance_and_unavoidable_ignorance_differ_as_excuses
    (E : Type)
    (first second : E)
    (culpablyAvoidsKnowledge lacksAccess mitigatedByIgnorance : E → Prop)
    (firstCase : culpablyAvoidsKnowledge first)
    (secondCase : lacksAccess second)
    (deliberate : ∀ x, culpablyAvoidsKnowledge x → ¬ mitigatedByIgnorance x)
    (involuntary : ∀ x, lacksAccess x → mitigatedByIgnorance x)
    : ¬ mitigatedByIgnorance first ∧ mitigatedByIgnorance second := ⟨deliberate first firstCase, involuntary second secondCase⟩

end Aquinas.Tertia
