import Scholasticism.Aquinas.TheCommonObjectAndItsUnequalEnjoyment

namespace Aquinas.Prima

/-- ST I. 27.1, arg. 1 Movement outward. -/
theorem a_strictly_outward_reading_of_procession_is_excluded_by_immobility_and_absence_of_an_external_terminus
    (Kind : Type)
    (divine procession localMotion external : Kind → Prop)
    (interpretation : ∀ p, procession p → localMotion p ∨ external p)
    (immobility : ∀ p, divine p → ¬ localMotion p)
    (interior : ∀ p, divine p → ¬ external p)
    : ¬ (∃ p, divine p ∧ procession p) := by
  rintro ⟨p,d,q⟩
  rcases interpretation _ q with m | e
  · exact immobility _ d m
  · exact interior _ d e

/-- ST I. 27.1, arg. 2 The sense of diversity. -/
theorem essential_diversity_would_exclude_a_procession_if_origin_were_always_a_difference_of_nature
    (Person Kind : Type)
    (divine : Person → Prop)
    (origin : Person → Person → Prop)
    (nature : Person → Kind)
    (diversity : ∀ p q, origin p q → nature p ≠ nature q)
    (simplicity : ∀ p q, divine p → divine q → nature p = nature q)
    : ¬ (∃ p q, divine p ∧ divine q ∧ origin p q) := by
  rintro ⟨p,q,d,e,h⟩
  exact diversity _ _ h (simplicity _ _ d e)

/-- ST I. 27.1, arg. 3 The first principle and a prior cause. -/
theorem the_first_principle_cannot_proceed_from_another_if_every_origin_supplies_a_prior_external_cause
    (Kind : Type)
    (first : Kind)
    (origin externalCause : Kind → Kind → Prop)
    (exterior : ∀ p q, origin p q → externalCause q p)
    (priority : ∀ c, ¬ externalCause c first)
    : ¬ (∃ x, origin first x) := by
  rintro ⟨x,h⟩
  exact priority _ (exterior _ _ h)

/-- ST I. 27.1, s. c. John’s two expressions. -/
theorem johns_language_of_coming_forth_and_being_sent_can_refer_to_distinct_relations_without_inequality_of_nature
    (Person Kind : Type)
    (father son : Person)
    (origin mission : Kind)
    (sends : Person → Person → Prop)
    (nature : Person → Kind)
    (temporal : Kind → Prop)
    (sent : sends father son)
    (community : nature father = nature son)
    (missionInTime : temporal mission)
    (timelessOrigin : ¬ temporal origin)
    : origin ≠ mission ∧ ¬ (∀ p q, sends p q → nature p ≠ nature q) := by
  have n := Lombard.a_mission_can_manifest_origin_without_inferior_nature father son sends nature sent community
  exact ⟨fun e => timelessOrigin (e.symm ▸ missionInTime),n⟩

/-- ST I. 27.1, co. Arius and the two testimonies. -/
theorem the_sons_divine_title_and_the_spirits_temple_exclude_the_two_created_termini_on_the_determinations_reading
    (Kind : Type)
    (son spirit : Kind)
    (trueGod templeOwner created : Kind → Prop)
    (johannine : trueGod son)
    (pauline : templeOwner spirit)
    (cult : ∀ p, templeOwner p → trueGod p)
    (creator : ∀ p, trueGod p → ¬ created p)
    : (trueGod son ∧ trueGod spirit) ∧ ¬ created son ∧ ¬ created spirit := by
  have s := cult _ pauline
  exact ⟨⟨johannine,s⟩,creator _ johannine,creator _ s⟩

/-- ST I. 27.1, co. The external-role interpretation. -/
theorem the_order_of_the_sons_action_toward_the_fathers_action_excludes_identifying_the_two_personal_subjects
    (Person Kind : Type)
    (father son : Person)
    (work : Kind)
    (fromPerson : Person → Person → Prop)
    (acts : Person → Kind → Prop)
    (source : fromPerson son father)
    (asymmetry : ∀ p, ¬ fromPerson p p)
    (firstActs : acts father work)
    (likewise : ∀ w, acts father w → acts son w)
    : son ≠ father ∧ (∃ w, acts father w ∧ acts son w) := by
  exact ⟨fun e => asymmetry _ (e ▸ source),⟨_,firstActs,likewise _ firstActs⟩⟩

/-- ST I. 27.1, co. The concept and the voice. -/
theorem the_inner_word_and_its_audible_sign_can_correspond_while_only_the_word_remains_in_the_speaker
    (Kind : Type)
    (divineWord thought sound : Kind)
    (proceeds external immanent : Kind → Prop)
    (signifies : Kind → Kind → Prop)
    (witness : proceeds divineWord)
    (division : ∀ p, proceeds p → external p ∨ immanent p)
    (divine : ¬ external divineWord)
    (human : immanent thought ∧ external sound)
    (inward : ∀ p, external p → ¬ immanent p)
    (sign : signifies sound thought)
    : (proceeds divineWord ∧ immanent divineWord) ∧ (signifies sound thought ∧ sound ≠ thought) := by
  have h := revealed_procession_is_immanent Kind divineWord proceeds external immanent witness division divine
  have neq : sound ≠ thought := fun e => inward _ human.2 (e.symm ▸ human.1)
  exact ⟨h,sign,neq⟩

/-- ST I. 27.1, ad 1 The omitted case. -/
theorem an_immanent_intelligible_origin_falls_outside_the_disjunction_used_in_the_objection_from_motion
    (Kind : Type)
    (word : Kind)
    (proceeds stays localMotion passesOut : Kind → Prop)
    (procession : proceeds word ∧ stays word)
    (distinctions : ∀ p, stays p → ¬ localMotion p ∧ ¬ passesOut p)
    : ¬ (∀ p, proceeds p → localMotion p ∨ passesOut p) := by
  intro r
  have n := distinctions _ procession.2
  exact (r _ procession.1).elim n.1 n.2

/-- ST I. 27.1, ad 2 Perfect unity in the act of understanding. -/
theorem the_words_perfect_intelligible_origin_excludes_difference_of_nature_without_erasing_the_relation_of_origin
    (Person Kind : Type)
    (father word : Person)
    (nature expressed : Person → Kind)
    (origin : Person → Person → Prop)
    (procession : origin word father)
    (selfUnderstanding : expressed word = nature father)
    (perfectExpression : nature word = expressed word)
    : (origin word father ∧ nature word = nature father) ∧ ¬ (∀ p q, origin p q → nature p ≠ nature q) := by
  have same := perfectExpression.trans selfUnderstanding
  exact ⟨⟨procession,same⟩,fun r => r _ _ procession same⟩

/-- ST I. 27.1, ad 3 The builder and the house. -/
theorem the_builders_internal_conception_can_explain_his_external_work_without_being_an_external_cause_of_the_builder
    (Person Kind : Type)
    (builder : Person)
    (plan house : Kind)
    (knows makes : Person → Kind → Prop)
    (governs : Kind → Kind → Prop)
    (causesBuilder : Kind → Person → Prop)
    (art : knows builder plan)
    (construction : makes builder house ∧ governs plan house)
    (interior : ¬ causesBuilder plan builder)
    : (∃ p, knows builder p ∧ governs p house ∧ ¬ causesBuilder p builder) ∧ makes builder house := ⟨⟨plan,art,construction.2,interior⟩,construction.1⟩

end Aquinas.Prima
