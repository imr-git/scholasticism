import Scholasticism.Aquinas.TertiaBaptismAndTemptation

namespace Aquinas.Tertia

/-- ST III.42.1. The successive audiences of proclamation. -/
theorem priority_in_the_proclamation_is_compatible_with_a_later_universal_mission
    (E : Type)
    (israel nations : E)
    (preachedToInitially preachedToLater : E → Prop)
    (promise : preachedToInitially israel)
    (extension : preachedToLater nations)
    (delay : ¬ preachedToInitially nations)
    : (∃ x, preachedToInitially x) ∧ (∃ y, preachedToLater y ∧ ¬ preachedToInitially y) := ⟨⟨israel, promise⟩, ⟨nations, extension, delay⟩⟩

/-- ST III.42.2. Scandal and the common good of hearers. -/
theorem private_offense_is_insufficient_to_defeat_a_teaching_required_for_the_common_good
    (E : Type)
    (teaching : E)
    (requiredForCommonSalvation causesOffense shouldOmit : E → Prop)
    (necessity : requiredForCommonSalvation teaching)
    (offense : causesOffense teaching)
    (priority : ∀ x, requiredForCommonSalvation x → ¬ shouldOmit x)
    : causesOffense teaching ∧ ¬ shouldOmit teaching := ⟨offense, priority teaching necessity⟩

/-- ST III.42.3. Intention, audience and subject matter of secret teaching. -/
theorem limited_initial_instruction_can_serve_an_intention_of_public_disclosure
    (E : Type)
    (disciples crowd : E)
    (initiallyTaught transmitsTo : E → E → Prop)
    (teaching : E)
    (first : initiallyTaught teaching disciples)
    (mission : transmitsTo disciples crowd)
    : ∃ intermediaries, initiallyTaught teaching intermediaries ∧ transmitsTo intermediaries crowd := ⟨disciples, first, mission⟩

/-- ST III.42.4. The teacher’s voice and the disciples’ writing. -/
theorem a_teacher_can_reach_later_readers_through_the_writing_of_disciples
    (E : Type)
    (christ disciple reader : E)
    (teaches writesFor : E → E → Prop)
    (instruction : teaches christ disciple)
    (writtenWitness : writesFor disciple reader)
    : ∃ x, teaches christ x ∧ writesFor x reader := ⟨disciple, instruction, writtenWitness⟩

/-- ST III.43.1. The evidential office of signs. -/
theorem a_sign_can_support_teaching_whose_object_exceeds_a_human_demonstration
    (E F : Type)
    (sign : E)
    (teaching : F)
    (attests : E → F → Prop)
    (beyondNaturalDemonstration : F → Prop)
    (work : attests sign teaching)
    (mystery : beyondNaturalDemonstration teaching)
    : ∃ t, beyondNaturalDemonstration t ∧ ∃ s, attests s t := ⟨teaching, mystery, sign, work⟩

/-- ST III.43.2. Principal and instrumental causes in miraculous works. -/
theorem instrumental_human_action_does_not_displace_the_principal_divine_cause
    (E : Type)
    (humanAct divinePower miracle : E)
    (instrumentOf produces : E → E → Prop)
    (assumption : instrumentOf humanAct divinePower)
    (principal : produces divinePower miracle)
    (instrumentality : ∀ x y z, instrumentOf x y → produces y z → produces x z)
    : produces humanAct miracle ∧ produces divinePower miracle := ⟨instrumentality humanAct divinePower miracle assumption principal, principal⟩

/-- ST III.43.3. The beginning of the signs at Cana. -/
theorem public_signs_confirm_a_public_teaching_when_both_are_present
    (E : Type)
    (infancy ministry : E)
    (teachingIsPublic signsFittingForTeaching : E → Prop)
    (earlier : ¬ teachingIsPublic infancy)
    (later : teachingIsPublic ministry)
    (conf : ∀ x, signsFittingForTeaching x ↔ teachingIsPublic x)
    : ¬ signsFittingForTeaching infancy ∧ signsFittingForTeaching ministry := ⟨fun h => earlier ((conf infancy).mp h), (conf ministry).mpr later⟩

/-- ST III.43.4. What the miracles are said to manifest. -/
theorem the_kind_manner_and_teaching_of_a_sign_are_distinct_sources_of_testimony
    (E : Type)
    (sign : E)
    (exceedsCreatedPower worksByOwnAuthority confirmsDivineTeaching warrantsTestimony : E → Prop)
    (kind : exceedsCreatedPower sign)
    (manner : worksByOwnAuthority sign)
    (message : confirmsDivineTeaching sign)
    (conjunction : ∀ x, exceedsCreatedPower x → worksByOwnAuthority x → confirmsDivineTeaching x → warrantsTestimony x)
    : warrantsTestimony sign := conjunction sign kind manner message

/-- ST III.44.1. Deliverance from demonic oppression. -/
theorem a_liberation_can_signify_a_wider_victory_than_the_particular_case
    (E : Type)
    (liberation : E)
    (removesDemonicOppression manifestsVictory : E → Prop)
    (caseAtIssue : removesDemonicOppression liberation)
    (signification : ∀ x, removesDemonicOppression x → manifestsVictory x)
    : manifestsVictory liberation := signification liberation caseAtIssue

/-- ST III.44.2. Heavenly and earthly signs. -/
theorem a_sign_in_the_heavens_tests_the_scope_of_the_creators_power
    (E : Type)
    (star earth : E)
    (celestial terrestrial subjectToDivinePower : E → Prop)
    (first : celestial star ∧ subjectToDivinePower star)
    (second : terrestrial earth ∧ subjectToDivinePower earth)
    : (∃ x, celestial x ∧ subjectToDivinePower x) ∧ (∃ x, terrestrial x ∧ subjectToDivinePower x) := ⟨⟨star, first⟩, ⟨earth, second⟩⟩

/-- ST III.44.3. Particular cures and the intended end. -/
theorem a_particular_bodily_healing_can_be_a_sign_of_a_universal_spiritual_end
    (E F : Type)
    (work : E)
    (recipient : F)
    (healsBodily : E → F → Prop)
    (signifiesSpiritualSalvation : E → Prop)
    (restoration : healsBodily work recipient)
    (purpose : ∀ act person, healsBodily act person → signifiesSpiritualSalvation act)
    : (∃ x, healsBodily work x) ∧ signifiesSpiritualSalvation work := ⟨⟨recipient, restoration⟩, purpose work recipient restoration⟩

/-- ST III.44.4. The range of created kinds. -/
theorem works_in_nonrational_creation_extend_the_visible_range_of_a_sign
    (E : Type)
    (human tree : E)
    (rational affectedBySign : E → Prop)
    (humanCase : rational human ∧ affectedBySign human)
    (otherCase : ¬ rational tree ∧ affectedBySign tree)
    : (∃ x, rational x ∧ affectedBySign x) ∧ (∃ y, ¬ rational y ∧ affectedBySign y) := ⟨⟨human, humanCase⟩, ⟨tree, otherCase⟩⟩

/-- ST III.45.1. The Transfiguration and the way of the Passion. -/
theorem a_foreseen_good_can_sustain_endurance_of_a_difficult_means
    (E : Type)
    (disciple : E)
    (glimpsesGlory desiresEnd canEndurePath : E → Prop)
    (vision : glimpsesGlory disciple)
    (attraction : ∀ x, glimpsesGlory x → desiresEnd x)
    (path : ∀ x, desiresEnd x → canEndurePath x)
    : canEndurePath disciple := path disciple (attraction disciple vision)

/-- ST III.45.2. The nature and mode of the brightness. -/
theorem a_temporary_manifestation_of_brightness_need_not_be_a_permanent_bodily_gift
    (E : Type)
    (appearance : E)
    (genuineGloriousLight permanentlyInheres : E → Prop)
    (reality : genuineGloriousLight appearance)
    (temporaryManifestation : ¬ permanentlyInheres appearance)
    : ¬ (∀ x, genuineGloriousLight x → permanentlyInheres x) := fun h => temporaryManifestation (h appearance reality)

/-- ST III.45.3. Witnesses on the mountain. -/
theorem witnesses_from_before_and_after_the_incarnation_support_one_testimony
    (E : Type)
    (moses peter : E)
    (representsEarlier representsLater witness : E → Prop)
    (prophet : representsEarlier moses ∧ witness moses)
    (apostle : representsLater peter ∧ witness peter)
    : (∃ x, representsEarlier x ∧ witness x) ∧ (∃ y, representsLater y ∧ witness y) := ⟨⟨moses, prophet⟩, ⟨peter, apostle⟩⟩

/-- ST III.45.4. The voice of the Father at two manifestations. -/
theorem the_same_natural_sonship_can_ground_adoption_in_grace_and_in_glory
    (E : Type)
    (baptism mountain : E)
    (manifestsNaturalSonship graceSign glorySign : E → Prop)
    (first : manifestsNaturalSonship baptism ∧ graceSign baptism)
    (second : manifestsNaturalSonship mountain ∧ glorySign mountain)
    : (∃ x, manifestsNaturalSonship x ∧ graceSign x) ∧ (∃ y, manifestsNaturalSonship y ∧ glorySign y) := ⟨⟨baptism, first⟩, ⟨mountain, second⟩⟩

end Aquinas.Tertia
