import Scholasticism.Aquinas.MoralNeedForGrace
import Scholasticism.Aquinas.WisdomLoveAndTwoInseparableMissions
import Scholasticism.Aquinas.IntellectualFaculty
import Scholasticism.Aquinas.TheObstacleTheDepartureAndTheReturn

namespace Aquinas.TheTwoLightsAndThePersistenceOfAStain

/-- I-II.86.1, s. c.. Ben Sira moves from Solomon’s conduct to the division of his kingdom and then explicitly affirms a surviving Davidic root. The family consequence does not revoke the promise. -/
theorem solomons_stained_glory_and_the_divided_kingdom_are_compatible_with_the_continued_promise_to_davids_line
    {P : Type}
    (solomon heir : P)
    (followsDesire stained : P → Prop)
    (childOf : P → P → Prop)
    (bearsDivision survivingRoot : P → Prop)
    (conduct : followsDesire solomon)
    (censure : ∀ p, followsDesire p → stained p)
    (family : childOf heir solomon)
    (division : ∀ p, childOf p solomon → bearsDivision p)
    (preserved : survivingRoot heir) :
    (stained solomon ∧ bearsDivision heir ∧ survivingRoot heir) ∧ ¬ (∀ p, childOf p solomon → bearsDivision p → ¬ survivingRoot p) := by
  have burden := division _ family
  exact ⟨⟨censure _ conduct,burden,preserved⟩,fun h => h _ family burden preserved⟩

/-- I-II.86.1, co.. The exercise in question fails to conform to natural reason and divine law. The natural power on which understanding depends still belongs to an agent who personally understands. This separates the two measures of goodness in an act from the underlying intellectual capacity. -/
theorem failing_to_order_an_act_by_either_light_does_not_require_losing_the_natural_power_of_understanding
    {P A : Type}
    (human divine : P)
    (understood fault : A)
    (understands hasPower : P → A → Prop)
    (participates : P → P → Prop)
    (orderedByReason orderedByLaw disordered : A → Prop)
    (experience : understands human understood)
    (operation : ∀ p a, understands p a → hasPower p a)
    (received : participates human divine)
    (deviation : ¬ orderedByReason fault ∧ ¬ orderedByLaw fault)
    (measure : ∀ a, ¬ orderedByReason a → ¬ orderedByLaw a → disordered a) :
    (hasPower human understood ∧ participates human divine) ∧ (disordered fault ∧ ¬ orderedByReason fault ∧ ¬ orderedByLaw fault) := by
  have ability := Aquinas.Prima.participated_intellectual_light_is_intrinsic_to_the_soul P A human divine understood understands hasPower participates experience operation received
  exact ⟨ability,measure _ deviation.1 deviation.2,deviation⟩

/-- I-II.86.1, ad 2. Augustine’s intemperance example in I.43.5 distinguishes two objects of approval. Applying that distinction to the reply leaves truthful understanding available without endorsement of what is understood. -/
theorem approving_the_true_account_of_a_vice_can_instruct_the_intellect_while_the_will_refuses_what_the_account_describes
    {K : Type}
    (vice account : K)
    (known approved teaches : K → Prop)
    (knowledge : known vice ∧ known account)
    (approval : ¬ approved vice ∧ approved account)
    (instruction : ∀ x, known x → approved x → teaches x) :
    (vice ≠ account ∧ teaches account ∧ ¬ approved vice) ∧ ¬ (∀ x, known x → approved x) := by
  have distinction := Aquinas.Prima.augustines_approval_of_knowing_what_a_vice_is_does_not_approve_the_vice K vice account known approved knowledge approval
  exact ⟨⟨distinction.1.1,instruction _ knowledge.2 distinction.1.2,approval.1⟩,distinction.2⟩

/-- I-II.86.1, arg. 3. In the objection’s second horn the good absent in every grave fault is grace. The conclusion that all traces are one requires sameness of the missing good to determine identity. That is the premise refuted in the reply by cause-indexed privations. -/
theorem describing_each_stain_only_by_its_missing_good_collapses_all_the_traces_of_grave_faults_into_one
    {F S G : Type}
    (first second : F)
    (grace : G)
    (trace : F → S)
    (missing : S → G)
    (grave : F → Prop)
    (cases : grave first ∧ grave second)
    (aversion : ∀ f, grave f → missing (trace f) = grace)
    (onlyLoss : ∀ x y, missing x = missing y → x = y) :
    (trace first = trace second) ∧ (∀ x y, grave x → grave y → trace x = trace y) := by
  have all : ∀ x y, grave x → grave y → trace x = trace y := fun x y hx hy => onlyLoss _ _ ((aversion _ hx).trans (aversion _ hy).symm)
  exact ⟨all _ _ cases.1 cases.2,all⟩

/-- I-II.86.2, s. c.. The second person explicitly addresses the recipients while the first person includes the delegation. Both support the temporal claim. The second person leaves the moral state of the speaker unsettled, and the first person need not exclude the hearers. -/
theorem both_pronouns_in_the_peor_citation_locate_an_earlier_faults_consequence_in_the_present_without_naming_the_same_party
    {R P : Type}
    (sumReading bibleReading : R)
    (speaker hearer : P)
    (bears : R → P → Prop)
    (recallsPeor : R → Prop)
    (firstPerson : R → Prop)
    (time : recallsPeor sumReading ∧ recallsPeor bibleReading)
    (address : bears sumReading hearer)
    (inclusive : firstPerson bibleReading)
    (usage : ∀ r, firstPerson r → bears r speaker)
    (grammar : ¬ firstPerson sumReading) :
    ((recallsPeor sumReading ∧ (∃ p, bears sumReading p)) ∧ (recallsPeor bibleReading ∧ (∃ p, bears bibleReading p))) ∧ (bears sumReading hearer ∧ bears bibleReading speaker) ∧ ¬ (∀ r, recallsPeor r → (∃ p, bears r p) → firstPerson r) := by
  have includesSpeaker := usage _ inclusive
  exact ⟨⟨⟨time.1,⟨_,address⟩⟩,time.2,⟨_,includesSpeaker⟩⟩,⟨address,includesSpeaker⟩,fun h => grammar (h _ time.1 ⟨_,address⟩)⟩

/-- I-II.86.2, co.. I–II.109.7 distinguishes restoration of the light by a gift from the divine movement of the person turning. The cessation of a prior act supplies neither by itself. The case of someone who has stopped but remains turned away tests the inference to restoration. -/
theorem the_gracious_return_that_restores_light_and_moves_the_will_requires_more_than_a_pause_in_the_earlier_act
    {P : Type}
    (restored paused : P)
    (rises relit returns gift moved ceased : P → Prop)
    (recovery : rises restored)
    (aspects : ∀ p, rises p → relit p ∧ returns p)
    (light : ∀ p, relit p → gift p)
    (turn : ∀ p, returns p → moved p)
    (caseOfPause : ceased paused ∧ ¬ returns paused) :
    (gift restored ∧ moved restored) ∧ (ceased paused ∧ ¬ rises paused) ∧ ¬ (∀ p, ceased p → rises p) := by
  have healing := Aquinas.MoralNeedForGrace.recovery_from_sin_requires_both_renewal_and_motion rises relit returns gift moved restored recovery aspects light turn
  have no := fun h => caseOfPause.2 (aspects _ h).2
  exact ⟨healing,⟨caseOfPause.1,no⟩,fun h => no (h _ caseOfPause.1)⟩

end Aquinas.TheTwoLightsAndThePersistenceOfAStain
