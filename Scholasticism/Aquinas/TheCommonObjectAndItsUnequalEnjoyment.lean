import Scholasticism.Aquinas.ParticipationAndAttainment
import Scholasticism.Lombard.DegreesOfBeatitudeAndFinalWillArguments
import Scholasticism.Aquinas.SufficiencySelfKnowledgeAndTheActOfEnjoyment

namespace Aquinas.Prima

/-- ST I. 26.3, arg. 1 The supreme good in an absolute sense. -/
theorem two_absolute_highest_goods_would_collapse_to_one_under_uniqueness
    (Person Kind : Type)
    (god : Kind)
    (happy : Person → Prop)
    (felicity : Person → Kind)
    (supreme : Kind → Prop)
    (divine : supreme god)
    (human : ∀ p, happy p → supreme (felicity p))
    (uniqueness : ∀ a c, supreme a → supreme c → a = c)
    : ∀ p, happy p → felicity p = god := fun p h => uniqueness _ _ (human p h) divine

/-- ST I. 26.3, arg. 2 One end for rational nature. -/
theorem the_unique_final_object_identifies_each_beatitude_with_god_if_beatitude_always_means_the_object
    (Person Kind : Type)
    (first second : Person)
    (god : Kind)
    (endObject felicity : Person → Kind)
    (finality : ∀ p, endObject p = god)
    (reading : ∀ p, felicity p = endObject p)
    : (felicity first = god ∧ felicity second = god) ∧ felicity first = felicity second := by
  have h : ∀ p, felicity p = god := fun p => (reading p).trans (finality p)
  exact ⟨⟨h _,h _⟩,(h _).trans (h _).symm⟩

/-- ST I. 26.3, s. c. The stars and the degree of glory. -/
theorem the_difference_in_clarity_of_two_participants_is_compatible_with_the_same_divine_object
    (Person Kind : Type)
    (first second : Person)
    (god : Kind)
    (reward : Person → Kind)
    (clarity : Person → Nat)
    (shared : ∀ p, reward p = god)
    (difference : clarity first < clarity second)
    : (reward first = reward second ∧ first ≠ second) ∧ ¬ (∀ p q, reward p = reward q → clarity p = clarity q) := by
  have h := Lombard.one_denarius_and_many_mansions_are_compatible_when_the_common_reward_is_enjoyed_in_unequal_degrees first second god reward clarity shared difference
  have n : first ≠ second := fun e => Nat.ne_of_lt difference (congrArg clarity e)
  exact ⟨⟨h.1,n⟩,h.2⟩

/-- ST I. 26.3, co. The object understood and the act of understanding. -/
theorem a_created_act_of_understanding_can_have_an_uncreated_object_while_divine_understanding_is_itself_uncreated
    (Person Kind : Type)
    (god saint : Person)
    (blessed creature : Person → Prop)
    (objectOf : Person → Person)
    (actOf : Person → Kind)
    (created : Kind → Prop)
    (state : creature saint ∧ blessed saint)
    (commonObject : ∀ p, blessed p → objectOf p = god)
    (received : ∀ p, creature p → created (actOf p))
    (selfObject : objectOf god = god)
    (uncreated : ¬ created (actOf god))
    : (objectOf saint = objectOf god ∧ created (actOf saint)) ∧ actOf saint ≠ actOf god := by
  have h := one_object_and_created_acts_of_beatitude Person Kind god blessed creature objectOf actOf created commonObject received saint state.1 state.2
  exact ⟨⟨h.1.trans selfObject.symm,h.2⟩,fun e => uncreated (e ▸ h.2)⟩

/-- ST I. 26.3, co. The owner and the surveyor of the tree. -/
theorem knowledge_of_celestial_measures_is_neither_the_test_nor_a_necessary_condition_of_augustines_felicity
    (Kind : Type)
    (faithful surveyor : Kind)
    (knowsGod measures happy : Kind → Prop)
    (owner : knowsGod faithful ∧ ¬ measures faithful)
    (specialist : measures surveyor ∧ ¬ knowsGod surveyor)
    (criterion : ∀ p, happy p ↔ knowsGod p)
    : (happy faithful ∧ ¬ happy surveyor) ∧ ¬ (∀ p, measures p ↔ happy p) := by
  have y := (criterion _).mpr owner.1
  have n : ¬ happy surveyor := fun h => specialist.2 ((criterion _).mp h)
  exact ⟨⟨y,n⟩,fun r => n ((r _).mp specialist.1)⟩

/-- ST I. 26.3, ad 1 Two ranges of comparison. -/
theorem the_highest_participable_created_good_need_not_be_the_absolutely_highest_good
    (Kind : Type)
    (divineGood createdAct : Kind)
    (participable : Kind → Prop)
    (degree : Kind → Nat)
    (maximum : ∀ g, participable g → degree g ≤ degree createdAct)
    (higher : degree createdAct < degree divineGood)
    : ¬ participable divineGood ∧ createdAct ≠ divineGood := by
  exact ⟨fun h => Nat.not_le_of_lt higher (maximum _ h),fun eq => Nat.ne_of_lt higher (congrArg degree eq)⟩

/-- ST I. 26.3, ad 2 The miser’s money. -/
theorem the_thing_possessed_and_the_act_of_possessing_it_have_distinct_identity_conditions
    (Person Kind : Type)
    (first second : Person)
    (money : Kind)
    (objectOf actOf : Person → Kind)
    (owner : Kind → Person)
    (oneObject : objectOf first = money ∧ objectOf second = money)
    (subjects : owner (actOf first) = first ∧ owner (actOf second) = second)
    (distinct : first ≠ second)
    : objectOf first = objectOf second ∧ actOf first ≠ actOf second := by
  refine ⟨oneObject.1.trans oneObject.2.symm,?_⟩
  intro same
  exact distinct (subjects.1.symm.trans ((congrArg owner same).trans subjects.2))

/-- ST I. 26.4, arg. 1 False claims to happiness. -/
theorem a_false_conception_of_happiness_would_disprove_inclusion_if_inclusion_transferred_its_falsehood
    (Kind : Type)
    (counterfeit : Kind)
    (candidate mistaken included : Kind → Prop)
    (proposal : candidate counterfeit ∧ mistaken counterfeit)
    (noFalsehood : ∀ x, included x → ¬ mistaken x)
    : ¬ (∀ x, candidate x → included x) := fun r => noFalsehood _ (r _ proposal.1) proposal.2

/-- ST I. 26.4, arg. 2 The mode of a bodily good. -/
theorem including_corporeal_pleasure_in_its_corporeal_mode_would_imply_a_body_in_the_recipient
    (Person Kind : Type)
    (god : Person)
    (pleasure : Kind)
    (bodilyGood : Kind → Prop)
    (inSameMode : Kind → Person → Prop)
    (embodied : Person → Prop)
    (caseGood : bodilyGood pleasure)
    (transfer : ∀ g p, bodilyGood g → inSameMode g p → embodied p)
    (spirit : ¬ embodied god)
    : ¬ inSameMode pleasure god ∧ ¬ (∀ g, bodilyGood g → inSameMode g god) := by
  have n : ¬ inSameMode pleasure god := fun h => spirit (transfer _ _ caseGood h)
  exact ⟨n,fun r => n (r _ caseGood)⟩

/-- ST I. 26.4, s. c. Every happiness has some perfection. -/
theorem every_genuine_perfection_of_a_created_happiness_falls_under_the_universal_perfection_of_its_first_cause
    (Person Kind : Type)
    (god : Person)
    (creature : Person → Prop)
    (caused : Person → Person → Prop)
    (happyBy hasGood eminent : Person → Kind → Prop)
    (first : ∀ p, creature p → caused god p)
    (likeness : ∀ a p f, caused a p → hasGood p f → hasGood a f ∨ eminent a f)
    (perfective : ∀ p f, happyBy p f → hasGood p f)
    : ∀ p f, creature p → happyBy p f → hasGood god f ∨ eminent god f := by
  have h := perfections_present_in_first_cause Person Kind god creature caused hasGood eminent first likeness
  exact fun p f c happiness => h p f c (perfective _ _ happiness)

/-- ST I. 26.4, co. The feature that accounts for desirability. -/
theorem what_makes_a_proposed_happiness_desirable_can_preexist_in_its_first_good_even_when_the_proposal_is_inadequate
    (Person Kind : Type)
    (divineGood mistakenProposal : Person)
    (feature : Kind)
    (good : Kind → Prop)
    (sought participation higher : Kind → Person → Prop)
    (adequate : Person → Prop)
    (attraction : sought feature mistakenProposal)
    (incomplete : ¬ adequate mistakenProposal)
    (reason : ∀ f p, sought f p → good f)
    (source : ∀ f, good f → participation f divineGood)
    (eminence : ∀ f p, participation f p → higher f p)
    : higher feature divineGood ∧ ¬ (∀ p, sought feature p → adequate p) := by
  have h := desirable_goods_preexist_in_divine_beatitude Person Kind divineGood good sought participation higher reason source eminence feature mistakenProposal attraction
  exact ⟨h,fun r => incomplete (r _ attraction)⟩

/-- ST I. 26.4, co. What riches promise. -/
theorem wealth_can_promise_sufficiency_without_being_either_sufficient_for_it_or_required_for_it
    (Kind : Type)
    (rich god : Kind)
    (hasWealth sufficient needsHelp : Kind → Prop)
    (wealth : hasWealth rich ∧ needsHelp rich)
    (dependence : ∀ p, needsHelp p → ¬ sufficient p)
    (divine : sufficient god ∧ ¬ hasWealth god)
    : ¬ (∀ p, hasWealth p → sufficient p) ∧ ¬ (∀ p, sufficient p → hasWealth p) := ⟨fun r => dependence _ wealth.2 (r _ wealth.1),fun r => divine.2 (r _ divine.1)⟩

/-- ST I. 26.4, ad 1 Imperfect likeness and its defect. -/
theorem a_positive_likeness_in_a_failed_good_can_be_retained_without_retaining_its_defect
    (Person Kind : Type)
    (partialGood firstGood : Person)
    (positive missing : Kind)
    (hasGood : Person → Kind → Prop)
    (partialState : hasGood partialGood positive ∧ ¬ hasGood partialGood missing)
    (fullness : hasGood firstGood positive ∧ hasGood firstGood missing)
    : (hasGood partialGood positive ∧ hasGood firstGood positive) ∧ ¬ (∀ f, hasGood firstGood f ↔ hasGood partialGood f) := ⟨⟨partialState.1,fullness.1⟩,fun r => partialState.2 ((r _).mp fullness.2)⟩

/-- ST I. 26.4, ad 2 From bodily possession to spiritual perfection. -/
theorem a_good_can_have_a_bodily_and_a_spiritual_mode_of_possession_while_remaining_one_object_of_attribution
    (Person Kind : Type)
    (god creature : Person)
    (good : Kind)
    (bodily spiritual : Person → Kind → Prop)
    (embodied : Person → Prop)
    (finite : bodily creature good)
    (higher : spiritual god good)
    (matter : ∀ p f, bodily p f → embodied p)
    (immaterial : ¬ embodied god)
    : (bodily creature good ∧ spiritual god good) ∧ ¬ bodily god good ∧ creature ≠ god := by
  have n : ¬ bodily god good := fun h => immaterial (matter _ _ h)
  exact ⟨⟨finite,higher⟩,n,fun e => n (e ▸ finite)⟩

/-- ST I. 26.3, ad 2 The same distinction in the treatise on happiness. -/
theorem the_unique_good_sought_can_be_enjoyed_through_a_created_act_that_is_not_itself_the_absolute_supreme_good
    (Kind : Type)
    (god target enjoyment : Kind)
    (supreme created : Kind → Prop)
    (enjoys : Kind → Kind → Prop)
    (divine : supreme god)
    (objective : supreme target)
    (unique : ∀ p q, supreme p → supreme q → p = q)
    (fruition : enjoys enjoyment target)
    (received : created enjoyment)
    (uncreated : ¬ created god)
    : target = god ∧ enjoys enjoyment god ∧ ¬ supreme enjoyment ∧ created enjoyment := by
  have distinct : enjoyment ≠ god := fun e => uncreated (e ▸ received)
  have h := Aquinas.ParticipationAndAttainment.the_unique_supreme_object_can_be_attained_by_a_distinct_good god target enjoyment supreme enjoys divine objective unique fruition distinct
  exact ⟨h.1,h.2.1,h.2.2,received⟩

end Aquinas.Prima
