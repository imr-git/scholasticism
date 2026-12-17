import Scholasticism.Aquinas.ReasoningFromPrinciplesAndTestingConclusionsByReturnToThem
import Scholasticism.Lombard.ConsentAndFreeJudgmentArguments

namespace Aquinas.Prima

inductive SubjectOfReason79 where
  | eternalRule | temporalMeasure | contingentChoice
  deriving DecidableEq

def temporalSubject79 : SubjectOfReason79 → Prop
  | .eternalRule => False
  | .temporalMeasure | .contingentChoice => True

def necessarySubject79 : SubjectOfReason79 → Prop
  | .eternalRule | .temporalMeasure => True
  | .contingentChoice => False

/-- ST I. 79.9, arg. 1 Where Augustine seeks the image. -/
theorem restricting_the_image_to_contemplation_distinguishes_offices_even_when_they_belong_to_one_mind
    (Person Kind : Type)
    (higher lower : Person)
    (bearer : Person → Kind)
    (image triad : Person → Prop)
    (high : image higher)
    (low : triad lower ∧ ¬ image lower)
    (common : bearer higher = bearer lower)
    : (higher ≠ lower ∧ triad lower ∧ bearer higher = bearer lower) ∧ ¬ (∀ x, triad x → image x) := by
  exact ⟨⟨fun e => low.2 (e ▸ high),low.1,common⟩,fun all => low.2 (all _ low.1)⟩

/-- ST I. 79.9, arg. 2 Why nothing gives rise to itself. -/
theorem the_asymmetry_of_the_rule_and_what_is_ruled_distinguishes_those_terms_but_does_not_yet_distinguish_their_faculty
    (Person Kind : Type)
    (measure measured : Person)
    (regulates : Person → Person → Prop)
    (faculty : Person → Kind)
    (direction : regulates measure measured)
    (irreflexive : ∀ p, ¬ regulates p p)
    (shared : faculty measure = faculty measured)
    : (measure ≠ measured ∧ regulates measure measured) ∧ ¬ (∀ a b, regulates a b → faculty a ≠ faculty b) := by
  exact ⟨⟨fun e => irreflexive measured (e ▸ direction),direction⟩,fun all => all _ _ direction shared⟩

/-- ST I. 79.9, arg. 3 The proposed identification with Aristotle’s two parts. -/
theorem equating_the_scientific_with_the_eternal_and_the_opinative_with_the_temporal_fails_for_a_necessary_proposition_about_temporal_things

    : (temporalSubject79 .temporalMeasure ∧ necessarySubject79 .temporalMeasure) ∧ ¬ (∀ s, necessarySubject79 s → ¬ temporalSubject79 s) ∧ ¬ (∀ s, temporalSubject79 s → ¬ necessarySubject79 s) := by
  exact ⟨⟨True.intro,True.intro⟩,fun all => all .temporalMeasure True.intro True.intro,fun all => all .temporalMeasure True.intro True.intro⟩

/-- ST I. 79.9, arg. 4 Opinion and the judgment that tests it. -/
theorem an_opinion_from_an_image_can_be_examined_and_rejected_so_the_initial_assent_is_distinct_from_the_verdict
    (Person Kind : Type)
    (opinion judgment : Person)
    (claim : Kind)
    (takes : Person → Kind → Prop)
    (faculty : Person → Kind)
    (proposal : takes opinion claim)
    (correction : ¬ takes judgment claim)
    (same : faculty opinion = faculty judgment)
    : (opinion ≠ judgment ∧ faculty opinion = faculty judgment) ∧ ¬ (∀ x y, faculty x = faculty y → (takes x claim ↔ takes y claim)) := by
  exact ⟨⟨fun e => correction (e ▸ proposal),same⟩,fun all => correction ((all _ _ same).1 proposal)⟩

/-- ST I. 79.9, s. c. One mind and two offices. -/
theorem lombards_two_offices_of_a_single_reason_preserve_augustines_contrast_within_one_mind
    (Person Kind : Type)
    (higher lower : Person)
    (bearer : Person → Kind)
    (attendsEternal : Person → Prop)
    (one : bearer higher = bearer lower)
    (contemplation : attendsEternal higher)
    (administration : ¬ attendsEternal lower)
    : (higher ≠ lower ∧ bearer higher = bearer lower) ∧ ¬ (∀ x y, bearer x = bearer y → (attendsEternal x ↔ attendsEternal y)) := by
  have h := Lombard.distinct_offices_of_one_reason_do_not_require_two_rational_souls higher lower bearer attendsEternal one contemplation administration
  exact ⟨h,fun all => administration ((all _ _ h.2).1 contemplation)⟩

/-- ST I. 79.9, co. The two directions of reasoning. -/
theorem one_act_of_inquiry_can_discover_an_eternal_standard_through_a_temporal_effect_and_then_employ_it_to_judge_temporal_things
    (Kind : Type)
    (effect standard caseAtHand : Kind)
    (known : Kind → Prop)
    (evidences measuredBy : Kind → Kind → Prop)
    (canJudge : Kind → Prop)
    (experience : known effect)
    (evidence : evidences effect standard)
    (discovery : ∀ x y, known x → evidences x y → known y)
    (rule : measuredBy caseAtHand standard)
    (judgment : ∀ x y, known y → measuredBy x y → canJudge x)
    : known standard ∧ canJudge caseAtHand := by
  have h := discovery _ _ experience evidence
  exact ⟨h,judgment _ _ h rule⟩

/-- ST I. 79.9, co. What it means to consult an eternal standard. -/
theorem a_changeable_body_can_be_judged_by_a_distinct_unchanging_measure_without_imparting_its_change_to_the_measure
    (Kind : Type)
    (body standard : Kind)
    (changes immutable : Kind → Prop)
    (judgedBy : Kind → Kind → Prop)
    (movement : changes body)
    (rule : immutable standard)
    (fixed : ∀ x, immutable x → ¬ changes x)
    (comparison : judgedBy body standard)
    : (judgedBy body standard ∧ body ≠ standard ∧ ¬ changes standard) ∧ ¬ (∀ x y, judgedBy x y → changes x → changes y) := by
  have h := Lombard.judging_a_changeable_body_by_an_unchanging_measure_distinguishes_the_measure_from_what_it_measures body standard changes immutable judgedBy movement rule fixed comparison
  exact ⟨⟨h.1.1,h.1.2,fixed _ rule⟩,h.2⟩

/-- ST I. 79.9, co. Geometry and optics. -/
theorem a_geometrical_principle_and_the_optical_conclusion_drawn_from_it_can_belong_to_distinct_habits_of_one_power
    (Person Kind : Type)
    (optical geometrical : Person)
    (optics geometry : Kind)
    (powerAt habitAt : Person → Kind)
    (derivedFrom : Person → Person → Prop)
    (continuous : powerAt optical = powerAt geometrical)
    (starting : habitAt geometrical = geometry)
    (ending : habitAt optical = optics)
    (separate : geometry ≠ optics)
    (deduction : derivedFrom optical geometrical)
    : (powerAt optical = powerAt geometrical ∧ habitAt optical ≠ habitAt geometrical) ∧ derivedFrom optical geometrical := by
  have h := higher_and_lower_reason_share_a_faculty_across_distinct_offices Person Kind geometrical optical geometry optics powerAt habitAt continuous starting ending separate
  exact ⟨h,deduction⟩

/-- ST I. 79.9, ad 1 Parts by division of office. -/
theorem a_partition_by_office_can_have_two_members_independent_of_the_number_of_underlying_powers
    (Person Kind : Type)
    (upper lower : Person)
    (faculty : Person → Kind)
    (division : upper ≠ lower)
    (unity : faculty upper = faculty lower)
    : (∃ a b, a ≠ b ∧ faculty a = faculty b) ∧ ¬ (∀ a b, faculty a = faculty b → a = b) := by
  exact ⟨⟨_,_,division,unity⟩,fun all => division (all _ _ unity)⟩

/-- ST I. 79.9, ad 2 The principles are what derive. -/
theorem a_derived_principle_can_be_used_in_the_lower_office_and_be_regulated_by_a_principle_of_the_higher
    (Kind : Type)
    (higher lower decision : Kind)
    (depends : Kind → Kind → Prop)
    (governs : Kind → Kind → Prop)
    (derivation : depends lower higher)
    (decisionRule : depends decision lower)
    (transmission : ∀ x y z, depends x y → depends y z → governs z x)
    (noSelf : ∀ x, ¬ depends x x)
    : governs higher decision ∧ lower ≠ higher := by
  exact ⟨transmission _ _ _ decisionRule derivation,fun e => noSelf higher (e ▸ derivation)⟩

/-- ST I. 79.9, ad 3 A strict inclusion and a common object. -/
theorem aristotles_opinative_subjects_are_strictly_narrower_than_aquinass_temporal_subjects_on_his_examples

    : ((∀ s, ¬ necessarySubject79 s → temporalSubject79 s) ∧ (∃ s, temporalSubject79 s ∧ necessarySubject79 s)) ∧ temporalSubject79 .contingentChoice ∧ ¬ necessarySubject79 .contingentChoice := by
  constructor
  · constructor
    · intro s
      cases s <;> simp [necessarySubject79,temporalSubject79]
    · exact ⟨.temporalMeasure,True.intro,True.intro⟩
  · exact ⟨True.intro,id⟩

/-- ST I. 79.9, ad 3 Aquinas’s reading of Ethics VI. -/
theorem the_difference_between_demonstrating_a_property_and_forming_an_opinion_can_distinguish_habits_within_one_intellectual_power
    (Person Kind : Type)
    (demonstrative opinative : Person)
    (habit power : Person → Kind)
    (certain : Person → Prop)
    (proof : certain demonstrative)
    (opinion : ¬ certain opinative)
    (aptitudes : ∀ x y, habit x = habit y → (certain x ↔ certain y))
    (intellectual : power demonstrative = power opinative)
    : (habit demonstrative ≠ habit opinative ∧ power demonstrative = power opinative) ∧ ¬ (∀ x y, power x = power y → habit x = habit y) := by
  have d : habit demonstrative ≠ habit opinative := fun e => opinion ((aptitudes _ _ e).1 proof)
  exact ⟨⟨d,intellectual⟩,fun all => d (all _ _ intellectual)⟩

/-- ST I. 79.9, ad 4 How an opinion becomes a settled judgment. -/
theorem an_opinion_may_lean_to_one_side_before_a_certain_principle_determines_the_judgment_of_that_same_intellect
    (Person Kind : Type)
    (opinion settled : Person)
    (faculty : Person → Kind)
    (inclines fears examined approved : Person → Prop)
    (tentative : inclines opinion ∧ fears opinion)
    (judged : examined settled ∧ approved settled)
    (assurance : ∀ x, examined x → approved x → ¬ fears x)
    (same : faculty opinion = faculty settled)
    : (inclines opinion ∧ fears opinion ∧ ¬ fears settled) ∧ (opinion ≠ settled ∧ faculty opinion = faculty settled) := by
  have n := assurance _ judged.1 judged.2
  exact ⟨⟨tentative.1,tentative.2,n⟩,fun e => n (e ▸ tentative.2),same⟩

end Aquinas.Prima
