import Scholasticism.Aquinas.HumanSoul
import Scholasticism.Aquinas.TheLawInTheMembersAndTheOrderOfEmbodiment

namespace Aquinas.SubstantialFormAndThePowersThatExercisePersonalActs

/-- I-II.83.2, arg. 1. The objection uses the test for a personal act: the power can be moved by its possessor’s will. It applies the same test to inheritance. -/
theorem the_personal_wills_inability_to_move_the_substance_of_the_soul_excludes_the_essence_only_if_every_fault_requires_that_sort_of_motion
    {S : Type}
    (essence : S)
    (movedByOwnWill subject : S → Prop)
    (nature : ¬ movedByOwnWill essence)
    (test : ∀ s, subject s → movedByOwnWill s) :
    ¬ subject essence := fun s => nature (test _ s)

/-- I-II.83.2, ad 1. The reply distinguishes the personal exercise of a power from receiving a nature in generation. It indexes the term of the movement to the source. -/
theorem the_childs_own_will_and_the_first_parents_act_through_generation_reach_distinct_immediate_terms
    {S : Type}
    (essence power : S)
    (generationReaches ownWillReaches : S → Prop)
    (origin : generationReaches essence)
    (nature : ¬ ownWillReaches essence)
    (personal : ownWillReaches power) :
    (generationReaches essence ∧ ownWillReaches power) ∧ ¬ (∀ s, generationReaches s → ownWillReaches s) := ⟨⟨origin,personal⟩,fun all => nature (all _ origin)⟩

/-- I-II.83.2, arg. 2. The objection locates the privation in the subject of what it opposes, after identifying the subject of the original gift with that of a personal virtue. -/
theorem the_argument_from_virtue_and_its_opposite_depends_on_locating_original_justice_only_as_a_virtue_in_a_power
    {S : Type}
    (power : S)
    (subjectVirtue subjectGift subjectDefect : S → Prop)
    (virtue : subjectVirtue power)
    (analogy : ∀ s, subjectVirtue s → subjectGift s)
    (opposition : ∀ s, subjectGift s → subjectDefect s) :
    subjectDefect power := opposition _ (analogy _ virtue)

/-- I-II.83.2, ad 2. The reply says the gift was given to human nature. The earlier Prima account of its transmission permits a child to have the gift before performing the personal acts whose immediate principles are powers. -/
theorem the_counterfactual_child_receiving_justice_with_a_nature_distinguishes_the_endowment_from_a_virtue_earned_by_the_childs_own_exercise
    {P G : Type}
    (parent child : P)
    (justice : G)
    (sharesNature : P → P → Prop)
    (speciesGift : G → Prop)
    (gifted : P → G → Prop)
    (exercised : P → Prop)
    (generation : sharesNature child parent)
    (endowment : gifted parent justice)
    (common : speciesGift justice)
    (transmission : ∀ x y g, sharesNature x y → speciesGift g → gifted y g → gifted x g)
    (infancy : ¬ exercised child) :
    (gifted child justice ∧ ¬ exercised child) ∧ ¬ (∀ p, gifted p justice → exercised p) := by
  have h := Aquinas.Prima.a_gift_to_the_whole_nature_is_communicated_with_that_nature P G parent child justice sharesNature speciesGift gifted generation endowment common transmission
  exact ⟨⟨h,infancy⟩,fun all => infancy (all _ h)⟩

/-- I-II.83.2, arg. 3. The objector infers a common explanatory order from two sequences: from flesh to soul, and from the soul’s essence to its powers. -/
theorem the_analogy_between_the_two_derivations_would_give_priority_to_the_powers_if_every_later_term_were_prior_in_perfection
    {S : Type}
    (flesh essence power : S)
    (derived priorPerfect : S → S → Prop)
    (steps : derived flesh essence ∧ derived essence power)
    (extension : ∀ x y, derived x y → priorPerfect y x) :
    priorPerfect essence flesh ∧ priorPerfect power essence := ⟨extension _ _ steps.1,extension _ _ steps.2⟩

/-- I-II.83.2, ad 3. Matter and form are ordered differently in generation and perfection. Unlike matter relative to form, a power depends on its subject according to both orders. -/
theorem form_can_follow_matter_in_generation_while_a_power_follows_its_substantial_subject_in_both_generation_and_perfection
    {S : Type}
    (body form power : S)
    (earlier moreBasic : S → S → Prop)
    (formation : earlier body form ∧ moreBasic form body)
    (powers : earlier form power ∧ moreBasic form power)
    (asymmetry : ∀ x y, moreBasic x y → ¬ moreBasic y x) :
    (earlier body form ∧ moreBasic form body) ∧ (earlier form power ∧ ¬ moreBasic power form) ∧ ¬ (∀ x y, earlier x y → moreBasic y x) := by
  have n := asymmetry _ _ powers.2
  exact ⟨formation,⟨powers.1,n⟩,fun all => n (all _ _ powers.1)⟩

/-- I-II.83.2, arg. 4. The objection infers a shared primary subject from an unqualified identification of original fault with concupiscence. -/
theorem putting_concupiscence_in_a_power_would_locate_the_entire_inherited_condition_there_only_if_the_two_descriptions_were_unqualifiedly_identical
    {S : Type}
    (power : S)
    (seatOfDesire primarySeat : S → Prop)
    (desire : seatOfDesire power)
    (identity : ∀ s, seatOfDesire s ↔ primarySeat s) :
    primarySeat power := (identity _).mp desire

/-- I-II.83.2, ad 4. The reply returns to question 82.3 and restricts predication of concupiscence to its material and consequent role. -/
theorem the_presence_of_the_material_consequence_in_a_power_cannot_identify_that_power_as_the_first_subject_of_the_formal_defect
    {S : Type}
    (essence power : S)
    (formally materially : S → Prop)
    (principal : formally essence)
    (consequence : materially power)
    (order : ¬ formally power) :
    (formally essence ∧ materially power) ∧ ¬ (∀ s, materially s → formally s) := ⟨⟨principal,consequence⟩,fun all => order (all _ consequence)⟩

/-- I-II.83.2, s. c.. The counterauthority appeals to the Prima’s distinction of substantial form and powers. The eye and the ear test the supposition that possessing the soul’s essence requires possessing each power in the same part. -/
theorem the_soul_as_form_can_be_present_in_two_living_organs_even_when_the_same_sensory_power_is_not_common_to_the_two
    {O F : Type}
    (eye ear : O)
    (sight : F)
    (living essencePresent : O → Prop)
    (organ : O → F → Prop)
    (parts : living eye ∧ living ear)
    (form : ∀ part, living part → essencePresent part)
    (vision : organ eye sight)
    (auditory : ¬ organ ear sight) :
    (essencePresent eye ∧ essencePresent ear) ∧ (organ eye sight ∧ ¬ organ ear sight) ∧ ¬ (∀ part, living part → organ part sight) := by
  have r := Aquinas.Prima.whole_essence_in_a_part_does_not_require_every_power O F eye ear sight living essencePresent organ parts form vision auditory
  exact ⟨⟨r.1,r.2.1⟩,⟨r.2.2.1,auditory⟩,r.2.2.2⟩

/-- I-II.83.2, co.. The determination uses the cause that first reaches the subject. Generation terminates in a human nature informed by the soul. By contrast, pleasure reaches a personal power as its proper object. -/
theorem consideration_of_the_moving_cause_locates_the_inherited_condition_in_the_essence_and_a_sin_moved_by_sensible_pleasure_in_the_appetitive_power
    {S : Type}
    (essence appetite : S)
    (formOfBody firstReached primaryOrigin reachedByPleasure primaryPersonal : S → Prop)
    (form : formOfBody essence)
    (generation : ∀ s, formOfBody s → firstReached s)
    (originRule : ∀ s, firstReached s → primaryOrigin s)
    (pleasure : reachedByPleasure appetite)
    (personalRule : ∀ s, reachedByPleasure s → primaryPersonal s) :
    primaryOrigin essence ∧ primaryPersonal appetite := by
  have r := Aquinas.MoralOriginalSubject.origin_first_reaches_the_soul_as_form_of_the_body formOfBody firstReached primaryOrigin essence form generation originRule
  exact ⟨r,personalRule _ pleasure⟩

end Aquinas.SubstantialFormAndThePowersThatExercisePersonalActs
