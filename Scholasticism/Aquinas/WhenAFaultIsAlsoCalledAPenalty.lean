import Scholasticism.Lombard.FaultPunishmentAndAuthorshipArguments
import Scholasticism.Aquinas.TheThreeOrdersAndTheDebtOfPunishment

namespace Aquinas.WhenAFaultIsAlsoCalledAPenalty

/-- I-II.87.2, arg. 1. The end assigned to punishment in the objection is virtue. It also assumes that every penalty improves its own bearer in precisely the same respect as an act of fault. -/
theorem identifying_every_penalty_with_what_improves_the_wrongdoer_excludes_fault_as_penalty_only_with_that_restriction_on_the_beneficiary
    {A : Type}
    (laterFault : A)
    (directlyImproves penal : A → Prop)
    (worsens : ¬ directlyImproves laterFault)
    (endRule : ∀ a, penal a → directlyImproves a) :
    ¬ penal laterFault := fun h => worsens (endRule _ h)

/-- I-II.87.2, ad 1. The reply distinguishes the person who may subsequently rise more careful from the witness who can learn caution. This removes the requirement that the fault itself directly produce virtue in the wrongdoer. -/
theorem a_witness_can_be_deterred_by_anothers_fall_even_if_that_fall_fails_to_correct_the_person_who_fell
    {P : Type}
    (witness wrongdoer : P)
    (sees learns amended : P → Prop)
    (sight : sees witness)
    (instruction : ∀ p, sees p → learns p)
    (own : ¬ amended wrongdoer) :
    (learns witness ∧ ¬ amended wrongdoer) ∧ ¬ (∀ p, learns p → amended wrongdoer) := by
  have l := instruction _ sight
  exact ⟨⟨l,own⟩,fun all => own (all _ l)⟩

/-- I-II.87.2, arg. 2. The objection concerns just punishment as an act attributed to God. The wrong act as culpable is excluded from that attribution. -/
theorem a_fault_excluded_from_divine_authorship_cannot_itself_be_identified_with_a_just_divine_judgment
    {E : Type}
    (fault : E)
    (fromGod justSentence : E → Prop)
    (culpable : ¬ fromGod fault)
    (order : ∀ e, justSentence e → fromGod e) :
    ¬ justSentence fault := fun j => culpable (order _ j)

/-- I-II.87.2, ad 2. The second reply restricts the objection to the fault considered in itself. The distinction can be witnessed by two aspects with distinct grounds of attribution. -/
theorem excluding_authorship_of_the_wrongful_act_leaves_open_its_connection_with_an_unwanted_consequence_under_another_description
    {E : Type}
    (wrong judgment : E)
    (fromGod justPenalty : E → Prop)
    (related : E → E → Prop)
    (fault : ¬ fromGod wrong)
    (justice : justPenalty judgment)
    (attribution : ∀ e, justPenalty e → fromGod e)
    (relation : related wrong judgment) :
    (¬ justPenalty wrong ∧ related wrong judgment) ∧ judgment ≠ wrong := ⟨⟨fun j => fault (attribution _ j),relation⟩,fun eq => fault (eq ▸ attribution _ justice)⟩

/-- I-II.87.2, arg. 3. The objection is valid of the culpable act as chosen. The determination qualifies its application to burdens accompanying the act. -/
theorem under_one_description_an_act_cannot_both_proceed_from_the_will_and_be_contrary_to_that_same_willing
    {A : Type}
    (fault : A)
    (chosen penalInSameRespect : A → Prop)
    (voluntary : chosen fault)
    (contrary : ∀ a, penalInSameRespect a → ¬ chosen a) :
    ¬ penalInSameRespect fault := fun h => contrary _ h voluntary

/-- I-II.87.2, s. c.. Gregory and Lombard give coveting, theft and perjury as an ordered case. Being penal in relation to the preceding fault does not remove the character of the middle act as culpable, or its role in the next fault. -/
theorem gregorys_theft_between_coveting_and_perjury_supplies_a_case_of_a_fault_called_penal_for_a_different_fault
    {F : Type}
    (desire theft perjury : F)
    (time : F → Nat)
    (leads penaltyOf conceals : F → F → Prop)
    (culpable : F → Prop)
    (chain : leads desire theft ∧ leads theft perjury)
    (sequence : ∀ x y, leads x y → time x < time y)
    (retribution : ∀ x y, leads x y → penaltyOf y x)
    (concealment : conceals perjury theft)
    (wrong : culpable theft) :
    (culpable theft ∧ penaltyOf theft desire ∧ leads theft perjury) ∧ ¬ leads perjury theft := by
  have o := Lombard.the_middle_fault_in_gregorys_example_answers_different_questions_about_its_antecedent_and_its_concealment desire theft perjury time leads penaltyOf conceals chain sequence retribution concealment
  exact ⟨⟨wrong,o.1.1⟩,o.2.2⟩

/-- I-II.87.2, co.. Three relations are distinguished. A removed restraint concerns a prior fault. Hardship intrinsic to acting and an unwanted outcome can be attributed to the very undertaking whose good was sought. -/
theorem a_chosen_act_can_be_penal_through_the_removal_of_a_restraint_the_burden_of_its_execution_or_an_unwanted_effect
    {A E : Type}
    (prior act : A)
    (hardship outcome : E)
    (removedAid occasion chosen : A → Prop)
    (effectOf : E → A → Prop)
    (unwanted penal : E → Prop)
    (withdrawal : removedAid prior)
    (occasioned : ∀ x, removedAid x → occasion act)
    (choice : chosen act)
    (within : effectOf hardship act ∧ unwanted hardship)
    (sequel : effectOf outcome act ∧ unwanted outcome)
    (scope : ∀ y x, effectOf y x → unwanted y → penal y) :
    occasion act ∧ chosen act ∧ penal hardship ∧ penal outcome := by
  have h := Aquinas.MoralPenalDebt.an_unwanted_effect_can_be_penal_while_the_act_is_chosen chosen effectOf unwanted penal act hardship choice within.1 within.2 scope
  have s := Aquinas.MoralPenalDebt.an_unwanted_effect_can_be_penal_while_the_act_is_chosen chosen effectOf unwanted penal act outcome choice sequel.1 sequel.2 scope
  exact ⟨occasioned _ withdrawal,h.1,h.2,s.2⟩

end Aquinas.WhenAFaultIsAlsoCalledAPenalty
