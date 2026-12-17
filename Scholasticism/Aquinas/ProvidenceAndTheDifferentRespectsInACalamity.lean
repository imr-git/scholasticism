import Scholasticism.Lombard.FaultPunishmentAndAuthorshipArguments
import Scholasticism.Aquinas.TheGoodAgentTheDefectiveActAndTheIncidentalEffect

namespace Aquinas.Prima

/-- ST I. 49.2, arg. 1 What Amos and Isaiah actually supply. -/
theorem the_prophetic_use_of_evil_for_a_calamity_can_support_divine_authorship_of_something_so_named
    (Kind : Type)
    (disaster : Kind)
    (publicCalamity calledEvil attributed : Kind → Prop)
    (amos : publicCalamity disaster ∧ attributed disaster)
    (reading : ∀ e, publicCalamity e → calledEvil e)
    : (∃ e, calledEvil e ∧ attributed e) ∧ ¬ (∀ e, calledEvil e → ¬ attributed e) := by
  have h := reading _ amos.1
  exact ⟨⟨disaster,h,amos.2⟩,fun all => all _ h amos.2⟩

/-- ST I. 49.2, arg. 2 Is primary causation transmitted in every respect. -/
theorem unrestricted_transfer_from_every_secondary_effect_to_the_first_cause_would_include_its_defective_character
    (Kind : Type)
    (god : Kind)
    (evil good : Kind → Prop)
    (originates produces : Kind → Kind → Prop)
    (secondary : ∀ e, evil e → (∃ g, good g ∧ produces g e))
    (first : ∀ g, good g → originates god g)
    (transfer : ∀ x y z, originates x y → produces y z → produces x z)
    : ∀ e, evil e → (∃ g, (good g ∧ originates god g) ∧ (produces g e ∧ produces god e)) := by
  intro e h
  obtain ⟨g,gg,p⟩ := secondary e h
  have f := first _ gg
  exact ⟨g,⟨gg,f⟩,p,transfer _ _ _ f p⟩

/-- ST I. 49.2, arg. 3 Aristotle’s pilot and the generalization to divine aid. -/
theorem the_pilot_example_gives_opposed_outcomes_by_presence_and_absence_and_requires_an_added_premise_to_generalize
    (Person : Type)
    (pilot provider : Person)
    (saves canOmit lossFromOmission : Person → Prop)
    (safety : saves pilot ∧ saves provider)
    (difference : canOmit pilot ∧ ¬ canOmit provider)
    (route : ∀ p, lossFromOmission p → canOmit p)
    : (saves provider ∧ ¬ lossFromOmission provider) ∧ ¬ (∀ p, saves p → lossFromOmission p) := by
  have no := fun h => difference.2 (route _ h)
  exact ⟨⟨safety.2,no⟩,fun all => no (all _ safety.2)⟩

/-- ST I. 49.2, s. c. Augustine on being and tending toward nonbeing. -/
theorem the_explanation_of_a_things_existence_and_the_explanation_of_its_falling_away_have_different_objects
    (Kind : Type)
    (beingOfThing fallingAway : Kind)
    (explainsAsBeing tendsToNonbeing fromGod : Kind → Prop)
    (creation : explainsAsBeing beingOfThing)
    (authorship : ∀ x, explainsAsBeing x → fromGod x)
    (loss : tendsToNonbeing fallingAway)
    (restriction : ∀ x, tendsToNonbeing x → ¬ fromGod x)
    : (fromGod beingOfThing ∧ ¬ fromGod fallingAway) ∧ beingOfThing ≠ fallingAway := by
  have yes := authorship _ creation
  have no := restriction _ loss
  exact ⟨⟨yes,no⟩,fun e => no (e ▸ yes)⟩

/-- ST I. 49.2, co. The exclusion of a voluntary fault. -/
theorem a_defect_of_the_operation_cannot_be_attributed_to_a_principal_cause_whose_action_has_no_defect
    (Person Kind : Type)
    (god creature : Person)
    (fault : Kind)
    (lack : Person → Prop)
    (defectiveIn : Person → Kind → Prop)
    (failureOfAction : Kind → Prop)
    (perfect : ¬ lack god)
    (action : failureOfAction fault)
    (rule : ∀ p x, failureOfAction x → defectiveIn p x → lack p)
    (secondary : defectiveIn creature fault)
    : (defectiveIn creature fault ∧ ¬ defectiveIn god fault) ∧ creature ≠ god := by
  have no := fun h => perfect (rule _ _ action h)
  exact ⟨⟨secondary,no⟩,fun e => no (e ▸ secondary)⟩

/-- ST I. 49.2, co. The actual occurrence of a local corruption. -/
theorem an_actual_loss_within_the_intended_order_presupposes_an_occurrence_in_that_order
    (Person Kind : Type)
    (bearer : Person)
    (vulnerable : Person → Prop)
    (due holds : Person → Kind → Prop)
    (evilIn : Person → Prop)
    (intendedOrder : Prop)
    (purpose : intendedOrder)
    (fallible : vulnerable bearer)
    (occurs : ∀ x, vulnerable x → (∃ p, due x p ∧ ¬ holds x p))
    (account : ∀ x p, due x p → ¬ holds x p → evilIn x)
    : intendedOrder ∧ ((∃ p, due bearer p ∧ ¬ holds bearer p) ∧ (∃ x, evilIn x)) := by
  exact ⟨purpose,actual_corruption_requires_an_occurrence_in_addition_to_the_existence_of_a_fallible_good Person Kind bearer vulnerable due holds evilIn fallible occurs account⟩

/-- ST I. 49.2, co. Hannah’s song and Wisdom on death. -/
theorem the_death_attributed_in_hannahs_song_and_the_death_denied_in_wisdom_are_compatible_under_distinct_causal_descriptions
    (Kind : Type)
    (death fault : Kind)
    (ordains culpable penalty directlyIntended : Kind → Prop)
    (hannah : ordains death)
    (punishment : penalty death)
    (wrong : culpable fault)
    (innocence : ∀ x, culpable x → ¬ ordains x)
    (wisdom : ¬ directlyIntended death)
    : (ordains death ∧ ¬ directlyIntended death) ∧ ((death ≠ fault ∧ ¬ ordains fault) ∧ ¬ (∀ x, ordains x → directlyIntended x)) := by
  have h := Lombard.the_penalty_of_death_does_not_make_its_judge_author_of_the_deserving_fault death fault ordains culpable penalty hannah punishment wrong innocence
  exact ⟨⟨h.1.1,wisdom⟩,h.2,fun all => wisdom (all _ hannah)⟩

/-- ST I. 49.2, co. The order of justice. -/
theorem the_good_of_just_order_can_explain_the_penalty_without_entering_the_origin_of_the_fault_it_punishes
    (Kind : Type)
    (penalty fault : Kind)
    (justResponseTo : Kind → Kind → Prop)
    (ordained disorderedAct : Kind → Prop)
    (judgment : justResponseTo penalty fault)
    (justice : ∀ p f, justResponseTo p f → ordained p)
    (wrong : disorderedAct fault)
    (agency : ∀ f, disorderedAct f → ¬ ordained f)
    : (ordained penalty ∧ ¬ ordained fault) ∧ penalty ≠ fault := by
  have p := justice _ _ judgment
  have f := agency _ wrong
  exact ⟨⟨p,f⟩,fun e => f (e ▸ p)⟩

/-- ST I. 49.2, ad 1 Which evil is predicated in the prophetic sayings. -/
theorem calling_the_citys_punishment_evil_does_not_transfer_divine_authorship_to_the_offense
    (Kind : Type)
    (calamity offense : Kind)
    (ordains culpable penalty calledEvil : Kind → Prop)
    (prophets : ordains calamity)
    (penal : penalty calamity)
    (fault : culpable offense)
    (innocence : ∀ x, culpable x → ¬ ordains x)
    (names : calledEvil calamity ∧ calledEvil offense)
    : (calledEvil calamity ∧ ordains calamity) ∧ ((calledEvil offense ∧ ¬ ordains offense) ∧ ¬ (∀ x, calledEvil x → ordains x)) := by
  have h := Lombard.the_penalty_of_death_does_not_make_its_judge_author_of_the_deserving_fault calamity offense ordains culpable penalty prophets penal fault innocence
  exact ⟨⟨names.1,h.1.1⟩,⟨names.2,h.2.2⟩,fun all => h.2.2 (all _ names.2)⟩

/-- ST I. 49.2, ad 2 How the same step has two causal descriptions. -/
theorem the_motive_power_and_the_condition_of_a_leg_explain_different_aspects_of_the_same_limping_step
    (Person Kind : Type)
    (power leg : Person)
    (motion unevenness : Kind)
    (explains : Person → Kind → Prop)
    (moving : explains power motion)
    (deformity : explains leg unevenness ∧ ¬ explains power unevenness)
    : (motion ≠ unevenness ∧ power ≠ leg) ∧ ¬ (∀ aspect, explains leg aspect → explains power aspect) := by
  exact ⟨⟨fun e => deformity.2 (e ▸ moving),fun e => deformity.2 (e ▸ deformity.1)⟩,fun all => deformity.2 (all _ deformity.1)⟩

/-- ST I. 49.2, ad 3 The absent sailor and divine assistance. -/
theorem a_shipwreck_explained_by_an_omission_does_not_support_the_same_explanation_where_all_requisite_aid_is_given
    (Person Kind : Type)
    (sailor god : Person)
    (rescue : Kind)
    (required does : Person → Kind → Prop)
    (negligentCause : Person → Prop)
    (pilot : required sailor rescue ∧ ¬ does sailor rescue)
    (diligence : ∀ x, required god x → does god x)
    (account : ∀ p, negligentCause p ↔ (∃ x, required p x ∧ ¬ does p x))
    : (negligentCause sailor ∧ ¬ negligentCause god) ∧ sailor ≠ god := by
  have s := (account _).mpr ⟨rescue,pilot⟩
  have g : ¬ negligentCause god := by
    intro h
    obtain ⟨x,r,omission⟩ := (account _).mp h
    exact omission (diligence _ r)
  exact ⟨⟨s,g⟩,fun e => g (e ▸ s)⟩

end Aquinas.Prima
