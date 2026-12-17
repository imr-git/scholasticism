import Scholasticism.Aquinas.TwoOrdersOfRemedyAndTheInstitutionOfPenance

namespace Aquinas.TheDurationOfSatisfactionAndTheContinuityOfRepentance

/-- III.84.8, arg. 1. The objection infers from Ezekiel 18 that once life is restored no further penitential work is called for. The claim that it serves only an outstanding debt is crucial. -/
theorem immediate_remission_would_end_the_use_of_penance_if_removal_of_past_fault_were_its_only_end
    {T : Type}
    (now : T)
    (remitted outstanding needsPenance : T → Prop)
    (ezekiel : remitted now)
    (removed : ∀ t, remitted t → ¬ outstanding t)
    (exclusiveEnd : ∀ t, needsPenance t → outstanding t) :
    ¬ needsPenance now := fun h => removed _ ezekiel (exclusiveEnd _ h)

/-- III.84.8, ad 1. Aquinas distinguishes what true penitence effects in its first instant from preservation against future falls. The second consideration can persist after the first has been achieved. -/
theorem the_immediate_remission_of_a_past_offense_leaves_a_prospective_reason_to_persevere
    {T : Type}
    (now : T)
    (pardoned danger continuingPurpose : T → Prop)
    (remission : pardoned now)
    (futureRisk : danger now)
    (preventiveReason : ∀ t, danger t → continuingPurpose t) :
    (pardoned now ∧ continuingPurpose now) ∧ ¬ (∀ t, pardoned t → ¬ continuingPurpose t) := by
  have h := preventiveReason _ futureRisk
  exact ⟨⟨remission,h⟩,fun all => all _ remission h⟩

/-- III.84.8, arg. 2. The objection makes being a beginner necessary for every act of penitence, while one ought to advance beyond that stage. -/
theorem if_every_penitential_act_belonged_exclusively_to_beginners_progress_would_exclude_all_further_penance
    {P : Type}
    (advanced : P)
    (penitent beginner : P → Prop)
    (progress : ¬ beginner advanced)
    (restriction : ∀ p, penitent p → beginner p) :
    ¬ penitent advanced := fun h => progress (restriction _ h)

/-- III.84.8, ad 2. Paul’s appeal to his former persecution in 1 Corinthians 15:9 supplies the example. The conjunction of exterior and interior acts at a first return need not confine interior disapproval to that stage. -/
theorem pauls_acknowledgment_of_his_former_persecution_places_interior_penitence_in_a_person_already_exercising_an_advanced_office
    {P : Type}
    (paul : P)
    (holdsApostolicOffice condemnsFormerAct inwardPenance beginner : P → Prop)
    (apostle : holdsApostolicOffice paul)
    (confession : condemnsFormerAct paul)
    (sorrow : ∀ p, condemnsFormerAct p → inwardPenance p)
    (progress : ∀ p, holdsApostolicOffice p → ¬ beginner p) :
    inwardPenance paul ∧ ¬ (∀ p, inwardPenance p → beginner p) := by
  have h := sorrow _ confession
  exact ⟨h,fun all => progress _ apostle (all _ h)⟩

/-- III.84.8, arg. 3. The objector takes a specified term of years in the penitential canons as the end of all penance. A transfer from one assigned observance to all penitential obligation is required. -/
theorem a_finite_canonical_term_would_limit_every_penitential_obligation_if_the_canons_term_governed_the_entire_practice
    {T : Type}
    (afterTerm : T)
    (withinTerm owesPenance : T → Prop)
    (elapsed : ¬ withinTerm afterTerm)
    (unrestricted : ∀ t, owesPenance t → withinTerm t) :
    ¬ owesPenance afterTerm := fun h => elapsed (unrestricted _ h)

/-- III.84.8, ad 3. The reply expressly assigns terms to the exterior work. Completing the specified satisfaction leaves room for the continuing interior judgment about the fault. -/
theorem the_canons_limit_the_duration_of_the_assigned_work_while_leaving_interior_disapproval_possible_afterward
    {T : Type}
    (afterTerm : T)
    (disapproves complete owesWork : T → Prop)
    (interior : disapproves afterTerm)
    (completed : complete afterTerm)
    (limit : ∀ t, complete t → ¬ owesWork t) :
    (disapproves afterTerm ∧ ¬ owesWork afterTerm) ∧ ¬ (∀ t, disapproves t → owesWork t) := by
  have h := Aquinas.Tertia.ending_a_finite_satisfaction_is_compatible_with_continuing_to_reject_the_fault T afterTerm disapproves complete owesWork interior completed limit
  exact ⟨h,fun all => h.2 (all _ h.1)⟩

/-- III.84.8, s. c.. The cited treatise asks what remains of pardon if penitence ceases. Lombard IV.14 c.2 quotes the same passage while distinguishing truth at the outset from constancy sufficient to the end. -/
theorem the_warning_about_losing_sorrow_and_pardon_distinguishes_a_genuine_beginning_from_perseverance_to_the_end
    {S : Type}
    (initial last : S)
    (genuine perseveres sufficient : S → Prop)
    (commenced : genuine initial)
    (interrupted : ¬ perseveres initial)
    (endures : perseveres last)
    (complete : sufficient last)
    (condition : ∀ t, sufficient t → perseveres t) :
    (genuine initial ∧ ¬ sufficient initial) ∧ sufficient last ∧ ¬ (∀ t, genuine t → sufficient t) := by
  have h := Lombard.continuing_sorrow_as_a_condition_of_perfected_penance_does_not_erase_the_initial_purpose initial last genuine perseveres sufficient commenced interrupted endures complete condition
  exact ⟨h.1,h.2.1.2,h.2.2⟩

/-- III.84.8, co.. Aquinas distinguishes the judgment that the past fault is displeasing from sorrow as suffered. In this life disapproval causes sorrow in a subject capable of it. Isaiah 65 is cited for the absence of affliction in the blessed. -/
theorem the_saints_can_disapprove_of_past_faults_without_the_sorrow_to_which_the_present_life_is_susceptible
    {S : Type}
    (way glory : S)
    (disapproves susceptible grieves : S → Prop)
    (judgments : disapproves way ∧ disapproves glory)
    (conditions : susceptible way ∧ ¬ susceptible glory)
    (actual : ∀ s, disapproves s → susceptible s → grieves s)
    (passion : ∀ s, grieves s → susceptible s) :
    (grieves way ∧ ¬ grieves glory) ∧ ¬ (∀ s, disapproves s → grieves s) := by
  have no : ¬ grieves glory := fun h => conditions.2 (passion _ h)
  exact ⟨⟨actual _ judgments.1 conditions.1,no⟩,fun h => no (h _ judgments.2)⟩

/-- III.84.9, arg. 1. Jeremiah 31 permits Rachel’s eyes to cease from tears. The objection identifies continuity of all penitence with continuity of its visible expression. -/
theorem jeremiahs_command_to_cease_weeping_would_interrupt_every_penance_if_every_penitential_state_were_weeping
    {T : Type}
    (respite : T)
    (tears penitence : T → Prop)
    (rest : ¬ tears respite)
    (identification : ∀ t, penitence t → tears t) :
    ¬ (∀ t, penitence t) := fun all => rest (identification _ (all _))

/-- III.84.9, ad 1. The reply interprets the promised reward in Jeremiah as complete remission of guilt and punishment. It marks the end of a requirement for exterior signs while allowing the enduring disposition. -/
theorem reward_for_the_finished_exterior_work_allows_tears_to_cease_while_the_penitential_resolution_continues
    {T : Type}
    (after : T)
    (fullRemission owesTears resolution : T → Prop)
    (reward : fullRemission after)
    (endOfWork : ∀ t, fullRemission t → ¬ owesTears t)
    (habit : resolution after) :
    (resolution after ∧ ¬ owesTears after) ∧ ¬ (∀ t, resolution t → owesTears t) := by
  have no := endOfWork _ reward
  exact ⟨⟨habit,no⟩,fun h => no (h _ habit)⟩

/-- III.84.9, arg. 2. The objection invokes joyful service in the Psalm and Aristotle on contraries. It applies the incompatibility to every pair of joyful and sorrowful acts occurring at one time. -/
theorem joy_over_the_good_work_of_repenting_would_rule_out_present_sorrow_under_an_unrestricted_incompatibility
    {P : Type}
    (person : P)
    (doesGoodWork rejoices grieves : P → Prop)
    (penance : doesGoodWork person)
    (joy : ∀ p, doesGoodWork p → rejoices p)
    (contrary : ∀ p, rejoices p → ¬ grieves p) :
    ¬ grieves person := contrary _ (joy _ penance)

/-- III.84.9, ad 2. The difference of object and respect matters for simple acts of will. Aquinas first distinguishes the contrary movements of the sensitive appetite. His example allows approval of a just person’s justice and disapproval of that person’s suffering. -/
theorem sorrow_over_the_fault_and_joy_over_its_just_disapproval_have_different_objects_even_in_the_same_person
    {O : Type}
    (fault itsDisapproval : O)
    (approves disapproves : O → Prop)
    (aversion : disapproves fault)
    (hope : approves itsDisapproval)
    (sameRespect : ∀ x, approves x → ¬ disapproves x) :
    (disapproves fault ∧ approves itsDisapproval) ∧ fault ≠ itsDisapproval := ⟨⟨aversion,hope⟩,fun eq => sameRespect _ hope (eq ▸ aversion)⟩

/-- III.84.9, arg. 3. Second Corinthians 2 asks that the penitent be consoled lest excessive sorrow swallow him. The objection takes any consolation to end sorrow altogether. -/
theorem pauls_command_to_console_would_forbid_every_continuing_sorrow_if_consolation_always_erased_sorrow_entirely
    {T : Type}
    (occasion : T)
    (consoled grieves : T → Prop)
    (paul : consoled occasion)
    (abolishes : ∀ t, consoled t → ¬ grieves t) :
    ¬ (∀ t, grieves t) := fun all => abolishes _ paul (all _)

/-- III.84.9, ad 3. Aquinas applies Aristotle’s account of the mean in the passions. Consolation can remove the excess that conduces to despair and leave the proper aversion to the fault. No numerical measure of that mean is required. -/
theorem moderating_sorrow_so_that_it_does_not_overwhelm_the_penitent_is_compatible_with_some_sorrow_remaining
    {S : Type}
    (consoled : S)
    (moderate excessive someSorrow : S → Prop)
    (mean : moderate consoled)
    (measure : ∀ s, moderate s → someSorrow s ∧ ¬ excessive s) :
    (someSorrow consoled ∧ ¬ excessive consoled) ∧ ¬ (∀ s, ¬ excessive s → ¬ someSorrow s) := by
  have h := measure _ mean
  exact ⟨h,fun all => all _ h.2 h.1⟩

/-- III.84.9, s. c.. The cited treatise interprets John 8:11 as extending to a new will to offend. The guarded disposition therefore excludes simultaneous contrary resolve on its own characterization. -/
theorem guarding_penitential_sorrow_is_expressed_as_maintaining_a_resolution_against_a_new_will_to_sin
    {S : Type}
    (occasion : S)
    (guarded formsContraryWill keepsPurpose : S → Prop)
    (continued : guarded occasion)
    (meaning : ∀ s, guarded s → keepsPurpose s)
    (incompatibility : ∀ s, keepsPurpose s → ¬ formsContraryWill s) :
    keepsPurpose occasion ∧ ¬ formsContraryWill occasion := by
  have h := meaning _ continued
  exact ⟨h,incompatibility _ h⟩

/-- III.84.9, co.. One cannot spend every instant in an actual interior or exterior act of penance. The will can nevertheless preserve its purpose and refrain from acts that would destroy the habit. -/
theorem sleep_supplies_an_interval_in_which_a_habitual_resolution_survives_the_interruption_of_a_conscious_penitential_act
    {T : Type}
    (night : T)
    (resolved considering asleep : T → Prop)
    (intention : resolved night)
    (rest : asleep night)
    (interruption : ∀ t, asleep t → ¬ considering t) :
    (∃ t, resolved t ∧ ¬ considering t) ∧ ¬ (∀ t, resolved t → considering t) := by
  have h := Aquinas.Tertia.continuous_habitual_disapproval_does_not_require_an_uninterrupted_conscious_act T night resolved considering asleep intention rest interruption
  obtain ⟨t,ht,no⟩ := h
  exact ⟨⟨t,ht,no⟩,fun all => no (all _ ht)⟩

end Aquinas.TheDurationOfSatisfactionAndTheContinuityOfRepentance
