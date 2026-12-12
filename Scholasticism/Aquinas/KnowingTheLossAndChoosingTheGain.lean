import Scholasticism.Aquinas.MoralMalice
import Scholasticism.Aquinas.PassionPriorResolutionAndTheThreeSensesOfVenial

namespace Aquinas.KnowingTheLossAndChoosingTheGain

/-- I-II.78.1, arg. 1. The objection combines Proverbs 14:22 and the Aristotelian dictum that the bad person is ignorant with a strong account of what that ignorance excludes. -/
theorem proverbs_on_the_error_of_evildoers_excludes_deliberate_malice_only_if_all_practical_error_excludes_knowledge_of_the_wrong
    {A : Type}
    (wrong errs deliberate : A → Prop)
    (scripture : ∀ a, wrong a → errs a)
    (opposition : ∀ a, errs a → ¬ deliberate a) :
    ∀ a, wrong a → ¬ deliberate a := fun a h => opposition a (scripture a h)

/-- I-II.78.1, ad 1. The article distinguishes ignorance of a general wrong, failure to apply that knowledge now, and error concerning what loss ought to be accepted for another good. -/
theorem recognizing_what_is_wrong_and_choosing_it_as_worth_its_cost_can_coexist
    {A : Type}
    (chooser : A)
    (knowsWrong acceptsLoss judgesWorthwhile judgesWell : A → Prop)
    (agency : knowsWrong chooser ∧ acceptsLoss chooser)
    (preference : ∀ a, acceptsLoss a → judgesWorthwhile a)
    (norm : ∀ a, knowsWrong a → judgesWorthwhile a → ¬ judgesWell a) :
    (knowsWrong chooser ∧ ¬ judgesWell chooser) ∧ ¬ (∀ a, ¬ judgesWell a → ¬ knowsWrong a) := by
  have n := norm _ agency.1 (preference _ agency.2)
  exact ⟨⟨agency.1,n⟩,fun all => all _ n agency.1⟩

/-- I-II.78.1, arg. 2. The objection identifies intending evil as such with every possible choice of an action having a foreseen evil. -/
theorem dionysiuss_rejection_of_intending_evil_as_such_excludes_deliberate_malice_only_if_that_is_its_definition
    {A : Type}
    (intendsEvilAsSuch malicious : A → Prop)
    (dionysius : ∀ a, ¬ intendsEvilAsSuch a)
    (definitionClaim : ∀ a, malicious a → intendsEvilAsSuch a) :
    ¬ (∃ a, malicious a) := fun ⟨a,h⟩ => dionysius a (definitionClaim a h)

/-- I-II.78.1, ad 2. Aquinas gives a conditional choice. The person would prefer the pleasure without offense but will knowingly incur the offense when the alternatives presented force a choice. -/
theorem preferring_a_gain_without_the_loss_and_still_choosing_the_gain_with_the_loss_over_forgoing_it_is_consistent
    {O : Type}
    (withoutLoss withLoss forgo : O)
    (preferred : O → O → Prop)
    (incurs : O → Prop)
    (ranking : preferred withoutLoss withLoss ∧ preferred withLoss forgo)
    (outcomes : ¬ incurs withoutLoss ∧ incurs withLoss) :
    (∃ x y, preferred x y ∧ ¬ incurs x ∧ incurs y) ∧ (∃ x y, preferred x y ∧ incurs x) := ⟨⟨withoutLoss,withLoss,ranking.1,outcomes⟩,⟨withLoss,forgo,ranking.2,outcomes.2⟩⟩

/-- I-II.78.1, arg. 3. The objection assumes both that malice is itself a fault and that each instance in a chain must have a prior one of the same kind. -/
theorem a_regress_would_follow_from_demanding_a_distinct_earlier_fault_for_every_deliberate_fault
    {A : Type}
    (first : A)
    (fault : A → Prop)
    (precedes : A → A → Prop)
    (firstness : fault first ∧ ¬ (∃ a, fault a ∧ precedes a first)) :
    ¬ (∀ a, fault a → ∃ b, fault b ∧ precedes b a) := fun all => firstness.2 (all _ firstness.1)

/-- I-II.78.1, ad 3. The reply distinguishes a habit, the present act of choice, and an earlier culpable source such as envy at another person’s grace. A causal chain can have a first fault. -/
theorem the_exterior_act_arising_from_an_interior_choice_and_an_envy_causing_a_later_offense_do_not_make_a_fault_its_own_cause
    {A : Type}
    (source envy attack : A)
    (fault : A → Prop)
    (causes : A → A → Prop)
    (links : causes source envy ∧ causes envy attack)
    (kinds : ¬ fault source ∧ fault envy ∧ fault attack)
    (firstness : ∀ a, fault a → ¬ causes a envy) :
    (∃ a b, fault a ∧ fault b ∧ causes a b) ∧ ¬ (∀ b, fault b → ∃ a, fault a ∧ causes a b) := by
  have h := Aquinas.TheFourCausesAndTheMiddleFaultInGregory.a_first_fault_with_a_cause_other_than_fault_and_a_subsequent_fault_with_a_faulty_cause_can_both_occur source envy attack fault causes links kinds firstness
  exact ⟨h.1,h.2.2⟩

/-- I-II.78.1, s. c.. Job 34:27 joins turning from God to unwillingness to know his ways. Aquinas’s commentary distinguishes a refusal to learn from a lack of access to the relevant direction. -/
theorem elihus_description_of_those_who_turn_away_and_will_not_understand_supplies_a_case_of_deliberate_wrong
    {P : Type}
    (person : P)
    (couldKnow refuses turnsAway sins : P → Prop)
    (witness : couldKnow person ∧ refuses person ∧ turnsAway person)
    (rule : ∀ p, turnsAway p → sins p) :
    (∃ p, couldKnow p ∧ refuses p ∧ sins p) ∧ ¬ (∀ p, refuses p → ¬ couldKnow p) := ⟨⟨person,witness.1,witness.2.1,rule _ witness.2.2⟩,fun all => all _ witness.2.1 witness.1⟩

/-- I-II.78.1, co.. Aquinas compares accepting a bodily loss for life with a disordered reversal of the order between temporal goods and the good of rational or divine order. The inference concerns what one accepts for the preferred end. -/
theorem a_deliberate_ranking_in_favor_of_a_temporal_gain_can_explain_acceptance_of_a_foreseen_spiritual_loss
    {A G : Type}
    (choice : A)
    (temporal spiritual : G)
    (ranks : A → G → G → Prop)
    (accepts knows choosesLoss malicious : A → Prop)
    (preference : ranks choice temporal spiritual)
    (tradeoff : ∀ a, ranks a temporal spiritual → accepts a)
    (awareness : knows choice)
    (election : ∀ a, accepts a → knows a → choosesLoss a)
    (malice : ∀ a, choosesLoss a → malicious a) :
    (knows choice ∧ choosesLoss choice ∧ malicious choice) ∧ ¬ (∀ a, malicious a → ¬ knows a) := by
  have ac := tradeoff _ preference
  have m := Aquinas.MoralMalice.a_known_spiritual_loss_can_be_chosen_for_a_temporal_gain accepts knows choosesLoss malicious choice ac awareness election malice
  exact ⟨⟨awareness,election _ ac awareness,m⟩,fun all => all _ m awareness⟩

/-- I-II.78.2, arg. 1. The objection compares habitual minor speech with the unqualified gravity attributed to malice. -/
theorem the_custom_of_idle_speech_challenges_the_habit_inference_only_if_every_choice_from_habit_is_grave_without_qualification
    {A : Type}
    (idle : A)
    (fromHabit grave malicious : A → Prop)
    (word : fromHabit idle ∧ ¬ grave idle)
    (gravity : ∀ a, malicious a → grave a) :
    ¬ (∀ a, fromHabit a → malicious a) := fun all => word.2 (gravity _ (all _ word.1))

/-- I-II.78.2, ad 1. The reply restricts bad without qualification to a loss of spiritual good such as charity. It allows a lesser disorder under another respect. -/
theorem a_habit_of_venial_faults_can_be_disordered_in_a_respect_while_leaving_charity_intact
    {A : Type}
    (idle : A)
    (limitedDisorder retainsCharity unqualifiedEvil : A → Prop)
    (venial : limitedDisorder idle ∧ retainsCharity idle)
    (distinction : ∀ a, unqualifiedEvil a → ¬ retainsCharity a) :
    (limitedDisorder idle ∧ ¬ unqualifiedEvil idle) ∧ ¬ (∀ a, limitedDisorder a → unqualifiedEvil a) := by
  have n := fun e => distinction idle e venial.2
  exact ⟨⟨venial.1,n⟩,fun all => n (all _ venial.1)⟩

/-- I-II.78.2, arg. 2. The objection moves from the acts that gave rise to the habit to the kind of motive in the acts proceeding from the formed habit. -/
theorem the_similarity_of_an_earlier_act_and_a_later_habituated_act_would_transfer_the_motive_only_if_similarity_in_kind_sufficed
    {A K : Type}
    (prior later : A)
    (kind : A → K)
    (malicious : A → Prop)
    (same : kind prior = kind later)
    (earlier : ¬ malicious prior)
    (transfer : ∀ a b, kind a = kind b → malicious b → malicious a) :
    ¬ malicious later := fun h => earlier (transfer _ _ same h)

/-- I-II.78.2, ad 2. The later act arises from a settled disposition. The acts that formed it need not have had the same degree of completion. -/
theorem acts_with_the_same_objective_kind_can_differ_in_whether_the_habit_that_inclines_to_the_object_is_already_formed
    {A K : Type}
    (forming settled : A)
    (kind : A → K)
    (fromHabit : A → Prop)
    (same : kind forming = kind settled)
    (development : ¬ fromHabit forming ∧ fromHabit settled) :
    (kind forming = kind settled ∧ forming ≠ settled) ∧ ¬ (∀ a b, kind a = kind b → fromHabit b → fromHabit a) := ⟨⟨same,fun e => development.1 (e ▸ development.2)⟩,fun all => development.1 (all _ _ same development.2)⟩

/-- I-II.78.2, arg. 3. The objection contrasts Proverbs 2:14 with Aristotle on the regrets of the bad person. It transfers a present delight into an enduring state. -/
theorem the_proverb_about_rejoicing_in_wrongdoing_excludes_later_regret_only_if_pleasure_at_completion_persists_indefinitely
    {T : Type}
    (after : T)
    (enjoys regrets : T → Prop)
    (malicious : Prop)
    (later : regrets after)
    (persistence : malicious → ∀ t, enjoys t)
    (exclusion : ∀ t, enjoys t → ¬ regrets t) :
    ¬ malicious := fun h => exclusion _ (persistence h after) later

/-- I-II.78.2, ad 3. Aquinas distinguishes actually using the habit from a later consideration by reason. Many regret the inconvenience incurred without detesting the wrong as such. -/
theorem present_delight_in_an_act_from_habit_can_be_followed_by_regret_for_the_act_or_for_a_burdensome_consequence
    {T : Type}
    (during later : T)
    (uses enjoys regretsLoss hatesWrong : T → Prop)
    (exercise : uses during)
    (preference : ∀ t, uses t → enjoys t)
    (afterward : regretsLoss later ∧ ¬ hatesWrong later) :
    (enjoys during ∧ regretsLoss later) ∧ ¬ (∀ t, regretsLoss t → hatesWrong t) := ⟨⟨preference _ exercise,afterward.1⟩,fun all => afterward.2 (all _ afterward.1)⟩

/-- I-II.78.2, s. c.. The argument adapts Ethics VI on the object corresponding to a virtuous habit. The application depends on actual choice of the apparent good presented by the vicious one. -/
theorem a_characteristic_object_that_appears_choiceworthy_because_of_a_vicious_habit_can_be_chosen_from_that_habit
    {A : Type}
    (choice : A)
    (exercised congenial choosesEvil malicious : A → Prop)
    (useOfHabit : exercised choice)
    (suitability : ∀ a, exercised a → congenial a)
    (choosing : ∀ a, exercised a → congenial a → choosesEvil a)
    (named : ∀ a, choosesEvil a → malicious a) :
    congenial choice ∧ malicious choice := by
  have c := suitability _ useOfHabit
  exact ⟨c,named _ (choosing _ useOfHabit c)⟩

/-- I-II.78.2, co.. Aquinas’s agent can do a good act or act from a passion instead of using the habit. Exercising the habit makes its object congenial even at the price of a spiritual loss. -/
theorem possessing_a_vicious_habit_during_an_act_and_acting_from_its_inclination_have_different_consequences
    {A : Type}
    (exercised unused : A)
    (possesses uses congenial acceptsLoss malicious rightAct : A → Prop)
    (cases : (possesses exercised ∧ uses exercised) ∧ (possesses unused ∧ rightAct unused))
    (appeal : ∀ a, uses a → congenial a)
    (cost : ∀ a, congenial a → acceptsLoss a)
    (criterion : ∀ a, acceptsLoss a → malicious a)
    (other : ∀ a, rightAct a → ¬ malicious a) :
    (malicious exercised ∧ ¬ malicious unused) ∧ ¬ (∀ a, possesses a → malicious a) := by
  have m := Aquinas.MoralMalice.acting_from_a_vicious_habit_is_a_choice_of_its_congenial_good uses congenial acceptsLoss malicious exercised cases.1.2 appeal cost criterion
  have n := other _ cases.2.2
  exact ⟨⟨m,n⟩,fun all => n (all _ cases.2.1)⟩

end Aquinas.KnowingTheLossAndChoosingTheGain
