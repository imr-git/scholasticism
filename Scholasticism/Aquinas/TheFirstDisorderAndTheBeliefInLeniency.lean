import Scholasticism.Lombard.PrideAndInitialKnowledgeArguments
import Scholasticism.Aquinas.TheFoundationAndTheThreeCombustibleMaterials

namespace Aquinas.TheFirstDisorderAndTheBeliefInLeniency

/-- I-II.89.3, arg. 1. The objection invokes the gloss on 1 Timothy 2:14. Its inference needs both the identified sense of venial and a condition taking the relevant belief as a guide to possibility. -/
theorem the_inference_from_adams_belief_to_the_real_possibility_of_a_first_lighter_fault_needs_reliability_about_the_object_of_that_belief
    {C : Type}
    (claim : C)
    (believes possible : C → Prop)
    (opinion : believes claim)
    (reliability : ∀ x, believes x → possible x) :
    possible claim := reliability _ opinion

/-- I-II.89.3, ad 1. Lombard distinguishes the woman’s belief about equality from Adam’s belief about pardon. Aquinas additionally separates easily pardonable from light by object. -/
theorem adams_expectation_of_leniency_does_not_identify_his_offense_as_a_venial_act_by_object
    {P C : Type}
    (adam eve : P)
    (equality leniency : C)
    (believes : P → C → Prop)
    (lightByObject : C → Prop)
    (herView : believes eve equality)
    (refuses : ¬ believes adam equality)
    (presumes : believes adam leniency)
    (differentQuestion : ¬ lightByObject leniency) :
    (equality ≠ leniency ∧ ¬ (∀ c, believes eve c → believes adam c)) ∧ (believes adam leniency ∧ ¬ lightByObject leniency) := by
  have d := Lombard.belief_in_leniency_and_belief_in_the_serpents_promise_are_distinct_errors adam eve equality leniency believes herView refuses presumes
  exact ⟨d,presumes,differentQuestion⟩

/-- I-II.89.3, arg. 2. The objection takes pride, curiosity or doubt as a lesser precursor. Its inference requires exclusion of an earlier grave inward fault. -/
theorem an_inward_fault_before_the_visible_deed_counts_as_an_earlier_venial_fault_only_if_the_visible_deed_is_the_first_grave_one
    {A : Type}
    (pride deed : A)
    (before : A → A → Prop)
    (faulty grave light : A → Prop)
    (interior : faulty pride ∧ before pride deed)
    (firstGrave : ∀ a, before a deed → ¬ grave a)
    (division : ∀ a, faulty a → ¬ grave a → light a) :
    light pride ∧ before pride deed := ⟨division _ interior.1 (firstGrave _ interior.2),interior.2⟩

/-- I-II.89.3, ad 2. The Master locates pride between the suggestion and the outward eating. Aquinas additionally identifies it as the first mortal fault and treats curiosity and doubt as subsequent. -/
theorem the_intervening_proud_response_can_be_the_first_grave_fault_and_still_precede_the_outward_deed
    (suggestion pride eating : Nat)
    (firstGrave : Nat → Prop)
    (occasion : suggestion < pride)
    (progression : pride < eating)
    (judgmentAtPride : firstGrave pride) :
    (suggestion < eating ∧ ¬ pride < suggestion) ∧ (firstGrave pride ∧ pride < eating) := by
  have o := Lombard.pride_can_precede_the_outward_act_without_preceding_the_suggestion suggestion pride eating occasion progression
  exact ⟨o,judgmentAtPride,progression⟩

/-- I-II.89.3, arg. 3. The greater to lesser objection treats opposition as a scale on which every smaller change must be possible. -/
theorem possibility_of_a_more_opposed_change_implies_possibility_of_a_less_opposed_one_only_under_a_downward_closure_rule
    {K : Type}
    (grave light : K)
    (lower : K → K → Prop)
    (possible : K → Prop)
    (ranking : lower light grave)
    (departure : possible grave)
    (closure : ∀ x y, lower x y → possible y → possible x) :
    possible light := closure _ _ ranking departure

/-- I-II.89.3, ad 3. The original order excludes a defect while the state persists. This leaves possible the loss of the state itself. -/
theorem a_change_that_destroys_original_harmony_can_be_possible_when_a_disorder_that_would_preserve_it_is_excluded
    {A : Type}
    (grave light : A)
    (possible preserves disordered : A → Prop)
    (loss : possible grave ∧ ¬ preserves grave)
    (lesser : preserves light ∧ disordered light)
    (integrity : ∀ a, preserves a → disordered a → ¬ possible a) :
    (possible grave ∧ ¬ possible light) ∧ ¬ (∀ a, disordered a → possible a) := by
  have n := integrity _ lesser.1 lesser.2
  exact ⟨⟨loss.1,n⟩,fun h => n (h _ lesser.2)⟩

/-- I-II.89.3, s. c.. Augustine supplies the absence of penal burden in the original state. The other premise assigns a debt to every fault. -/
theorem a_fault_which_would_leave_innocence_intact_cannot_introduce_a_penal_debt_into_that_intact_state
    {A : Type}
    (act : A)
    (fault penalty intact : A → Prop)
    (remaining : intact act)
    (paradise : ∀ a, intact a → ¬ penalty a)
    (debt : ∀ a, fault a → penalty a) :
    ¬ fault act := fun h => paradise _ remaining (debt _ h)

/-- I-II.89.3, co.. The inference rests on harmony of powers while the highest remains ordered, plus the observation that an isolated venial disorder would break the lower order. Rank alone does not respecify a light object. -/
theorem original_subjection_of_lower_powers_excludes_a_first_isolated_lower_disorder_without_reclassifying_every_lesser_act_as_grave
    {P : Type}
    (innocent : P)
    (upper lower isolated : P → Prop)
    (dignityChangesObject : Prop)
    (harmony : ∀ p, upper p → lower p)
    (defect : ∀ p, isolated p → ¬ lower p)
    (intact : upper innocent)
    (ranking : ¬ dignityChangesObject) :
    (lower innocent ∧ ¬ isolated innocent) ∧ ¬ dignityChangesObject := by
  have n := Aquinas.MoralVenialEffects.the_first_disorder_in_innocence_cannot_begin_below_the_highest_power upper lower isolated innocent harmony defect intact
  exact ⟨⟨harmony _ intact,n⟩,ranking⟩

end Aquinas.TheFirstDisorderAndTheBeliefInLeniency
