import Scholasticism.Aquinas.DesireAttentionAndIgnorance
import Scholasticism.Aquinas.KnowledgeOwedAtTheTimeAndTheWarningToCorinth

namespace Aquinas.WhichPartOfTheActRemainsVoluntary

/-- I-II.76.3, arg. 1. The objector applies the necessary condition of voluntary action using an unrestricted minor premise about ignorance. -/
theorem requiring_voluntariness_for_fault_would_excuse_all_ignorance_if_ignorance_universally_removed_voluntariness
    {A : Type}
    (ignorant whollyInvoluntary faulty voluntary : A → Prop)
    (minor : ∀ a, ignorant a → whollyInvoluntary a)
    (control : ∀ a, whollyInvoluntary a → ¬ voluntary a)
    (necessary : ∀ a, faulty a → voluntary a) :
    ∀ a, ignorant a → ¬ faulty a := fun a i f => control a (minor a i) (necessary a f)

/-- I-II.76.3, ad 1. An uninformed agent who would act even with the knowledge does not pass the test for causing involuntariness. -/
theorem ignorance_concomitant_with_a_continuing_intention_does_not_make_everything_done_in_ignorance_involuntary
    {A : Type}
    (fixed : A)
    (uninformed persists involuntary : A → Prop)
    (facts : uninformed fixed ∧ persists fixed)
    (counterfactual : ∀ a, involuntary a → ¬ persists a) :
    (uninformed fixed ∧ ¬ involuntary fixed) ∧ ¬ (∀ a, uninformed a → involuntary a) := by
  have n := fun h => counterfactual fixed h facts.2
  exact ⟨⟨facts.1,n⟩,fun all => n (all _ facts.1)⟩

/-- I-II.76.3, arg. 2. The objection argues from the unintentional to the incidental and then to the absence of moral specification. -/
theorem a_wholly_unknown_aspect_does_not_give_a_moral_species_on_the_basis_of_an_intention_to_choose_that_aspect
    {R : Type}
    (aspect : R)
    (known intended incidental specifies : R → Prop)
    (unknown : ¬ known aspect)
    (apprehension : ∀ r, intended r → known r)
    (incidentalRule : ∀ r, ¬ intended r → incidental r)
    (specification : ∀ r, incidental r → ¬ specifies r) :
    ¬ specifies aspect := specification _ (incidentalRule _ (fun h => unknown (apprehension _ h)))

/-- I-II.76.3, ad 2. Aquinas preserves a moral specification under the aspect that remains known and voluntary. -/
theorem a_known_wrong_can_remain_intended_even_though_an_additional_description_is_incidental_to_the_choice
    {R : Type}
    (knownWrong missed : R)
    (voluntary intended intentionalFault : R → Prop)
    (present : voluntary knownWrong ∧ intentionalFault knownWrong)
    (missing : ¬ intended missed)
    (purpose : ∀ r, voluntary r → intended r) :
    (intended knownWrong ∧ intentionalFault knownWrong) ∧ knownWrong ≠ missed := by
  have i := purpose _ present.1
  exact ⟨⟨i,present.2⟩,fun e => missing (e ▸ i)⟩

/-- I-II.76.3, arg. 3. The objection treats failure to possess knowledge as a universal loss of rational agency. -/
theorem if_every_ignorance_removed_the_use_of_reason_every_act_done_in_ignorance_would_lack_one_condition_of_imputation
    {A : Type}
    (ignorance reasonActive responsible : A → Prop)
    (exclusion : ∀ a, ignorance a → ¬ reasonActive a)
    (subject : ∀ a, responsible a → reasonActive a) :
    ∀ a, ignorance a → ¬ responsible a := fun a i r => exclusion a i (subject a r)

/-- I-II.76.3, ad 3. The reply contrasts a complete loss of rational use with ignorance compatible with recognition and choice of a wrong as such. -/
theorem total_loss_of_rational_use_and_ignorance_of_one_circumstance_have_different_effects_on_imputation
    {A : Type}
    (unable limited : A)
    (ignorant reasonActive imputable : A → Prop)
    (absent : ¬ reasonActive unable)
    (capacity : ∀ a, imputable a → reasonActive a)
    (bounded : ignorant limited ∧ imputable limited) :
    (¬ imputable unable ∧ reasonActive limited) ∧ ¬ (∀ a, ignorant a → ¬ imputable a) := ⟨⟨fun h => absent (capacity _ h),capacity _ bounded.2⟩,fun all => all _ bounded.1 bounded.2⟩

/-- I-II.76.3, s. c.. Augustine, On Free Choice III.18.51, appeals to the existence of acts rightly blamed and to prayer for mercy. Here the Summa makes explicit the premise that a deed rightly blamed involves fault. -/
theorem the_correction_of_deeds_done_in_ignorance_in_augustine_restricts_the_universal_claim_of_entire_excuse
    {A : Type}
    (episode : A)
    (throughIgnorance properlyBlamed faulty whollyExcused : A → Prop)
    (witness : throughIgnorance episode ∧ properlyBlamed episode)
    (judgment : ∀ a, properlyBlamed a → faulty a)
    (pardonClaim : ∀ a, whollyExcused a → ¬ faulty a) :
    (throughIgnorance episode ∧ ¬ whollyExcused episode) ∧ ¬ (∀ a, throughIgnorance a → whollyExcused a) := by
  have pair := Aquinas.ThePracticalSyllogismAndTheKnowledgeThatWouldRestrain.augustines_correction_of_the_excerpt_from_free_choice_admits_human_faults_to_which_ignorance_contributes episode throughIgnorance properlyBlamed faulty witness judgment
  have n := fun h => pardonClaim episode h (judgment _ witness.2)
  exact ⟨⟨witness.1,n⟩,fun all => pair.2 (fun a i => pardonClaim _ (all a i))⟩

/-- I-II.76.3, co.. Two agents would refuse if informed. In one case ignorance was voluntarily incurred by neglect. In the other it was not imputable. The answer also distinguishes a known wrong from an unknown circumstance. -/
theorem the_same_uninformed_choice_can_have_a_different_measure_of_excuse_according_to_whether_the_ignorance_itself_was_voluntary
    {P : Type}
    (negligent diligent : P)
    (wouldProceed voluntaryIgnorance causal involuntarySimply involuntaryInPart entirelyExcused : P → Prop)
    (contrast : ¬ wouldProceed negligent ∧ ¬ wouldProceed diligent)
    (neglect : voluntaryIgnorance negligent)
    (innocent : ¬ voluntaryIgnorance diligent)
    (effective : causal negligent ∧ causal diligent)
    (antecedent : ∀ p, causal p → ¬ voluntaryIgnorance p → ¬ wouldProceed p → involuntarySimply p)
    (consequent : ∀ p, causal p → voluntaryIgnorance p → ¬ wouldProceed p → involuntaryInPart p ∧ ¬ involuntarySimply p)
    (excuse : ∀ p, entirelyExcused p ↔ involuntarySimply p) :
    ((involuntaryInPart negligent ∧ ¬ entirelyExcused negligent) ∧ entirelyExcused diligent) ∧ ¬ (∀ p, ¬ wouldProceed p → entirelyExcused p) := by
  have h := Aquinas.DesireAttentionAndIgnorance.the_same_counterfactual_refusal_can_accompany_voluntary_or_inculpable_ignorance negligent diligent wouldProceed voluntaryIgnorance causal involuntarySimply involuntaryInPart contrast neglect innocent effective antecedent consequent
  have n := fun e => h.1.2 ((excuse negligent).mp e)
  exact ⟨⟨⟨h.1.1,n⟩,(excuse _).mpr h.2.1⟩,fun all => n (all _ contrast.1)⟩

end Aquinas.WhichPartOfTheActRemainsVoluntary
