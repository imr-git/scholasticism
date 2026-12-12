import Scholasticism.Aquinas.TheGravityOfPerjuryAndResponsibilityForAnOathDisputed
import Scholasticism.Aquinas.SacredThingsAndReverence

namespace Aquinas.TheObjectOfDishonorAndTheSpecificationOfASacredWrongDisputed

/-- II-II.99.1, arg. 1. The objector cites a historical rule concerning a prince’s judgment. A civil use of the name outside a sacred object would defeat the definition if every use of the word were a proper one. -/
theorem the_civil_use_of_the_name_sacrilege_challenges_a_definition_only_if_its_predication_is_literal
    {A : Type}
    (calledSacrilege againstSacred : A → Prop)
    (civilCase : A)
    (wordUsage : calledSacrilege civilCase)
    (civilOnly : ¬ againstSacred civilCase) :
    ¬ (∀ a, calledSacrilege a → againstSacred a) := fun h => civilOnly (h civilCase wordUsage)

/-- II-II.99.1, arg. 2. The objector cites a discriminatory medieval restriction on Jews holding public office. The challenge to the definition relies on identifying the office itself with the object alleged to suffer dishonor. -/
theorem a_public_office_considered_in_itself_need_not_be_consecrated
    {O : Type}
    (publicOffice consecrated : O → Prop)
    (appointment : O)
    (civic : publicOffice appointment)
    (ordinary : ¬ consecrated appointment) :
    ¬ (∀ o, publicOffice o → consecrated o) := fun h => ordinary (h appointment civic)

/-- II-II.99.1, arg. 3. The objector assumes human action cannot remove a divine consecration. That excludes every violation only under a further interpretation of what it is to violate a sacred thing. -/
theorem the_argument_from_divine_power_assumes_that_to_violate_something_is_to_destroy_its_sanctity
    {A : Type}
    (removesSanctity violates : A → Prop)
    (preserved : ∀ a, ¬ removesSanctity a)
    (interpretation : ∀ a, violates a → removesSanctity a) :
    ∀ a, ¬ violates a := fun a h => preserved a (interpretation a h)

/-- II-II.99.1, s. c.. The contrary attributes the derivation of the word to Isidore. Its example expresses the ordinary wrong of theft and specifies the object as something sacred. -/
theorem isidores_example_of_stealing_whats_sacred_has_a_specified_object
    {A G : Type}
    (objectTaken : A → G)
    (theft : A → Prop)
    (sacred : G → Prop)
    (exampleAct : A)
    (taking : theft exampleAct)
    (holy : sacred (objectTaken exampleAct)) :
    ∃ a, theft a ∧ sacred (objectTaken a) := ⟨exampleAct, taking, holy⟩

/-- II-II.99.1, ad 1. Aquinas cites the common good and the portrayal of rulers as ministers in Wisdom 6. His explanation explicitly characterizes this extension as based on likeness. -/
theorem a_ruler_referred_to_divine_providence_can_supply_an_analogical_use_of_a_name
    {A : Type}
    (comparedToDivineService namedByAnalogy strictSacrilege : A → Prop)
    (civilCase : A)
    (ministryAnalogy : comparedToDivineService civilCase)
    (extensionRule : ∀ a, comparedToDivineService a → namedByAnalogy a)
    (properScope : ¬ strictSacrilege civilCase) :
    namedByAnalogy civilCase ∧ ¬ strictSacrilege civilCase := ⟨extensionRule civilCase ministryAnalogy, properScope⟩

/-- II-II.99.1, ad 2. Aquinas invokes 1 Corinthians 6 and 1 Peter 2 concerning a sanctified people. His defense of the discriminatory restriction requires a separate historical evaluative premise that the appointment injures that people. This inference does not derive the premise from those verses. -/
theorem the_appeal_to_a_holy_people_shifts_the_alleged_object_of_dishonor_from_the_office_to_the_community
    {O C : Type}
    (injuresCommunity : O → C → Prop)
    (holy : C → Prop)
    (allegedInjuryToSacred : O → Prop)
    (appointment : O)
    (community : C)
    (epistles : holy community)
    (disputedJudgment : injuresCommunity appointment community)
    (rationale : ∀ o c, holy c → injuresCommunity o c → allegedInjuryToSacred o) :
    allegedInjuryToSacred appointment := rationale appointment community epistles disputedJudgment

/-- II-II.99.1, ad 3. Aquinas locates irreverence in the conduct of the one showing it. A dishonored object that retains its sanctity distinguishes that conduct from destruction of its consecration. -/
theorem dishonor_can_be_in_the_agent_while_the_object_retains_its_consecration
    {A G : Type}
    (target : A → G)
    (dishonors : A → Prop)
    (stillSacred : G → Prop)
    (act : A)
    (conduct : dishonors act)
    (consecration : stillSacred (target act)) :
    ¬ (∀ a, dishonors a → ¬ stillSacred (target a)) := fun h => h act conduct consecration

/-- II-II.99.2, arg. 1. The objection combines Augustine’s broad account of sin with the cited rule about attacking the sanctity of law. It requires a step from transgressing a law to attacking its sanctity as such. -/
theorem treating_every_transgression_as_an_attack_on_the_sanctity_of_law_makes_sacrilege_universal
    {A : Type}
    (sin againstLaw attacksSanctity sacrilege : A → Prop)
    (augustine : ∀ a, sin a → againstLaw a)
    (identification : ∀ a, againstLaw a → attacksSanctity a)
    (ruleOfKind : ∀ a, attacksSanctity a → sacrilege a) :
    ∀ a, sin a → sacrilege a := fun a h => ruleOfKind a (identification a (augustine a h))

/-- II-II.99.2, arg. 2. The objection observes that acts assigned to different material kinds can all be called sacrilege. Incompatibility follows if sharing a religious description forces the material kinds to coincide. -/
theorem the_objection_from_several_kinds_of_wrong_depends_on_their_being_exclusive_on_all_grounds
    {A K : Type}
    (materialKind : A → K)
    (religiousDescription : A → Prop)
    (first second : A)
    (different : materialKind first ≠ materialKind second)
    (sameAspect : religiousDescription first ∧ religiousDescription second) :
    ¬ (∀ a c, religiousDescription a → religiousDescription c → materialKind a = materialKind c) := fun h => different (h first second sameAspect.1 sameAspect.2)

/-- II-II.99.2, arg. 3. The objection says a special wrong must occur in isolation. Its claim that no instance of sacrilege can stand apart from other faults would prevent that test from being met. -/
theorem the_objection_demands_a_case_of_sacrilege_without_an_additional_kind_of_wrong
    {A : Type}
    (sacrilege otherFault : A → Prop)
    (allegedInseparability : ∀ a, sacrilege a → otherFault a) :
    ¬ (∃ a, sacrilege a ∧ ¬ otherFault a) := fun ⟨a, s, n⟩ => n (allegedInseparability a s)

/-- II-II.99.2, s. c.. Aquinas argues from the specific virtue concerned with divine honor to its corresponding fault. The correspondence of species supplies an explicit moral premise. -/
theorem the_contrary_classifies_sacrilege_by_its_opposition_to_the_specific_virtue_of_religion
    {V F : Type}
    (specialVirtue : V → Prop)
    (opposes : F → V → Prop)
    (specificFault : F → Prop)
    (religion : V)
    (sacrilege : F)
    (religionSpecific : specialVirtue religion)
    (contrary : opposes sacrilege religion)
    (correspondence : ∀ f v, opposes f v → specialVirtue v → specificFault f) :
    specificFault sacrilege := correspondence sacrilege religion contrary religionSpecific

/-- II-II.99.2, ad 1. The reply gives two grounds in its historical discussion of unbelief and misrepresentation of the words of divine law. A conclusion on either ground requires its own premise. -/
theorem opposition_to_the_words_of_divine_law_and_failure_to_believe_can_describe_different_aspects_of_one_act
    {A : Type}
    (withholdsAssent distortsWords unbelief sacrilege : A → Prop)
    (act : A)
    (beliefCase : withholdsAssent act)
    (textualCase : distortsWords act)
    (assentGround : ∀ a, withholdsAssent a → unbelief a)
    (wordsGround : ∀ a, distortsWords a → sacrilege a) :
    unbelief act ∧ sacrilege act := ⟨assentGround act beliefCase, wordsGround act textualCase⟩

/-- II-II.99.2, ad 2. Aquinas compares distinct acts ordered to one vice with acts of several virtues commanded by one virtue. The earlier account of sanctity gives an instance where a work retains its other virtuous object while being referred to divine service. -/
theorem acts_of_different_material_kinds_can_share_a_formal_description_through_the_end_to_which_they_are_ordered
    {A : Type}
    (hasOtherVirtuousObject referredToGod explicitlyCultic : A → Prop)
    (work : A)
    (otherVirtue : hasOtherVirtuousObject work)
    (dedication : referredToGod work)
    (immediate : ¬ explicitlyCultic work) :
    ∃ a, hasOtherVirtuousObject a ∧ referredToGod a ∧ ¬ explicitlyCultic a := Aquinas.ReligionAsVirtue.sanctity_can_refer_works_of_other_virtues_to_divine_service hasOtherVirtuousObject referredToGod explicitlyCultic work otherVirtue dedication immediate

/-- II-II.99.2, ad 3. The example concerns an act of a judge permissible elsewhere. The reply presupposes the distinction of settings and treats the sacred place as the sole additional source of the wrong in this case. -/
theorem an_action_otherwise_permitted_can_acquire_its_fault_solely_from_the_sacred_place
    {A : Type}
    (againstSacred otherFault : A → Prop)
    (actInSanctuary : A)
    (place : againstSacred actInSanctuary)
    (otherwisePermitted : ¬ otherFault actInSanctuary) :
    ∃ a, againstSacred a ∧ ¬ otherFault a := ⟨actInSanctuary, place, otherwisePermitted⟩

end Aquinas.TheObjectOfDishonorAndTheSpecificationOfASacredWrongDisputed
