import Scholasticism.Aquinas.MoralHabitDistinctions
import Scholasticism.Aquinas.MoralVirtueOrigins
import Scholasticism.Aquinas.TheEclipseTheFallingStoneAndThePaymentOfADebt

namespace Aquinas.TheTemperatePersonTheInsensibleAndTheHero

/-- Knowing vice and virtue under one inquiry does not make that knowledge
both a vice and a virtue. The medical comparison from the previous article
yields one inquiry despite two opposed objects. -/
theorem being_about_both_contraries_differs_from_being_contrary_dispositions
    (examines : TheEclipseTheFallingStoneAndThePaymentOfADebt.Condition → Prop)
    (start : TheEclipseTheFallingStoneAndThePaymentOfADebt.Condition) (knows : examines start)
    (contrast : ∀ c, examines c → examines (TheEclipseTheFallingStoneAndThePaymentOfADebt.opposite c))
    {H S : Type} (kind : H → S) (fits : S → Prop) (virtue vice : H)
    (accord : fits (kind virtue)) (discord : ¬ fits (kind vice)) :
    (examines .health ∧ examines .disease) ∧ kind virtue ≠ kind vice := by
  obtain ⟨health,disease,_⟩ := TheEclipseTheFallingStoneAndThePaymentOfADebt.a_medical_inquiry_closed_under_the_opposed_condition_covers_both examines start knows contrast
  exact ⟨⟨health,disease⟩,MoralHabitDistinctions.virtue_and_vice_diverge_in_species kind fits virtue vice accord discord⟩

/-- A predicate common to all existing habits cannot distinguish two of them.
Fitness for rational operation can still distinguish two present dispositions. -/
theorem a_transcendental_good_common_to_all_habits_cannot_replace_goodness_of_operation
    {H : Type} (existsAsHabit goodAsBeing fits : H → Prop) (virtue vice : H)
    (actual : existsAsHabit virtue ∧ existsAsHabit vice)
    (convertible : ∀ h, existsAsHabit h ↔ goodAsBeing h)
    (moral : fits virtue ∧ ¬ fits vice) :
    goodAsBeing virtue ∧ goodAsBeing vice ∧ ¬ (∀ h, goodAsBeing h ↔ fits h) := by
  have vg := (convertible virtue).1 actual.1
  have bg := (convertible vice).1 actual.2
  exact ⟨vg,bg,fun same => moral.2 ((same vice).1 bg)⟩

/-- At a given mean both privations of fit have determinate and opposite
directions. The common failure of fit cannot recover the direction. -/
theorem an_excess_and_a_defect_can_be_two_different_failures_about_one_appetite
    (measure : Nat) (room : 0 < measure) :
    ∃ deficient excessive : Nat, deficient < measure ∧ measure < excessive ∧
      deficient ≠ measure ∧ excessive ≠ measure ∧ deficient ≠ excessive := by
  exact ⟨measure-1,measure+1,by omega,by omega,by omega,by omega,by omega⟩

/-- Absence of a good habit is compatible with no contrary habit. A settled
inclination against reason is a determinate positive disposition. -/
inductive Appetite where | unformed | moderated | indulgent | insensible
  deriving DecidableEq

def illDisposed : Appetite → Prop
  | .indulgent | .insensible => True
  | _ => False

theorem a_subject_lacking_temperance_need_not_already_have_either_contrary_vice :
    (∃ s : Appetite, s ≠ .moderated ∧ ¬ illDisposed s) ∧
      (∃ a b, illDisposed a ∧ illDisposed b ∧ a ≠ b) :=
  ⟨⟨.unformed,by decide,id⟩,⟨.indulgent,.insensible,trivial,trivial,by decide⟩⟩

/-- Human and higher rules can each have a fitting act while differing in
what their fit consists in. Sharing the evaluative predicate cannot identify
the species whose rules would then have to coincide. -/
theorem two_good_habits_can_concern_the_same_matter_under_different_rules
    {H R S M : Type} (ruleOf : H → R) (kind : H → S) (matter : H → M)
    (suitable : R → H → Prop) (human higher : H) (oneMatter : matter human = matter higher)
    (goods : suitable (ruleOf human) human ∧ suitable (ruleOf higher) higher)
    (rules : ruleOf human ≠ ruleOf higher) (criterion : ∀ x y, kind x = kind y → ruleOf x = ruleOf y) :
    matter human = matter higher ∧ suitable (ruleOf human) human ∧
      suitable (ruleOf higher) higher ∧ kind human ≠ kind higher :=
  ⟨oneMatter,goods.1,goods.2,MoralVirtueOrigins.different_rules_specify_two_temperances ruleOf kind human higher rules criterion⟩

/-- The exclusion concerns one respect at one time. A person's opposed
conditions at different times do not constitute simultaneous contraries. -/
theorem a_change_in_one_persons_disposition_does_not_join_good_and_bad_in_one_respect :
    ∃ conditionAt : Bool → Appetite, conditionAt false = .indulgent ∧
      conditionAt true = .moderated ∧ ¬ (∃ t, conditionAt t = .indulgent ∧ conditionAt t = .moderated) := by
  refine ⟨fun t => if t then .moderated else .indulgent, rfl, rfl, ?_⟩
  rintro ⟨t,x,y⟩
  cases x.symm.trans y

end Aquinas.TheTemperatePersonTheInsensibleAndTheHero
