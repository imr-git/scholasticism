import Scholasticism.Aquinas.MoralVirtueMean
import Scholasticism.Aquinas.VowsAndPromise

namespace Aquinas.TheMaximumTheMeanAndTheScopeOfAVow

/-- The measure of appetite is right reason. The premise classifying
departures from the rule supplies the exhaustive division used in the answer. -/
theorem conformity_with_the_rule_of_reason_excludes_both_ways_of_missing_the_measure
    {A : Type} (fits above below : A → Prop) (act : A)
    (deviation : ¬ fits act → above act ∨ below act)
    (excess : above act → ¬ fits act) (defect : below act → ¬ fits act) :
    fits act ↔ ¬ above act ∧ ¬ below act := by
  constructor
  · intro good
    exact ⟨fun h => excess h good, fun h => defect h good⟩
  · intro h
    exact Classical.byContradiction fun bad => (deviation bad).elim h.1 h.2

/-- In the special case of ordered quantities, a maximum claim can
coincide with the rational mean if the occasion calls for that amount. -/
theorem the_greatest_expenditure_can_itself_equal_the_due_amount
    (outlay due ceiling : Nat) (greatest : outlay = ceiling) (occasion : due = ceiling) :
    outlay = ceiling ∧ ¬ outlay < due ∧ ¬ due < outlay :=
  ⟨greatest, (MoralVirtueMean.agreement_with_measure outlay due).mp (greatest.trans occasion.symm)⟩

/-- Altering the circumstances of one expenditure changes its assessment.
The caller supplies a case in which the whole amount is due and one in
which a smaller outlay is due. In the first, withholding part is a defect. -/
theorem the_same_great_expenditure_can_be_due_in_one_case_and_excessive_in_another
    (great small firstDue secondDue : Nat) (ordered : small < great)
    (first : firstDue = great) (second : secondDue = small) :
    (¬ great < firstDue ∧ ¬ firstDue < great) ∧ secondDue < great ∧ small < firstDue := by
  have mean := (MoralVirtueMean.agreement_with_measure great firstDue).mp first.symm
  exact ⟨mean, second ▸ ordered, first ▸ ordered⟩

/-- Giving everything to the poor leaves open the giver's motive.
The witness with a vain end prevents quantity alone from entailing a rightly ordered gift. -/
theorem two_total_gifts_can_differ_in_conformity_because_of_their_ends
    {A : Type} (givesAll rightEnd rightManner : A → Prop) (faithful vain : A)
    (a : givesAll faithful) (b : givesAll vain) (e : rightEnd faithful)
    (m : rightManner faithful) (v : ¬ rightEnd vain) :
    (givesAll faithful ∧ rightEnd faithful ∧ rightManner faithful) ∧
    givesAll vain ∧ ¬ (∀ x, givesAll x → rightEnd x ∧ rightManner x) :=
  ⟨⟨a, e, m⟩, b, fun all => v (all vain b).1⟩

/-- The example of omission concerns a person already bound by a vow.
A person's actual omission refutes a claim that fidelity governs every
due performance in that person's conduct. -/
theorem a_broken_vow_exhibits_deficiency_under_an_obligation_already_undertaken
    {A : Type} (vowed due kept : A → Prop) (act : A)
    (promise : vowed act) (binds : ∀ x, vowed x → due x) (omitted : ¬ kept act) :
    due act ∧ ¬ (∀ x, due x → kept x) :=
  ⟨binds act promise, fun faithful => omitted
    (VowsAndPromise.fidelity_requires_fulfillment_of_a_vow_made_to_god
      vowed due kept act promise binds faithful)⟩

end Aquinas.TheMaximumTheMeanAndTheScopeOfAVow
