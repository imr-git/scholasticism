import Scholasticism.Aquinas.MoralImputation
import Scholasticism.Aquinas.ReasonAndTheMeasureOfWilling

namespace Aquinas.TheErrorOfAWorkAndTheFaultOfItsAgent

/-- I–II.21.1 arg. 1 and ad 1. Aristotle speaks of failures of nature in what comes to be. The product can receive its designation from the process whose proper result it lacks. Keeping product and act distinct preserves the original order of explanation. -/
theorem a_defective_product_points_to_a_defect_in_generation_without_being_the_generating_act {Process Product : Type}
    (outcome : Product)
    (produces : Process → Product → Prop)
    (failure : Process → Prop)
    (defective : Product → Prop)
    (defectName : Product → Prop)
    (given : defective outcome)
    (origin : ∀ y, defective y → ∃ a, produces a y ∧ failure a)
    (denomination : ∀ a y, failure a → produces a y → defectName y) :
    defectName outcome ∧ (∃ a, failure a ∧ produces a outcome) := by
  obtain ⟨a,makes,errs⟩ := origin _ given
  exact ⟨denomination _ _ errs makes,⟨a,errs,makes⟩⟩

/-- I–II.21.1 arg. 2 and ad 2. A person can intend and achieve a particular object that cannot be referred to happiness. Natural production likewise succeeds in forming something even when it fails to perfect the thing generated. -/
theorem an_attained_proximate_end_can_coexist_with_failure_of_order_to_happiness {Act End : Type}
    (chosen : Act)
    (near happiness : End)
    (attains ordered : Act → End → Prop)
    (success : attains chosen near)
    (properEnd : ordered chosen near)
    (defect : ¬ ordered chosen happiness) :
    (near ≠ happiness ∧ attains chosen near) ∧ ¬ (∀ a e, attains a e → ordered a happiness) := by
  exact ⟨⟨fun eq => defect (eq ▸ properEnd),success⟩,fun rule => defect (rule _ _ success)⟩

/-- I–II.21.1 arg. 3, co. and ad 3. The privation in a punishment suffered is an evil for its subject. The fault lies in an act deviating from its due order to an end. The wider extension of evil is compatible with the sinfulness of a voluntary evil act. -/
theorem a_punishment_suffered_and_a_disordered_choice_distinguish_evil_from_sin {Case : Type}
    (choice penalty : Case)
    (willed evil departs disordered sinful : Case → Prop)
    (own : willed choice)
    (bad : evil choice)
    (affliction : evil penalty ∧ ¬ willed penalty)
    (departure : ∀ a, willed a → evil a → departs a)
    (order : ∀ a, departs a → disordered a)
    (fault : ∀ a, willed a → disordered a → sinful a)
    (actualSin : ∀ a, sinful a → willed a) :
    (sinful choice ∧ ¬ sinful penalty) ∧ ¬ (∀ a, evil a → sinful a) := by
  have c := Aquinas.MoralImputation.moral_evil_as_departure_from_rule willed evil departs disordered sinful choice own bad departure order fault
  have no : ¬ sinful penalty := fun f => affliction.2 (actualSin _ f)
  exact ⟨⟨c,no⟩,fun rule => no (rule _ affliction.1)⟩

/-- I–II.21.1 s.c. and co. The order of human reason is proximate and eternal law is supreme. Augustine’s definition extends to a desire. The criterion can address an inward voluntary movement and an outward well-ordered work under the appropriate premises. -/
theorem an_interior_wish_can_violate_the_supreme_rule_and_a_good_choice_preserve_the_proximate_rule {Act : Type}
    (wish uprightChoice : Act)
    (desire againstLaw sinful enacted good followsReason conformsLaw right : Act → Prop)
    (inward : desire wish)
    (violates : againstLaw wish)
    (definitionOfSin : ∀ a, desire a → againstLaw a → sinful a)
    (unperformed : ¬ enacted wish)
    (goodAct : good uprightChoice)
    (measure : ∀ a, good a → followsReason a ∧ conformsLaw a)
    (rectitude : ∀ a, followsReason a → conformsLaw a → right a) :
    (sinful wish ∧ ¬ (∀ a, sinful a → enacted a)) ∧ right uprightChoice := by
  have interior := Aquinas.ReasonAndTheMeasureOfWilling.an_unexecuted_desire_can_fall_under_augustines_definition_of_sin wish desire againstLaw sinful enacted inward violates definitionOfSin unperformed
  have ordered := measure _ goodAct
  exact ⟨interior,rectitude _ ordered.1 ordered.2⟩

/-- I–II.21.2 arg. 1, co. and ad 1. Natural agents in this comparison are determined to their activity. A natural failure therefore need not be blameworthy. In a bad voluntary choice the power to govern the act grounds its imputation. -/
theorem a_failure_in_nature_and_a_blameworthy_voluntary_failure_have_different_principles_of_imputation {Act : Type}
    (choice spontaneous : Act)
    (voluntary controlled imputable evil blame error : Act → Prop)
    (owned : voluntary choice)
    (defect : evil choice)
    (mastery : ∀ a, voluntary a → controlled a)
    (attribution : ∀ a, controlled a → imputable a)
    (reproof : ∀ a, imputable a → evil a → blame a)
    (natural : error spontaneous ∧ ¬ controlled spontaneous)
    (requires : ∀ a, blame a → controlled a) :
    (blame choice ∧ ¬ blame spontaneous) ∧ ¬ (∀ a, error a → blame a) := by
  have c := Aquinas.MoralImputation.voluntary_mastery_and_blame voluntary controlled imputable evil blame choice owned defect mastery attribution reproof
  have no : ¬ blame spontaneous := fun b => natural.2 (requires _ b)
  exact ⟨⟨c,no⟩,fun all => no (all _ natural.1)⟩

/-- I–II.21.2 arg. 2 and ad 2. Technical failure misses the particular work the maker intends, even if a maker intending a bad work instead produces a good one. Deliberately making a deceptive bad work can succeed at its design while offending the common end of life. -/
theorem a_willful_fraud_can_hit_the_craftsmans_design_while_a_good_product_can_miss_that_design {Case Product : Type}
    (fraud misfire : Case)
    (intended produced : Case → Product)
    (badWork goodWork : Product)
    (craftError moralFault deceives : Case → Prop)
    (aims : intended fraud = badWork ∧ intended misfire = badWork)
    (works : produced fraud = badWork ∧ produced misfire = goodWork)
    (opposed : badWork ≠ goodWork)
    (technical : ∀ c, craftError c ↔ produced c ≠ intended c)
    (deception : deceives fraud)
    (commonEnd : ∀ c, deceives c → moralFault c) :
    (moralFault fraud ∧ ¬ craftError fraud) ∧ craftError misfire := by
  have hits := works.1.trans aims.1.symm
  have misses : produced misfire ≠ intended misfire := fun eq => opposed (aims.2.symm.trans (eq.symm.trans works.2))
  exact ⟨⟨commonEnd _ deception,fun h => ((technical _).1 h) hits⟩,(technical _).2 misses⟩

/-- I–II.21.2 arg. 3 and ad 3. Dionysius describes the weakness of evil. The kind of incapacity that could remove or diminish blame must remove some mastery. A weakness lying within the relevant mastery fails that test. -/
theorem voluntary_weakness_is_compatible_with_undiminished_responsibility_for_the_fault {Act : Type}
    (choice : Act)
    (weak mastered mitigated excused : Act → Prop)
    (disorder : weak choice)
    (power : mastered choice)
    (loss : ∀ a, mitigated a ∨ excused a → ¬ mastered a) :
    (weak choice ∧ ¬ mitigated choice ∧ ¬ excused choice) ∧ ¬ (∀ a, weak a → mitigated a ∨ excused a) := by
  exact ⟨⟨disorder,fun h => loss _ (Or.inl h) power,fun h => loss _ (Or.inr h) power⟩,fun rule => loss _ (rule _ disorder) power⟩

/-- I–II.21.2 s.c. and co. Aristotle’s accounts of virtue and praise connect good work and praise. The response states the intervening premise: one imputes the goodness to the agent of a voluntary work. -/
theorem praise_of_a_virtuous_work_depends_on_the_agents_ownership_of_that_work {Act Person : Type}
    (work : Act)
    (agent : Person)
    (virtuous good : Act → Prop)
    (controls attributed praised : Person → Act → Prop)
    (virtue : virtuous work)
    (effect : ∀ a, virtuous a → good a)
    (mastery : controls agent work)
    (responsibility : ∀ p a, controls p a → attributed p a)
    (judgement : ∀ p a, good a → attributed p a → praised p a) :
    good work ∧ attributed agent work ∧ praised agent work := by
  have g := effect _ virtue
  have mine := responsibility _ _ mastery
  exact ⟨g,mine,judgement _ _ g mine⟩

end Aquinas.TheErrorOfAWorkAndTheFaultOfItsAgent
