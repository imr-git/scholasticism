import Scholasticism.Aquinas.CharityAndCorrection
import Scholasticism.Aquinas.ThePracticalSyllogismAndTheKnowledgeThatWouldRestrain

namespace Aquinas.KnowledgeOwedAtTheTimeAndTheWarningToCorinth

/-- I-II.76.2, arg. 1. The objection restricts Augustine’s definition to a positive act and construes ignorance as a privation. -/
theorem excluding_all_omissions_from_word_deed_and_desire_would_exclude_ignorance_from_fault
    {A : Type}
    (ignorance : A)
    (positive sinful : A → Prop)
    (privation : ¬ positive ignorance)
    (restrictiveDefinition : ∀ a, sinful a → positive a) :
    ¬ sinful ignorance := fun h => privation (restrictiveDefinition _ h)

/-- I-II.76.2, ad 1. An omitted effort to acquire knowledge may itself fall under the definition of culpable conduct. -/
theorem failing_to_seek_the_instruction_one_owes_can_fall_under_the_negative_counterpart_of_a_deed_required_by_the_divine_law
    {A : Type}
    (inquiry : A)
    (owed feasible undertaken negligent faulty : A → Prop)
    (duty : owed inquiry ∧ feasible inquiry)
    (omitted : ¬ undertaken inquiry)
    (omission : ∀ a, owed a → feasible a → ¬ undertaken a → negligent a)
    (responsibility : ∀ a, negligent a → faulty a) :
    (faulty inquiry ∧ ¬ undertaken inquiry) ∧ ¬ (∀ a, faulty a → undertaken a) := by
  have f := responsibility _ (omission _ duty.1 duty.2 omitted)
  exact ⟨⟨f,omitted⟩,fun all => omitted (all _ f)⟩

/-- I-II.76.2, arg. 2. The objector treats the closer opposition of sin to grace as grounds for an inference concerning knowledge. -/
theorem classifying_both_ignorance_and_loss_of_grace_as_pure_penalties_requires_the_transfer_of_a_claim_about_grace_to_every_such_privation
    {A : Type}
    (graceLost knowledgeLost : A)
    (penalty fault : A → Prop)
    (grace : penalty graceLost ∧ ¬ fault graceLost)
    (analogy : ∀ a b, penalty a → ¬ fault a → penalty b → ¬ fault b)
    (ignorance : penalty knowledgeLost) :
    ¬ fault knowledgeLost := analogy _ _ grace.1 grace.2 ignorance

/-- I-II.76.2, ad 2. Preparation to receive grace can be neglected, even though the person cannot produce grace by study. -/
theorem the_knowledge_one_can_acquire_by_studying_and_the_grace_one_receives_as_a_gift_have_different_relations_to_ones_acts
    {G : Type}
    (knowledge grace : G)
    (attainableByStudy aGift neglectPossible : G → Prop)
    (learning : attainableByStudy knowledge)
    (gift : aGift grace)
    (divine : ∀ g, aGift g → ¬ attainableByStudy g)
    (preparation : neglectPossible grace) :
    ((attainableByStudy knowledge ∧ ¬ attainableByStudy grace) ∧ neglectPossible grace) ∧ knowledge ≠ grace := by
  have n := divine _ gift
  exact ⟨⟨⟨learning,n⟩,preparation⟩,fun e => n (e ▸ learning)⟩

/-- I-II.76.2, arg. 3. The objector assigns all guilt exclusively to the act of will and treats the privation solely as its consequence. -/
theorem locating_voluntariness_in_the_antecedent_act_of_will_alone_would_exclude_the_ensuing_failure_to_learn
    {A : Type}
    (choice omission : A)
    (faulty : A → Prop)
    (restriction : ∀ a, faulty a → a = choice)
    (distinct : omission ≠ choice) :
    ¬ faulty omission := fun h => distinct (restriction _ h)

/-- I-II.76.2, ad 3. The reply compares the commanded action in a transgression with a voluntary failure to learn or consider. -/
theorem the_will_that_commands_and_the_omission_voluntarily_left_to_follow_can_both_enter_the_description_of_fault
    {A : Type}
    (choosing omission : A)
    (commanded : A → A → Prop)
    (voluntary breaksDuty faulty : A → Prop)
    (intent : voluntary choosing)
    (order : commanded choosing omission)
    (extension : ∀ a b, voluntary a → commanded a b → voluntary b)
    (omissionRule : ∀ a, voluntary a → breaksDuty a → faulty a)
    (duty : breaksDuty omission)
    (distinct : choosing ≠ omission) :
    (voluntary omission ∧ faulty omission) ∧ ¬ (∀ a, faulty a → a = choosing) := by
  have v := extension _ _ intent order
  have f := omissionRule _ v duty
  exact ⟨⟨v,f⟩,fun all => distinct (all _ f).symm⟩

/-- I-II.76.2, arg. 4. The objector takes endurance of the privation to require endurance of the guilt. -/
theorem ignorance_remaining_after_repentance_would_exclude_its_earlier_culpability_if_every_persisting_state_preserved_its_former_guilt
    {T : Type}
    (before after : T)
    (ignorant guilty : T → Prop)
    (persistence : ignorant before ∧ ignorant after)
    (pardon : ¬ guilty after)
    (identityPremise : ∀ x y, ignorant x → ignorant y → guilty x → guilty y) :
    ¬ guilty before := fun h => pardon (identityPremise _ _ persistence.1 persistence.2 h)

/-- I-II.76.2, ad 4. The continuing privation and the negligence removed by repentance supply different temporal conditions. -/
theorem knowledge_can_still_be_missing_after_repentance_has_removed_the_negligence_for_which_the_ignorance_was_imputed
    {T : Type}
    (before after : T)
    (ignorant negligent culpableIgnorance : T → Prop)
    (sameDeficit : ignorant before ∧ ignorant after)
    (change : negligent before ∧ ¬ negligent after)
    (criterion : ∀ t, culpableIgnorance t ↔ ignorant t ∧ negligent t) :
    (culpableIgnorance before ∧ ¬ culpableIgnorance after) ∧ ¬ (∀ t, ignorant t → culpableIgnorance t) := by
  have n := fun h => change.2 ((criterion after).mp h).2
  exact ⟨⟨(criterion _).mpr ⟨sameDeficit.1,change.1⟩,n⟩,fun all => n (all _ sameDeficit.2)⟩

/-- I-II.76.2, arg. 5. The objection tests the proposed identification by the duration of ignorance between acts. -/
theorem identifying_the_enduring_state_of_ignorance_with_continuous_actual_sin_yields_a_fault_at_every_instant
    {T : Type}
    (lacksKnowledge sinful : T → Prop)
    (persistence : ∀ t, lacksKnowledge t)
    (identification : ∀ t, lacksKnowledge t → sinful t) :
    ∀ t, sinful t := fun t => identification t (persistence t)

/-- I-II.76.2, ad 5. Aquinas applies the temporal condition of affirmative precepts to the failure to learn. -/
theorem the_positive_duty_to_acquire_knowledge_does_not_make_the_uninstructed_person_commit_an_actual_omission_at_every_instant
    {T : Type}
    (rest instruction : T)
    (appropriate obligation ignorant omission : T → Prop)
    (otherTime : ¬ appropriate rest)
    (timeRule : ∀ t, obligation t → appropriate t)
    (ignorance : ignorant rest ∧ ignorant instruction)
    (due : obligation instruction)
    (actual : ∀ t, omission t ↔ obligation t ∧ ignorant t) :
    (¬ (∀ t, obligation t) ∧ (¬ omission rest ∧ omission instruction)) ∧ ¬ (∀ t, ignorant t → omission t) := by
  have limited := Aquinas.CharityAndCorrection.an_affirmative_precept_need_not_bind_at_every_instant appropriate obligation rest otherTime timeRule
  have n := fun h => otherTime (timeRule _ ((actual rest).mp h).1)
  exact ⟨⟨limited,n,(actual _).mpr ⟨due,ignorance.2⟩⟩,fun all => n (all _ ignorance.1)⟩

/-- I-II.76.2, s. c.. The Latin consequence at 1 Corinthians 14:38 concerns disregard of apostolic direction. Lombard’s Pauline gloss contrasts an uninstructed believer’s inability to grasp a theological subtlety. -/
theorem the_warning_to_a_person_refusing_the_apostles_instruction_and_the_child_unable_to_grasp_a_subtlety_have_different_scopes
    {P : Type}
    (disobedient little : P)
    (disregards lacksSubtlety ignorant liable culpable : P → Prop)
    (recipients : disregards disobedient ∧ lacksSubtlety little)
    (warning : ∀ p, disregards p → liable p)
    (censure : ∀ p, liable p → culpable p)
    (incomplete : ∀ p, lacksSubtlety p → ignorant p)
    (innocent : ¬ culpable little) :
    (liable disobedient ∧ culpable disobedient) ∧ (ignorant little ∧ ¬ culpable little) ∧ ¬ (∀ p, ignorant p → culpable p) := by
  have l := warning _ recipients.1
  have i := incomplete _ recipients.2
  exact ⟨⟨l,censure _ l⟩,⟨i,innocent⟩,fun all => innocent (all _ i)⟩

/-- I-II.76.2, co.. Aquinas distinguishes a knowable theorem generally outside one’s duties, knowledge specifically required for an office, and invincible ignorance. -/
theorem the_geometrical_theorem_the_officials_duty_and_the_impossible_inquiry_separate_capacity_obligation_and_culpable_neglect
    {C : Type}
    (office geometry inaccessible : C)
    (able knows owes invincible negligent : C → Prop)
    (official : able office ∧ owes office ∧ ¬ knows office)
    (student : able geometry ∧ ¬ owes geometry)
    (inaccessibleCase : invincible inaccessible)
    (limit : ∀ c, invincible c → ¬ able c)
    (necessary : ∀ c, negligent c → owes c ∧ able c)
    (omission : ∀ c, able c → owes c → ¬ knows c → negligent c) :
    (negligent office ∧ ¬ negligent geometry ∧ ¬ negligent inaccessible) ∧ ¬ (∀ c, able c → negligent c) := by
  have imm := Aquinas.MoralIgnorance.invincible_ignorance_is_not_negligence invincible able owes negligent inaccessible inaccessibleCase limit necessary
  have g := fun h => student.2 (necessary geometry h).1
  exact ⟨⟨omission _ official.1 official.2.1 official.2.2,g,imm⟩,fun all => g (all _ student.1)⟩

end Aquinas.KnowledgeOwedAtTheTimeAndTheWarningToCorinth
