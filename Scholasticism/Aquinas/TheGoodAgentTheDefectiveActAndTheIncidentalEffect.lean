import Scholasticism.Lombard.FirstEvilAndPrivationArguments
import Scholasticism.Aquinas.FaultPenaltyAndTheGoodThatEachOpposes

namespace Aquinas.Prima

/-- ST I. 49.1, arg. 1 How far does the rule about fruit extend. -/
theorem extending_the_good_trees_rule_to_every_good_cause_would_exclude_every_bad_effect_of_such_a_cause
    (Kind : Type)
    (good bad : Kind → Prop)
    (bears causes : Kind → Kind → Prop)
    (gospel : ∀ t f, good t → bears t f → ¬ bad f)
    (extension : ∀ t f, causes t f → bears t f)
    : ¬ (∃ t f, good t ∧ causes t f ∧ bad f) := by
  rintro ⟨t,f,h,c,e⟩
  exact gospel _ _ h (extension _ _ c) e

/-- ST I. 49.1, arg. 2 Applying a rule about opposites. -/
theorem the_exclusion_of_causation_between_opposites_requires_the_good_and_the_loss_to_be_opposed_in_the_same_respect
    (Kind : Type)
    (good evil : Kind → Prop)
    (opposite produces : Kind → Kind → Prop)
    (allocation : ∀ x y, good x → evil y → opposite x y)
    (exclusion : ∀ x y, opposite x y → ¬ produces x y)
    : ∀ x y, produces x y → good x → ¬ evil y := fun _ _ c g e => exclusion _ _ (allocation _ _ g e) c

/-- ST I. 49.1, arg. 3 The regress in the objection about defective causes. -/
theorem if_every_defective_effect_requires_a_prior_evil_in_its_cause_there_cannot_be_a_caused_first_fault
    (Kind : Type)
    (first : Kind)
    (defective evil : Kind → Prop)
    (causes earlier : Kind → Kind → Prop)
    (loss : defective first)
    (origin : ∃ x, causes x first)
    (before : ∀ x, causes x first → earlier x first)
    (initial : ∀ x, earlier x first → ¬ evil x)
    (counts : ∀ x, defective x → evil x)
    : ¬ (∀ x y, causes x y → defective y → defective x) := by
  obtain ⟨x,c⟩ := origin
  exact fun all => initial x (before x c) (counts _ (all _ _ c loss))

/-- ST I. 49.1, arg. 4 The scope of the Dionysian denial. -/
theorem an_unrestricted_denial_of_all_causes_of_evil_would_exclude_even_the_good_subject_from_among_its_causes
    (Kind : Type)
    (loss : Kind)
    (good : Kind → Prop)
    (causes : Kind → Kind → Prop)
    (reading : ¬ (∃ x, causes x loss))
    : ¬ (∃ x, good x ∧ causes x loss) ∧ ¬ (∃ x, ¬ good x ∧ causes x loss) := by
  constructor <;> rintro ⟨x,_,c⟩ <;> exact reading ⟨x,c⟩

/-- ST I. 49.1, s. c. The first bad will and its subsequent fruit. -/
theorem the_good_origin_of_the_first_bad_will_does_not_require_that_its_subsequent_bad_work_come_from_a_good_will
    (Kind : Type)
    (first deed : Kind)
    (causes prior : Kind → Kind → Prop)
    (good evil : Kind → Prop)
    (source : ∃ x, causes x first)
    (priority : ∀ x, causes x first → prior x first)
    (initial : ∀ x, prior x first → ¬ evil x)
    (division : ∀ x, causes x first → good x ∨ evil x)
    (bad : evil first)
    (fruit : causes first deed)
    : (∃ x, good x ∧ causes x first) ∧ (evil first ∧ causes first deed) ∧ first ≠ deed := by
  obtain ⟨⟨x,h,g⟩,_,d⟩ := Lombard.the_first_fault_can_be_an_evil_cause_of_later_faults_without_having_an_evil_cause_itself first deed causes prior good evil source priority initial division bad fruit
  exact ⟨⟨x,g,h⟩,⟨bad,fruit⟩,d⟩

/-- ST I. 49.1, co. A cause for the departure from what is due. -/
theorem the_cause_that_displaces_a_thing_from_its_due_condition_must_have_actuality_and_hence_some_goodness
    (Kind : Type)
    (loss : Kind → Prop)
    (causes : Kind → Kind → Prop)
    (being actual perfect desirable good : Kind → Prop)
    (displacement : ∀ y, loss y → (∃ x, causes x y))
    (efficacy : ∀ x y, causes x y → being x)
    (esse : ∀ x, being x ↔ actual x)
    (act : ∀ x, actual x ↔ perfect x)
    (appetite : ∀ x, perfect x ↔ desirable x)
    (account : ∀ x, desirable x ↔ good x)
    : ∀ y, loss y → (∃ x, causes x y ∧ (being x ∧ good x)) := by
  have convert := convertibility_of_good_and_being Kind being actual perfect desirable good esse act appetite account
  intro y hy
  obtain ⟨x,c⟩ := displacement _ hy
  have ex := efficacy _ _ c
  exact ⟨x,c,ex,(convert x).mp ex⟩

/-- ST I. 49.1, co. The four causal questions give different answers. -/
theorem the_good_capacity_of_the_subject_accounts_for_a_privation_materially_without_a_positive_form_or_end_of_that_privation
    (Person Kind : Type)
    (body : Person)
    (form : Kind)
    (capable present : Person → Kind → Prop)
    (perfection : Kind → Prop)
    (goodCapacity : Person → Prop)
    (orderedToDue formalExplanation finalExplanation : Person → Prop)
    (apt : capable body form)
    (lacks : ¬ present body form)
    (perfectionOfForm : perfection form)
    (order : ∀ p f, capable p f → perfection f → goodCapacity p)
    (misses : ¬ orderedToDue body)
    (formalTest : ∀ p, formalExplanation p → present p form)
    (finalTest : ∀ p, finalExplanation p → orderedToDue p)
    : (goodCapacity body ∧ capable body form) ∧ (¬ formalExplanation body ∧ ¬ finalExplanation body) := by
  have h := the_subject_that_can_receive_light_is_good_as_a_capacity_even_when_it_is_dark Person Kind body form capable present perfection goodCapacity apt lacks perfectionOfForm order
  exact ⟨⟨h.1.1,apt⟩,fun c => lacks (formalTest _ c),fun c => misses (finalTest _ c)⟩

/-- ST I. 49.1, co. A successful action can cause another thing to perish. -/
theorem successful_induction_of_one_form_can_remove_an_incompatible_form_without_any_weakness_in_the_agent
    (Person Kind : Type)
    (recipient : Person)
    (fireForm waterForm : Kind)
    (before after : Person → Kind → Prop)
    (intended : Kind → Prop)
    (fullPower : Prop)
    (earlier : before recipient waterForm)
    (success : after recipient fireForm)
    (exclusion : ∀ p, after p fireForm → ¬ after p waterForm)
    (tendency : intended fireForm ∧ ¬ intended waterForm)
    (strength : fullPower)
    : (before recipient waterForm ∧ ¬ after recipient waterForm) ∧ (fullPower ∧ fireForm ≠ waterForm) := by
  have loss := exclusion _ success
  exact ⟨⟨earlier,loss⟩,strength,fun e => tendency.2 (e ▸ tendency.1)⟩

/-- ST I. 49.1, co. Three places in which heating can fail. -/
theorem failure_of_the_proper_effect_leaves_open_a_defect_in_the_agent_the_instrument_or_the_receiving_matter
    (Kind : Type)
    (action : Kind)
    (missing failedOperation weakPower unfitInstrument unreadyMatter : Kind → Prop)
    (effect : missing action)
    (division : ∀ x, missing x → failedOperation x ∨ unreadyMatter x)
    (principles : ∀ x, failedOperation x → weakPower x ∨ unfitInstrument x)
    : (weakPower action ∨ unfitInstrument action ∨ unreadyMatter action) ∧ ((¬ weakPower action ∧ ¬ unfitInstrument action) → unreadyMatter action) := by
  have cases : weakPower action ∨ unfitInstrument action ∨ unreadyMatter action := by
    rcases division _ effect with h|h
    · rcases principles _ h with w|i
      · exact Or.inl w
      · exact Or.inr (Or.inl i)
    · exact Or.inr (Or.inr h)
  refine ⟨cases,?_⟩
  intro sound
  exact (cases.resolve_left sound.1).resolve_left sound.2

/-- ST I. 49.1, co. Why a more powerful cause can do greater damage. -/
theorem greater_strength_of_fire_can_increase_both_its_proper_effect_and_the_corruption_of_water
    (Kind : Type)
    (mild strong : Kind)
    (power imposition loss : Kind → Nat)
    (strength : power mild < power strong)
    (success : ∀ x y, power x < power y → imposition x < imposition y)
    (displacement : ∀ x y, imposition x < imposition y → loss x < loss y)
    : (imposition mild < imposition strong ∧ loss mild < loss strong) ∧ ¬ (∀ x y, loss x < loss y → power y < power x) := by
  have i := success _ _ strength
  have l := displacement _ _ i
  exact ⟨⟨i,l⟩,fun all => Nat.lt_asymm strength (all _ _ l)⟩

/-- ST I. 49.1, ad 1 Augustine’s two uses of origin. -/
theorem the_moral_fruit_of_a_good_will_and_the_origin_of_a_bad_will_in_a_good_nature_are_compatible
    (Kind : Type)
    (creature will act : Kind)
    (goodNature badWill goodWill badAct : Kind → Prop)
    (originates bears : Kind → Kind → Prop)
    (rational : goodNature creature)
    (movement : originates creature will ∧ badWill will)
    (work : bears will act ∧ badAct act)
    (moral : ∀ w f, goodWill w → bears w f → ¬ badAct f)
    : (¬ goodWill will ∧ (goodNature creature ∧ originates creature will)) ∧ ¬ (∀ c w, goodNature c → originates c w → ¬ badWill w) := ⟨⟨fun h => moral _ _ h work.1 work.2, rational,movement.1⟩,fun h => h _ _ rational movement.1 movement.2⟩

/-- ST I. 49.1, ad 2 Opposition with a change of subject or location. -/
theorem the_external_cold_that_concentrates_internal_heat_is_an_incidental_cause_of_an_opposite_in_a_different_place
    (Kind : Type)
    (outside inside : Kind)
    (cold warm : Kind → Prop)
    (drivesInto concentrates : Kind → Kind → Prop)
    (surrounding : cold outside ∧ ¬ warm outside)
    (retreats : drivesInto outside inside)
    (transfer : ∀ x y, cold x → drivesInto x y → concentrates x y)
    (result : ∀ x y, concentrates x y → warm y)
    : (concentrates outside inside ∧ warm inside) ∧ outside ≠ inside := by
  have c := transfer _ _ surrounding.1 retreats
  have w := result _ _ c
  exact ⟨⟨c,w⟩,fun e => surrounding.2 (e ▸ w)⟩

/-- ST I. 49.1, ad 3 When a voluntary defect becomes culpable. -/
theorem failure_to_consider_a_rule_can_precede_action_without_itself_constituting_the_fault_of_acting_without_the_rule
    (Kind : Type)
    (idle choice : Kind)
    (acts attends culpable : Kind → Prop)
    (occasions : ¬ acts idle ∧ acts choice)
    (missing : ¬ attends idle ∧ ¬ attends choice)
    (responsibility : ∀ t, culpable t ↔ acts t ∧ ¬ attends t)
    : (¬ culpable idle ∧ culpable choice) ∧ (idle ≠ choice ∧ ¬ (∀ t, ¬ attends t → culpable t)) := by
  have no : ¬ culpable idle := fun h => occasions.1 ((responsibility _).mp h).1
  have yes := (responsibility _).mpr ⟨occasions.2,missing.2⟩
  exact ⟨⟨no,yes⟩,fun e => occasions.1 (e ▸ occasions.2),fun all => no (all _ missing.1)⟩

/-- ST I. 49.1, ad 4 The denial of direct causation in Dionysius. -/
theorem an_intended_effect_entailing_a_loss_supplies_an_incidental_explanation_even_when_no_agent_aims_at_that_loss
    (Kind : Type)
    (agent form loss : Kind)
    (induces aims entails : Kind → Kind → Prop)
    (success : induces agent form ∧ aims agent form)
    (sequence : entails form loss)
    (privation : ∀ x, ¬ aims x loss)
    : ((∃ x f, induces x f ∧ (aims x f ∧ entails f loss)) ∧ ¬ (∃ x, aims x loss)) ∧ form ≠ loss := by
  exact ⟨⟨⟨agent,form,success.1,success.2,sequence⟩,fun ⟨x,h⟩ => privation x h⟩,fun e => privation _ (e ▸ success.2)⟩

end Aquinas.Prima
