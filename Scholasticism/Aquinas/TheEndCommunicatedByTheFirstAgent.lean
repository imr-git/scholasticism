import Scholasticism.Aquinas.ActionForAnEnd
import Scholasticism.Aquinas.TheModelInTheMindAndTheMaterialInstance

namespace Aquinas.Prima

/-- ST I. 44.4, arg. 1 An end as something the agent needs. -/
theorem the_first_agent_is_barred_from_acting_for_an_end_only_if_every_end_supplies_a_lack
    (Person Kind : Type)
    (god : Person)
    (aims needs : Person → Kind → Prop)
    (rule : ∀ a e, aims a e → needs a e)
    (sufficient : ∀ e, ¬ needs god e)
    : (∀ e, ¬ aims god e) ∧ ¬ (∃ e, aims god e) := by
  have no := fun e h => sufficient e (rule _ _ h)
  exact ⟨no,fun ⟨e,h⟩ => no e h⟩

/-- ST I. 44.4, arg. 2 A generator and the end of generation. -/
theorem the_numerical_difference_between_a_generator_and_the_products_form_yields_the_objection_only_if_the_proximate_form_exhausts_the_end
    (Kind : Type)
    (god productForm : Kind)
    (finalCause : Kind → Prop)
    (different : god ≠ productForm)
    (endRule : ∀ e, finalCause e → e = productForm)
    (naturalEnd : finalCause productForm)
    : (finalCause productForm ∧ ¬ finalCause god) ∧ ¬ (∀ e, finalCause e) := by
  have no := fun h => different (endRule _ h)
  exact ⟨⟨naturalEnd,no⟩,fun all => no (all _)⟩

/-- ST I. 44.4, arg. 3 An unknowingly pursued end. -/
theorem the_absence_of_conscious_knowledge_excludes_a_universal_end_only_if_every_appetite_knows_its_ultimate_object
    (Person Kind : Type)
    (creature : Person)
    (god : Kind)
    (seeks knows : Person → Kind → Prop)
    (unaware : ¬ knows creature god)
    (principle : ∀ p g, seeks p g → knows p g)
    : ¬ seeks creature god ∧ ¬ (∀ p, seeks p god) := by
  have no := fun h => unaware (principle _ _ h)
  exact ⟨no,fun every => no (every _)⟩

/-- ST I. 44.4, arg. 4 Two causes and an ordering. -/
theorem placing_the_final_cause_before_the_efficient_cause_would_make_god_prior_to_himself_only_if_the_order_were_between_bearers
    (Kind : Type)
    (finalBearer efficientBearer : Kind)
    (prior : Kind → Kind → Prop)
    (single : finalBearer = efficientBearer)
    (strict : ∀ x, ¬ prior x x)
    : ¬ prior finalBearer efficientBearer ∧ (prior finalBearer efficientBearer → finalBearer ≠ efficientBearer) := ⟨fun h => strict _ (single ▸ h),fun h eq => strict _ (eq ▸ h)⟩

/-- ST I. 44.4, s. c. The purpose specified in Proverbs. -/
theorem proverbs_supplies_the_identity_of_the_end_in_aquinass_latin_reading_while_a_purpose_for_each_work_alone_does_not
    (Person Kind : Type)
    (work : Person)
    (god other : Kind)
    (intended : Person → Kind → Prop)
    (distinct : other ≠ god)
    (purpose : intended work other)
    (only : ∀ x, intended work x → x = other)
    : (∃ e, intended work e) ∧ ¬ intended work god := ⟨⟨other,purpose⟩,fun g => distinct (only _ g).symm⟩

/-- ST I. 44.4, co. Why this effect rather than another. -/
theorem determinate_reception_of_a_form_requires_a_directed_agent_in_the_nonaccidental_case
    (Kind Person : Type)
    (matter : Kind)
    (form : Person)
    (acquires : Kind → Person → Prop)
    (moves : Kind → Kind → Person → Prop)
    (directed : Kind → Person → Prop)
    (actualization : ∀ s f, acquires s f → (∃ agent, moves agent s f))
    (determination : ∀ agent s f, moves agent s f → directed agent f)
    (effect : acquires matter form)
    : (∃ agent, moves agent matter form ∧ directed agent form) ∧ ¬ (∀ agent, ¬ directed agent form) := by
  have order := Aquinas.ActionForAnEnd.removing_every_final_determination_excludes_the_induction_of_a_form matter form acquires moves directed actualization determination
  exact ⟨order.1 effect,fun none => order.2 none effect⟩

/-- ST I. 44.4, co. One good viewed from the agent and the recipient. -/
theorem the_first_agent_can_communicate_the_same_good_that_the_recipient_is_being_disposed_to_receive
    (Person Kind : Type)
    (god creature : Person)
    (perfection : Kind)
    (intendsToGive seeksToReceive receivesByAct : Person → Kind → Prop)
    (agent : intendsToGive god perfection)
    (ordering : ∀ e, intendsToGive god e → seeksToReceive creature e)
    (pure : ∀ e, ¬ receivesByAct god e)
    : (intendsToGive god perfection ∧ seeksToReceive creature perfection ∧ ¬ receivesByAct god perfection) ∧ ¬ (∀ p e, intendsToGive p e → receivesByAct p e) := ⟨⟨agent,ordering _ agent,pure _⟩,fun rule => pure _ (rule _ _ agent)⟩

/-- ST I. 44.4, co. The common end through the proper perfection. -/
theorem a_creature_can_reach_a_likeness_of_the_divine_good_through_its_own_proper_perfection
    (Person Kind : Type)
    (divineGood : Kind)
    (creature : Person → Prop)
    (own : Person → Kind)
    (seeks tendsTo : Person → Kind → Prop)
    (likeness : Kind → Kind → Prop)
    (inclination : ∀ p, creature p → seeks p (own p))
    (participation : ∀ p, creature p → likeness (own p) divineGood)
    (descent : ∀ p g e, seeks p g → likeness g e → tendsTo p e)
    : (∀ p, creature p → tendsTo p divineGood) ∧ (∀ p, creature p → (∃ g, seeks p g ∧ likeness g divineGood)) := by
  have each := the_divine_good_as_universal_end Person Kind divineGood creature own seeks likeness inclination participation
  exact ⟨fun p h => (each p h).elim (fun _ good => descent _ _ _ good.1 good.2),each⟩

/-- ST I. 44.4, ad 1 Divine liberality. -/
theorem a_benefactor_can_act_for_the_good_communicated_without_seeking_a_private_return
    (Person Kind : Type)
    (god : Person)
    (good : Kind)
    (communicates seeksReturn : Person → Kind → Prop)
    (forGood liberal : Person → Prop)
    (gift : communicates god good)
    (pure : ∀ x, ¬ seeksReturn god x)
    (purpose : ∀ p e, communicates p e → forGood p)
    (generosity : ∀ p, forGood p → (∀ x, ¬ seeksReturn p x) → liberal p)
    : (forGood god ∧ liberal god) ∧ ¬ (∀ p, forGood p → (∃ e, seeksReturn p e)) := by
  have endGood := purpose _ _ gift
  exact ⟨⟨endGood,generosity _ endGood pure⟩,fun rule => (rule _ endGood).elim (fun e r => pure e r)⟩

/-- ST I. 44.4, ad 2 Why the product does not outrank its generator. -/
theorem the_form_in_the_generated_subject_can_be_the_proximate_end_of_communicating_the_generators_likeness
    (Kind : Type)
    (generator productForm : Kind)
    (communicatesLikeness : Kind → Kind → Prop)
    (independentEnd : Kind → Prop)
    (nobler : Kind → Kind → Prop)
    (communication : communicatesLikeness generator productForm)
    (ranking : independentEnd productForm → nobler productForm generator)
    (limit : ¬ nobler productForm generator)
    : (communicatesLikeness generator productForm ∧ ¬ independentEnd productForm) ∧ ¬ (∀ a f, communicatesLikeness a f → independentEnd f) := by
  have no := fun h => limit (ranking h)
  exact ⟨⟨communication,no⟩,fun law => no (law _ _ communication)⟩

/-- ST I. 44.4, ad 3 Intellectual, sensitive and natural appetite. -/
theorem direction_to_an_unknown_good_applies_to_natural_appetite_without_attributing_knowledge_to_it
    (Person Kind : Type)
    (director naturalSubject : Person)
    (good : Kind)
    (orders : Person → Person → Kind → Prop)
    (aims knows : Person → Kind → Prop)
    (ordered : orders director naturalSubject good)
    (naturalInclination : ∀ a b x, orders a b x → aims b x)
    (unaware : ¬ knows naturalSubject good)
    : (aims naturalSubject good ∧ ¬ knows naturalSubject good) ∧ ¬ (∀ a x, aims a x → knows a x) := by
  have order := Aquinas.ActionForAnEnd.receiving_direction_to_an_end_can_leave_the_directors_end_unknown director naturalSubject good orders aims knows ordered naturalInclination unaware
  exact ⟨⟨order.1,unaware⟩,order.2⟩

/-- ST I. 44.4, ad 4 Priority among accounts of one reality. -/
theorem three_causal_descriptions_and_the_origin_of_matter_are_compatible_with_one_first_principle
    (Kind Person : Type)
    (endRole agentRole exemplarRole : Kind)
    (god matter : Person)
    (bearer : Kind → Person)
    (beforeInReason : Kind → Kind → Prop)
    (prior causes : Person → Person → Prop)
    (roles : bearer endRole = god ∧ bearer agentRole = god ∧ bearer exemplarRole = god)
    (order : beforeInReason endRole agentRole)
    (irreflexive : ∀ x, ¬ prior x x)
    (material : causes god matter)
    : (beforeInReason endRole agentRole ∧ ¬ prior (bearer endRole) (bearer agentRole)) ∧ (bearer exemplarRole = bearer agentRole ∧ causes god matter) := by
  have eq := roles.1.trans roles.2.1.symm
  exact ⟨⟨order,fun h => irreflexive _ (eq ▸ h)⟩,⟨roles.2.2.trans roles.2.1.symm,material⟩⟩

end Aquinas.Prima
