import Scholasticism.Aquinas.TheUniversalGoodAndAnInclinationReceivedWithinTheWill

namespace Aquinas.Prima

/-- ST I. 105.5, arg. 1 Two accounts of sufficiency. -/
theorem the_sufficiency_of_the_first_agent_excludes_the_secondary_agents_work_only_if_every_additional_cause_is_redundant
    (Act : Type)
    (workToday : Act)
    (provided secondActs : Act → Prop)
    (whole : provided workToday)
    (office : secondActs workToday)
    : (provided workToday ∧ secondActs workToday) ∧ ¬ (∀ a, provided a → ¬ secondActs a) := by
  exact ⟨⟨whole,office⟩,fun all => all _ whole office⟩

/-- ST I. 105.5, arg. 2 One motion and its causes. -/
theorem the_number_of_the_act_does_not_itself_determine_the_number_of_distinct_orders_under_which_it_has_a_cause
    (Being Rank Act : Type)
    (maker worker : Being)
    (process : Act)
    (rank : Being → Rank)
    (acts : Being → Act → Prop)
    (joint : acts maker process ∧ acts worker process)
    (different : rank maker ≠ rank worker)
    : maker ≠ worker ∧ (∃ a b, rank a ≠ rank b ∧ acts a process ∧ acts b process) := by
  exact ⟨fun e => different (congrArg rank e),⟨maker,worker,different,joint⟩⟩

/-- ST I. 105.5, arg. 3 Does the first gift exhaust the contribution?. -/
theorem giving_a_form_at_the_beginning_and_maintaining_its_power_during_a_later_operation_are_distinct_relations
    (Stage : Type)
    (origin exercise : Stage)
    (given active conserved : Stage → Prop)
    (first : given origin)
    (later : active exercise)
    (support : ∀ t, active t → conserved t)
    (times : origin ≠ exercise)
    : given origin ∧ (∃ t, t ≠ origin ∧ active t ∧ conserved t) := by
  exact ⟨first,⟨exercise,times.symm,later,support _ later⟩⟩

/-- ST I. 105.5, s. c. Isaiah on works done for us. -/
theorem isaiahs_language_of_works_done_for_the_people_and_the_summas_language_of_work_within_them_need_a_bridge_between_beneficiary_and_agent
    (Person Act : Type)
    (beneficiary performer : Person)
    (workDone : Act)
    (forPerson withinPerson : Act → Person → Prop)
    (benefit : forPerson workDone beneficiary)
    (agency : withinPerson workDone performer)
    (exclusiveAgent : ∀ a, withinPerson workDone a → a = performer)
    (distinct : beneficiary ≠ performer)
    : (forPerson workDone beneficiary ∧ ¬ withinPerson workDone beneficiary) ∧ withinPerson workDone performer ∧ ¬ (∀ e p, forPerson e p → withinPerson e p) := by
  have n := fun h => distinct (exclusiveAgent _ h)
  exact ⟨⟨benefit,n⟩,agency,fun all => n (all _ _ benefit)⟩

/-- ST I. 105.5, co. Can a fire heat?. -/
theorem a_fire_endowed_with_an_effective_heating_power_refutes_the_exclusive_claim_that_created_natures_do_no_work
    (Being : Type)
    (fire : Being)
    (endowed suitable acts idle : Being → Prop)
    (power : endowed fire)
    (material : suitable fire)
    (exercise : ∀ a, endowed a → suitable a → acts a)
    (empty : ∀ a, idle a → ¬ acts a)
    : (acts fire ∧ ¬ idle fire) ∧ ¬ (∀ a, endowed a → ¬ acts a) := by
  have w := exercise _ power material
  exact ⟨⟨w,fun h => empty _ h w⟩,fun h => h _ power w⟩

/-- ST I. 105.5, co. The artisan’s work. -/
theorem the_planned_bed_the_carpenters_application_and_the_instruments_edge_have_distinct_roles_in_one_cut
    (Case : Type)
    (work rest : Case)
    (intended sharp applied cut : Case → Prop)
    (plan : intended work ∧ intended rest)
    (edge : sharp work ∧ sharp rest)
    (activity : applied work ∧ ¬ applied rest)
    (combined : ∀ t, intended t → sharp t → applied t → cut t)
    (indispensable : ∀ t, cut t → applied t)
    : (cut work ∧ ¬ cut rest) ∧ ¬ (∀ t, intended t → sharp t → cut t) := by
  have w := combined _ plan.1 edge.1 activity.1
  have n := fun c => activity.2 (indispensable _ c)
  exact ⟨⟨w,n⟩,fun all => n (all _ plan.2 edge.2)⟩

/-- ST I. 105.5, co. Three respects of first causation. -/
theorem the_end_of_a_created_act_its_dependence_on_the_first_agents_application_and_its_sustained_power_belong_to_one_act
    (Being Act : Type)
    (first worker : Being)
    (deed : Act)
    (performs : Being → Act → Prop)
    (grants : Being → Being → Prop)
    (actsThrough : Being → Being → Act → Prop)
    (seeksGood orderedToFirst : Act → Prop)
    (own : performs worker deed)
    (power : grants first worker)
    (instrument : ∀ a b e, grants a b → performs b e → actsThrough a b e)
    (endRule : seeksGood deed)
    (participation : ∀ e, seeksGood e → orderedToFirst e)
    : (performs worker deed ∧ actsThrough first worker deed) ∧ orderedToFirst deed := by
  have h := operative_secondary_causality_depends_on_a_sustained_power Being Act first worker deed performs grants actsThrough own power instrument
  exact ⟨h,participation _ endRule⟩

/-- ST I. 105.5, co. Job on skin, flesh, bones and sinews. -/
theorem job_can_attribute_the_clothing_of_the_body_to_god_while_the_growth_of_its_parts_has_created_causes
    (Agent Part : Type)
    (god nature : Agent)
    (skin bone : Part)
    (attributed worksThrough : Agent → Part → Prop)
    (growth : worksThrough nature skin ∧ worksThrough nature bone)
    (ultimate : ∀ p, worksThrough nature p → attributed god p)
    : (attributed god skin ∧ attributed god bone) ∧ ¬ (∀ p, attributed god p → ¬ worksThrough nature p) := by
  exact ⟨⟨ultimate _ growth.1,ultimate _ growth.2⟩,fun all => all _ (ultimate _ growth.1) growth.1⟩

/-- ST I. 105.5, ad 1 Why the created action is useful. -/
theorem the_sufficiency_of_the_first_agent_can_include_the_secondary_agents_actual_power_to_work
    (Effect Agent : Type)
    (effect planned : Effect → Prop)
    (given achieves : Agent → Effect → Prop)
    (plan : ∀ x, effect x → planned x)
    (creature : ∃ c x, effect x ∧ given c x)
    (exercise : ∀ c x, given c x → achieves c x)
    : (∃ x c, planned x ∧ given c x ∧ achieves c x) ∧ ¬ (∀ x c, planned x → ¬ achieves c x) := by
  exact the_created_agents_capacity_for_a_particular_work_can_be_planned_in_the_very_order_it_executes Effect Agent effect planned given achieves plan creature exercise

/-- ST I. 105.5, ad 2 The force of the same-order qualification. -/
theorem a_uniqueness_rule_within_one_rank_of_agents_does_not_compete_with_the_attribution_of_one_act_across_two_ranks
    (Being Role Act : Type)
    (first secondary : Being)
    (oneAct : Act)
    (role : Being → Role)
    (causes : Being → Act → Prop)
    (both : causes first oneAct ∧ causes secondary oneAct)
    (separate : first ≠ secondary)
    (uniqueness : ∀ a b e, role a = role b → causes a e → causes b e → a = b)
    : role first ≠ role secondary ∧ (∃ e, causes first e ∧ causes secondary e) := by
  exact ⟨fun same => separate (uniqueness _ _ _ same both.1 both.2),⟨oneAct,both⟩⟩

/-- ST I. 105.5, ad 3 More than the initial institution. -/
theorem the_gift_of_a_form_leaves_further_explanatory_roles_for_conservation_application_and_end
    (Stage : Type)
    (first later : Stage)
    (granted sustained applied finalCause : Stage → Prop)
    (beginning : granted first)
    (ongoing : sustained later ∧ applied later ∧ finalCause later)
    (distinct : first ≠ later)
    : granted first ∧ (∃ t, t ≠ first ∧ sustained t ∧ applied t ∧ finalCause t) := by
  exact ⟨beginning,⟨later,distinct.symm,ongoing⟩⟩

end Aquinas.Prima
