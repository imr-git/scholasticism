import Scholasticism.Lombard.RibAndImmortalityArguments
import Scholasticism.Aquinas.TheActionOfOneBodyUponAnother

namespace Aquinas.Prima

/-- ST I. 115.2, arg. 1 Does reason name something spiritual in matter?. -/
theorem a_power_can_be_material_in_its_subject_while_its_exemplary_source_is_intelligible
    (Item : Type)
    (power ideal : Item)
    (fromIdeal : Item → Item → Prop)
    (inMatter intelligible : Item → Prop)
    (received : inMatter power ∧ ¬ intelligible power)
    (exemplar : intelligible ideal ∧ fromIdeal power ideal)
    : (fromIdeal power ideal ∧ inMatter power ∧ power ≠ ideal) ∧ ¬ (∀ x y, fromIdeal x y → intelligible y → intelligible x) := by
  exact ⟨⟨exemplar.2,received.1,fun e => received.2 (e ▸ exemplar.1)⟩,fun rule => received.2 (rule _ _ exemplar.2 exemplar.1)⟩

/-- ST I. 115.2, arg. 2 What is moved to the site?. -/
theorem the_thing_conveyed_to_a_place_can_be_a_body_even_when_its_efficacy_is_ascribed_to_a_power
    (Item : Type)
    (carrier power : Item)
    (contains : Item → Item → Prop)
    (transported active : Item → Prop)
    (motion : transported carrier ∧ ¬ transported power)
    (ground : contains carrier power ∧ active power)
    : (contains carrier power ∧ transported carrier ∧ active power ∧ carrier ≠ power) ∧ ¬ (∀ x y, contains x y → transported x → transported y) := by
  exact ⟨⟨ground.1,motion.1,ground.2,fun e => motion.2 (e ▸ motion.1)⟩,fun all => motion.2 (all _ _ ground.1 motion.1)⟩

/-- ST I. 115.2, arg. 3 The disputed subject of the power. -/
theorem the_passivity_of_prime_matter_does_not_rule_out_an_active_principle_in_a_formed_material_subject
    (Item : Type)
    (matter composite : Item)
    (material active : Item → Prop)
    (pure : ¬ active matter)
    (form : material composite ∧ active composite)
    : (material composite ∧ composite ≠ matter) ∧ ¬ (∀ x, material x → ¬ active x) := by
  exact ⟨⟨form.1,fun e => pure (e ▸ form.2)⟩,fun all => all _ form.1 form.2⟩

/-- ST I. 115.2, arg. 4 The objection from miracles. -/
theorem an_extraordinary_effect_with_a_causal_explanation_beyond_the_seminal_course_distinguishes_the_extensions_of_the_two_names
    (Effect : Type)
    (ordinary sign : Effect)
    (seminal causal : Effect → Prop)
    (generation : seminal ordinary)
    (inclusion : ∀ e, seminal e → causal e)
    (extraordinary : causal sign ∧ ¬ seminal sign)
    : (causal ordinary ∧ causal sign ∧ ordinary ≠ sign) ∧ ¬ (∀ e, causal e → seminal e) := by
  exact ⟨⟨inclusion _ generation,extraordinary.1,fun e => extraordinary.2 (e ▸ generation)⟩,fun all => extraordinary.2 (all _ extraordinary.1)⟩

/-- ST I. 115.2, s. c. What the visible seed presupposes. -/
theorem augustines_distinction_between_visible_seed_and_the_more_hidden_principle_excludes_identifying_the_two_by_visibility
    (Item : Type)
    (visibleSeed hiddenSource : Item)
    (apparent generative : Item → Prop)
    (arisesFrom : Item → Item → Prop)
    (observed : apparent visibleSeed ∧ generative visibleSeed)
    (ground : generative hiddenSource ∧ ¬ apparent hiddenSource)
    (origin : arisesFrom visibleSeed hiddenSource)
    : (arisesFrom visibleSeed hiddenSource ∧ visibleSeed ≠ hiddenSource) ∧ ¬ (∀ x, generative x → apparent x) := by
  exact ⟨⟨origin,fun e => ground.2 (e ▸ observed.1)⟩,fun all => ground.2 (all _ ground.1)⟩

/-- ST I. 115.2, co. How the name is extended. -/
theorem borrowing_the_name_of_seed_from_living_generation_extends_the_name_to_a_common_relevant_power
    (Item : Type)
    (germ element : Item)
    (intrinsic livingGerm seminal : Item → Prop)
    (living : livingGerm germ ∧ intrinsic germ)
    (elementPower : intrinsic element ∧ ¬ livingGerm element)
    (extensionOfName : ∀ x, intrinsic x → seminal x)
    : (seminal germ ∧ seminal element ∧ germ ≠ element) ∧ ¬ (∀ x, seminal x → livingGerm x) := by
  have e := extensionOfName _ elementPower.1
  exact ⟨⟨extensionOfName _ living.2,e,fun eq => elementPower.2 (eq ▸ living.1)⟩,fun rule => elementPower.2 (rule _ e)⟩

/-- ST I. 115.2, co. The four orders of the same account. -/
theorem the_seed_produced_by_a_plant_can_depend_on_primordial_powers_and_still_supply_the_immediate_source_for_a_later_offspring
    (Item : Type)
    (elements plant seed offspring : Item)
    (fromPower depends : Item → Item → Prop)
    (parent : fromPower plant elements)
    (emission : fromPower seed plant)
    (next : fromPower offspring seed)
    (origin : ∀ x y, fromPower x y → depends x y)
    (trans : ∀ x y z, depends x y → depends y z → depends x z)
    : (depends seed elements ∧ depends offspring seed ∧ depends offspring elements) ∧ depends seed plant := by
  have first := a_particular_seed_is_downstream_from_the_universal_created_powers Item elements plant seed fromPower depends parent emission origin trans
  have second := origin _ _ next
  exact ⟨⟨first,second,trans _ _ _ second first⟩,origin _ _ emission⟩

/-- ST I. 115.2, ad 1 Denomination from the exemplar. -/
theorem derivation_from_an_ideal_can_explain_the_name_reason_without_imputing_an_act_of_reasoning_to_a_material_power
    (Item : Type)
    (power idea : Item)
    (derives : Item → Item → Prop)
    (ideal calledReason thinks : Item → Prop)
    (source : derives power idea ∧ ideal idea)
    (name : ∀ x y, derives x y → ideal y → calledReason x)
    (material : ¬ thinks power)
    : (calledReason power ∧ ¬ thinks power) ∧ ¬ (∀ x, calledReason x → thinks x) := by
  have r := name _ _ source.1 source.2
  exact ⟨⟨r,material⟩,fun all => material (all _ r)⟩

/-- ST I. 115.2, ad 2 Application through the bearer. -/
theorem applying_a_bodily_part_that_bears_an_active_power_can_be_counted_as_applying_the_power_at_the_place_of_operation
    (Agent Item : Type)
    (gardener : Agent)
    (seed : Item)
    (brings createsPower applies : Agent → Item → Prop)
    (capable : Item → Prop)
    (sowing : brings gardener seed)
    (fecundity : capable seed)
    (application : ∀ a x, brings a x → capable x → applies a x)
    (natural : ¬ createsPower gardener seed)
    : (applies gardener seed ∧ ¬ createsPower gardener seed) ∧ ¬ (∀ a x, applies a x → createsPower a x) := by
  have s := application _ _ sowing fecundity
  exact ⟨⟨s,natural⟩,fun all => natural (all _ _ s)⟩

/-- ST I. 115.2, ad 3 The historical biological premise. -/
theorem using_seed_for_both_contributions_to_generation_defeats_the_premise_that_everything_called_seed_must_be_the_active_contribution
    (Contribution : Type)
    (first second : Contribution)
    (calledSeed active passive : Contribution → Prop)
    (activeCase : calledSeed first ∧ active first)
    (passiveCase : calledSeed second ∧ passive second ∧ ¬ active second)
    : (active first ∧ passive second ∧ first ≠ second) ∧ ¬ (∀ x, calledSeed x → active x) := by
  exact ⟨⟨activeCase.2,passiveCase.2.1,fun eq => passiveCase.2.2 (eq ▸ activeCase.2)⟩,fun law => passiveCase.2.2 (law _ passiveCase.1)⟩

/-- ST I. 115.2, ad 4 The seed, the ideal and the extraordinary effect. -/
theorem a_miracle_can_exceed_natural_seminal_powers_while_remaining_within_the_divine_order_and_the_creatures_capacity_to_receive
    (Effect : Type)
    (unusual ordinary : Effect)
    (ordered receptive seminal natural : Effect → Prop)
    (decree : ordered unusual)
    (capacity : receptive unusual)
    (beyond : ¬ seminal unusual)
    (course : ∀ e, natural e → seminal e)
    (exampleCase : natural ordinary)
    : (ordered unusual ∧ receptive unusual ∧ ¬ natural unusual) ∧ (seminal ordinary ∧ unusual ≠ ordinary) ∧ ¬ (∀ e, ordered e → seminal e) := by
  have h := Lombard.a_divinely_ordered_effect_can_exceed_the_course_fixed_in_created_causes unusual ordered receptive seminal natural decree capacity beyond course
  exact ⟨⟨h.1.1,h.1.2,h.2⟩,⟨course _ exampleCase,fun e => h.2 (e ▸ exampleCase)⟩,fun all => beyond (all _ decree)⟩

end Aquinas.Prima
