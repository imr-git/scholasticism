import Scholasticism.Aquinas.OneEndTwoKindsOfEffectAndTheNumerousParticulars

namespace Aquinas.Prima

/-- ST I. 103.5, arg. 1 Ecclesiastes on time and chance. -/
theorem a_swift_racers_failure_to_win_and_a_strong_fighters_failure_to_prevail_refute_sufficiency_without_removing_every_order
    (Person : Type)
    (runner fighter : Person)
    (swift wins strong prevails ordered : Person → Prop)
    (race : swift runner ∧ ¬ wins runner)
    (contest : strong fighter ∧ ¬ prevails fighter)
    (scope : ordered runner ∧ ordered fighter)
    : ¬ (∀ p, swift p → wins p) ∧ ¬ (∀ p, strong p → prevails p) ∧ (ordered runner ∧ ordered fighter) := by
  exact ⟨fun h => race.2 (h _ race.1),fun h => contest.2 (h _ contest.1),scope⟩

/-- ST I. 103.5, arg. 2 The object of the apostle’s question. -/
theorem pauls_question_about_the_ox_can_exclude_reception_of_a_rational_precept_without_excluding_the_ox_from_governance
    (Being : Type)
    (ox : Being)
    (creature governed addressed rational : Being → Prop)
    (beast : creature ox)
    (care : ∀ x, creature x → governed x)
    (irrational : ¬ rational ox)
    (instruction : ∀ x, addressed x → rational x)
    : (governed ox ∧ ¬ addressed ox) ∧ ¬ (∀ x, governed x → addressed x) := by
  have h := Lombard.universal_care_can_include_oxen_without_giving_them_the_rational_law ox creature governed addressed rational beast care irrational instruction
  exact ⟨h,fun all => h.2 (all _ h.1)⟩

/-- ST I. 103.5, arg. 3 A rational creature governs itself. -/
theorem mastery_of_ones_act_excludes_being_merely_passive_but_does_not_exclude_dependence_in_the_powers_of_self_government
    (Person : Type)
    (human : Person)
    (directs ownPowers received autonomous : Person → Prop)
    (choice : directs human ∧ ownPowers human)
    (endowment : received human)
    (independence : ∀ p, autonomous p → ¬ received p)
    : (directs human ∧ ¬ autonomous human) ∧ ¬ (∀ p, directs p → autonomous p) := by
  have n := fun h => independence _ h endowment
  exact ⟨⟨choice.1,n⟩,fun all => n (all _ choice.1)⟩

/-- ST I. 103.5, s. c. Augustine’s political conclusion. -/
theorem augustines_examples_of_a_feather_and_a_leaf_broaden_the_range_of_the_premise_before_his_inference_about_earthly_kingdoms
    (Thing : Type)
    (feather leaf kingdom : Thing)
    (created hasOrderedParts governed : Thing → Prop)
    (examples : hasOrderedParts feather ∧ hasOrderedParts leaf)
    (kingdoms : created kingdom)
    (order : ∀ x, hasOrderedParts x → governed x)
    (providence : ∀ p, created p → governed p)
    : (governed feather ∧ governed leaf) ∧ governed kingdom ∧ ¬ (∃ p, created p ∧ ¬ governed p) := by
  exact ⟨⟨order _ examples.1,order _ examples.2⟩,providence _ kingdoms,fun ⟨p,c,n⟩ => n (providence _ c)⟩

/-- ST I. 103.5, co. Two grounds for the scope of governance. -/
theorem universal_production_and_universal_orientation_to_the_good_each_exclude_an_unprovided_creature_under_their_respective_governance_principles
    (Thing : Type)
    (created produced perfected directed governed : Thing → Prop)
    (cause : ∀ x, created x → produced x)
    (completion : ∀ x, produced x → perfected x)
    (tillEnd : ∀ x, perfected x → governed x)
    (endGiven : ∀ x, created x → directed x)
    (reach : ∀ x, directed x → governed x)
    : (∀ x, created x → perfected x ∧ governed x) ∧ ¬ (∃ x, created x ∧ ¬ governed x) := by
  have h := every_created_being_falls_within_the_order_to_the_divine_good Thing created directed governed endGiven reach
  exact ⟨fun x c => ⟨completion _ (cause _ c),tillEnd _ (completion _ (cause _ c))⟩,h⟩

/-- ST I. 103.5, co. Who speaks in Ezekiel’s vision. -/
theorem the_vision_in_ezekiel_reports_the_peoples_denial_of_divine_care_while_the_speaking_judge_counts_their_acts
    (Person Claim : Type)
    (people judge : Person)
    (abandonment verdict : Claim)
    (endorses narrates : Person → Claim → Prop)
    (charge : endorses people abandonment)
    (narration : narrates judge abandonment)
    (reply : endorses judge verdict)
    (opposed : ∀ s, endorses s verdict → ¬ endorses s abandonment)
    : (narrates judge abandonment ∧ ¬ endorses judge abandonment) ∧ people ≠ judge := by
  have n := opposed _ reply
  exact ⟨⟨narration,n⟩,fun e => n (e ▸ charge)⟩

/-- ST I. 103.5, ad 1 The order of quantification under the sun. -/
theorem a_chance_outcome_possible_for_each_kind_of_generable_thing_need_not_make_every_outcome_in_each_kind_chance
    (Kind Event : Type)
    (kind : Kind)
    (usual : Event)
    (occurs chance : Kind → Event → Prop)
    (scope : ∀ k, ∃ e, occurs k e ∧ chance k e)
    (regular : occurs kind usual ∧ ¬ chance kind usual)
    : (∃ e, occurs kind e ∧ chance kind e) ∧ ¬ (∀ k e, occurs k e → chance k e) := by
  exact ⟨scope _,fun all => regular.2 (all _ _ regular.1)⟩

/-- ST I. 103.5, ad 2 Distinguishing the creature governed from the creature addressed. -/
theorem the_ox_can_be_provided_for_through_a_law_addressed_to_its_rational_keeper
    (Being : Type)
    (keeper ox : Being)
    (creature governed addressed rational : Being → Prop)
    (entrusted benefits owes : Being → Being → Prop)
    (beast : creature ox)
    (care : ∀ p, creature p → governed p)
    (animal : ¬ rational ox)
    (precepts : ∀ p, addressed p → rational p)
    (assigned : entrusted keeper ox)
    (service : benefits keeper ox)
    (charge : ∀ p q, entrusted p q → benefits p q → owes p q)
    (addressee : addressed keeper)
    : (governed ox ∧ owes keeper ox) ∧ (addressed keeper ∧ ¬ addressed ox) ∧ keeper ≠ ox := by
  exact Lombard.delegating_the_care_of_the_ox_to_a_rational_keeper_leaves_the_ox_within_divine_providence keeper ox creature governed addressed rational entrusted benefits owes beast care animal precepts assigned service charge addressee

/-- ST I. 103.5, ad 3 The principles of self-government. -/
theorem divine_governance_of_the_powers_of_intellect_and_will_is_compatible_with_an_act_held_to_be_ones_own
    (Power Act : Type)
    (intellect will : Power)
    (deed : Act)
    (directsItself : Act → Prop)
    (uses : Act → Power → Prop)
    (needsDirection : Power → Prop)
    (own : directsItself deed)
    (powers : uses deed intellect ∧ uses deed will)
    (dependence : ∀ p, uses deed p → needsDirection p)
    : (directsItself deed ∧ needsDirection intellect ∧ needsDirection will) ∧ ¬ (∀ p, uses deed p → ¬ needsDirection p) := by
  have d := dependence _ powers.1
  exact ⟨⟨own,d,dependence _ powers.2⟩,fun all => all _ powers.1 d⟩

end Aquinas.Prima
