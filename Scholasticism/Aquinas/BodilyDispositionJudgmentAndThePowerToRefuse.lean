import Scholasticism.Aquinas.TheSunAsCauseAndTheConfigurationAsSign

namespace Aquinas.Prima

/-- ST I. 115.4, arg. 1 An instrument of a higher agent. -/
theorem a_power_exercised_by_a_principal_agent_need_not_be_exercised_through_every_instrument_of_that_agent
    (Work : Type)
    (motion illumination : Work)
    (doneByMover viaBody : Work → Prop)
    (actions : doneByMover motion ∧ doneByMover illumination)
    (routes : viaBody motion ∧ ¬ viaBody illumination)
    : (doneByMover illumination ∧ ¬ viaBody illumination ∧ illumination ≠ motion) ∧ ¬ (∀ w, doneByMover w → viaBody w) := by
  exact ⟨⟨actions.2,routes.2,fun e => routes.2 (e ▸ routes.1)⟩,fun all => routes.2 (all _ actions.2)⟩

/-- ST I. 115.4, arg. 2 The argument from variety. -/
theorem a_uniform_principle_of_diverse_acts_need_not_be_a_bodys_uniform_motion
    (Principle : Type)
    (orbit intellect : Principle)
    (uniform governsChoices : Principle → Prop)
    (uniformity : uniform orbit ∧ uniform intellect)
    (difference : governsChoices intellect ∧ ¬ governsChoices orbit)
    : (∃ x, uniform x ∧ governsChoices x) ∧ intellect ≠ orbit ∧ ¬ (∀ x, uniform x → governsChoices x) := by
  exact ⟨⟨intellect,uniformity.2,difference.1⟩,fun e => difference.2 (e ▸ difference.1),fun all => difference.2 (all _ uniformity.1)⟩

/-- ST I. 115.4, arg. 3 From predictions to causes. -/
theorem some_successful_predictions_of_public_events_cannot_by_themselves_demonstrate_the_direct_determination_of_every_choice
    (Event : Type)
    (war : Event)
    (predicted occurred directNecessity : Event → Prop)
    (report : predicted war ∧ occurred war)
    (freeCause : ¬ directNecessity war)
    : (predicted war ∧ occurred war ∧ ¬ directNecessity war) ∧ ¬ (∀ e, predicted e → occurred e → directNecessity e) := by
  exact ⟨⟨report.1,report.2,freeCause⟩,fun all => freeCause (all _ report.1 report.2)⟩

/-- ST I. 115.4, s. c. The Damascene’s argument from responsibility. -/
theorem the_point_of_deliberation_and_the_attribution_of_praise_supply_johns_objection_to_an_all_necessitating_celestial_rule
    (Act : Type)
    (choice : Act)
    (responsible deliberated necessitated : Act → Prop)
    (human : responsible choice ∧ deliberated choice)
    (exclusion : ∀ x, necessitated x → ¬ responsible x)
    : (deliberated choice ∧ ¬ necessitated choice) ∧ ¬ (∀ x, necessitated x) := by
  have n := fun h => exclusion _ h human.1
  exact ⟨⟨human.2,n⟩,fun all => n (all _)⟩

/-- ST I. 115.4, co. A disturbed image and a resisted passion. -/
theorem an_obstructed_organ_can_hinder_judgment_while_an_actually_stirred_passion_leaves_the_choice_open
    (Episode : Type)
    (impairment choice : Episode)
    (imageryUnavailable judgmentWorks stirred resists follows : Episode → Prop)
    (damage : imageryUnavailable impairment)
    (prerequisite : ∀ e, imageryUnavailable e → ¬ judgmentWorks e)
    (influence : stirred choice)
    (refusal : resists choice)
    (freedom : ∀ e, resists e → ¬ follows e)
    : (imageryUnavailable impairment ∧ ¬ judgmentWorks impairment) ∧ (stirred choice ∧ ¬ follows choice) ∧ ¬ (∀ e, stirred e → follows e) := by
  have r := a_stirred_passion_can_be_resisted_by_the_human_will Episode choice stirred resists follows influence refusal freedom
  exact ⟨⟨damage,prerequisite _ damage⟩,r,fun h => r.2 (h _ r.1)⟩

/-- ST I. 115.4, ad 1 Illumination and consent. -/
theorem the_spiritual_movers_direct_illumination_and_its_bodily_instrument_do_not_force_the_will_to_accept_what_is_proposed
    (Episode : Type)
    (offered : Episode)
    (illuminated understands assents : Episode → Prop)
    (teaching : illuminated offered)
    (receives : ∀ e, illuminated e → understands e)
    (withheld : ¬ assents offered)
    : (understands offered ∧ ¬ assents offered) ∧ ¬ (∀ e, illuminated e → assents e) := by
  exact ⟨⟨receives _ teaching,withheld⟩,fun all => withheld (all _ teaching)⟩

/-- ST I. 115.4, ad 2 Two orders of causes. -/
theorem two_varieties_of_effect_can_be_referred_to_their_own_uniform_principles_without_reducing_all_of_them_to_celestial_motion
    (Event Principle : Type)
    (motion choice : Event)
    (sky divine : Principle)
    (under : Event → Principle → Prop)
    (bodily : under motion sky)
    (intellectual : under choice divine ∧ ¬ under choice sky)
    : (under motion sky ∧ under choice divine ∧ divine ≠ sky) ∧ ¬ (∀ e, under e divine → under e sky) := by
  exact ⟨⟨bodily,intellectual.1,fun e => intellectual.2 (e ▸ intellectual.1)⟩,fun law => intellectual.2 (law _ intellectual.1)⟩

/-- ST I. 115.4, ad 3 The qualification attached to a prediction about many people. -/
theorem a_majority_that_follows_a_shared_inclination_leaves_room_for_a_particular_person_who_resists_it
    (Person : Type)
    (wise : Person)
    (inclined assents resists : Person → Prop)
    (compliantCount resistingCount : Nat)
    (majority : resistingCount < compliantCount)
    (common : inclined wise)
    (judgment : resists wise)
    (liberty : ∀ x, resists x → ¬ assents x)
    : (resistingCount < compliantCount ∧ inclined wise ∧ ¬ assents wise) ∧ ¬ (∀ x, inclined x → assents x) := by
  have r := bodily_influence_on_passion_cannot_determine_every_choice Person wise inclined assents resists common judgment liberty
  exact ⟨⟨majority,common,liberty _ judgment⟩,r⟩

end Aquinas.Prima
