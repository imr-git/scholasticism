import Scholasticism.Aquinas.TheReachOfAGuardiansOfficeAndTheRankOfItsHolder

namespace Aquinas.Prima

/-- ST I. 113.4, arg. 1 The range of an unrestricted claim. -/
theorem christs_humanity_and_superiority_to_all_angels_test_the_claim_that_every_human_has_a_superior_angel
    (Person : Type)
    (christ : Person)
    (human angel : Person → Prop)
    (guards above : Person → Person → Prop)
    (incarnation : human christ)
    (greater : ∀ a, angel a → ¬ above a christ)
    (authority : ∀ a p, guards a p → above a p)
    : ¬ (∃ a, angel a ∧ guards a christ) ∧ ¬ (∀ p, human p → (∃ a, angel a ∧ guards a p)) := by
  have none : ¬ ∃ a, angel a ∧ guards a christ := by
    rintro ⟨a,ang,g⟩
    exact greater a ang (authority a christ g)
  exact ⟨none,fun all => none (all _ incarnation)⟩

/-- ST I. 113.4, arg. 2 The suppressed premise about danger. -/
theorem the_inference_from_adams_original_order_to_absence_of_danger_needs_every_threat_to_arise_within_him
    (Threat : Type)
    (serpent : Threat)
    (inward threatens : Threat → Prop)
    (order : ∀ e, inward e → ¬ threatens e)
    (assault : threatens serpent)
    : (∃ e, threatens e ∧ ¬ inward e) ∧ ¬ (∀ e, threatens e → inward e) := by
  have outside := fun h => order _ h assault
  exact ⟨⟨serpent,assault,outside⟩,fun rule => outside (rule _ assault)⟩

/-- ST I. 113.4, arg. 3 Three different proposed guarantees. -/
theorem failure_of_salvation_right_intention_or_immunity_from_temptation_refutes_only_the_corresponding_guarantees
    (Person : Type)
    (lost unbeliever adversary : Person)
    (outwardGood saved rightIntention freeOfSatan : Person → Prop)
    (loss : ¬ saved lost)
    (deed : outwardGood unbeliever ∧ ¬ rightIntention unbeliever)
    (coming : ¬ freeOfSatan adversary)
    : ¬ (∀ p, saved p) ∧ ¬ (∀ p, outwardGood p → rightIntention p) ∧ ¬ (∀ p, freeOfSatan p) := by
  exact ⟨fun rule => loss (rule _),fun rule => deed.2 (rule _ deed.1),fun rule => coming (rule _)⟩

/-- ST I. 113.4, s. c. Which souls are within the testimony?. -/
theorem a_commission_to_each_soul_reaches_a_nonbeliever_as_soon_as_the_nonbeliever_is_included_among_those_souls
    (Person Agent : Type)
    (unbeliever : Person)
    (humanSoul believes : Person → Prop)
    (charged : Agent → Person → Prop)
    (human : humanSoul unbeliever)
    (unbelief : ¬ believes unbeliever)
    (jerome : ∀ p, humanSoul p → (∃ a, charged a p))
    : (∃ a, charged a unbeliever) ∧ ¬ (∀ a p, charged a p → believes p) := by
  obtain ⟨a,h⟩ := jerome _ human
  exact ⟨⟨a,h⟩,fun restriction => unbelief (restriction _ _ h)⟩

/-- ST I. 113.4, co. The guide and the fellow ruler. -/
theorem the_office_that_accompanies_a_journey_ceases_at_arrival_while_the_relation_to_a_fellow_ruler_can_begin_there
    (State : Type)
    (pilgrim blessed lost : State)
    (danger onWay guarded fellowRuler punished : State → Prop)
    (journey : onWay pilgrim)
    (risks : ∀ x, onWay x → danger x)
    (protection : ∀ x, onWay x → danger x → guarded x)
    (ends : ¬ onWay blessed ∧ ¬ onWay lost)
    (office : ∀ x, guarded x → onWay x)
    (after : fellowRuler blessed ∧ punished lost)
    : guarded pilgrim ∧ (fellowRuler blessed ∧ ¬ guarded blessed) ∧ (punished lost ∧ ¬ guarded lost) := by
  have h := the_guardians_office_is_ordered_to_the_wayfarers_journey State pilgrim blessed danger onWay guarded journey risks protection ends.1 office
  exact ⟨h.1,⟨after.1,h.2⟩,after.2,fun g => ends.2 (office _ g)⟩

/-- ST I. 113.4, ad 1 Christ as wayfarer and comprehensor. -/
theorem the_ministers_who_serve_christ_in_his_passible_condition_need_not_be_superior_to_him_as_guardians
    (Person : Type)
    (christ envoy : Person)
    (sees passible ledByWord : Person → Prop)
    (serves superiorGuard : Person → Person → Prop)
    (twoRespects : sees christ ∧ passible christ)
    (direction : ledByWord christ)
    (immediate : ∀ p, ledByWord p → (∀ a, ¬ superiorGuard a p))
    (gospel : serves envoy christ)
    : (sees christ ∧ passible christ ∧ serves envoy christ) ∧ ¬ (∃ a, superiorGuard a christ) ∧ ¬ (∀ a p, serves a p → superiorGuard a p) := by
  have n := immediate _ direction
  exact ⟨⟨twoRespects.1,twoRespects.2,gospel⟩,fun ⟨a,h⟩ => n a h,fun rule => n _ (rule _ _ gospel)⟩

/-- ST I. 113.4, ad 2 The serpent and the first human. -/
theorem protection_against_an_external_ambush_has_an_object_even_when_inward_disorder_is_absent
    (Person : Type)
    (adam : Person)
    (internallyOrdered internalThreat ambushed needsGuard : Person → Prop)
    (justice : internallyOrdered adam)
    (integrity : ∀ p, internallyOrdered p → ¬ internalThreat p)
    (serpent : ambushed adam)
    (defense : ∀ p, ambushed p → needsGuard p)
    : (¬ internalThreat adam ∧ needsGuard adam) ∧ ¬ (∀ p, needsGuard p → internalThreat p) := by
  have i := integrity _ justice
  have g := defense _ serpent
  exact ⟨⟨i,g⟩,fun rule => i (rule _ g)⟩

/-- ST I. 113.4, ad 3 A limit on the harm actually done. -/
theorem preventing_one_of_the_harms_an_agent_intends_is_an_effect_of_guardianship_even_if_another_harm_occurs
    (Act : Type)
    (blocked done : Act)
    (intended occurs restrained : Act → Prop)
    (one : intended blocked ∧ restrained blocked)
    (restraint : ∀ e, restrained e → ¬ occurs e)
    (other : intended done ∧ occurs done)
    : (∃ e, intended e ∧ ¬ occurs e) ∧ (∃ e, intended e ∧ occurs e) ∧ blocked ≠ done := by
  have n := restraint _ one.2
  exact ⟨⟨blocked,one.1,n⟩,⟨done,other⟩,fun eq => n (eq ▸ other.2)⟩

end Aquinas.Prima
