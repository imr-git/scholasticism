import Scholasticism.Aquinas.PrudentCommandAndTheOrderToAnEnd

namespace Aquinas.Prima

/-- ST I. 22.2, arg. 1 Chance relative to a cause. -/
theorem chance_would_be_excluded_if_an_event_provided_for_in_any_respect_could_not_be_accidental_in_any_respect
    (Kind : Type)
    (meeting : Kind)
    (fortuitous provided : Kind → Prop)
    (chance : fortuitous meeting)
    (exclusion : ∀ e, provided e → ¬ fortuitous e)
    : ¬ (∀ e, provided e) := fun h => exclusion _ (h _) chance

/-- ST I. 22.2, arg. 2 The disjunction from an observed evil. -/
theorem an_unprevented_harm_requires_a_limit_of_power_or_of_care_only_if_everywise_provider_prevents_every_harm_in_its_charge
    (Kind : Type)
    (evilEvent : Kind)
    (prevented preventable caredFor : Kind → Prop)
    (actual : ¬ prevented evilEvent)
    (localRule : ∀ e, caredFor e → preventable e → prevented e)
    : ¬ preventable evilEvent ∨ ¬ caredFor evilEvent := by
  by_cases p : preventable evilEvent
  · exact Or.inr (fun c => actual (localRule _ c p))
  · exact Or.inl p

/-- ST I. 22.2, arg. 3 A necessary occurrence. -/
theorem a_necessary_event_would_be_outside_providence_if_all_provision_had_the_object_of_human_deliberation
    (Kind : Type)
    (event : Kind)
    (necessary deliberable provided : Kind → Prop)
    (nature : necessary event)
    (scope : ∀ e, necessary e → ¬ deliberable e)
    (extension : ∀ e, provided e → deliberable e)
    : ¬ provided event := fun h => scope _ nature (extension _ h)

/-- ST I. 22.2, arg. 4 Sirach and the psalm on being left to oneself. -/
theorem the_expressions_left_to_ones_own_counsel_and_given_over_to_desire_exclude_providence_only_under_a_common_reading_of_leaving
    (Kind : Type)
    (chooser wrongdoer : Kind)
    (selfCounsel permittedFault leftUnruled : Kind → Prop)
    (sirach : selfCounsel chooser)
    (psalm : permittedFault wrongdoer)
    (first : ∀ p, selfCounsel p → leftUnruled p)
    (second : ∀ p, permittedFault p → leftUnruled p)
    : leftUnruled chooser ∧ leftUnruled wrongdoer := ⟨first _ sirach,second _ psalm⟩

/-- ST I. 22.2, arg. 5 Paul’s use of the law about an ox. -/
theorem the_argument_from_the_oxen_excludes_irrational_creatures_only_with_a_generalization_of_the_negative
    (Kind : Type)
    (ox : Kind)
    (animal governed : Kind → Prop)
    (caseData : animal ox)
    (strictReading : ¬ governed ox)
    (similar : ∀ x, animal x → (governed x → governed ox))
    : (∀ x, animal x → ¬ governed x) ∧ ¬ (∀ x, governed x) := ⟨fun x h v => strictReading (similar _ h v),fun h => strictReading (h _)⟩

/-- ST I. 22.2, s. c. Wisdom reaching from end to end. -/
theorem wisdoms_reach_to_both_extremes_combines_with_its_ordering_of_all_to_include_the_least
    (Kind : Type)
    (least : Kind)
    (existsAsCreature ordered governed : Kind → Prop)
    (caseData : existsAsCreature least)
    (wisdom : ∀ x, existsAsCreature x → ordered x)
    (meaning : ∀ x, ordered x → governed x)
    : ordered least ∧ governed least := ⟨wisdom _ caseData,meaning _ (wisdom _ caseData)⟩

/-- ST I. 22.2, co. The scope of first causality. -/
theorem the_causality_of_both_species_and_individuals_extends_providence_to_this_perishable_creature
    (Kind : Type)
    (thisAnimal : Kind)
    (singular creature caused ordered : Kind → Prop)
    (individual : singular thisAnimal)
    (nature : ∀ x, singular x → creature x)
    (causation : ∀ x, creature x → caused x)
    (endRule : ∀ x, caused x → ordered x)
    : ordered thisAnimal ∧ ¬ (∀ x, singular x → ¬ ordered x) := by
  have h := singulars_fall_under_providence Kind singular creature caused ordered nature causation endRule thisAnimal individual
  exact ⟨h,fun deny => deny _ individual h⟩

/-- ST I. 22.2, co. Maimonides and the particular encounter. -/
theorem a_species_level_rule_and_exceptional_provision_for_humans_leave_open_which_individual_animal_encounters_are_provided
    (Kind : Type)
    (traveler spider : Kind)
    (individual animal intellectuallyShares particularCare : Kind → Prop)
    (persons : individual traveler ∧ intellectuallyShares traveler)
    (animals : individual spider ∧ animal spider ∧ ¬ intellectuallyShares spider)
    (restriction : ∀ x, individual x → (particularCare x ↔ intellectuallyShares x))
    : particularCare traveler ∧ ¬ particularCare spider ∧ ¬ (∀ x, individual x → particularCare x) := by
  have excluded : ¬ particularCare spider := fun h => animals.2.2 ((restriction _ animals.1).1 h)
  exact ⟨(restriction _ persons.1).2 persons.2,excluded,fun all => excluded (all _ animals.1)⟩

/-- ST I. 22.2, co. The second proof from knowledge through art. -/
theorem a_product_known_singularly_falls_within_the_makers_art_when_the_knowledge_is_productive
    (Kind : Type)
    (individual : Kind)
    (known inCreativeArt ordered : Kind → Prop)
    (knowledge : known individual)
    (divineArt : ∀ x, known x → inCreativeArt x)
    (measure : ∀ x, inCreativeArt x → ordered x)
    : inCreativeArt individual ∧ ordered individual := ⟨divineArt _ knowledge,measure _ (divineArt _ knowledge)⟩

/-- ST I. 22.2, ad 1 Water interrupting combustion. -/
theorem a_particular_cause_can_be_impeded_by_another_inside_the_range_of_the_universal_cause
    (Person Kind : Type)
    (interruption : Person)
    (occurs localAim universalOrder : Person → Prop)
    (finite included : Kind → Prop)
    (produces : Kind → Person → Prop)
    (caseData : occurs interruption ∧ ¬ localAim interruption)
    (source : ∀ x, occurs x → (∃ c, finite c ∧ produces c x))
    (scope : ∀ c, finite c → included c)
    (reach : ∀ c x, included c → produces c x → universalOrder x)
    : ¬ localAim interruption ∧ universalOrder interruption := ⟨caseData.2,an_interfering_natural_cause_remains_within_a_universal_cause_that_includes_every_particular_cause Person Kind interruption occurs universalOrder finite included produces source scope reach caseData.1⟩

/-- ST I. 22.2, ad 1 The master’s two commissions. -/
theorem the_two_servants_can_meet_at_one_destination_without_either_foreseeing_the_meeting
    (Person Kind : Type)
    (first second : Person)
    (meetingPlace : Kind)
    (destination : Person → Kind)
    (expectsMeeting : Person → Prop)
    (orders : destination first = meetingPlace ∧ destination second = meetingPlace)
    (independence : ¬ expectsMeeting first ∧ ¬ expectsMeeting second)
    : destination first = destination second ∧ ¬ expectsMeeting first ∧ ¬ expectsMeeting second := ⟨orders.1.trans orders.2.symm,independence⟩

/-- ST I. 22.2, ad 2 The lion’s food and the martyr’s endurance. -/
theorem permitting_the_occasion_of_a_good_need_not_make_the_fault_itself_a_good_to_be_chosen
    (Person Kind : Type)
    (persecution : Person)
    (patience : Kind)
    (occasions : Person → Kind → Prop)
    (goodFruit : Kind → Prop)
    (goodInItself : Person → Prop)
    (occasion : occasions persecution patience)
    (fruit : goodFruit patience)
    (fault : ¬ goodInItself persecution)
    : ¬ (∀ a, (∃ f, occasions a f ∧ goodFruit f) → goodInItself a) := by
  have h := the_patience_of_martyrs_can_be_a_good_fruit_of_persecution_without_conferring_goodness_on_the_persecution Person Kind persecution patience occasions goodFruit goodInItself occasion fruit fault
  exact fun all => h.2 (all _ h.1)

/-- ST I. 22.2, ad 3 The human artisan and the author of nature. -/
theorem people_may_use_a_necessary_natural_order_that_the_creator_itself_establishes
    (Kind : Type)
    (law : Kind)
    (usedByArt institutedByHuman institutedByCreator underProvidence : Kind → Prop)
    (nature : usedByArt law ∧ ¬ institutedByHuman law)
    (authorship : institutedByCreator law)
    (scope : ∀ a, institutedByCreator a → underProvidence a)
    : underProvidence law ∧ ¬ (∀ a, underProvidence a → institutedByHuman a) := by
  have p := scope _ authorship
  exact ⟨p,fun all => nature.2 (all _ p)⟩

/-- ST I. 22.2, ad 4 Freedom within the order of a first cause. -/
theorem the_created_power_of_self_direction_can_be_causally_dependent_in_its_very_exercise
    (Kind : Type)
    (chooser wrongdoer : Kind)
    (deliberates dependsOnFirst sustained sparedFromFault : Kind → Prop)
    (choice : deliberates chooser)
    (dependence : ∀ p, deliberates p → dependsOnFirst p)
    (permission : ¬ sparedFromFault wrongdoer)
    (conservation : sustained wrongdoer)
    : (deliberates chooser ∧ dependsOnFirst chooser) ∧ ¬ (∀ p, ¬ sparedFromFault p → ¬ sustained p) := ⟨⟨choice,dependence _ choice⟩,fun r => r _ permission conservation⟩

/-- ST I. 22.2, ad 5 The limited denial of care for oxen. -/
theorem the_governance_of_an_individual_ox_does_not_imply_imputability_to_blame_or_reward
    (Kind : Type)
    (ox : Kind)
    (governed free imputable : Kind → Prop)
    (provision : governed ox)
    (animal : ¬ free ox)
    (condition : ∀ x, imputable x → free x)
    : governed ox ∧ ¬ imputable ox ∧ ¬ (∀ x, governed x → imputable x) := by
  have n : ¬ imputable ox := fun h => animal (condition _ h)
  exact ⟨provision,n,fun all => n (all _ provision)⟩

end Aquinas.Prima
