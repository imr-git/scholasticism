import Scholasticism.Aquinas.PreparationRemissionAndTheDurationOfJohnsMinistry

namespace Aquinas.TheRecipientTheSanctifierAndTheDifferentRites

/-- III.39.1, arg. 1. The objection starts from the meaning of baptism as washing and restricts the possible purpose of its reception to the washing away of something impure in the recipient. -/
theorem the_innocence_of_christ_excludes_his_baptism_only_if_every_person_receiving_a_washing_requires_purification
    {P : Type}
    (christ : P)
    (receives needsCleansing : P → Prop)
    (innocence : ¬ needsCleansing christ)
    (definition : ∀ p, receives p → needsCleansing p) :
    ¬ receives christ := fun act => innocence (definition _ act)

/-- III.39.1, ad 1. Aquinas assigns to Christ the purpose of cleansing rather than being cleansed. The agents and recipients of these different acts need not occupy the same places in their respective relations. -/
theorem the_person_who_outwardly_receives_the_washing_can_be_the_agent_of_sanctification_for_others
    {P : Type}
    (john christ other : P)
    (washes sanctifies : P → P → Prop)
    (personallyNeedsRemission : P → Prop)
    (jordan : washes john christ)
    (effect : sanctifies christ other)
    (innocent : ¬ personallyNeedsRemission christ) :
    (washes john christ ∧ sanctifies christ other) ∧ ¬ (∀ p q, washes p q → personallyNeedsRemission q) := ⟨⟨jordan,effect⟩,fun all => innocent (all _ _ jordan)⟩

/-- III.39.1, arg. 2. The objector explains circumcision by fulfillment of the old law then extends this requirement to the reception of baptism. A rite with another purpose is excluded by that further premise alone. -/
theorem the_absence_of_an_old_law_command_rules_out_christs_baptism_only_if_fulfilling_an_old_command_is_the_only_reason_for_his_rites
    {R : Type}
    (baptism : R)
    (commandedByOldLaw fittingForChrist : R → Prop)
    (scope : ¬ commandedByOldLaw baptism)
    (exhaustive : ∀ r, fittingForChrist r → commandedByOldLaw r) :
    ¬ fittingForChrist baptism := fun act => scope (exhaustive _ act)

/-- III.39.1, ad 2. The reply situates circumcision under fulfillment and baptism under beginning the new order. Both acts can have a fitting ground even if one was not required by the old law. -/
theorem fulfilling_the_old_law_and_inaugurating_the_new_give_different_grounds_for_two_rites_undertaken_by_the_same_person
    {R : Type}
    (circumcision baptism : R)
    (fulfillsOld beginsNew fitting : R → Prop)
    (old : fulfillsOld circumcision)
    (newOrder : beginsNew baptism)
    (purposes : ∀ r, fulfillsOld r ∨ beginsNew r → fitting r)
    (contrast : ¬ fulfillsOld baptism) :
    (fitting circumcision ∧ fitting baptism) ∧ ¬ (∀ r, fitting r → fulfillsOld r) := ⟨⟨purposes _ (Or.inl old),purposes _ (Or.inr newOrder)⟩,fun all => contrast (all _ (purposes _ (Or.inr newOrder)))⟩

/-- III.39.1, arg. 3. The objection compares Christ to what is unmoved in the kind of motion of which it is first. Inferring that he cannot receive a water washing also requires identifying that washing with the movement of which he is the first principle. -/
theorem a_first_mover_principle_excludes_christs_reception_only_under_the_same_kind_of_motion_in_which_he_is_first
    {K : Type}
    (spiritual water : K)
    (first receives : K → Prop)
    (john : first spiritual)
    (unmoved : ∀ k, first k → ¬ receives k)
    (identity : water = spiritual) :
    ¬ receives water := identity ▸ unmoved _ john

/-- III.39.1, ad 3. Aquinas restricts first agency to the spiritual effect and identifies what is received as a washing in water. The latter does not violate a first-mover principle restricted to the former. -/
theorem being_first_in_spiritual_baptism_is_consistent_with_receiving_a_washing_in_water
    {K : Type}
    (spiritual water : K)
    (first receives : K → Prop)
    (agency : first spiritual)
    (principle : ∀ k, first k → ¬ receives k)
    (jordan : receives water) :
    (¬ receives spiritual ∧ receives water) ∧ spiritual ≠ water := ⟨⟨principle _ agency,jordan⟩,fun same => principle _ agency (same ▸ jordan)⟩

/-- III.39.1, s. c.. Matthew 3:13 specifies a destination, an intended action and the baptizer. This is evidence of what Jesus came to do, while motives concerning cleansing or exemplariness are supplied elsewhere. -/
theorem matthew_assigns_to_jesuss_journey_from_galilee_the_purpose_of_receiving_baptism_from_john
    {P L : Type}
    (jesus john : P)
    (jordan : L)
    (goesTo : P → L → Prop)
    (seeksWashingBy : P → P → Prop)
    (journey : goesTo jesus jordan)
    (purpose : seeksWashingBy jesus john) :
    ∃ p, goesTo p jordan ∧ seeksWashingBy p john := ⟨jesus,journey,purpose⟩

/-- III.39.2, arg. 1. The objection applies what is customary for John’s penitential rite to Christ whose sinlessness is affirmed. It relies on taking the general purpose as a necessary personal disposition in every application. -/
theorem the_name_baptism_of_repentance_excludes_an_innocent_recipient_only_if_actual_penitence_is_required_of_every_recipient
    {P : Type}
    (christ : P)
    (receives repents hasSinned : P → Prop)
    (penitential : ∀ p, receives p → repents p)
    (object : ∀ p, repents p → hasSinned p)
    (innocence : ¬ hasSinned christ) :
    ¬ receives christ := fun act => innocence (object _ (penitential _ act))

/-- III.39.2, ad 1. Aquinas invokes Ambrose on refusing the washing of grace when Christ accepted the washing of repentance. The earlier exemplarity principle places Christ outside the class requiring personal remission while his example can exhort those within it. -/
theorem receiving_a_rite_one_does_not_need_can_serve_as_an_example_to_someone_who_does_need_their_own_saving_rite
    {P : Type}
    (christ disciple : P)
    (receives needs setsExample exhorted : P → Prop)
    (jordan : receives christ)
    (pure : ¬ needs christ)
    (rule : ∀ p, receives p → setsExample p)
    (need : needs disciple)
    (invitation : ∀ p, setsExample christ → needs p → exhorted p) :
    (setsExample christ ∧ ¬ needs christ) ∧ exhorted disciple := by
  have model := Aquinas.Tertia.an_exemplary_action_can_be_undertaken_without_the_defect_it_cures_in_others P christ receives needs setsExample jordan pure rule
  exact ⟨model,invitation _ model.1 need⟩

/-- III.39.2, arg. 2. The objection argues from neither the legal washing nor Christ’s own baptism being received to the rejection of John’s intermediate rite. The additional principle treats participation in the middle as requiring reception of an extreme. -/
theorem excluding_both_extremes_would_exclude_an_intermediate_rite_only_if_accepting_the_middle_required_accepting_at_least_one_extreme
    {R : Type}
    (legal john christian : R)
    (received : R → Prop)
    (older : ¬ received legal)
    (newer : ¬ received christian)
    (middle : received john → received legal ∨ received christian) :
    ¬ received john := fun act => (middle act).elim older newer

/-- III.39.2, ad 2. In the distinction given here John’s baptism has a real call to refrain from sin without producing the remission of the Christian rite. Aquinas uses these descriptions to distinguish John’s rite from the merely figural rite at one end and the grace-conferring one at the other. -/
theorem an_intermediate_rite_can_have_a_property_missing_at_either_extreme_and_so_meet_a_different_condition_for_fitness
    {R : Type}
    (legal john christian : R)
    (merelyFigural confersGrace : R → Prop)
    (figure : merelyFigural legal)
    (middle : ¬ merelyFigural john ∧ ¬ confersGrace john)
    (gift : confersGrace christian) :
    (john ≠ legal ∧ john ≠ christian) ∧ (∃ r, ¬ merelyFigural r ∧ ¬ confersGrace r) := ⟨⟨fun e => middle.1 (e ▸ figure),fun e => middle.2 (e ▸ gift)⟩,⟨john,middle⟩⟩

/-- III.39.2, arg. 3. The objection assesses the rite appropriate to Christ by its rank among baptisms. This presumes that only a maximal rite can be received fittingly by Christ in this instance. -/
theorem the_rule_assigning_every_greatest_thing_to_christ_would_exclude_a_nonmaximal_baptism_only_if_it_applied_to_remedies_received
    {R : Type}
    (john : R)
    (maximallyEffective fittingForChrist : R → Prop)
    (rank : ¬ maximallyEffective john)
    (selection : ∀ r, fittingForChrist r → maximallyEffective r) :
    ¬ fittingForChrist john := fun fit => rank (selection _ fit)

/-- III.39.2, ad 3. Aquinas uses the analogy of a healthy person and an effective medicine. The order of remedial efficacy concerns the remedy, whereas need for it depends on a defect in the recipient. An absent defect can leave the best remedy unneeded. -/
theorem a_persons_perfection_can_remove_need_for_the_most_effective_remedy_without_diminishing_that_remedys_efficacy
    {P R : Type}
    (christ : P)
    (remedy : R)
    (healthy : P → Prop)
    (powerful : R → Prop)
    (needs : P → R → Prop)
    (perfection : healthy christ)
    (efficacy : powerful remedy)
    (rule : ∀ p r, healthy p → ¬ needs p r) :
    (powerful remedy ∧ ¬ needs christ remedy) ∧ ¬ (∀ r, powerful r → needs christ r) := ⟨⟨efficacy,rule _ _ perfection⟩,fun all => rule _ _ perfection (all _ efficacy)⟩

/-- III.39.2, s. c.. The article uses Matthew’s naming of the baptizer to identify the rite under discussion. The identity of minister licenses the identification under the specific ministry assigned to John. -/
theorem matthews_named_minister_identifies_johns_washing_as_the_rite_jesus_sought
    {P R : Type}
    (christ john : P)
    (johnsRite : R)
    (seeksFrom : P → P → Prop)
    (offers : P → R → Prop)
    (intendedRite : P → R → Prop)
    (matthew : seeksFrom christ john)
    (office : offers john johnsRite)
    (identification : ∀ p m r, seeksFrom p m → offers m r → intendedRite p r) :
    intendedRite christ johnsRite := identification _ _ _ matthew office

/-- III.39.2, co.. Aquinas explicitly recalls his account of the first instant of conception in explaining why Christ did not need to be baptized spiritually. This application uses the uninterrupted possession of the first gift and leaves intact the outward purpose of John’s washing. -/
theorem grace_from_the_first_personal_union_excludes_needing_a_spiritual_washing_to_acquire_grace_at_the_jordan
    {T : Type}
    (first jordan : T)
    (united full needsFirstGrace : T → Prop)
    (assumed : united first)
    (unionGrace : ∀ t, united t → full t)
    (preserved : full first → full jordan)
    (remedy : ∀ t, full t → ¬ needsFirstGrace t) :
    (full first ∧ full jordan) ∧ ¬ needsFirstGrace jordan := by
  have initial := Aquinas.Tertia.personal_union_at_conception_places_the_fullness_of_grace_there T first united full assumed unionGrace
  exact ⟨⟨initial,preserved initial⟩,remedy _ (preserved initial)⟩

end Aquinas.TheRecipientTheSanctifierAndTheDifferentRites
