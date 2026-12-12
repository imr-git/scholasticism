import Scholasticism.Aquinas.SensoryMaturityTheFleeingLambAndTheFledglingsLesson

namespace Aquinas.Prima

/-- ST I. 102.1, arg. 1 Bede, the marginal gloss and the alleged height. -/
theorem a_flood_argument_from_lunar_height_needs_a_vertical_premise_beyond_the_direction_of_the_garden
    (Site : Type)
    (garden lowEast : Site)
    (eastern lunar aboveFlood flooded : Site → Prop)
    (direction : eastern garden)
    (elevation : lunar garden → aboveFlood garden)
    (waters : ∀ p, aboveFlood p → ¬ flooded p)
    (low : eastern lowEast ∧ flooded lowEast)
    : (lunar garden → ¬ flooded garden) ∧ ¬ (∀ p, eastern p → aboveFlood p) ∧ ¬ (∀ p, eastern p → ¬ flooded p) := by
  have h := Lombard.the_direction_in_the_old_translation_does_not_supply_the_height_needed_in_the_glosss_flood_argument garden lowEast eastern lunar aboveFlood flooded direction elevation waters low
  exact ⟨h.1.2,h.2.2,h.2.1⟩

/-- ST I. 102.1, arg. 1 Earth at that height and the intervening region. -/
theorem the_two_physical_objections_attack_a_lunar_elevation_and_not_every_bodily_place
    (Site : Type)
    (garden : Site)
    (bodily lunar stable crossesFire : Site → Prop)
    (dwelling : bodily garden ∧ stable garden)
    (earth : ∀ p, bodily p → lunar p → ¬ stable p)
    (position : ∀ p, lunar p → crossesFire p)
    (burning : ∀ p, crossesFire p → ¬ stable p)
    : (¬ lunar garden ∧ bodily garden) ∧ ¬ (∀ p, bodily p → lunar p) ∧ ¬ crossesFire garden ∧ (lunar garden → ¬ stable garden) := by
  have n := fun h => earth _ dwelling.1 h dwelling.2
  exact ⟨⟨n,dwelling.1⟩,fun all => n (all _ dwelling.1),fun h => burning _ h dwelling.2,fun h => burning _ (position _ h)⟩

/-- ST I. 102.1, arg. 2 Four rivers and their visible sources. -/
theorem an_observed_spring_elsewhere_excludes_an_earlier_source_only_under_a_rule_identifying_every_known_spring_with_the_first_source
    (Site : Type)
    (head spring : Site)
    (first seen : Site → Prop)
    (upstream : first head)
    (downstream : seen spring)
    (unique : ∀ p, first p → p = head)
    (separate : spring ≠ head)
    : (first head ∧ seen spring ∧ ¬ first spring) ∧ ¬ (∀ p, seen p → first p) := by
  have n := fun h => separate (unique _ h)
  exact ⟨⟨upstream,downstream,n⟩,fun all => n (all _ downstream)⟩

/-- ST I. 102.1, arg. 3 The scope of a survey. -/
theorem a_geographer_who_reports_every_reached_place_need_not_report_a_place_outside_the_survey
    (Site : Type)
    (garden : Site)
    (existsSite reached reported : Site → Prop)
    (coverage : ∀ p, reached p → reported p)
    (silence : ¬ reported garden)
    (possibility : existsSite garden)
    : ¬ reached garden ∧ ¬ (∀ p, existsSite p → reached p) := by
  have n := fun h => silence (coverage _ h)
  exact ⟨n,fun all => n (all _ possibility)⟩

/-- ST I. 102.1, arg. 4 Proverbs as a rule for Genesis. -/
theorem calling_wisdom_a_tree_of_life_does_not_make_wisdom_the_only_possible_bearer_of_the_expression
    (Thing : Type)
    (wisdom tree : Thing)
    (named corporeal : Thing → Prop)
    (proverb : named wisdom ∧ ¬ corporeal wisdom)
    (garden : named tree ∧ corporeal tree)
    : wisdom ≠ tree ∧ ¬ (∀ x, named x → ¬ corporeal x) ∧ ¬ (∀ x, named x → corporeal x) := by
  exact ⟨fun e => proverb.2 (e ▸ garden.2),fun all => all _ garden.1 garden.2,fun all => proverb.2 (all _ proverb.1)⟩

/-- ST I. 102.1, arg. 5 When is a planting reported?. -/
theorem a_later_position_in_the_narrative_excludes_an_earlier_planting_only_if_the_narrator_never_recalls_an_earlier_event
    (third sixth plantReport sixthReport : Nat)
    (timeOrder : third < sixth)
    (telling : sixthReport < plantReport)
    : third ≠ sixth ∧ plantReport ≠ sixthReport ∧ ¬ ((third < sixth) ↔ (plantReport < sixthReport)) := by omega

/-- ST I. 102.1, s. c. Three readings, with a reason for the third. -/
theorem augustines_adam_who_both_lived_and_signified_christ_supplies_the_parallel_for_both_senses_of_the_garden
    (SubjectDomain : Type)
    (adam christ garden church : SubjectDomain)
    (lived historical placeOfAdam : SubjectDomain → Prop)
    (figures : SubjectDomain → SubjectDomain → Prop)
    (life : lived adam)
    (receive : ∀ x, lived x → historical x)
    (paul : figures adam christ)
    (placed : placeOfAdam garden)
    (figure : figures garden church)
    : (historical adam ∧ figures adam christ) ∧ ¬ (∀ x y, figures x y → ¬ historical x) ∧ ¬ (∀ p, figures p church → ¬ placeOfAdam p) := by
  have h := Lombard.the_history_and_typology_of_adam_defeat_a_rule_excluding_figures_from_the_history_of_paradise adam christ garden church lived historical placeOfAdam figures life receive paul placed figure
  exact ⟨h.1,h.2.1,h.2.2.1⟩

/-- ST I. 102.1, co. The rule for this genre of narration. -/
theorem the_historical_narration_supports_a_bodily_place_and_a_spiritual_reading_can_then_have_that_place_as_its_subject
    (Site : Type)
    (garden : Site)
    (narrated bodily signifies located : Site → Prop)
    (genre : narrated garden)
    (fidelity : ∀ p, narrated p → bodily p)
    (figure : signifies garden)
    (unsettled : ¬ located garden)
    : (bodily garden ∧ signifies garden) ∧ ¬ (∀ p, narrated p → located p) := by
  have h := the_spiritual_reading_preserves_the_literal_garden Site garden narrated bodily signifies genre fidelity figure
  exact ⟨h,fun all => unsettled (all _ genre)⟩

/-- ST I. 102.1, co. An argument from fitness for the east. -/
theorem the_argument_for_the_fitness_of_an_eastern_location_adds_an_ancient_cosmological_ordering_to_the_description_of_the_garden
    (Site : Type)
    (east elsewhere : Site)
    (gardenName onRight noble fitting : Site → Prop)
    (description : gardenName east ∧ gardenName elsewhere)
    (orientation : onRight east ∧ ¬ onRight elsewhere)
    (priority : ∀ p, onRight p → noble p)
    (esteem : ∀ p, noble p → fitting p)
    : fitting east ∧ ¬ (∀ p, gardenName p → onRight p) := by
  exact ⟨esteem _ (priority _ orientation.1),fun all => orientation.2 (all _ description.2)⟩

/-- ST I. 102.1, ad 1 Two literal construals and a likeness. -/
theorem the_likeness_of_an_even_climate_to_the_heavens_survives_the_rejection_of_both_lunar_height_and_the_middle_air
    (SubjectDomain : Type)
    (garden church : SubjectDomain)
    (dwelling : SubjectDomain → Prop)
    (figures : SubjectDomain → SubjectDomain → Prop)
    (lunar crosses evenAir likeHeaven middle : SubjectDomain → Prop)
    (home : dwelling garden)
    (significance : figures garden church)
    (physical : ∀ p, lunar p → crosses p)
    (fiery : ∀ p, crosses p → ¬ dwelling p)
    (climate : evenAir garden)
    (likeness : ∀ p, evenAir p → likeHeaven p)
    (exposure : ∀ p, middle p → ¬ dwelling p)
    : (likeHeaven garden ∧ ¬ lunar garden ∧ ¬ middle garden) ∧ ¬ (∀ p, likeHeaven p → lunar p) := by
  have h := Lombard.a_real_place_of_habitation_can_share_a_quality_of_the_heavens_without_extending_to_the_lunar_sphere garden church dwelling figures lunar crosses evenAir likeHeaven middle home significance physical fiery climate likeness exposure
  exact ⟨⟨h.1.2.2,h.2.1,h.2.2.1⟩,fun all => h.2.1 (all _ h.1.2.2)⟩

/-- ST I. 102.1, ad 2 Augustine’s suggested route. -/
theorem a_hidden_interval_followed_by_reemergence_is_compatible_with_the_identity_of_the_river_at_both_visible_ends
    (Site River : Type)
    (source hidden spring : Site)
    (stream : River)
    (course : Site → River)
    (visible : Site → Prop)
    (identityOfStream : course source = stream ∧ course hidden = stream ∧ course spring = stream)
    (seen : visible source ∧ ¬ visible hidden ∧ visible spring)
    (separate : source ≠ spring)
    : (course source = course spring ∧ course hidden = course spring) ∧ hidden ≠ spring ∧ ¬ (∀ p q, course p = course q → p = q) := by
  have same := identityOfStream.1.trans identityOfStream.2.2.symm
  exact ⟨⟨same,identityOfStream.2.1.trans identityOfStream.2.2.symm⟩,fun e => seen.2.1 (e ▸ seen.2.2),fun all => separate (all _ _ same)⟩

/-- ST I. 102.1, ad 2 What was reported of the sources. -/
theorem knowledge_of_a_visible_spring_and_denial_that_a_source_exists_have_opposite_implications_for_the_objection_from_known_origins
    (Site : Type)
    (knownSpring unlocated : Site)
    (existsAt knownAt emerged : Site → Prop)
    (accepted : knownAt knownSpring)
    (factive : ∀ s, knownAt s → existsAt s)
    (mereOrigin : emerged unlocated ∧ ¬ knownAt unlocated)
    : (knownAt knownSpring ∧ existsAt knownSpring) ∧ ¬ (knownAt knownSpring ∧ ¬ existsAt knownSpring) ∧ ¬ (∀ s, emerged s → knownAt s) := by
  have existence := factive _ accepted
  exact ⟨⟨accepted,existence⟩,fun h => h.2 existence,fun all => mereOrigin.2 (all _ mereOrigin.1)⟩

/-- ST I. 102.1, ad 3 A limit of testimony. -/
theorem the_presence_of_a_barrier_distinguishes_a_failure_to_report_a_site_from_a_survey_of_that_site_with_a_negative_result
    (Site : Type)
    (garden : Site)
    (blocked accessible surveyed : Site → Prop)
    (barrier : blocked garden)
    (route : ∀ p, blocked p → ¬ accessible p)
    (test : ∀ p, surveyed p → accessible p)
    : ¬ surveyed garden ∧ ¬ (∀ p, surveyed p) := by
  have n := fun h => route _ barrier (test _ h)
  exact ⟨n,fun all => n (all _)⟩

/-- ST I. 102.1, ad 4 The bodily benefit, the sign and the other tree. -/
theorem a_bodily_tree_can_have_a_gift_for_preserving_life_and_a_spiritual_significance_at_the_same_time
    (Tree : Type)
    (tree : Tree)
    (granted preserves figures named bodily : Tree → Prop)
    (gift : granted tree)
    (efficacy : ∀ t, granted t → preserves t)
    (title : ∀ t, preserves t → named t)
    (sign : figures tree)
    (wood : bodily tree)
    : (preserves tree ∧ figures tree ∧ bodily tree) ∧ ¬ (∀ t, figures t → ¬ bodily t) := by
  have h := Lombard.the_name_of_the_tree_of_life_can_designate_a_bodily_benefit_whose_power_is_received_as_a_gift tree granted preserves figures named gift efficacy title sign
  exact ⟨⟨h.1.2.2.1,h.1.2.2.2,wood⟩,fun all => all _ sign wood⟩

/-- ST I. 102.1, ad 4 What the tree of knowledge teaches. -/
theorem experiencing_the_penalty_of_disobedience_adds_a_mode_of_knowledge_even_when_the_difference_between_good_and_evil_was_already_understood
    (Stage : Type)
    (innocent later : Stage)
    (discerns undergoes knowsLife understandsLoss : Stage → Prop)
    (life : knowsLife innocent)
    (opposition : ∀ t, knowsLife t → understandsLoss t)
    (intelligible : ∀ t, understandsLoss t → discerns t)
    (prior : ¬ undergoes innocent)
    (fall : undergoes later)
    : (discerns innocent ∧ ¬ undergoes innocent) ∧ undergoes later ∧ innocent ≠ later ∧ ¬ (∀ t, discerns t → undergoes t) := by
  have h := Lombard.understanding_a_loss_through_its_known_opposite_does_not_require_having_undergone_the_loss innocent later discerns undergoes knowsLife understandsLoss life opposition intelligible prior fall
  exact ⟨⟨intelligible _ h.1.1,h.1.2⟩,fall,h.2.1,h.2.2.1⟩

/-- ST I. 102.1, ad 5 Two chronologies of planting. -/
theorem the_initial_provision_for_plants_and_their_later_actual_growth_can_be_assigned_different_times_under_augustines_reading
    (third sixth actualFirst actualSecond : Nat)
    (days : third < sixth)
    (developmental : sixth < actualFirst)
    (recap : actualSecond = third)
    : (third < actualFirst ∧ actualSecond < sixth) ∧ actualFirst ≠ actualSecond := by omega

/-- ST I. 102.1, ad 5 Different temporal senses of in the beginning. -/
theorem a_third_day_planting_recalled_when_adam_is_placed_in_the_garden_differs_from_a_planting_prior_to_heaven_and_earth
    (Event : Type)
    (earth vegetation planting placement : Event)
    (prior : Event → Event → Prop)
    (order : ∀ x y z, prior x y → prior y z → prior x z)
    (strict : ∀ t, ¬ prior t t)
    (earthFirst : prior earth vegetation)
    (later : prior vegetation placement)
    (bede : planting = vegetation)
    : (prior earth planting ∧ prior planting placement) ∧ ¬ prior planting earth ∧ planting ≠ placement := by
  exact Lombard.identifying_the_planting_with_the_day_of_vegetation_does_not_put_it_before_the_creation_of_the_earth earth vegetation planting placement prior order strict earthFirst later bede

end Aquinas.Prima
