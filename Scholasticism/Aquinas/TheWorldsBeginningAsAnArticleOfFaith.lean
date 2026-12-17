import Scholasticism.Aquinas.PossibilityMotionAndTheFirstInstant

namespace Aquinas.Prima

/-- ST I. 46.2, arg. 1 The contested premise about every made thing. -/
theorem explaining_the_world_by_an_efficient_cause_implies_a_first_time_only_if_every_made_thing_has_one
    (Kind : Type)
    (world : Kind)
    (efficientCause made firstTime : Kind → Prop)
    (cause : efficientCause world)
    (dependent : ∀ x, efficientCause x → made x)
    (timing : ∀ x, made x → firstTime x)
    : made world ∧ firstTime world := by
  have created := dependent _ cause
  exact ⟨created,timing _ created⟩

/-- ST I. 46.2, arg. 2 The ambiguity of from nothing. -/
theorem excluding_a_prior_material_yields_a_temporal_beginning_only_with_an_additional_reading_of_from_nothing
    (Person Kind : Type)
    (world : Person)
    (fromMaterial : Person → Person → Prop)
    (existsAt : Person → Kind → Prop)
    (noMaterial : ∀ m, ¬ fromMaterial world m)
    (sameDuration : ∀ t, existsAt world t)
    : (¬ (∃ m, fromMaterial world m)) ∧ ¬ ((¬ (∃ m, fromMaterial world m)) → (∃ t, ¬ existsAt world t)) := by
  have contrast := denial_of_preexisting_material_does_not_entail_a_time_at_which_the_effect_was_absent Person Kind world fromMaterial existsAt noMaterial sameDuration
  exact ⟨contrast.1.1,contrast.2⟩

/-- ST I. 46.2, arg. 3 An intellectual agent and its beginning of work. -/
theorem extending_the_timing_of_an_artisans_deliberation_to_every_intellectual_cause_makes_its_product_temporal
    (Person Kind : Type)
    (god artisan : Person)
    (world : Kind)
    (intellectual deliberates : Person → Prop)
    (makes : Person → Kind → Prop)
    (firstTime : Kind → Prop)
    (subjects : intellectual artisan ∧ intellectual god)
    (model : ∀ p, intellectual p → deliberates p)
    (product : makes god world)
    (timeRule : ∀ p w, deliberates p → makes p w → firstTime w)
    : deliberates artisan ∧ firstTime world := ⟨model _ subjects.1,timeRule _ _ (model _ subjects.2) product⟩

/-- ST I. 46.2, arg. 4 From local beginnings to a global beginning. -/
theorem the_recent_origin_of_a_skill_or_settlement_implies_a_recent_world_only_on_a_globalizing_assumption
    (Kind : Type)
    (craft settlement : Kind)
    (startsLocally : Kind → Prop)
    (worldBegan : Prop)
    (history : startsLocally craft ∧ startsLocally settlement)
    (inference : ∀ x, startsLocally x → worldBegan)
    : worldBegan ∧ ((¬ worldBegan) → ¬ (∀ x, startsLocally x → worldBegan)) := ⟨inference _ history.1,fun no rule => no (rule _ history.2)⟩

/-- ST I. 46.2, arg. 5 Two senses of an unbounded duration. -/
theorem excluding_a_creatures_equality_with_god_in_duration_excludes_beginninglessness_only_if_it_would_confer_such_equality
    (Kind : Type)
    (world god : Kind)
    (withoutBeginning : Kind → Prop)
    (duration : Kind → Kind)
    (different : duration world ≠ duration god)
    (bridge : ∀ x, withoutBeginning x → duration x = duration god)
    : ¬ withoutBeginning world ∧ world ≠ god := ⟨fun h => different (bridge _ h),fun eq => different (congrArg duration eq)⟩

/-- ST I. 46.2, arg. 6 Where would the alleged infinite traversal start. -/
theorem the_presence_of_today_rules_out_a_passage_with_infinitely_many_intervening_days_if_a_completed_passage_must_have_finite_length
    (Kind : Type)
    (today : Kind)
    (completedTraversal infiniteBetween : Kind → Prop)
    (completion : completedTraversal today)
    (limit : ∀ x, completedTraversal x → ¬ infiniteBetween x)
    : ¬ infiniteBetween today ∧ ¬ (completedTraversal today ∧ infiniteBetween today) := by
  have finite := limit _ completion
  exact ⟨finite,fun h => finite h.2⟩

/-- ST I. 46.2, arg. 7 The series of human parents. -/
theorem ruling_out_an_infinite_chain_of_jointly_required_causes_excludes_an_infinite_genealogy_only_if_the_two_orders_coincide
    (Kind : Type)
    (births : Kind)
    (unboundedGenealogy jointlyRequiredRegress : Kind → Prop)
    (regressLimit : ¬ jointlyRequiredRegress births)
    (identification : ∀ s, unboundedGenealogy s → jointlyRequiredRegress s)
    : ¬ unboundedGenealogy births ∧ ¬ (unboundedGenealogy births ∧ ¬ jointlyRequiredRegress births) := by
  have no := fun h => regressLimit (identification _ h)
  exact ⟨no,fun pair => no pair.1⟩

/-- ST I. 46.2, arg. 8 The count of surviving souls. -/
theorem distinct_surviving_souls_from_an_unbounded_human_past_would_exceed_each_fixed_finite_count
    (Kind : Type)
    (census : Nat → Kind)
    (count : Kind → Nat)
    (survivors : ∀ n, n ≤ count (census n))
    : ¬ (∃ b, ∀ n, count (census n) ≤ b) := by
  intro ⟨b,upper⟩
  exact (Nat.not_succ_le_self b) (Nat.le_trans (survivors (b+1)) (upper (b+1)))

/-- ST I. 46.2, s. c. How Moses can be a prophet of the past. -/
theorem gregorys_example_distinguishes_revelation_of_a_past_beginning_from_an_eyewitness_report
    (Kind Person : Type)
    (moses : Person)
    (beginning : Kind)
    (witnessed reports : Person → Kind → Prop)
    (revealed : Kind → Prop)
    (timeOfNarrator : ¬ witnessed moses beginning)
    (disclosure : revealed beginning)
    (testimony : ∀ e, revealed e → reports moses e)
    : (reports moses beginning ∧ ¬ witnessed moses beginning) ∧ ¬ (∀ e, reports moses e → witnessed moses e) := by
  have record := testimony _ disclosure
  exact ⟨⟨record,timeOfNarrator⟩,fun law => timeOfNarrator (law _ record)⟩

/-- ST I. 46.2, co. A definition abstracts from here and now. -/
theorem agreement_on_what_a_kind_is_does_not_by_itself_determine_when_instances_of_that_kind_first_exist
    (Kind Person : Type)
    (earlier later : Person)
    (essence : Person → Kind)
    (start : Person → Nat)
    (sameNature : essence earlier = essence later)
    (differentDates : start earlier < start later)
    : (essence earlier = essence later ∧ start earlier ≠ start later) ∧ ¬ (∀ x y, essence x = essence y → start x = start y) := by
  have distinct := Nat.ne_of_lt differentDates
  exact ⟨⟨sameNature,distinct⟩,fun determine => distinct (determine _ _ sameNature)⟩

/-- ST I. 46.2, co. Beginning known through revelation. -/
theorem the_nonnecessity_of_a_chosen_duration_and_the_abstraction_of_the_kind_leave_revelation_as_the_stated_ground
    (Kind : Type)
    (beginning : Kind)
    (fromEssence fromNecessaryWill demonstrated revealed : Kind → Prop)
    (routes : ∀ x, demonstrated x → fromEssence x ∨ fromNecessaryWill x)
    (nature : ¬ fromEssence beginning)
    (freelyWilled : ¬ fromNecessaryWill beginning)
    (faith : revealed beginning)
    : (revealed beginning ∧ ¬ demonstrated beginning) ∧ ¬ (∀ x, revealed x → demonstrated x) := by
  have distinction := the_temporal_beginning_is_received_in_faith Kind beginning fromEssence fromNecessaryWill demonstrated revealed routes nature freelyWilled faith
  exact ⟨distinction,fun conflate => distinction.2 (conflate _ distinction.1)⟩

/-- ST I. 46.2, co. A further authority reported for manuscript G. -/
theorem gregorys_seed_analogy_blocks_an_inference_from_present_appearance_to_impossibility_without_demonstrating_resurrection
    (Kind : Type)
    (seed tree : Kind)
    (hasCapacity hasMatureForm : Kind → Prop)
    (latent : hasCapacity seed ∧ ¬ hasMatureForm seed)
    (growth : hasMatureForm tree)
    : (hasCapacity seed ∧ seed ≠ tree) ∧ ¬ (∀ x, ¬ hasMatureForm x → ¬ hasCapacity x) := by
  have analogy := the_trees_visible_growth_can_follow_from_a_seed_without_the_tree_having_been_present_in_its_full_size Kind seed tree hasCapacity hasMatureForm latent growth
  exact ⟨analogy.1,fun rule => rule _ latent.2 latent.1⟩

/-- ST I. 46.2, ad 1 A foot in the dust. -/
theorem the_always_present_footprint_distinguishes_a_causal_source_from_an_earlier_instant
    (Kind : Type)
    (presses footprint : Kind → Prop)
    (causedByFoot : Kind → Prop)
    (pressure : ∀ t, presses t)
    (impression : ∀ t, presses t → footprint t ∧ causedByFoot t)
    : (∀ t, footprint t ∧ causedByFoot t) ∧ ¬ (∃ t, presses t ∧ ¬ footprint t) := by
  have coexistence := fun t => impression t (pressure t)
  exact ⟨coexistence,fun ⟨t,h,absence⟩ => absence (impression t h).1⟩

/-- ST I. 46.2, ad 1 The distinction between motion and illumination. -/
theorem a_prior_agent_is_required_in_successive_production_but_an_instantaneous_effect_can_coexist_with_its_cause
    (Kind : Type)
    (motion illumination : Kind)
    (agentTime effectTime : Kind → Nat)
    (process : agentTime motion < effectTime motion)
    (immediate : agentTime illumination = effectTime illumination)
    : (agentTime motion < effectTime motion ∧ agentTime illumination = effectTime illumination) ∧ ¬ (∀ x, agentTime x < effectTime x) := ⟨⟨process,immediate⟩,fun rule => (Nat.ne_of_lt (rule _)) immediate⟩

/-- ST I. 46.2, ad 2 The possibility allowed to the philosophers. -/
theorem ex_nihilo_as_the_absence_of_material_leaves_the_time_of_a_caused_world_open
    (Person Kind : Type)
    (world : Person)
    (materialFor : Person → Person → Prop)
    (present : Person → Kind → Prop)
    (withoutMatter : ∀ m, ¬ materialFor world m)
    (beginninglessCase : ∀ t, present world t)
    : (¬ (∃ m, materialFor world m) ∧ ¬ (∃ t, ¬ present world t)) ∧ ¬ (∀ x, (¬ (∃ m, materialFor x m)) → (∃ t, ¬ present x t)) := by
  have reading := denial_of_preexisting_material_does_not_entail_a_time_at_which_the_effect_was_absent Person Kind world materialFor present withoutMatter beginninglessCase
  exact ⟨reading.1,fun rule => reading.2 (rule world)⟩

/-- ST I. 46.2, ad 3 Deliberation is not part of every act of intellect. -/
theorem a_search_that_precedes_a_decision_can_explain_an_artisans_delay_without_explaining_a_divine_act
    (Person : Type)
    (artisan god : Person)
    (intelligent searchesForPlan passesToConclusion : Person → Prop)
    (human : intelligent artisan ∧ searchesForPlan artisan)
    (divine : intelligent god ∧ ¬ passesToConclusion god)
    (inquiry : ∀ a, searchesForPlan a → passesToConclusion a)
    : (passesToConclusion artisan ∧ ¬ searchesForPlan god) ∧ ¬ (∀ a, intelligent a → searchesForPlan a) := by
  have no := fun h => divine.2 (inquiry _ h)
  exact ⟨⟨inquiry _ human.2,no⟩,fun rule => no (rule _ divine.1)⟩

/-- ST I. 46.2, ad 4 The longer history of a region. -/
theorem alternating_habitation_and_abandonment_allow_many_local_beginnings_without_a_date_for_the_whole_world
    (occupied : Nat → Prop)
    (alternating : ∀ n, ¬ occupied (2*n) ∧ occupied (2*n+1))
    : (∀ n, ¬ occupied (2*n) ∧ occupied (2*n+1)) ∧ ¬ (∃ b, ∀ n, b ≤ n → occupied (2*n)) := by
  refine ⟨alternating,?_⟩
  intro ⟨b,after⟩
  exact (alternating b).1 (after b (Nat.le_refl _))

/-- ST I. 46.2, ad 5 Boethius on what eternity means. -/
theorem successive_duration_with_no_first_moment_is_still_distinguished_from_wholly_simultaneous_eternity
    (Kind : Type)
    (cosmic divine : Kind)
    (withoutBeginning successive : Kind → Prop)
    (unbounded : withoutBeginning cosmic ∧ withoutBeginning divine)
    (temporal : successive cosmic)
    (eternity : ¬ successive divine)
    : (withoutBeginning cosmic ∧ cosmic ≠ divine) ∧ ¬ (∀ x y, withoutBeginning x → withoutBeginning y → x = y) := by
  have different := succession_distinguishes_time_from_eternity Kind cosmic divine successive temporal eternity
  exact ⟨⟨unbounded.1,different⟩,fun collapse => different (collapse _ _ unbounded.1 unbounded.2)⟩

/-- ST I. 46.2, ad 6 Finite distance for each pair of assigned endpoints. -/
theorem every_designated_past_day_can_lie_finitely_far_from_today_without_a_farthest_past_day
    (distanceToToday : Nat → Nat)
    (indexing : ∀ n, distanceToToday n = n)
    : (∀ n, distanceToToday n = n) ∧ ¬ (∃ bound, ∀ n, distanceToToday n ≤ bound) := by
  refine ⟨indexing,?_⟩
  intro ⟨bound,maximum⟩
  have later := maximum (bound+1)
  rw [indexing] at later
  exact Nat.not_succ_le_self bound later

/-- ST I. 46.2, ad 7 A broken hammer and the staff moved by the hand. -/
theorem a_replacement_hammer_can_act_when_its_predecessor_is_absent_unlike_the_staff_in_a_currently_required_order
    (Kind Person : Type)
    (oldHammer currentHammer hand : Person)
    (strike push : Kind)
    (presentAt neededFor : Person → Kind → Prop)
    (caseData : (presentAt currentHammer strike ∧ ¬ presentAt oldHammer strike) ∧ neededFor hand push)
    (essential : ∀ a e, neededFor a e → presentAt a e)
    : (presentAt currentHammer strike ∧ ¬ neededFor oldHammer strike) ∧ presentAt hand push := ⟨⟨caseData.1.1,fun h => caseData.1.2 (essential _ _ h)⟩,essential _ _ caseData.2⟩

/-- ST I. 46.2, ad 8 The scope of the argument from souls. -/
theorem an_eternally_existing_creature_need_not_be_a_human_and_so_does_not_require_eternal_human_generation
    (Person : Type)
    (angel human : Person)
    (creature beginningless belongsToHumanKind : Person → Prop)
    (angelCase : creature angel ∧ beginningless angel ∧ ¬ belongsToHumanKind angel)
    (humanCase : creature human ∧ belongsToHumanKind human)
    (restricted : ∀ x, belongsToHumanKind x → ¬ beginningless x)
    : (¬ beginningless human ∧ (∃ x, creature x ∧ beginningless x)) ∧ ¬ (∀ x, creature x → ¬ beginningless x) := ⟨⟨restricted _ humanCase.2,⟨angel,angelCase.1,angelCase.2.1⟩⟩,fun allCreatures => allCreatures _ angelCase.1 angelCase.2.1⟩

/-- ST I. 46.2, ad 8 The scope of the reference to Algazel. -/
theorem reporting_an_accidental_infinity_of_souls_is_distinct_from_endorsing_it_as_the_authors_own_thesis
    (Kind Person : Type)
    (ghazali ibnSina : Person)
    (infiniteSouls : Kind)
    (expounds objectsTo : Person → Kind → Prop)
    (namedHolder : Kind → Person)
    (exposition : expounds ghazali infiniteSouls)
    (critique : objectsTo ghazali infiniteSouls)
    (attribution : namedHolder infiniteSouls = ibnSina)
    (speakers : ghazali ≠ ibnSina)
    : (expounds ghazali infiniteSouls ∧ objectsTo ghazali infiniteSouls) ∧ (namedHolder infiniteSouls = ibnSina ∧ ¬ (∀ p c, expounds p c → namedHolder c = p)) := ⟨⟨exposition,critique⟩,attribution,fun rule => speakers ((rule _ _ exposition).symm.trans attribution)⟩

end Aquinas.Prima
