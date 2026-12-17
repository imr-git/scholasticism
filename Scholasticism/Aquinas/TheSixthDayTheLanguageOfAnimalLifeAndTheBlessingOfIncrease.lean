import Scholasticism.Aquinas.TheFifthDayTheMediumOfMotionAndTheSourceOfAnimals

namespace Aquinas.Prima

/-- ST I. 72.1, arg. 1 A living creature and its principle of life. -/
theorem having_a_living_soul_is_compatible_with_the_composite_animals_being_distinct_from_that_which_animates_it
    (Kind : Type)
    (soul animal : Kind)
    (givesLife : Kind → Kind → Prop)
    (part : Kind → Kind → Prop)
    (animates : givesLife soul animal)
    (principle : part soul animal)
    (proper : ∀ x y, part x y → x ≠ y)
    : (givesLife soul animal ∧ soul ≠ animal) ∧ ¬ (∀ x y, givesLife x y → x = y) := by
  have n := proper _ _ principle
  exact ⟨⟨animates,n⟩,fun all => n (all _ _ animates)⟩

/-- ST I. 72.1, arg. 2 Genus and species in the list. -/
theorem a_domestic_quadruped_refutes_a_division_that_makes_domesticated_beasts_disjoint_from_all_quadrupeds
    (Kind : Type)
    (ox : Kind)
    (domestic quadruped : Kind → Prop)
    (cattle : domestic ox)
    (limbs : ∀ x, domestic x → quadruped x)
    : (domestic ox ∧ quadruped ox) ∧ ¬ (∀ x, quadruped x → ¬ domestic x) := by
  have h := limbs _ cattle
  exact ⟨⟨cattle,h⟩,fun all => all _ h cattle⟩

/-- ST I. 72.1, arg. 3 Why is human kind unnamed?. -/
theorem mention_of_a_kind_for_every_being_in_a_kind_would_make_the_human_omission_inconsistent_with_the_narrative
    (Kind : Type)
    (person beast : Kind)
    (hasKind namesKind : Kind → Prop)
    (kinds : hasKind person ∧ hasKind beast)
    (wording : ¬ namesKind person ∧ namesKind beast)
    : (hasKind person ∧ ¬ namesKind person) ∧ ¬ (∀ x, hasKind x → namesKind x) := by
  exact ⟨⟨kinds.1,wording.1⟩,fun all => wording.1 (all _ kinds.1)⟩

/-- ST I. 72.1, arg. 4 A more similar recipient. -/
theorem a_rule_of_explicit_blessing_by_similarity_to_humans_would_require_the_land_animals_blessing_to_be_repeated
    (Kind : Type)
    (fish beast : Kind)
    (affinity : Kind → Nat)
    (explicitBlessing : Kind → Prop)
    (prior : explicitBlessing fish)
    (comparison : affinity fish < affinity beast)
    (rule : ∀ x y, explicitBlessing x → affinity x < affinity y → explicitBlessing y)
    : explicitBlessing beast ∧ (¬ explicitBlessing beast → ¬ (∀ x y, explicitBlessing x → affinity x < affinity y → explicitBlessing y)) := by
  exact ⟨rule _ _ prior comparison,fun n all => n (all _ _ prior comparison)⟩

/-- ST I. 72.1, arg. 5 Which sort of corruption is excluded?. -/
theorem a_kind_requiring_prior_decay_could_not_appear_actually_at_institution_given_the_objectors_total_exclusion_of_decay
    (Kind : Type)
    (kind : Kind)
    (arisesByDecay appears : Kind → Prop)
    (decay : Prop)
    (route : arisesByDecay kind)
    (dependence : ∀ x, arisesByDecay x → appears x → decay)
    (initial : ¬ decay)
    : ¬ appears kind ∧ (∀ x, arisesByDecay x → ¬ appears x) := by
  have n := fun x (h : arisesByDecay x) (a : appears x) => initial (dependence _ h a)
  exact ⟨n _ route,n⟩

/-- ST I. 72.1, arg. 6 Does a dangerous kind have to be later?. -/
theorem the_exclusion_of_actual_harm_in_innocence_excludes_the_creatures_presence_only_if_its_presence_always_harms
    (Kind : Type)
    (creature : Kind)
    (present dangerous harms : Kind → Prop)
    (venom : dangerous creature)
    (innocence : ¬ harms creature)
    (necessity : ∀ x, present x → dangerous x → harms x)
    : ¬ present creature ∧ (present creature → ¬ (∀ x, present x → dangerous x → harms x)) := by
  exact ⟨fun h => innocence (necessity _ h venom),fun h all => innocence (all _ h venom)⟩

/-- ST I. 72.1, s. c. The sixth-day witness. -/
theorem the_command_to_earth_and_the_notice_of_land_animals_in_genesis_are_enclosed_by_the_sixth_day
    (Kind : Type)
    (command creatures closure : Kind)
    (day : Kind → Nat)
    (grouped : Kind → Kind → Prop)
    (textual : grouped command closure ∧ grouped creatures closure)
    (same : ∀ x y, grouped x y → day x = day y)
    (finalDay : day closure = 6)
    : day command = 6 ∧ day creatures = 6 := by
  exact ⟨(same _ _ textual.1).trans finalDay,(same _ _ textual.2).trans finalDay⟩

/-- ST I. 72.1, co. The region named on both days. -/
theorem the_repeated_mention_of_earth_links_the_third_days_distinction_and_the_sixth_days_terrestrial_inhabitants
    (Person Kind : Type)
    (beast : Person)
    (earth third sixth : Kind)
    (rangesIn furnishes : Person → Kind → Prop)
    (distinguishedOn adornedOn corresponds : Kind → Kind → Prop)
    (namesEarth : Kind → Prop)
    (habitat : rangesIn beast earth)
    (inhabitant : ∀ x r, rangesIn x r → furnishes x r)
    (domain : distinguishedOn earth third)
    (animalDay : adornedOn earth sixth)
    (order : ∀ r d e, distinguishedOn r d → adornedOn r e → corresponds e d)
    (wording : namesEarth third ∧ namesEarth sixth)
    : (furnishes beast earth ∧ corresponds sixth third) ∧ (namesEarth third ∧ namesEarth sixth) := by
  have h := terrestrial_animals_complete_the_corresponding_region Person Kind beast earth third sixth rangesIn furnishes distinguishedOn adornedOn corresponds habitat inhabitant domain animalDay order
  exact ⟨h,wording⟩

/-- ST I. 72.1, co. The same two readings for land animals. -/
theorem the_causal_account_of_terrestrial_kinds_can_follow_the_fifth_day_argument_without_requiring_visible_terrestrial_animals_at_the_initial_stage
    (Kind : Type)
    (sixth later : Kind)
    (power actual : Kind → Prop)
    (institution : power sixth)
    (unfolding : ¬ actual sixth)
    (appearance : actual later)
    : sixth ≠ later ∧ (power sixth ∧ actual later) ∧ ¬ (∀ t, power t → actual t) := by
  have h := the_reading_in_terms_of_productive_power_does_not_date_the_actual_appearance_of_each_bird_and_fish_to_that_same_stage Kind sixth later power actual institution unfolding appearance
  exact ⟨h.1.1,⟨institution,h.2⟩,h.1.2⟩

/-- ST I. 72.1, ad 1 The fish in the spring at Bulla Regia. -/
theorem fish_that_anticipate_feeding_supply_an_experimental_counterexample_to_the_universal_denial_of_memory_in_fish
    (Kind : Type)
    (springFish : Kind)
    (fish learned anticipates remembers : Kind → Prop)
    (sample : fish springFish)
    (conditioning : learned springFish ∧ anticipates springFish)
    (criterion : ∀ x, learned x → anticipates x → remembers x)
    : (fish springFish ∧ remembers springFish) ∧ ¬ (∀ x, fish x → ¬ remembers x) := by
  have h := criterion _ conditioning.1 conditioning.2
  exact ⟨⟨sample,h⟩,fun all => all _ sample h⟩

/-- ST I. 72.1, ad 1 Degrees of life and particular skill. -/
theorem a_lower_general_place_in_the_reported_order_of_animal_life_can_coexist_with_superior_skill_in_a_particular_task
    (Kind : Type)
    (bee beast : Kind)
    (general skill : Kind → Nat)
    (rank : general bee < general beast)
    (ability : skill beast < skill bee)
    : (bee ≠ beast ∧ skill beast < skill bee) ∧ ¬ (∀ x y, general x < general y → skill x ≤ skill y) := by
  exact ⟨⟨fun e => (Nat.ne_of_lt rank) (congrArg general e),ability⟩,fun all => (Nat.not_le_of_lt ability) (all _ _ rank)⟩

/-- ST I. 72.1, ad 2 Two ways of reading the quadrupeds. -/
theorem the_quadruped_heading_covers_deer_outside_the_three_narrower_labels_and_can_also_be_a_genus_for_a_short_legged_reptile
    (Kind : Type)
    (deer lizard : Kind)
    (four domestic fierce creeping : Kind → Prop)
    (wild : four deer ∧ ¬ domestic deer ∧ ¬ fierce deer ∧ ¬ creeping deer)
    (reptile : four lizard ∧ creeping lizard)
    : (∃ x, four x ∧ ¬ (domestic x ∨ fierce x ∨ creeping x)) ∧ (∃ x, four x ∧ creeping x) ∧ deer ≠ lizard := by
  exact ⟨⟨_,wild.1,fun h => h.elim wild.2.1 (fun w => w.elim wild.2.2.1 wild.2.2.2)⟩,⟨_,reptile⟩,fun e => wild.2.2.2 (e.symm ▸ reptile.2)⟩

/-- ST I. 72.1, ad 3 Kind and the image. -/
theorem a_rule_of_generation_shared_with_the_other_animals_can_apply_to_humans_without_their_kind_being_named_a_second_time
    (Kind : Type)
    (human other : Kind)
    (reproducesLike namedKind calledImage : Kind → Prop)
    (humanCase : reproducesLike human ∧ calledImage human ∧ ¬ namedKind human)
    (otherCase : reproducesLike other ∧ namedKind other)
    : (reproducesLike human ∧ calledImage human ∧ human ≠ other) ∧ ¬ (∀ x, reproducesLike x → namedKind x) := by
  exact ⟨⟨humanCase.1,humanCase.2.1,fun e => humanCase.2.2 (e.symm ▸ otherCase.2)⟩,fun all => humanCase.2.2 (all _ humanCase.1)⟩

/-- ST I. 72.1, ad 4 A blessing understood and a blessing repeated. -/
theorem the_gift_of_propagation_can_extend_to_a_land_animal_without_repeating_the_formula_already_spoken_over_fish_and_birds
    (Kind : Type)
    (fish beast human : Kind)
    (multiplies repeatedInText : Kind → Prop)
    (early : multiplies fish ∧ repeatedInText fish)
    (land : multiplies beast ∧ ¬ repeatedInText beast)
    (special : multiplies human ∧ repeatedInText human)
    : (multiplies beast ∧ beast ≠ human ∧ beast ≠ fish) ∧ ¬ (∀ x, multiplies x → repeatedInText x) := by
  exact ⟨⟨land.1,fun e => land.2 (e.symm ▸ special.2),fun e => land.2 (e.symm ▸ early.2)⟩,fun all => land.2 (all _ land.1)⟩

/-- ST I. 72.1, ad 5 What was present to decay?. -/
theorem the_absence_of_animal_carrion_precludes_actual_generation_by_that_route_without_excluding_the_same_power_or_other_materials
    (Kind : Type)
    (plantRemains animalRemains : Kind)
    (available actuallyUsed power : Kind → Prop)
    (materials : available plantRemains ∧ ¬ available animalRemains)
    (condition : ∀ x, actuallyUsed x → available x)
    (potential : power animalRemains)
    : (available plantRemains ∧ ¬ actuallyUsed animalRemains ∧ power animalRemains) ∧ ¬ (∀ x, power x → actuallyUsed x) := by
  have n := fun h => materials.2 (condition _ h)
  exact ⟨⟨materials.1,n,potential⟩,fun all => n (all _ potential)⟩

/-- ST I. 72.1, ad 6 Augustine’s workshop. -/
theorem the_injury_of_a_visitor_does_not_entail_that_the_tool_serves_no_purpose_in_the_craftsmans_workshop
    (Kind : Type)
    (tool : Kind)
    (injures serves knownToVisitor : Kind → Prop)
    (accident : injures tool)
    (art : serves tool ∧ ¬ knownToVisitor tool)
    : (injures tool ∧ serves tool) ∧ ¬ (∀ x, injures x → ¬ serves x) ∧ ¬ (∀ x, ¬ knownToVisitor x → ¬ serves x) := by
  exact ⟨⟨accident,art.1⟩,fun all => all _ accident art.1,fun all => all _ art.2 art.1⟩

/-- ST I. 72.1, ad 6 Ordered use before the fall. -/
theorem a_creatures_continuing_nature_before_and_after_the_fall_is_compatible_with_harm_arising_only_in_the_later_condition
    (Kind : Type)
    (innocence fallen : Kind)
    (existsAt harms orderedUse : Kind → Prop)
    (original : existsAt innocence)
    (originalOrder : orderedUse innocence)
    (safeguard : ∀ t, orderedUse t → ¬ harms t)
    (injury : harms fallen)
    (continuing : existsAt fallen)
    : (innocence ≠ fallen ∧ ¬ (∀ t, existsAt t → harms t)) ∧ (existsAt fallen ∧ harms fallen ∧ ¬ orderedUse fallen) := by
  have h := the_thorns_in_a_cultivated_field_can_become_penal_for_a_person_without_the_first_creation_of_their_kind_at_the_fall Kind innocence fallen existsAt harms original (safeguard _ originalOrder) injury continuing
  exact ⟨h.1,h.2.1,h.2.2,fun ordered => safeguard _ ordered injury⟩

end Aquinas.Prima
