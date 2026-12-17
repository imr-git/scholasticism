import Scholasticism.Aquinas.TheOperationsOfASoulAndTheMotionOfTheHeavens

namespace Aquinas.Prima

/-- ST I. 71.1, arg. 1 The limit of water’s own power. -/
theorem the_requirement_of_seed_in_one_kind_excludes_the_sufficiency_of_water_alone_for_every_animal
    (Kind : Type)
    (kind : Kind)
    (needsSeed waterAlone : Kind → Prop)
    (seed : needsSeed kind)
    (absence : ∀ x, waterAlone x → ¬ needsSeed x)
    : ¬ waterAlone kind ∧ ¬ (∀ x, waterAlone x) := by
  have n := fun h => absence _ h seed
  exact ⟨n,fun all => n (all _)⟩

/-- ST I. 71.1, arg. 2 A body moving toward earth. -/
theorem the_sinking_of_a_body_implies_a_terrestrial_predominance_only_under_the_elements_motion_rule
    (Kind : Type)
    (fish : Kind)
    (downward : Kind → Prop)
    (earth water : Kind → Nat)
    (namedFromWater : Kind → Prop)
    (motion : downward fish)
    (heavy : ∀ x, downward x → water x < earth x)
    (inference : ∀ x, namedFromWater x → earth x ≤ water x)
    : water fish < earth fish ∧ ¬ namedFromWater fish := by
  have h := heavy _ motion
  exact ⟨h,fun n => (Nat.not_le_of_lt h) (inference _ n)⟩

/-- ST I. 71.1, arg. 3 An inference from fish to birds. -/
theorem the_air_would_be_the_birds_source_if_every_animals_medium_of_motion_were_its_material_origin
    (Person Kind : Type)
    (bird fish : Person)
    (air water : Kind)
    (habitat origin : Person → Kind)
    (motion : habitat bird = air ∧ habitat fish = water)
    (different : air ≠ water)
    (identity : ∀ x, origin x = habitat x)
    : (origin bird = air ∧ origin fish = water) ∧ origin bird ≠ origin fish := by
  have b := (identity bird).trans motion.1
  have f := (identity fish).trans motion.2
  exact ⟨⟨b,f⟩,fun eq => different (b.symm.trans (eq.trans f))⟩

/-- ST I. 71.1, arg. 4 The seal as a counterexample. -/
theorem the_seal_walks_with_feet_and_thus_defeats_a_universal_reading_of_creeping_as_exclusive_locomotion
    (Kind : Type)
    (seaCalf : Kind)
    (aquatic walksOnLand onlyCreeps : Kind → Prop)
    (caseSeal : aquatic seaCalf ∧ walksOnLand seaCalf)
    (exclusive : ∀ x, onlyCreeps x → ¬ walksOnLand x)
    : (aquatic seaCalf ∧ ¬ onlyCreeps seaCalf) ∧ ¬ (∀ x, aquatic x → onlyCreeps x) := by
  have n := fun h => exclusive _ h caseSeal.2
  exact ⟨⟨caseSeal.1,n⟩,fun all => n (all _ caseSeal.1)⟩

/-- ST I. 71.1, arg. 5 Perfection and sequence. -/
theorem giving_animal_rank_control_of_the_date_of_creation_would_reverse_the_narrated_order_of_the_fifth_and_sixth_days
    (Kind : Type)
    (fish beast : Kind)
    (rank day : Kind → Nat)
    (higher : rank fish < rank beast)
    (days : day fish = 5 ∧ day beast = 6)
    : day fish < day beast ∧ ¬ (∀ x y, rank x < rank y → day y ≤ day x) := by
  have h : day fish < day beast := by omega
  exact ⟨h,fun all => (Nat.not_le_of_lt h) (all _ _ higher)⟩

/-- ST I. 71.1, s. c. Two named sorts of inhabitant. -/
theorem genesis_names_both_swimming_life_and_winged_creatures_under_the_fifth_day_boundary
    (Kind : Type)
    (bird fish : Kind)
    (day : Kind → Nat)
    (flies : Kind → Prop)
    (framing : day bird = 5 ∧ day fish = 5)
    (habitats : flies bird ∧ ¬ flies fish)
    : (day bird = day fish ∧ bird ≠ fish) ∧ ¬ (∀ x y, day x = day y → (flies x ↔ flies y)) := by
  have e := framing.1.trans framing.2.symm
  exact ⟨⟨e,fun eq => habitats.2 (eq ▸ habitats.1)⟩,fun law => habitats.2 ((law _ _ e).1 habitats.1)⟩

/-- ST I. 71.1, co. The middle day and the middle region. -/
theorem the_regions_of_air_and_water_can_be_furnished_on_one_middle_day_through_two_distinct_ways_of_moving
    (Person Kind : Type)
    (bird fish : Person)
    (air water middle : Kind)
    (movesIn adorns : Person → Kind → Prop)
    (belongsTo : Kind → Kind → Prop)
    (flight : movesIn bird air)
    (swimming : movesIn fish water)
    (atmosphere : belongsTo air middle)
    (waters : belongsTo water middle)
    (filling : ∀ x e r, movesIn x e → belongsTo e r → adorns x r)
    (different : air ≠ water)
    : (adorns bird middle ∧ adorns fish middle) ∧ (∃ x y, belongsTo x middle ∧ belongsTo y middle ∧ x ≠ y) := by
  have h := swimmers_and_fliers_furnish_the_middle_region Person Kind bird fish air water middle movesIn belongsTo adorns flight swimming atmosphere waters filling
  exact ⟨h,⟨_,_,atmosphere,waters,different⟩⟩

/-- ST I. 71.1, co. Birds and fish in the waters’ power. -/
theorem the_reading_in_terms_of_productive_power_does_not_date_the_actual_appearance_of_each_bird_and_fish_to_that_same_stage
    (Kind : Type)
    (fifth later : Kind)
    (power actual : Kind → Prop)
    (institution : power fifth)
    (unfolding : ¬ actual fifth)
    (appearance : actual later)
    : (fifth ≠ later ∧ ¬ (∀ t, power t → actual t)) ∧ actual later := by
  have h := Lombard.material_origin_and_actual_appearance_have_distinct_dates fifth later power actual institution unfolding appearance
  exact ⟨h,appearance⟩

/-- ST I. 71.1, ad 1 Material and active principles. -/
theorem an_element_can_be_a_material_principle_of_animal_generation_while_the_ordinary_active_power_is_in_seed
    (Kind : Type)
    (water seed word : Kind)
    (material ordinaryActive firstActive : Kind → Prop)
    (substrate : material water ∧ ¬ ordinaryActive water)
    (reproduction : ordinaryActive seed)
    (institution : firstActive word)
    : (material water ∧ ordinaryActive seed ∧ firstActive word) ∧ seed ≠ water ∧ ¬ (∀ x, material x → ordinaryActive x) := by
  exact ⟨⟨substrate.1,reproduction,institution⟩,fun e => substrate.2 (e ▸ reproduction),fun all => substrate.2 (all _ substrate.1)⟩

/-- ST I. 71.1, ad 2 Quantity in a mixture and fitness for motion. -/
theorem the_element_most_abundant_in_a_body_can_differ_from_the_medium_for_which_its_motion_is_fitted
    (earthMatter waterMatter earthFitness waterFitness : Nat)
    (composition : waterMatter < earthMatter)
    (locomotion : earthFitness < waterFitness)
    : (waterMatter < earthMatter ∧ earthFitness < waterFitness) ∧ ¬ (waterMatter < earthMatter → waterFitness ≤ earthFitness) := by
  exact ⟨⟨composition,locomotion⟩,fun h => (Nat.not_le_of_lt locomotion) (h composition)⟩

/-- ST I. 71.1, ad 3 Air below the firmament. -/
theorem grouping_the_birds_lower_air_with_water_allows_a_shared_origin_without_identical_habitats
    (Kind Person : Type)
    (heaven air water earth : Kind)
    (bird fish : Person)
    (adorned : Kind → Nat)
    (origin dwelling : Person → Kind)
    (first : adorned heaven = 4)
    (middle : adorned air = 5 ∧ adorned water = 5)
    (last : adorned earth = 6)
    (different : air ≠ water)
    (commonSource : origin bird = water ∧ origin fish = water)
    (habitats : dwelling bird = air ∧ dwelling fish = water)
    : (origin bird = origin fish ∧ dwelling bird ≠ dwelling fish) ∧ (adorned (dwelling bird) = adorned (dwelling fish)) ∧ origin bird ≠ dwelling bird := by
  have h := Lombard.birds_and_fish_share_an_origin_and_day_without_thereby_having_the_same_region_of_habitation heaven air water earth adorned bird fish origin dwelling first middle last different commonSource habitats
  exact ⟨h.1,h.2.1,fun e => different (habitats.1.symm.trans (e.symm.trans commonSource.1))⟩

/-- ST I. 71.1, ad 4 Intermediate kinds and the great sea creatures. -/
theorem classifying_a_creature_by_its_greater_aquatic_affinity_can_include_an_intermediate_animal_that_also_walks_on_land
    (Kind : Type)
    (seaCalf : Kind)
    (waterFit landFit : Kind → Nat)
    (aquatic walks : Kind → Prop)
    (comparison : landFit seaCalf < waterFit seaCalf)
    (movement : walks seaCalf)
    (classification : ∀ x, landFit x < waterFit x → aquatic x)
    : (aquatic seaCalf ∧ walks seaCalf) ∧ ¬ (∀ x, aquatic x → ¬ walks x) := by
  have h := classification _ comparison
  exact ⟨⟨h,movement⟩,fun all => all _ h movement⟩

/-- ST I. 71.1, ad 5 Which order determines the fifth day?. -/
theorem the_sequence_of_furnishing_regions_can_place_an_animal_of_lesser_rank_before_one_of_greater_rank
    (middle land fishDate beastDate fishRank beastRank : Nat)
    (regions : middle < land)
    (matchDays : fishDate = middle ∧ beastDate = land)
    (rank : fishRank < beastRank)
    : (fishDate < beastDate ∧ fishRank < beastRank) ∧ ¬ (fishRank < beastRank → beastDate ≤ fishDate) := by
  have h : fishDate < beastDate := by omega
  exact ⟨⟨h,rank⟩,fun all => (Nat.not_le_of_lt h) (all rank)⟩

end Aquinas.Prima
