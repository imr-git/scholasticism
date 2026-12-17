import Scholasticism.Aquinas.CountingTheHeavensAsAWholeAsRegionsAndAsKindsOfVision

namespace Aquinas.Prima

/-- ST I. 69.1, arg. 1 Making and gathering. -/
theorem using_the_imperative_of_making_in_two_narrated_works_does_not_extend_it_to_the_third_without_a_uniformity_premise
    (Kind : Type)
    (light firmament gathering : Kind)
    (inSeries usesMaking : Kind → Prop)
    (precedents : usesMaking light ∧ usesMaking firmament)
    (third : inSeries gathering)
    (uniform : ∀ x, inSeries x → usesMaking x)
    : (usesMaking light ∧ usesMaking firmament ∧ usesMaking gathering) ∧ (¬ usesMaking gathering → ¬ (∀ x, inSeries x → usesMaking x)) := by
  exact ⟨⟨precedents.1,precedents.2,uniform _ third⟩,fun n law => n (law _ third)⟩

/-- ST I. 69.1, arg. 2 Where could the waters go?. -/
theorem a_world_completely_covered_by_water_has_no_previously_dry_receptacle_for_the_gathering_if_such_a_space_is_required
    (Kind : Type)
    (onEarth covered readyAsDryReceptacle : Kind → Prop)
    (coveredWorld : ∀ r, onEarth r → covered r)
    (drySpace : ∀ r, readyAsDryReceptacle r → onEarth r ∧ ¬ covered r)
    : ¬ (∃ r, readyAsDryReceptacle r) := by
  rintro ⟨r,h⟩
  exact (drySpace _ h).2 (coveredWorld _ (drySpace _ h).1)

/-- ST I. 69.1, arg. 3 Two disconnected waters. -/
theorem two_bodies_of_water_without_continuity_defeat_the_single_place_claim_only_if_that_claim_requires_direct_continuity
    (Kind : Type)
    (lake spring : Kind)
    (continuous : Kind → Kind → Prop)
    (onePlace : Prop)
    (different : ¬ continuous lake spring)
    (test : onePlace → (∀ x y, continuous x y))
    : ¬ onePlace ∧ ¬ (∀ x y, continuous x y) := by
  exact ⟨fun h => different (test h lake spring),fun h => different (h _ _)⟩

/-- ST I. 69.1, arg. 4 Natural flow and command. -/
theorem the_ordinary_flow_of_water_would_remove_the_need_for_a_command_only_if_natural_motion_excludes_divine_institution
    (Kind : Type)
    (flow : Kind)
    (natural orderedByCommand : Kind → Prop)
    (observed : natural flow)
    (rule : ∀ x, natural x → ¬ orderedByCommand x)
    : ¬ orderedByCommand flow ∧ (orderedByCommand flow → ¬ (∀ x, natural x → ¬ orderedByCommand x)) := by
  exact ⟨rule _ observed,fun h all => all _ observed h⟩

/-- ST I. 69.1, arg. 5 Earth already mentioned. -/
theorem an_earlier_mention_of_earth_excludes_a_first_occurrence_of_the_word_on_day_three_without_excluding_a_later_naming_in_another_sense
    (firstUse namingDay : Nat)
    (earlier : firstUse < 3)
    (formula : namingDay = 3)
    : firstUse < namingDay ∧ firstUse ≠ namingDay := by
  have h : firstUse < namingDay := formula.symm ▸ earlier
  exact ⟨h,Nat.ne_of_lt h⟩

/-- ST I. 69.1, s. c. Genesis 1:9--13. -/
theorem the_third_day_formula_associates_the_gathering_and_dry_appearance_with_the_same_narrated_work
    (Kind : Type)
    (gathering appearance : Kind)
    (dayOf : Kind → Nat)
    (sameWork : Kind → Kind → Prop)
    (textual : sameWork gathering appearance)
    (closure : dayOf appearance = 3)
    (within : ∀ x y, sameWork x y → dayOf x = dayOf y)
    : dayOf gathering = 3 ∧ dayOf gathering = dayOf appearance := by
  have h := within _ _ textual
  exact ⟨h.trans closure,h⟩

/-- ST I. 69.1, co. Priority without elapsed time. -/
theorem three_ranks_of_formation_can_have_one_temporal_origin_on_the_augustinian_reading_of_the_days
    (Kind : Type)
    (spiritual celestial elemental : Kind)
    (rank began : Kind → Nat)
    (ordered : rank spiritual < rank celestial ∧ rank celestial < rank elemental)
    (createdTogether : began spiritual = began celestial ∧ began celestial = began elemental)
    : (rank spiritual < rank elemental ∧ began spiritual = began elemental) ∧ ¬ (∀ x y, rank x < rank y → began x < began y) := by
  have s := createdTogether.1.trans createdTogether.2
  exact ⟨⟨Nat.lt_trans ordered.1 ordered.2,s⟩,fun law => (Nat.ne_of_lt (law _ _ ordered.1)) createdTogether.1⟩

/-- ST I. 69.1, co. Darkness, the abyss, and dry ground. -/
theorem the_three_reported_bodily_deficiencies_have_different_resolutions_under_the_temporal_reading
    (Kind : Type)
    (sky water land : Kind)
    (resolvesDarkness ordersWaters exposesLand : Kind → Prop)
    (first : resolvesDarkness sky ∧ ¬ exposesLand sky)
    (second : ordersWaters water ∧ ¬ resolvesDarkness water)
    (third : exposesLand land ∧ ¬ ordersWaters land)
    : sky ≠ water ∧ water ≠ land ∧ sky ≠ land := by
  exact ⟨fun e => second.2 (e ▸ first.1),fun e => third.2 (e ▸ second.1),fun e => first.2 (e.symm ▸ third.1)⟩

/-- ST I. 69.1, co. Let dry land appear. -/
theorem removing_the_water_cover_makes_the_land_visible_without_a_new_production_of_its_earthly_substance
    (Kind : Type)
    (land : Kind)
    (covered exposed visible formerly nowCovered existed : Kind → Prop)
    (waters : formerly land)
    (oldCover : ∀ x, formerly x → covered x)
    (gathering : ∀ x, formerly x → ¬ nowCovered x)
    (unveiled : ∀ x, covered x → ¬ nowCovered x → exposed x)
    (seen : ∀ x, exposed x → visible x)
    (prior : existed land)
    : (visible land ∧ existed land) ∧ ¬ nowCovered land := by
  have h := uncovering_dry_land_supplies_the_missing_distinction Kind land covered exposed visible formerly nowCovered waters oldCover gathering unveiled seen
  exact ⟨⟨h,prior⟩,gathering _ waters⟩

/-- ST I. 69.1, co. Two forms and their characteristic acts. -/
theorem the_substantial_forms_supply_the_characteristic_mobility_of_water_and_the_appearance_of_dry_earth_without_a_prior_duration_of_unformed_matter
    (Kind : Type)
    (matter water earth : Kind)
    (date : Kind → Nat)
    (flows exposed : Kind → Prop)
    (origin : date matter = date water ∧ date matter = date earth)
    (aqueous : flows water)
    (dry : exposed earth ∧ ¬ flows earth)
    : (date water = date earth ∧ water ≠ earth) ∧ (flows water ∧ exposed earth) ∧ ¬ (date matter < date water) := by
  exact ⟨⟨origin.1.symm.trans origin.2,fun e => dry.2 (e ▸ aqueous)⟩,⟨aqueous,dry.1⟩,fun h => (Nat.ne_of_lt h) origin.1⟩

/-- ST I. 69.1, ad 1 Why the verb changes. -/
theorem a_change_only_of_location_does_not_require_making_a_new_substance_under_the_bodily_reading
    (Person Kind : Type)
    (before after : Kind)
    (subject place : Kind → Person)
    (continuity : subject before = subject after)
    (relocation : place before ≠ place after)
    : (subject before = subject after ∧ before ≠ after) ∧ ¬ (∀ x y, subject x = subject y → place x = place y) := by
  exact ⟨⟨continuity,fun e => relocation (congrArg place e)⟩,fun law => relocation (law _ _ continuity)⟩

/-- ST I. 69.1, ad 2 Two changes in capacity. -/
theorem enlarging_a_basin_or_reducing_occupied_volume_gives_two_different_ways_to_gather_preexisting_water
    (initialSpace originalVolume newSpace compactVolume : Nat)
    (noRoom : initialSpace < originalVolume)
    (basin : originalVolume ≤ newSpace)
    (condensation : compactVolume ≤ initialSpace)
    : ((originalVolume ≤ newSpace ∧ initialSpace < newSpace) ∧ (compactVolume ≤ initialSpace ∧ compactVolume < originalVolume)) ∧ ¬ (originalVolume ≤ initialSpace) := by
  have h := Lombard.either_added_capacity_or_a_smaller_occupied_volume_can_allow_the_gathered_waters_to_fit initialSpace originalVolume newSpace compactVolume noRoom basin condensation
  exact ⟨h,Nat.not_le_of_lt noRoom⟩

/-- ST I. 69.1, ad 2 What the Red Sea comparison shows. -/
theorem a_shore_lower_than_a_neighboring_sea_does_not_alone_prove_a_steeper_water_surface_out_in_that_sea
    (coast inland seaHere seaThere : Nat)
    (lowLand : inland < seaHere)
    (levelSea : seaHere = seaThere)
    (shore : coast = seaHere)
    : (inland < seaThere ∧ coast = seaThere) ∧ ¬ (seaHere < seaThere ∨ seaThere < seaHere) := by
  exact ⟨⟨levelSea ▸ lowLand,shore.trans levelSea⟩,fun h => h.elim (fun lt => (Nat.ne_of_lt lt) levelSea) (fun lt => (Nat.ne_of_lt lt) levelSea.symm)⟩

/-- ST I. 69.1, ad 2 The initial state on the Augustinian account. -/
theorem creation_in_an_already_gathered_state_does_not_require_a_prior_time_when_water_covered_all_the_land
    (Kind : Type)
    (initial : Kind)
    (time : Kind → Nat)
    (gathered covered : Kind → Prop)
    (first : ∀ s, time initial ≤ time s)
    (arrangement : gathered initial)
    (original : ¬ covered initial)
    : (gathered initial ∧ ¬ covered initial) ∧ ¬ (∃ s, time s < time initial ∧ covered s) := by
  exact ⟨⟨arrangement,original⟩,fun ⟨s,h,_⟩ => (Nat.not_lt_of_ge (first s)) h⟩

/-- ST I. 69.1, ad 3 One ocean and several waters. -/
theorem sharing_a_terminus_in_the_sea_can_connect_distinct_bodies_of_water_through_intermediate_courses
    (Kind : Type)
    (sea first second : Kind)
    (joins : Kind → Kind → Prop)
    (endPoint : ∀ x, joins x sea)
    (connection : ∀ x y, joins x y → joins y x)
    (route : ∀ x y z, joins x y → joins y z → joins x z)
    (names : first ≠ second)
    : (∀ x y, joins x y) ∧ (∃ x y, joins x y ∧ x ≠ y) := by
  have h := Lombard.waters_joined_to_one_sea_form_one_connected_gathering sea joins endPoint connection route
  exact ⟨h,⟨first,second,h _ _,names⟩⟩

/-- ST I. 69.1, ad 4 Land for animals and plants. -/
theorem the_need_for_land_habitable_by_terrestrial_life_adds_an_end_to_the_account_of_waters_natural_motion
    (Kind : Type)
    (land : Kind)
    (supportsLife exposed solarProcess boundedByCommand : Kind → Prop)
    (purpose : supportsLife land)
    (necessary : ∀ r, supportsLife r → exposed r)
    (proximate : solarProcess land)
    (scriptural : boundedByCommand land)
    : (exposed land ∧ boundedByCommand land) ∧ ¬ (∀ r, solarProcess r → ¬ boundedByCommand r) := by
  exact ⟨⟨necessary _ purpose,scriptural⟩,fun rule => rule _ proximate scriptural⟩

/-- ST I. 69.1, ad 4 What it means for elements to do his word. -/
theorem fulfilling_the_command_through_a_natural_power_received_at_institution_preserves_the_waters_own_motion
    (Kind : Type)
    (water : Kind)
    (commanded hasInclination flows fulfils : Kind → Prop)
    (institution : commanded water)
    (gift : ∀ x, commanded x → hasInclination x)
    (exercise : ∀ x, hasInclination x → flows x)
    (obedience : ∀ x, commanded x → flows x → fulfils x)
    : (hasInclination water ∧ flows water ∧ fulfils water) ∧ ¬ (∀ x, flows x → ¬ fulfils x) := by
  have given := gift _ institution
  have movement := exercise _ given
  have h := obedience _ institution movement
  exact ⟨⟨given,movement,h⟩,fun law => law _ movement h⟩

/-- ST I. 69.1, ad 5 What is named in the third day. -/
theorem common_earth_can_include_the_covered_floor_while_earth_as_dry_land_excludes_it
    (Kind : Type)
    (shore floor : Kind)
    (earth dry namedAgainstSea : Kind → Prop)
    (land : earth shore ∧ dry shore)
    (submerged : earth floor ∧ ¬ dry floor)
    (restricted : ∀ x, namedAgainstSea x ↔ earth x ∧ dry x)
    : (namedAgainstSea shore ∧ earth floor ∧ ¬ namedAgainstSea floor) ∧ ¬ (∀ x, earth x → namedAgainstSea x) := by
  have n := fun h => submerged.2 ((restricted _).1 h).2
  exact ⟨⟨(restricted _).2 land,submerged.1,n⟩,fun all => n (all _ submerged.1)⟩

end Aquinas.Prima
