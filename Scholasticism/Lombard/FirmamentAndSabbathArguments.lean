import Scholasticism.Lombard.MatterLightAndWordArguments
namespace Lombard

/-- II.14.4 §§1–3. SCTA pll2d14c4-d1e3519, pll2d14c4-d1e3540, pll2d14c4-d1e3543, pll2d14c4-d1e3550. What Augustinian and Bedan accounts affirm in common underdetermines the mechanism. -/
theorem affirming_upper_waters_leaves_their_mode_of_suspension_open {Reading : Type}
    (bedan augustinian : Reading)
    (water solid drops : Reading → Prop)
    (ice : solid bedan)
    (vapor : drops augustinian)
    (solidAccount : ∀ r, solid r → water r)
    (vaporAccount : ∀ r, drops r → water r)
    (alternatives : ¬ solid augustinian ∧ ¬ drops bedan) :
    (water bedan ∧ water augustinian) ∧ (¬ (∀ r, water r → solid r) ∧ ¬ (∀ r, water r → drops r)) := by
  have bedanWater := solidAccount bedan ice
  have augustinianWater := vaporAccount augustinian vapor
  exact ⟨⟨bedanWater, augustinianWater⟩, fun h => alternatives.1 (h augustinian augustinianWater), fun h => alternatives.2 (h bedan bedanWater)⟩

/-- II.14.5 §2. SCTA pll2d14c5-d1e3531. A boundary common to both astronomical readings does not discriminate between motion and rest. -/
theorem a_firm_boundary_can_be_common_to_both_accounts_of_motion {Reading : Type}
    (moving still : Reading)
    (limit turns : Reading → Prop)
    (boundary : limit moving ∧ limit still)
    (motion : turns moving)
    (rest : ¬ turns still) :
    ¬ (∀ r, limit r → turns r) ∧ ¬ (∀ r, limit r → ¬ turns r) := by
  exact ⟨fun h => rest (h still boundary.2), fun h => h moving boundary.1 motion⟩

/-- II.14.8 §2. SCTA pll2d14c8-d1e3520. Common connection with the great sea reconciles the singular gathering with multiple branches. -/
theorem waters_joined_to_one_sea_form_one_connected_gathering {Basin : Type}
    (ocean : Basin)
    (joins : Basin → Basin → Prop)
    (common : ∀ b, joins b ocean)
    (symmetric : ∀ x y, joins x y → joins y x)
    (transitive : ∀ x y z, joins x y → joins y z → joins x z) :
    ∀ x y, joins x y := by
  intro x y
  exact transitive x ocean y (common x) (symmetric y ocean (common y))

/-- II.14.11, recalling II.13.3 and 5 §3. SCTA pll2d14c10-d1e3519, pll2d14c10-d1e3531. The prior created light and the later solar mark have different temporal roles. -/
theorem stellar_signs_dating_from_the_fourth_day_cannot_mark_the_earlier_first_light {Luminary : Type}
    (light sun : Luminary)
    (formed : Luminary → Nat)
    (sunMark : Nat → Prop)
    (sequence : formed light < formed sun)
    (requiresSun : ∀ t, sunMark t → formed sun ≤ t) :
    light ≠ sun ∧ ¬ sunMark (formed light) := by
  refine ⟨a_light_made_before_the_sun_is_distinct_from_the_later_luminary light sun formed sequence, ?_⟩
  intro mark
  exact Nat.not_le_of_lt sequence (requiresSun _ mark)

/-- II.15.3. SCTA pll2d15c3-d1e3519, pll2d15c3-d1e3530. The explanation locates harm after sin while allowing the creature itself to precede sin. -/
theorem becoming_harmful_after_the_fall_does_not_date_the_creation_of_the_animal {Time : Type}
    (innocence fallen : Time)
    (existsAt harmful : Time → Prop)
    (prior : existsAt innocence)
    (safe : ¬ harmful innocence)
    (later : harmful fallen) :
    innocence ≠ fallen ∧ ¬ (∀ t, existsAt t → harmful t) := by
  exact ⟨fun e => safe (e ▸ later), fun h => safe (h innocence prior)⟩

/-- II.15.4 and 6 §1. SCTA pll2d15c4-d1e3519, pll2d15c4-d1e3531, pll2d15c6-d1e3522. An original potential and a later appearance need different temporal predicates. -/
theorem material_origin_and_actual_appearance_have_distinct_dates {Time : Type}
    (first later : Time)
    (potential actual : Time → Prop)
    (seed : potential first)
    (deferred : ¬ actual first)
    (appearance : actual later) :
    first ≠ later ∧ ¬ (∀ t, potential t → actual t) := by
  exact ⟨fun e => deferred (e ▸ appearance), fun h => deferred (h first seed)⟩

/-- II.15.6 §2. SCTA pll2d15c6-d1e3542, pll2d15c6-d1e3546, pll2d15c6-d1e3561, pll2d15c6-d1e3573. The time of a sentence and that of its object can differ independently. -/
theorem successive_acts_of_narration_do_not_require_successive_acts_of_creation {Work Time : Type}
    (one two : Work)
    (told made : Work → Time)
    (speech : told one ≠ told two)
    (simultaneous : made one = made two) :
    ¬ (∀ x y, told x ≠ told y → made x ≠ made y) := by
  intro transfer
  exact transfer one two speech simultaneous

/-- II.15.9 §2 and 10 §1. SCTA pll2d15c9-d1e3542, pll2d15c10-d1e3519. The dedication analogy supplies an act of blessing within cessation of the institution of new kinds. -/
theorem dedicating_an_existing_work_is_a_work_without_creating_a_new_kind {Work : Type}
    (blessing : Work)
    (dedicates onSeventh institutes : Work → Prop)
    (sanctifying : dedicates blessing)
    (dedication : ∀ w, dedicates w → onSeventh w)
    (rest : ∀ w, onSeventh w → ¬ institutes w) :
    ∃ w, dedicates w ∧ onSeventh w ∧ ¬ institutes w := by
  have occurs := dedication blessing sanctifying
  exact ⟨blessing, sanctifying, occurs, rest blessing occurs⟩

/-- II.15 c.9 §1. Each creature is good and the whole displays a beauty constituted by their order. SCTA pll2d15c9-d1e3519. -/
theorem the_goodness_of_the_whole_can_include_an_order_that_no_member_has_in_isolation {Thing : Type}
    (whole first second : Thing)
    (partOf : Thing → Thing → Prop)
    (good : Thing → Prop)
    (orderedTogether : Thing → Thing → Prop)
    (memberOne : partOf first whole)
    (memberTwo : partOf second whole)
    (partsGood : ∀ x, partOf x whole → good x)
    (orderliness : orderedTogether first second)
    (between : ∀ x, ¬ orderedTogether x x) :
    good first ∧ good second ∧ first ≠ second ∧ (∃ x y, partOf x whole ∧ partOf y whole ∧ orderedTogether x y) := by
  have different : first ≠ second := fun same => between second (same ▸ orderliness)
  exact ⟨partsGood first memberOne, partsGood second memberTwo, different, ⟨first, second, memberOne, memberTwo, orderliness⟩⟩

/-- II.15. The sustaining power of the Creator explains why the Sabbath rest cannot exclude ongoing activity. SCTA pl-l2d15c7-d1e121. -/
theorem continued_subsistence_of_any_created_kind_requires_continued_divine_sustaining_activity_on_the_stated_premise {Kind Stage : Type}
    (creatureKind : Kind)
    (sabbath : Stage)
    (subsists sustained established : Kind → Stage → Prop)
    (existence : subsists creatureKind sabbath)
    (dependence : ∀ k t, subsists k t → sustained k t)
    (rest : ∀ k, ¬ established k sabbath) :
    (sustained creatureKind sabbath ∧ ¬ established creatureKind sabbath) ∧ ¬ (∀ k, ¬ sustained k sabbath) := by
  have governance := dependence creatureKind sabbath existence
  exact ⟨⟨governance, rest creatureKind⟩, fun stopped => stopped creatureKind governance⟩

/-- II.15 c.6 §1. The author records a simultaneous-creation reading with both initially formed kinds and kinds initially present in material causes. SCTA pll2d15c6-d1e3522. -/
theorem the_simultaneous_creation_reading_requires_both_initial_forms_and_later_formed_kinds {Kind Time : Type}
    (heavens plants : Kind)
    (first later : Time)
    (material formed : Kind → Time → Prop)
    (stars : formed heavens first)
    (seeds : material plants first)
    (deferred : ¬ formed plants first)
    (sprouting : formed plants later) :
    first ≠ later ∧ heavens ≠ plants ∧ (∃ k, formed k first) ∧ (∃ k, material k first ∧ ¬ formed k first ∧ formed k later) := by
  have stages := material_origin_and_actual_appearance_have_distinct_dates first later (material plants) (formed plants) seeds deferred sprouting
  exact ⟨stages.1, fun same => deferred (same ▸ stars), ⟨heavens, stars⟩, ⟨plants, seeds, deferred, sprouting⟩⟩

/-- II.14. The historical crystal example supplies a counterexample to a blanket impossibility thesis, although its properties cannot by themselves prove that a different item has the same material origin. SCTA pll2d14c3-d1e3518. -/
theorem the_crystal_analogy_tests_an_impossibility_claim_without_identifying_the_matter_of_the_firmament {Thing : Type}
    (crystal firmament : Thing)
    (fromWater firm clear : Thing → Prop)
    (exampleOrigin : fromWater crystal)
    (exampleQuality : firm crystal ∧ clear crystal)
    (targetQuality : firm firmament ∧ clear firmament)
    (distinct : firmament ≠ crystal) :
    ¬ (∀ x, fromWater x → ¬ (firm x ∧ clear x)) ∧ (∃ proposed : Thing → Prop, proposed crystal ∧ ¬ proposed firmament ∧ firm firmament ∧ clear firmament) := by
  exact ⟨fun impossibility => impossibility crystal exampleOrigin exampleQuality, ⟨fun x => x = crystal, rfl, distinct, targetQuality⟩⟩

/-- II.14. Augustine distinguishes the scriptural authors’ knowledge from the teaching the Spirit intends to communicate for salvation. Literal Genesis II.9.20 gives the argument; the SCTA inline reference reads n.30. SCTA pll2d14c5-d1e3519. -/
theorem knowledge_of_the_shape_of_heaven_does_not_require_scripture_to_teach_it_under_the_stated_saving_purpose {Question : Type}
    (shape : Question)
    (knownToAuthors taughtForSalvation servesSavingEnd : Question → Prop)
    (knowledge : knownToAuthors shape)
    (intention : ∀ x, taughtForSalvation x → servesSavingEnd x)
    (scope : ¬ servesSavingEnd shape) :
    (knownToAuthors shape ∧ ¬ taughtForSalvation shape) ∧ ¬ (∀ x, knownToAuthors x → taughtForSalvation x) ∧ ¬ (∀ x, ¬ taughtForSalvation x → ¬ knownToAuthors x) := by
  have omitted : ¬ taughtForSalvation shape := fun included => scope (intention shape included)
  exact ⟨⟨knowledge, omitted⟩, fun completeness => omitted (completeness shape knowledge), fun ignorance => ignorance shape omitted knowledge⟩

/-- II.15. The repetition of seven weekday positions does not identify a later individual day with the earlier one. Count elapsed days and use remainder modulo seven for the weekday position. SCTA pll2d15c10-d1e3531. -/
theorem a_new_calendar_day_after_any_positive_number_of_weeks_has_the_same_position_in_the_seven_day_cycle
    (day weeks : Nat)
    (positive : 0 < weeks) :
    (day + 7 * weeks) % 7 = day % 7 ∧ day < day + 7 * weeks := by
  omega

/-- II.15. Lombard also reads completion on the seventh day as recognition of the work already consummated, after discussing the distinctive work of blessing. SCTA pll2d15c10-d1e3536. -/
theorem reading_completion_as_recognition_of_an_already_finished_work_is_compatible_with_the_seventh_days_blessing {Work : Type}
    (blessing recognition : Work)
    (dedicates onSeventh institutes observesFinished : Work → Prop)
    (sanctifying : dedicates blessing)
    (dedication : ∀ w, dedicates w → onSeventh w)
    (rest : ∀ w, onSeventh w → ¬ institutes w)
    (observing : observesFinished recognition)
    (seventh : onSeventh recognition) :
    (∃ w, dedicates w ∧ onSeventh w ∧ ¬ institutes w) ∧ (observesFinished recognition ∧ ¬ institutes recognition) ∧ ¬ (∀ w, onSeventh w → institutes w) := by
  have consecration := dedicating_an_existing_work_is_a_work_without_creating_a_new_kind blessing dedicates onSeventh institutes sanctifying dedication rest
  exact ⟨consecration, ⟨observing, rest recognition seventh⟩, fun every => rest recognition seventh (every recognition seventh)⟩

/-- II.14. The conjecture of an already extended original mass is compatible with both accounts of the waters above the firmament. An origin proposed in II.12 does not decide whether they remain solid or in fine drops. SCTA pll2d14c4-d1e3519. -/
theorem an_account_of_where_upper_waters_came_from_does_not_choose_a_mechanism_for_their_suspension {Reading : Type}
    (bedan augustinian : Reading)
    (fromRare water solid drops : Reading → Prop)
    (both : fromRare bedan ∧ fromRare augustinian)
    (ice : solid bedan)
    (vapor : drops augustinian)
    (solidAccount : ∀ r, solid r → water r)
    (vaporAccount : ∀ r, drops r → water r)
    (alternatives : ¬ solid augustinian ∧ ¬ drops bedan) :
    (water bedan ∧ water augustinian) ∧ ¬ (∀ r, fromRare r → solid r) ∧ ¬ (∀ r, fromRare r → drops r) := by
  have accounts := affirming_upper_waters_leaves_their_mode_of_suspension_open bedan augustinian water solid drops ice vapor solidAccount vaporAccount alternatives
  exact ⟨accounts.1, fun rule => alternatives.1 (rule augustinian both.2), fun rule => alternatives.2 (rule bedan both.1)⟩

/-- II.15. Augustine’s sentence about Scripture’s successive telling belongs to the same discussion as his analogy of voice and word in I.15.29. Natural priority can govern the order of narration where the maker forms matter and form together. SCTA pll2d15c6-d1e3546. SCTA pll2d15c6-d1e3561. -/
theorem the_order_of_mosess_account_can_follow_material_origin_even_when_material_and_form_are_concreated {Thing : Type}
    (material formed : Thing)
    (fromMaterial : Thing → Thing → Prop)
    (made told : Thing → Nat)
    (formation : fromMaterial formed material)
    (asymmetry : ¬ fromMaterial material formed)
    (concreation : made material = made formed)
    (orderOfTelling : told material < told formed) :
    (material ≠ formed ∧ made material = made formed) ∧ (told material < told formed ∧ ¬ (∀ x y, told x ≠ told y → made x ≠ made y)) ∧ ¬ (∀ x y, fromMaterial y x → made x < made y) := by
  have origin := origin_from_a_material_element_does_not_require_an_earlier_time_than_the_formed_thing material formed fromMaterial made formation asymmetry concreation
  have distinctTimes : told material ≠ told formed := Nat.ne_of_lt orderOfTelling
  have wording := successive_acts_of_narration_do_not_require_successive_acts_of_creation material formed told made distinctTimes origin.1.2
  exact ⟨origin.1, ⟨orderOfTelling, wording⟩, origin.2⟩

/-- II.15. Genesis narrates the furnishing of the world before humanity exercises dominion in it. An earlier narrative position is therefore distinct from priority in dignity. SCTA pll2d15c5-d1e3519. -/
theorem the_one_for_whom_the_world_is_prepared_can_be_described_last_while_holding_priority_in_dignity {Creature : Type}
    (human world : Creature)
    (position : Creature → Nat)
    (preparedFor governs preferred : Creature → Creature → Prop)
    (story : position world < position human)
    (provision : preparedFor world human)
    (office : ∀ x y, preparedFor y x → governs x y)
    (rank : ∀ x y, governs x y → preferred x y)
    (strict : ∀ x y, preferred x y → ¬ preferred y x) :
    governs human world ∧ preferred human world ∧ ¬ preferred world human ∧ ¬ (∀ x y, position x < position y → preferred x y) := by
  have rule := office human world provision
  have higher := rank human world rule
  have reverseAbsent := strict human world higher
  exact ⟨rule,higher,reverseAbsent,fun always => reverseAbsent (always world human story)⟩

/-- II.15. The letter and wider ecclesial reception give Lombard reasons for presenting the six-day exposition first. Augustine’s reading supplies a counterexample to the stronger claim that successive narration itself requires separate acts of making. SCTA pll2d15c5-d1e3545. -/
theorem preferring_the_six_day_reading_for_exposition_does_not_make_order_of_speech_decisive_for_time_of_creation {Work Time Reading : Type}
    (one two : Work)
    (told made : Work → Time)
    (successive simultaneous : Reading)
    (letterFavours widelyApproved taughtFirst compatible : Reading → Prop)
    (ordered : told one ≠ told two)
    (together : made one = made two)
    (literal : letterFavours successive)
    (received : widelyApproved successive)
    (method : ∀ r, letterFavours r → widelyApproved r → taughtFirst r)
    (alternative : compatible simultaneous)
    (distinct : successive ≠ simultaneous) :
    taughtFirst successive ∧ (∃ r, compatible r ∧ r ≠ successive) ∧ ¬ (∀ x y, told x ≠ told y → made x ≠ made y) := by
  have distinction := successive_acts_of_narration_do_not_require_successive_acts_of_creation one two told made ordered together
  exact ⟨method successive literal received,⟨simultaneous,alternative,Ne.symm distinct⟩,distinction⟩

/-- II.15. Augustine distinguishes the goods of creation as natures from the order in which comparison can make a good more appreciable. A suitably placed contrast does not turn the defect compared into an added good substance. SCTA pll2d15c9-d1e3519. -/
theorem an_ordered_contrast_can_commend_a_good_without_making_the_evil_used_for_comparison_a_good_nature {Object : Type}
    (health wound : Object)
    (positiveCreatedGood goodInItself orderedWith morePraised privation : Object → Prop)
    (created : positiveCreatedGood health)
    (good : ∀ x, positiveCreatedGood x → goodInItself x)
    (defect : privation wound)
    (noSubstance : ∀ x, privation x → ¬ goodInItself x)
    (place : orderedWith wound)
    (comparison : ∀ x, orderedWith x → privation x → morePraised health) :
    (goodInItself health ∧ morePraised health) ∧ (orderedWith wound ∧ ¬ goodInItself wound) ∧ ¬ (∀ x, orderedWith x → goodInItself x) := by
  have favorable := comparison wound place defect
  have missing := noSubstance wound defect
  exact ⟨⟨good health created,favorable⟩,⟨place,missing⟩,fun transfer => missing (transfer wound place)⟩

/-- II.14. Genesis identifies a divider with waters on either side. The reading of the divider specifically as the starry heaven uses further evidence. The weaker spatial wording alone admits both a lower and an upper proposed divider. SCTA pll2d14c1-d1e3519. SCTA pll2d14c2-d1e3518. -/
theorem the_division_of_the_waters_requires_a_middle_boundary_but_its_identification_with_the_starry_heaven_adds_a_premise
    (low air stars upper : Nat)
    (levels : low < air ∧ air < stars ∧ stars < upper) :
    (low < air ∧ air < upper) ∧ (low < stars ∧ stars < upper) ∧ ¬ (∀ h, low < h → h < upper → h = stars) := by
  have lowStars := Nat.lt_trans levels.1 levels.2.1
  have highAir := Nat.lt_trans levels.2.1 levels.2.2
  exact ⟨⟨levels.1,highAir⟩,⟨lowStars,levels.2.2⟩,fun only => (Nat.ne_of_lt levels.2.1) (only air levels.1 highAir)⟩

/-- II.14. Augustine I.12.26 and Bede on Genesis 1:9 consider cavities receiving water and a rarer watery covering occupying less space when condensed. The possibilities change different terms in the condition for fitting the water into a gathering place. SCTA pll2d14c8-d1e3520. -/
theorem either_added_capacity_or_a_smaller_occupied_volume_can_allow_the_gathered_waters_to_fit
    (initialSpace originalVolume newSpace compactVolume : Nat)
    (noRoom : initialSpace < originalVolume)
    (basin : originalVolume ≤ newSpace)
    (condensation : compactVolume ≤ initialSpace) :
    (originalVolume ≤ newSpace ∧ initialSpace < newSpace) ∧ (compactVolume ≤ initialSpace ∧ compactVolume < originalVolume) := by
  omega

/-- II.14. Bede distinguishes seeing land once uncovered and conditions suitable for vegetation once the waterlogged earth dries. The fact of emergence by itself is not a premise that the soil is already suitable. SCTA pl-l2d14c7-d1e119. SCTA pl-l2d14c7-d1e129. -/
theorem the_exposure_of_the_earth_and_its_new_fitness_for_growth_are_distinct_effects_of_the_gathering {Stage : Type}
    (sodden dry : Stage)
    (uncovered saturated visible suitable : Stage → Prop)
    (beforeDrying : uncovered sodden ∧ saturated sodden)
    (afterDrying : uncovered dry ∧ ¬ saturated dry)
    (appearance : ∀ t, uncovered t → visible t)
    (unsuitable : ∀ t, saturated t → ¬ suitable t)
    (prepared : ∀ t, uncovered t → ¬ saturated t → suitable t) :
    (visible sodden ∧ ¬ suitable sodden) ∧ (visible dry ∧ suitable dry) ∧ ¬ (∀ t, visible t → suitable t) := by
  have exposed := appearance sodden beforeDrying.1
  have unfit := unsuitable sodden beforeDrying.2
  exact ⟨⟨exposed,unfit⟩,⟨appearance dry afterDrying.1,prepared dry afterDrying.1 afterDrying.2⟩,fun rule => unfit (rule sodden exposed)⟩

/-- II.14. A connected gathering can coexist with many branches in both space-making proposals. Its connectedness cannot distinguish a difference in capacity from a difference in occupied volume. SCTA pll2d14c8-d1e3520. -/
theorem connection_of_the_waters_into_one_gathering_does_not_decide_between_bedes_two_accounts_of_the_space_they_occupy {Basin : Type}
    (ocean : Basin)
    (joins : Basin → Basin → Prop)
    (initialSpace originalVolume newSpace compactVolume : Nat)
    (noRoom : initialSpace < originalVolume)
    (basin : originalVolume ≤ newSpace)
    (condensation : compactVolume ≤ initialSpace)
    (common : ∀ x, joins x ocean)
    (symmetric : ∀ x y, joins x y → joins y x)
    (transitive : ∀ x y z, joins x y → joins y z → joins x z) :
    (∀ x y, joins x y) ∧ (originalVolume ≤ newSpace ∧ initialSpace < newSpace) ∧ (compactVolume ≤ initialSpace ∧ compactVolume < originalVolume) := by
  have geometry := either_added_capacity_or_a_smaller_occupied_volume_can_allow_the_gathered_waters_to_fit initialSpace originalVolume newSpace compactVolume noRoom basin condensation
  have unity := waters_joined_to_one_sea_form_one_connected_gathering ocean joins common symmetric transitive
  exact ⟨unity,geometry⟩

/-- II.14. In Hugh and Lombard four regions are distinguished before they are furnished. Air and water receive their respective creatures on the same fifth day. Genesis 1:14 gives the fourth day’s luminaries. SCTA pll2d14c9-d1e3520, pll2d14c9-d1e3532. SCTA pll2d14c9-d1e3535. -/
theorem the_three_days_of_adornment_can_furnish_four_distinct_regions_because_air_and_water_receive_their_ornaments_on_one_day {Region : Type}
    (heaven air water earth : Region)
    (adorned : Region → Nat)
    (first : adorned heaven = 4)
    (middle : adorned air = 5 ∧ adorned water = 5)
    (last : adorned earth = 6)
    (different : air ≠ water) :
    (adorned heaven < adorned air ∧ adorned water < adorned earth) ∧ (air ≠ water ∧ adorned air = adorned water) ∧ ¬ (∀ x y, adorned x = adorned y → x = y) := by
  have shared := middle.1.trans middle.2.symm
  have upper : adorned heaven < adorned air := by omega
  have lower : adorned water < adorned earth := by omega
  exact ⟨⟨upper,lower⟩,⟨different,shared⟩,fun unique => different (unique air water shared)⟩

/-- II.15. The fifth day assigns birds and fishes to distinct regions and traces both to the waters. Hugh I.1.26 uses the birds as a counterexample to making the region adorned identical with the material of origin in every case. SCTA pll2d15c1-d1e3520. -/
theorem birds_and_fish_share_an_origin_and_day_without_thereby_having_the_same_region_of_habitation {Region : Type}
    (heaven air water earth : Region)
    (adorned : Region → Nat) {Creature : Type}
    (bird fish : Creature)
    (origin dwelling : Creature → Region)
    (first : adorned heaven = 4)
    (middle : adorned air = 5 ∧ adorned water = 5)
    (last : adorned earth = 6)
    (different : air ≠ water)
    (commonSource : origin bird = water ∧ origin fish = water)
    (habitats : dwelling bird = air ∧ dwelling fish = water) :
    (origin bird = origin fish ∧ dwelling bird ≠ dwelling fish) ∧ (adorned (dwelling bird) = adorned (dwelling fish)) ∧ ¬ (∀ x, origin x = dwelling x) := by
  have regions := the_three_days_of_adornment_can_furnish_four_distinct_regions_because_air_and_water_receive_their_ornaments_on_one_day heaven air water earth adorned first middle last different
  have distinctHome : dwelling bird ≠ dwelling fish := fun same => different (habitats.1.symm.trans (same.trans habitats.2))
  have day : adorned (dwelling bird) = adorned (dwelling fish) := by simpa [habitats.1,habitats.2] using regions.2.1.2
  have differentOrigin : origin bird ≠ dwelling bird := fun same => different (habitats.1.symm.trans (same.symm.trans commonSource.1))
  exact ⟨⟨commonSource.1.trans commonSource.2.symm,distinctHome⟩,day,fun rule => differentOrigin (rule bird)⟩

/-- II.14. The reported human origin from the earth and location in it contrast with a distinct end. Hugh profiles the human being as the one for whom the earth was made and refers the end to the Creator; the Master’s text says the human is for heaven. SCTA pll2d14c9-d1e3535. -/
theorem origin_from_earth_and_an_earthly_habitation_do_not_make_the_earth_the_end_of_human_creation {Creature Place : Type}
    (human : Creature)
    (earth heaven : Place)
    (origin dwelling endOf : Creature → Place)
    (madeFrom : origin human = earth)
    (dwells : dwelling human = earth)
    (endGiven : endOf human = heaven)
    (different : earth ≠ heaven) :
    (origin human = dwelling human ∧ endOf human ≠ dwelling human) ∧ ¬ (∀ x, origin x = dwelling x → endOf x = dwelling x) := by
  have localStanding := madeFrom.trans dwells.symm
  have further : endOf human ≠ dwelling human := fun same => different (dwells.symm.trans (same.symm.trans endGiven))
  exact ⟨⟨localStanding,further⟩,fun universal => further (universal human localStanding)⟩

/-- II.14. The earlier distinction between night and total darkness helps read the accommodation in Augustine II.13.27. The animal unable to bear sunlight need not be unable to tolerate the lesser light of a star-lit night. SCTA pll2d14c9-d1e3535. -/
theorem augustines_milder_night_can_serve_the_night_worker_and_the_animal_that_cannot_tolerate_sunlight {Luminary Time Creature : Type}
    (primitive sun : Luminary)
    (formed : Luminary → Nat)
    (early later : Time)
    (night totalDarkness starlit : Time → Prop)
    (worker animal : Creature)
    (canUseNightlight enduresSunlight needsNightWork : Creature → Prop)
    (earlyLight : formed primitive < formed sun)
    (both : night early ∧ night later)
    (starless : totalDarkness early)
    (laterStars : starlit later)
    (illumination : ∀ t, starlit t → ¬ totalDarkness t)
    (labor : needsNightWork worker)
    (benefit : ∀ c, needsNightWork c → canUseNightlight c)
    (temperate : canUseNightlight animal)
    (sunHurts : ¬ enduresSunlight animal) :
    (night later ∧ ¬ totalDarkness later) ∧ (canUseNightlight worker ∧ canUseNightlight animal ∧ ¬ enduresSunlight animal) ∧ ¬ (∀ c, canUseNightlight c → enduresSunlight c) := by
  have darkness := the_early_night_without_stars_and_the_later_star_lit_night_block_an_identification_of_night_with_total_darkness primitive sun formed early later night totalDarkness starlit earlyLight both starless laterStars illumination
  exact ⟨darkness.2.1,⟨benefit worker labor,temperate,sunHurts⟩,fun rule => sunHurts (rule animal temperate)⟩

/-- II.14. The Master gives two comparative reasons why heaven is furnished first: priority of formation and preeminence in beauty. This is a reason offered for the order of the regions, not a rule that making any object earlier makes it more excellent. SCTA pll2d14c9-d1e3535. -/
theorem the_precedence_of_heavens_adornment_uses_both_its_prior_formation_and_the_rank_assigned_to_it {Region : Type}
    (heaven other : Region)
    (formed furnished : Region → Nat)
    (surpasses : Region → Region → Prop)
    (earlier : formed heaven < formed other)
    (rank : surpasses heaven other)
    (strict : ∀ x y, surpasses x y → ¬ surpasses y x)
    (sequence : ∀ x y, formed x < formed y → surpasses x y → furnished x < furnished y) :
    (furnished heaven < furnished other ∧ ¬ surpasses other heaven) ∧ ¬ (furnished other < furnished heaven) ∧ heaven ≠ other := by
  have order := sequence heaven other earlier rank
  have distinct : heaven ≠ other := fun same => Nat.lt_irrefl _ (same ▸ earlier)
  exact ⟨⟨order,strict heaven other rank⟩,Nat.not_lt.mpr (Nat.le_of_lt order),distinct⟩

/-- II.15. The Septuagint and Augustine date completion to the sixth day. The Hebrew text and the Vulgate put the verb on the seventh. Both locate cessation on the seventh, and the Master sets the sixth-day reading alongside Genesis 1:31. SCTA pll2d15c8-d1e3519. -/
theorem the_two_readings_of_genesis_change_the_day_named_for_completion_while_leaving_the_day_of_rest_fixed {Reading Day : Type}
    (greek hebrew : Reading)
    (sixth seventh : Day)
    (completes rests : Reading → Day)
    (different : sixth ≠ seventh)
    (sixthText : completes greek = sixth)
    (seventhText : completes hebrew = seventh)
    (cessation : rests greek = seventh ∧ rests hebrew = seventh) :
    (rests greek = rests hebrew ∧ completes greek ≠ completes hebrew) ∧ (completes hebrew = rests hebrew ∧ completes greek ≠ rests greek) ∧ greek ≠ hebrew := by
  have days : completes greek ≠ completes hebrew := fun eq => different (sixthText.symm.trans (eq.trans seventhText))
  have apart : completes greek ≠ rests greek := fun eq => different (sixthText.symm.trans (eq.trans cessation.1))
  exact ⟨⟨cessation.1.trans cessation.2.symm,days⟩,⟨seventhText.trans cessation.2.symm,apart⟩,fun eq => days (congrArg completes eq)⟩

/-- II.15. Bede and the Master compare blessing the work on day seven with Solomon’s dedication of an already built temple. This makes the seventh-day attribution compatible with the preceding completion of the kinds. SCTA pll2d15c9-d1e3542. -/
theorem the_seventh_day_reading_can_include_a_blessing_of_what_was_already_complete_in_its_kinds_on_the_sixth {Work Kind : Type}
    (blessing : Work)
    (dedicates onSeventh institutes : Work → Prop)
    (belongToWhole completeBySixth : Kind → Prop)
    (sanctifying : dedicates blessing)
    (dedication : ∀ w, dedicates w → onSeventh w)
    (rest : ∀ w, onSeventh w → ¬ institutes w)
    (finished : ∀ k, belongToWhole k → completeBySixth k) :
    (∀ k, belongToWhole k → completeBySixth k) ∧ (∃ w, dedicates w ∧ onSeventh w ∧ ¬ institutes w) ∧ ¬ (∀ w, onSeventh w → institutes w) := by
  have seventh := dedicating_an_existing_work_is_a_work_without_creating_a_new_kind blessing dedicates onSeventh institutes sanctifying dedication rest
  obtain ⟨work,formal,day,old⟩ := seventh
  exact ⟨finished,⟨work,formal,day,old⟩,fun newKind => old (newKind work day)⟩

/-- II.15. Augustine’s source for the premise about continued conservation contrasts a house which stands after its builder leaves with a creature which requires its Creator in order to subsist. SCTA pl-l2d15c7-d1e121. -/
theorem the_builders_departure_from_a_standing_house_does_not_model_the_creators_withdrawal_from_a_subsisting_creature {Thing Stage : Type}
    (creature house : Thing)
    (seventh : Stage)
    (subsists sustained established attendedByBuilder : Thing → Stage → Prop)
    (existence : subsists creature seventh)
    (dependence : ∀ k t, subsists k t → sustained k t)
    (cessation : ∀ k, ¬ established k seventh)
    (building : subsists house seventh)
    (departs : ¬ attendedByBuilder house seventh) :
    (sustained creature seventh ∧ ¬ established creature seventh) ∧ (subsists house seventh ∧ ¬ attendedByBuilder house seventh) ∧ ¬ (∀ k, subsists k seventh → attendedByBuilder k seventh) ∧ ¬ (∀ k, ¬ sustained k seventh) := by
  have divine := continued_subsistence_of_any_created_kind_requires_continued_divine_sustaining_activity_on_the_stated_premise creature seventh subsists sustained established existence dependence cessation
  exact ⟨divine.1,⟨building,departs⟩,fun rule => departs (rule house building),divine.2⟩

/-- II.15. In Revelation 4:8 the living creatures do not rest from the acclamation. Lombard uses this witness with Bede’s semantic point to read rest from institution in Genesis alongside John 5:17. SCTA pl-l2d15c7-d1e121. -/
theorem the_unceasing_acclamation_in_revelation_illustrates_rest_with_respect_to_a_specified_work {Agent Work : Type}
    (creatures creator : Agent)
    (praise institute govern : Work)
    (continues restsFrom : Agent → Work → Prop)
    (cry : continues creatures praise)
    (lexical : ∀ a w, restsFrom a w ↔ ¬ continues a w)
    (noNew : ¬ continues creator institute)
    (gospel : continues creator govern) :
    (¬ restsFrom creatures praise ∧ restsFrom creator institute ∧ ¬ restsFrom creator govern) ∧ institute ≠ govern ∧ ¬ (∀ a w v, restsFrom a w → restsFrom a v) := by
  have chant : ¬ restsFrom creatures praise := fun h => (lexical creatures praise).1 h cry
  have stop := (lexical creator institute).2 noNew
  have active : ¬ restsFrom creator govern := fun h => (lexical creator govern).1 h gospel
  exact ⟨⟨chant,stop,active⟩,fun eq => noNew (eq.symm ▸ gospel),fun all => active (all creator institute govern stop)⟩

/-- II.14. Hugh’s first inference establishes the work’s goodness from its divine authorship, his next its recognition from divine knowledge. Lombard retains the claim that the commendation occurred although the words are absent here. SCTA pll2d14c6-d1e3519. -/
theorem hugh_derives_the_known_goodness_of_the_firmament_even_when_the_days_narrative_omits_the_verdict {Day : Type}
    (second : Day)
    (divineWork good knowsGood recorded : Day → Prop)
    (creation : divineWork second)
    (goodness : ∀ d, divineWork d → good d)
    (knowledge : ∀ d, good d → knowsGood d)
    (silent : ¬ recorded second) :
    (good second ∧ knowsGood second ∧ ¬ recorded second) ∧ ¬ (∀ d, knowsGood d → recorded d) ∧ ¬ (∀ d, good d → recorded d) := by
  have result := second_day_refutes_goodness_only_if_expressly_named second divineWork good recorded creation goodness silent
  have known := knowledge second result.1
  exact ⟨⟨result.1,known,silent⟩,fun all => silent (all second known),result.2⟩

/-- II.14. The Hebrew and the Latin read by the Master omit the second day’s commendation. The Greek includes it and Augustine quotes it. The proposed explanation by the symbolism of two has an occasion in only one reading, although recognition of the work’s goodness remains common. SCTA pll2d14c6-d1e3519. -/
theorem the_silence_to_which_the_numerical_reading_applies_is_present_in_the_hebrew_but_absent_from_the_greek_text_of_day_two {Witness Day : Type}
    (hebrew greek : Witness)
    (second : Day)
    (divineWork good knowsGood symbolicDay : Day → Prop)
    (records occasion : Witness → Day → Prop)
    (creation : divineWork second)
    (goodness : ∀ d, divineWork d → good d)
    (knowledge : ∀ d, good d → knowsGood d)
    (hebrewText : ¬ records hebrew second)
    (greekText : records greek second)
    (two : symbolicDay second)
    (reading : ∀ w d, occasion w d ↔ symbolicDay d ∧ ¬ records w d) :
    (good second ∧ knowsGood second) ∧ (occasion hebrew second ∧ ¬ occasion greek second) ∧ hebrew ≠ greek ∧ ¬ (∀ w, symbolicDay second → occasion w second) := by
  have known := hugh_derives_the_known_goodness_of_the_firmament_even_when_the_days_narrative_omits_the_verdict second divineWork good knowsGood (records hebrew) creation goodness knowledge hebrewText
  have hebrewOccasion := (reading hebrew second).2 ⟨two,hebrewText⟩
  have greekLimit : ¬ occasion greek second := fun h => ((reading greek second).1 h).2 greekText
  exact ⟨⟨known.1.1,known.1.2.1⟩,⟨hebrewOccasion,greekLimit⟩,fun equality => hebrewText (equality ▸ greekText),fun all => greekLimit (all greek two)⟩

/-- II.14. Hugh’s extended typological interpretation distinguishes the originally good work, the later bad acts of creatures, and knowing from approving. Lombard adopts the tentative symbolism of division without transmitting the ensuing account of the devil and the human. SCTA pll2d14c6-d1e3519. -/
theorem in_hughs_figure_a_good_created_work_can_signify_later_evil_acts_known_to_god_and_rejected_in_judgment {Work : Type}
    (firmament laterDeed : Work)
    (good bad known approved : Work → Prop)
    (signifies : Work → Work → Prop)
    (createdGood : good firmament)
    (later : bad laterDeed)
    (opposed : ∀ w, good w → ¬ bad w)
    (typology : signifies firmament laterDeed)
    (wisdom : ∀ w, bad w → known w)
    (rejectsEvil : ∀ w, bad w → ¬ approved w) :
    (good firmament ∧ ¬ bad firmament ∧ signifies firmament laterDeed) ∧ (known laterDeed ∧ ¬ approved laterDeed) ∧ ¬ (∀ x y, signifies x y → bad y → bad x) ∧ ¬ (∀ w, known w → approved w) := by
  have original := opposed firmament createdGood
  have seen := wisdom laterDeed later
  have rejected := rejectsEvil laterDeed later
  exact ⟨⟨createdGood,original,typology⟩,⟨seen,rejected⟩,fun all => original (all firmament laterDeed typology later),fun all => rejected (all laterDeed seen)⟩

end Lombard
