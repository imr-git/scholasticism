import Scholasticism.Lombard.MissionsAndGuardiansArguments
namespace Lombard

/-- II.12.5 §2 resumes II.2.5. SCTA pll2d12c5-d1e3524. Material confusion is a form, even though determinate arrangement is absent. -/
theorem lack_of_a_differentiated_form_need_not_leave_matter_without_any_form {Subject Form : Type}
    (matter : Subject)
    (mixture arrangement : Form)
    (hasForm : Subject → Form → Prop)
    (initial : hasForm matter mixture)
    (undifferentiated : ¬ hasForm matter arrangement) :
    (∃ f, hasForm matter f) ∧ mixture ≠ arrangement := by
  exact ⟨⟨mixture, initial⟩, form_in_one_respect_coexists_with_an_absence_of_form_in_another matter mixture arrangement hasForm initial undifferentiated⟩

/-- II.12.2 and 5 §§2–4. SCTA pll2d12c5-d1e3524, pll2d12c5-d1e3586. Unity of origin need not synchronize formal differentiation. -/
theorem one_material_origin_is_compatible_with_successive_differentiation {Work Time : Type}
    (first second : Work)
    (materialAt distinctAt : Work → Time)
    (together : materialAt first = materialAt second)
    (successive : distinctAt first ≠ distinctAt second) :
    ¬ (∀ x y, materialAt x = materialAt y → distinctAt x = distinctAt y) := by
  intro simultaneous
  exact successive (simultaneous first second together)

/-- II.13.4 §§1–2 and 5 §§1–2. SCTA pll2d13c4-d1e3536, pll2d13c4-d1e3540, pll2d13c5-d1e3537. An initial dawn ending a previous day is ruled out for the first day. -/
theorem the_first_day_can_begin_without_a_dawn_ending_a_previous_day {Day : Type}
    (first : Day)
    (earlier : Day → Day → Prop)
    (opensWithDawn : Day → Prop)
    (firstDay : ∀ d, ¬ earlier d first)
    (boundary : ∀ d, opensWithDawn d → ∃ previous, earlier previous d) :
    ¬ opensWithDawn first := by
  intro dawn
  obtain ⟨previous, before⟩ := boundary first dawn
  exact firstDay previous before

/-- II.13.2–3 and 5 §3. SCTA pll2d13c2-d1e3567, pll2d13c3-d1e3525, pll2d13c5-d1e3559. On the bodily interpretation, the earlier luminous body precedes the sun as a luminary. -/
theorem a_light_made_before_the_sun_is_distinct_from_the_later_luminary {Luminary : Type}
    (light sun : Luminary)
    (formed : Luminary → Nat)
    (sequence : formed light < formed sun) :
    light ≠ sun := by
  intro identity
  subst sun
  exact Nat.lt_irrefl _ sequence

/-- II.13.7 §§3–5. SCTA pll2d13c7-d1e3588, pll2d13c7-d1e3594, pll2d13c7-d1e3597. Common work is symmetric while the relation invoked by through need not be. -/
theorem a_shared_creative_work_does_not_reverse_the_sons_personal_origin {Person Work : Type}
    (father son : Person)
    (creation : Work)
    (acts : Person → Work → Prop)
    (fromPerson : Person → Person → Prop)
    (paternal : acts father creation)
    (filial : acts son creation)
    (origin : fromPerson son father)
    (underived : ¬ fromPerson father son) :
    (acts father creation ∧ acts son creation) ∧ ¬ (∀ a b, fromPerson a b → fromPerson b a) := by
  exact ⟨⟨paternal, filial⟩, fun symmetry => underived (symmetry son father origin)⟩

/-- Names borrowed from later forms (II.12 c.3). SCTA pll2d12c3-d1e3606. Several terms for the undifferentiated matter are drawn from different visible products. -/
theorem one_material_origin_can_be_named_by_distinct_future_products {Word Thing : Type}
    (earth water : Word)
    (matter : Thing)
    (customary genesis : Word → Thing)
    (distinct : customary earth ≠ customary water)
    (first : genesis earth = matter)
    (second : genesis water = matter) :
    earth ≠ water ∧ genesis earth = genesis water := by
  exact ⟨fun h => distinct (congrArg customary h), first.trans second.symm⟩

/-- II.13 c.2 §2. Augustine’s conditional interpretation concerns a creature’s formation by turning toward the Creator. SCTA pll2d13c2-d1e3522. -/
theorem the_spiritual_reading_identifies_one_angelic_nature_under_the_contrasting_descriptions_of_darkness_and_light {Stage Creature : Type}
    (before after : Stage)
    (subject : Stage → Creature)
    (unformed formed calledDark calledLight : Stage → Prop)
    (identity : subject before = subject after)
    (initial : unformed before)
    (turning : formed after)
    (darkness : ∀ t, unformed t → calledDark t)
    (illumination : ∀ t, formed t → calledLight t) :
    calledDark before ∧ calledLight after ∧ subject before = subject after := by
  exact ⟨darkness before initial, illumination after turning, identity⟩

/-- II.12. Augustine offers differing analogies for the names earth, abyss, and water applied to the same material origin. Compare pll2d12c3-d1e3517, pll2d12c3-d1e3561, and pll2d12c3-d1e3606. SCTA pll2d12c3-d1e3583. -/
theorem three_names_for_confused_matter_do_not_make_the_reasons_for_naming_it_interchangeable {Word Thing Reason : Type}
    (earth abyss water : Word)
    (matter : Thing)
    (plainName inGenesis : Word → Thing)
    (analogy : Word → Reason)
    (leastBeautiful confused growthFromMoisture : Reason)
    (familiar : plainName earth ≠ plainName water)
    (names : inGenesis earth = matter ∧ inGenesis abyss = matter ∧ inGenesis water = matter)
    (accounts : analogy earth = leastBeautiful ∧ analogy abyss = confused ∧ analogy water = growthFromMoisture)
    (reasons : leastBeautiful ≠ growthFromMoisture) :
    (earth ≠ water ∧ inGenesis earth = inGenesis abyss ∧ inGenesis abyss = inGenesis water) ∧ analogy abyss = confused ∧ ¬ (∃ determine : Thing → Reason, ∀ w, determine (inGenesis w) = analogy w) := by
  have two := one_material_origin_can_be_named_by_distinct_future_products earth water matter plainName inGenesis familiar names.1 names.2.2
  refine ⟨⟨two.1, names.1.trans names.2.1.symm, names.2.1.trans names.2.2.symm⟩, accounts.2.1, ?_⟩
  rintro ⟨determine, fits⟩
  have cannot := accounts.1.symm.trans ((fits earth).symm.trans ((congrArg determine two.2).trans ((fits water).trans accounts.2.2)))
  exact reasons cannot

/-- II.13. Lombard relates the morning-to-morning and evening-to-evening computations to opposite orders of light and darkness, including the change described in Ephesians 5:8. Compare pll2d13c5-d1e3522. SCTA pll2d13c5-d1e3519. -/
theorem the_natural_and_mystical_reckonings_group_the_same_daylight_with_different_nights {Portion Day : Type}
    (beforeNight daylight afterNight : Portion)
    (naturalDay sacredDay : Portion → Day)
    (natural : naturalDay daylight = naturalDay afterNight)
    (previous : naturalDay beforeNight ≠ naturalDay daylight)
    (ritual : sacredDay beforeNight = sacredDay daylight)
    (nextNight : sacredDay daylight ≠ sacredDay afterNight) :
    (naturalDay daylight = naturalDay afterNight ∧ sacredDay beforeNight = sacredDay daylight) ∧ ¬ (∃ convert : Day → Day, ∀ p, convert (naturalDay p) = sacredDay p) ∧ ¬ (∃ convert : Day → Day, ∀ p, convert (sacredDay p) = naturalDay p) := by
  refine ⟨⟨natural, ritual⟩, ?_, ?_⟩
  · rintro ⟨convert, aligns⟩
    exact nextNight ((aligns daylight).symm.trans ((congrArg convert natural).trans (aligns afterNight)))
  · rintro ⟨convert, aligns⟩
    exact previous ((aligns beforeNight).symm.trans ((congrArg convert ritual).trans (aligns daylight)))

/-- II.13. Augustine’s corporeal reading raises the subsequent fate of the first light. Forming the sun from it and its remaining distinct but indiscernible alongside the sun are presented as alternatives. SCTA pll2d13c5-d1e3565. -/
theorem the_present_invisibility_of_the_first_light_does_not_choose_between_the_two_accounts_of_its_fate {Luminary History : Type}
    (light sun : Luminary)
    (formed : Luminary → Nat)
    (fromLight accompanies sunReworked separateAppearance : History → Prop)
    (remade conjoined : History)
    (sequence : formed light < formed sun)
    (first : fromLight remade ∧ sunReworked remade)
    (second : accompanies conjoined ∧ ¬ sunReworked conjoined)
    (hidden : ¬ separateAppearance remade ∧ ¬ separateAppearance conjoined) :
    light ≠ sun ∧ (∃ h, fromLight h ∧ sunReworked h ∧ ¬ separateAppearance h) ∧ (∃ h, accompanies h ∧ ¬ sunReworked h ∧ ¬ separateAppearance h) ∧ ¬ (∀ h, ¬ separateAppearance h → sunReworked h) := by
  have distinct := a_light_made_before_the_sun_is_distinct_from_the_later_luminary light sun formed sequence
  exact ⟨distinct, ⟨remade, first.1, first.2, hidden.1⟩, ⟨conjoined, second.1, second.2, hidden.2⟩, fun infers => second.2 (infers conjoined hidden.2)⟩

/-- II.13. The instrumental interpretation is reported as the opponent’s. The reply preserves the personal origin and the creative act of Father, Son and Spirit, precluding treatment of Son or Spirit as a mere implement. Compare pll2d13c7-d1e3522, pll2d13c7-d1e3552, pll2d13c7-d1e3588, pll2d13c7-d1e3594 and pll2d13c7-d1e3601. SCTA pll2d13c7-d1e3583. -/
theorem creation_through_the_son_and_spirit_does_not_make_either_a_mere_implement {Person Work : Type}
    (father son spirit : Person)
    (creation : Work)
    (creates onlyImplement : Person → Work → Prop)
    (fromPerson : Person → Person → Prop)
    (agency : creates father creation ∧ creates son creation ∧ creates spirit creation)
    (origin : fromPerson son father)
    (underived : ¬ fromPerson father son)
    (implement : ∀ p w, onlyImplement p w → ¬ creates p w) :
    (creates father creation ∧ creates son creation ∧ creates spirit creation) ∧ (¬ onlyImplement son creation ∧ ¬ onlyImplement spirit creation) ∧ ¬ (∀ x y, fromPerson x y → fromPerson y x) := by
  have common := a_shared_creative_work_does_not_reverse_the_sons_personal_origin father son creation creates fromPerson agency.1 agency.2.1 origin underived
  exact ⟨⟨common.1.1, common.1.2, agency.2.2⟩, ⟨fun tool => implement son creation tool common.1.2, fun tool => implement spirit creation tool agency.2.2⟩, common.2⟩

/-- II.13. In the alternative explanation Father begets the one who works, just as he begets the judge. Father and Son are also said to work through the Spirit who proceeds from both. Compare pll2d13c7-d1e3601. SCTA pll2d13c7-d1e3597. -/
theorem the_father_can_be_named_as_working_through_the_son_because_he_begets_the_worker {Person Work : Type}
    (father son spirit : Person)
    (creation sentence : Work)
    (originates : Person → Person → Prop)
    (does : Person → Work → Prop)
    (through : Person → Person → Work → Prop)
    (birth : originates father son)
    (procession : originates father spirit ∧ originates son spirit)
    (makerJudge : does son creation ∧ does son sentence)
    (spiritWorks : does spirit creation)
    (reading : ∀ x y w, originates x y → does y w → through x y w)
    (underived : ¬ originates son father) :
    (through father son creation ∧ through father son sentence) ∧ (through father spirit creation ∧ through son spirit creation) ∧ ¬ (∀ x y w, through x y w → originates y x) := by
  have work := reading father son creation birth makerJudge.1
  exact ⟨⟨work, reading father son sentence birth makerJudge.2⟩, ⟨reading father spirit creation procession.1 spiritWorks, reading son spirit creation procession.2 spiritWorks⟩, fun reverse => underived (reverse father son creation work)⟩

/-- II.13. Augustine’s spiritual reading distinguishes the nature formed in love from the immutable Word to which it turns. The phases mark an order of explanation without requiring a measured interval. SCTA pll2d13c2-d1e3548. -/
theorem the_creature_formed_as_light_is_distinct_from_the_unchangeable_light_to_which_it_turns {Phase Being : Type}
    (before after : Phase)
    (word : Being)
    (subject : Phase → Being)
    (unformed formed calledDark calledLight : Phase → Prop)
    (turnsTo : Being → Being → Prop)
    (canBeUnformed : Being → Prop)
    (identity : subject before = subject after)
    (initial : unformed before)
    (conversion : turnsTo (subject after) word)
    (adherence : turnsTo (subject after) word → formed after)
    (darkness : ∀ t, unformed t → calledDark t)
    (illumination : ∀ t, formed t → calledLight t)
    (creaturely : ∀ t, unformed t → canBeUnformed (subject t))
    (unchanging : ¬ canBeUnformed word) :
    (calledDark before ∧ calledLight after ∧ subject before = subject after) ∧ turnsTo (subject after) word ∧ subject after ≠ word := by
  have reading := the_spiritual_reading_identifies_one_angelic_nature_under_the_contrasting_descriptions_of_darkness_and_light before after subject unformed formed calledDark calledLight identity initial (adherence conversion) darkness illumination
  refine ⟨reading, conversion, ?_⟩
  intro same
  exact unchanging ((identity.trans same) ▸ (creaturely before initial))

/-- II.13. Lombard gives range of light and greater brightness as alternative answers on the bodily reading, marking increased brightness as the preferred explanation. SCTA pll2d13c5-d1e3562. -/
theorem the_sun_can_add_range_or_brightness_after_the_first_light_already_suffices_for_day {Luminary Region : Type}
    (firstLight sun : Luminary)
    (lower : Region)
    (formed intensity : Luminary → Nat)
    (reaches : Luminary → Region → Prop)
    (sufficesForDay : Luminary → Prop)
    (sequence : formed firstLight < formed sun)
    (enough : sufficesForDay firstLight)
    (alternatives : (¬ reaches firstLight lower ∧ reaches sun lower) ∨ intensity firstLight < intensity sun) :
    firstLight ≠ sun ∧ sufficesForDay firstLight ∧ ¬ ((∀ r, reaches firstLight r ↔ reaches sun r) ∧ intensity firstLight = intensity sun) := by
  have distinct := a_light_made_before_the_sun_is_distinct_from_the_later_luminary firstLight sun formed sequence
  refine ⟨distinct, enough, ?_⟩
  rintro ⟨sameRange, sameIntensity⟩
  rcases alternatives with extra | brighter
  · exact extra.1 ((sameRange lower).2 extra.2)
  · exact (Nat.ne_of_lt brighter) sameIntensity

/-- II.12. Augustine’s analogy between voice and a formed word in De Genesi ad litteram I.15.29 distinguishes an order of material dependence from succession in time. SCTA pll2d12c2-d1e3517. -/
theorem origin_from_a_material_element_does_not_require_an_earlier_time_than_the_formed_thing {Thing : Type}
    (material formed : Thing)
    (fromMaterial : Thing → Thing → Prop)
    (made : Thing → Nat)
    (formation : fromMaterial formed material)
    (asymmetry : ¬ fromMaterial material formed)
    (concreation : made material = made formed) :
    (material ≠ formed ∧ made material = made formed) ∧ ¬ (∀ x y, fromMaterial y x → made x < made y) := by
  have distinct : material ≠ formed := fun h => asymmetry (h ▸ formation)
  have noPriority : ¬ made material < made formed := by omega
  exact ⟨⟨distinct, concreation⟩, fun rule => noPriority (rule material formed formation)⟩

/-- II.12. Gregory and Augustine can share an original material beginning while differing over the sense in which form was simultaneous. The fact of one material beginning cannot adjudicate the disagreement. SCTA pll2d12c2-d1e3517, pll2d12c2-d1e3514. SCTA pll2d12c2-d1e3523. -/
theorem the_two_patristic_readings_can_share_an_original_material_beginning_while_disagreeing_on_formal_succession {Work Time : Type}
    (first second : Work)
    (materialAt gregorianForm augustinianForm : Work → Time)
    (beginning : materialAt first = materialAt second)
    (successive : gregorianForm first ≠ gregorianForm second)
    (simultaneous : augustinianForm first = augustinianForm second) :
    (materialAt first = materialAt second ∧ augustinianForm first = augustinianForm second) ∧ ¬ (∀ x y, materialAt x = materialAt y → gregorianForm x = gregorianForm y) ∧ ¬ (∀ x, gregorianForm x = augustinianForm x) := by
  have limit := one_material_origin_is_compatible_with_successive_differentiation first second materialAt gregorianForm beginning successive
  refine ⟨⟨beginning, simultaneous⟩, limit, ?_⟩
  intro identical
  exact successive ((identical first).trans (simultaneous.trans (identical second).symm))

/-- II.12. The same central place can be occupied before and after disposition although the earth is initially obscured by a surrounding mixture. SCTA pll2d12c5-d1e3546. -/
theorem the_enveloping_mixture_can_hide_the_earth_without_moving_it_from_its_place {Stage Place : Type}
    (thenTime nowTime : Stage)
    (center : Place)
    (position : Stage → Place)
    (enveloped discernible : Stage → Prop)
    (early : position thenTime = center)
    (late : position nowTime = center)
    (enclosure : enveloped thenTime)
    (hidden : ∀ t, enveloped t → ¬ discernible t)
    (ordered : discernible nowTime) :
    position thenTime = position nowTime ∧ (¬ discernible thenTime ∧ discernible nowTime) ∧ ¬ (∀ x y, position x = position y → (discernible x ↔ discernible y)) := by
  have same := early.trans late.symm
  have unseen := hidden thenTime enclosure
  exact ⟨same, ⟨unseen, ordered⟩, fun h => unseen ((h thenTime nowTime same).mpr ordered)⟩

/-- II.12. Some put rarer material above the later firmament, from which the upper waters may derive. This possibility is consistent with taking the extent of the mass to equal the present outer bound of corporeal nature. SCTA pll2d12c5-d1e3546. SCTA pll2d12c5-d1e3567. -/
theorem an_original_mass_reaching_the_present_outer_limit_can_include_waters_above_the_firmament
    (firmamentHeight upperHeight firstLimit presentLimit : Nat)
    (above : firmamentHeight < upperHeight)
    (within : upperHeight ≤ firstLimit)
    (commonBound : firstLimit = presentLimit) :
    firmamentHeight < firstLimit ∧ firmamentHeight < presentLimit ∧ firstLimit ≠ firmamentHeight := by
  omega

/-- II.13. On the corporeal reading, the first light could shine in the region still covered by the abyss. The divers’ example challenges an impossibility claim and leaves the divine location proposed as probable. SCTA pll2d13c3-d1e3519, pll2d13c3-d1e3525. SCTA pll2d13c3-d1e3522. -/
theorem the_example_of_visibility_under_water_defeats_a_blanket_objection_to_first_light_in_the_abyss {Region : Type}
    (diversRegion primordialRegion : Region)
    (underWater lit : Region → Prop)
    (canBeLit : Region → Prop)
    (submerged : underWater diversRegion)
    (observation : lit diversRegion)
    (possibility : ∀ r, lit r → canBeLit r)
    (abyss : underWater primordialRegion) :
    (∃ r, underWater r ∧ canBeLit r) ∧ ¬ (∀ r, underWater r → ¬ canBeLit r) ∧ underWater primordialRegion := by
  have visible := possibility diversRegion observation
  exact ⟨⟨diversRegion, submerged, visible⟩, fun barrier => barrier diversRegion submerged visible, abyss⟩

/-- II.12. The opening explicitly joins the angelic and material beginnings before the days. Taken with the rival accounts it distinguishes that common beginning from the ways determinate forms can follow. SCTA pll2d12c1-d1e3517. -/
theorem the_common_beginning_of_angels_and_material_elements_does_not_decide_when_their_distinct_forms_appear {Work Time : Type}
    (first second : Work)
    (beginning angelBeginning materialBeginning : Time)
    (earlier : Time → Time → Prop)
    (materialAt successiveForm simultaneousForm : Work → Time)
    (initial : ∀ t, ¬ earlier t beginning)
    (spiritual : angelBeginning = beginning)
    (corporeal : materialBeginning = beginning)
    (one : materialAt first = materialBeginning)
    (two : materialAt second = materialBeginning)
    (ordered : successiveForm first ≠ successiveForm second)
    (simultaneous : simultaneousForm first = simultaneousForm second) :
    (angelBeginning = materialBeginning ∧ (∀ t, ¬ earlier t angelBeginning ∧ ¬ earlier t materialBeginning)) ∧ (materialAt first = materialAt second ∧ simultaneousForm first = simultaneousForm second) ∧ ¬ (∀ x, successiveForm x = simultaneousForm x) := by
  have original := angel_and_matter_have_no_precreation_interval beginning angelBeginning materialBeginning earlier initial spiritual corporeal
  have disputed := the_two_patristic_readings_can_share_an_original_material_beginning_while_disagreeing_on_formal_succession first second materialAt successiveForm simultaneousForm (one.trans two.symm) ordered simultaneous
  exact ⟨original, disputed.1, disputed.2.2⟩

/-- II.13. The final clause of the opening gives an argument of fitness for light at the start of adornment. It concerns the enabling of sight of subsequent works, not the actual presence of a spectator on the first day. SCTA pll2d13c1-d1e3519. -/
theorem priority_of_light_for_seeing_later_works_does_not_require_an_observer_at_the_first_moment {Work : Type}
    (firstMoment : Nat)
    (adornedAt : Work → Nat)
    (lightAvailable observerPresent : Nat → Prop)
    (canBeSeen seen : Work → Nat → Prop)
    (order : ∀ w, firstMoment ≤ adornedAt w)
    (persists : ∀ t, firstMoment ≤ t → lightAvailable t)
    (fitness : ∀ w, lightAvailable (adornedAt w) → canBeSeen w (adornedAt w))
    (noObserver : ¬ observerPresent firstMoment)
    (actOfSight : ∀ w t, seen w t → observerPresent t) :
    (∀ w, lightAvailable (adornedAt w) ∧ canBeSeen w (adornedAt w)) ∧ lightAvailable firstMoment ∧ ¬ (∃ w, seen w firstMoment) := by
  refine ⟨fun w => ⟨persists (adornedAt w) (order w), fitness w (persists (adornedAt w) (order w))⟩, persists firstMoment (Nat.le_refl _), ?_⟩
  rintro ⟨w, sees⟩
  exact noObserver (actOfSight w firstMoment sees)

/-- II.13. Day can name the luminous source, its illuminating effect in the air, or the whole interval of twenty-four hours. On the corporeal reading, the dark portion of the interval separates these uses. SCTA pll2d13c4-d1e3522. -/
theorem the_first_light_the_air_it_illuminates_and_the_interval_called_one_day_have_different_extensions
    (start night endOfDay : Nat)
    (sourceExists litHere : Nat → Prop)
    (whole : endOfDay = start + 24)
    (withinNight : start ≤ night ∧ night < endOfDay)
    (endurance : ∀ t, start ≤ t → t < endOfDay → sourceExists t)
    (beginning : litHere start)
    (darkAtNight : ¬ litHere night) :
    (endOfDay = start + 24 ∧ sourceExists start ∧ litHere start) ∧ (∃ t, start ≤ t ∧ t < endOfDay ∧ sourceExists t ∧ ¬ litHere t) ∧ ¬ (∀ t, sourceExists t → litHere t) := by
  have initial : start < endOfDay := by omega
  have stillShines := endurance night withinNight.1 withinNight.2
  exact ⟨⟨whole, endurance start (Nat.le_refl _) initial, beginning⟩, ⟨night, withinNight.1, withinNight.2, stillShines, darkAtNight⟩, fun same => darkAtNight (same night stillShines)⟩

/-- II.13. Bede derives the continued circuit of the first light from the completion of the day at the following morning. His fuller text states the competing extinction-and-recreation hypothesis which Lombard omits. SCTA pll2d13c5-d1e3541. -/
theorem bedes_argument_from_the_morning_boundary_excludes_extinction_at_the_first_evening_on_his_reading {Time : Type}
    (evening dawn completion : Time)
    (continuesBelow extinguishedAndRemade : Prop)
    (boundary : completion = dawn)
    (distinct : evening ≠ dawn)
    (extinctionTest : extinguishedAndRemade → completion = evening)
    (alternatives : continuesBelow ∨ extinguishedAndRemade) :
    continuesBelow ∧ ¬ extinguishedAndRemade ∧ completion ≠ evening := by
  have later : completion ≠ evening := fun same => distinct (same.symm.trans boundary)
  have noExtinction : ¬ extinguishedAndRemade := fun vanishes => later (extinctionTest vanishes)
  exact ⟨alternatives.resolve_right noExtinction, noExtinction, later⟩

/-- II.13. Bede contrasts the wholly dark nights before the luminaries with nights receiving starlight. On Lombard’s bodily account the primitive illuminator precedes the formed sun, and darkness of every kind is not a necessary feature of night. SCTA pll2d13c5-d1e3541. -/
theorem the_early_night_without_stars_and_the_later_star_lit_night_block_an_identification_of_night_with_total_darkness {Luminary Time : Type}
    (firstLight sun : Luminary)
    (formed : Luminary → Nat)
    (early later : Time)
    (night totalDarkness starlit : Time → Prop)
    (earlyLight : formed firstLight < formed sun)
    (both : night early ∧ night later)
    (starless : totalDarkness early)
    (laterStars : starlit later)
    (light : ∀ t, starlit t → ¬ totalDarkness t) :
    (firstLight ≠ sun ∧ night early ∧ totalDarkness early) ∧ (night later ∧ ¬ totalDarkness later) ∧ ¬ (∀ t, night t → totalDarkness t) := by
  have distinct := a_light_made_before_the_sun_is_distinct_from_the_later_luminary firstLight sun formed earlyLight
  have someLight := light later laterStars
  exact ⟨⟨distinct, both.1, starless⟩, ⟨both.2, someLight⟩, fun alwaysDark => someLight (alwaysDark later both.2)⟩

end Lombard
