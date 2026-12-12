import Scholasticism.Aquinas.Genesis

namespace Aquinas.Prima

/-- ST I.69.1. The appearance of dry land. -/
theorem uncovering_dry_land_supplies_the_missing_distinction
    (E : Type)
    (earth : E)
    (covered exposed visible : E → Prop)
    (formerly nowCovered : E → Prop)
    (waters : formerly earth)
    (oldCover : ∀ x, formerly x → covered x)
    (gathering : ∀ x, formerly x → ¬ nowCovered x)
    (uncovered : ∀ x, covered x → ¬ nowCovered x → exposed x)
    (showing : ∀ x, exposed x → visible x)
    : visible earth := showing earth (uncovered earth (oldCover earth waters) (gathering earth waters))

/-- ST I.69.2. Plants in their causes and in propagation. -/
theorem causal_institution_is_distinct_from_actual_germination
    (E : Type)
    (seedPower plant : E)
    (bestowed onThird germinatesLater : E → Prop)
    (sourceOf : E → E → Prop)
    (causallyPresent : E → Prop)
    (institution : onThird seedPower)
    (power : ∀ x, onThird x → bestowed x)
    (productive : sourceOf seedPower plant)
    (causal : ∀ x y, bestowed x → sourceOf x y → causallyPresent y)
    (propagation : germinatesLater plant)
    : causallyPresent plant ∧ germinatesLater plant := ⟨causal seedPower plant (power seedPower institution) productive, propagation⟩

/-- ST I.70.1. Why the luminaries are placed in actuality. -/
theorem the_firmament_cannot_produce_its_luminaries
    (E : Type)
    (heaven lamp : E)
    (issuedFrom capableOf : E → E → Prop)
    (initialActual : E → Prop)
    (alternative : initialActual lamp ∨ issuedFrom heaven lamp)
    (potentiality : ∀ x y, issuedFrom x y → capableOf x y)
    (limit : ¬ capableOf heaven lamp)
    : initialActual lamp := alternative.resolve_right (fun issued => limit (potentiality heaven lamp issued))

/-- ST I.70.2. Signs for human activities. -/
theorem lights_signify_seasons_and_serve_human_action
    (E F : Type)
    (light : E)
    (season work : F)
    (marks : E → F → Prop)
    (guides : F → F → Prop)
    (serves : E → F → Prop)
    (cycle : marks light season)
    (timing : guides season work)
    (sign : ∀ x s w, marks x s → guides s w → serves x w)
    : serves light work := sign light season work cycle timing

/-- ST I.70.3. A mover and a soul as substantial form. -/
theorem moving_a_luminary_need_not_be_its_substantial_form
    (E : Type)
    (mover sphere : E)
    (moves informs : E → E → Prop)
    (animatedAsAnimal guided : E → Prop)
    (motion : moves mover sphere)
    (motor : ∀ x y, moves x y → guided y)
    (animation : ∀ y, animatedAsAnimal y → ∃ x, informs x y)
    (celestial : ∀ x, ¬ informs x sphere)
    : guided sphere ∧ ¬ animatedAsAnimal sphere := ⟨motor mover sphere motion, fun animal => (animation sphere animal).elim (fun x form => celestial x form)⟩

/-- ST I.71.1. The middle region and its inhabitants. -/
theorem swimmers_and_fliers_furnish_the_middle_region
    (E F : Type)
    (bird fish : E)
    (air water middle : F)
    (movesIn : E → F → Prop)
    (belongsTo : F → F → Prop)
    (adorns : E → F → Prop)
    (flight : movesIn bird air)
    (swimming : movesIn fish water)
    (atmosphere : belongsTo air middle)
    (waters : belongsTo water middle)
    (furnishing : ∀ x e r, movesIn x e → belongsTo e r → adorns x r)
    : adorns bird middle ∧ adorns fish middle := ⟨furnishing bird air middle flight atmosphere, furnishing fish water middle swimming waters⟩

/-- ST I.72.1. The land and its inhabitants. -/
theorem terrestrial_animals_complete_the_corresponding_region
    (E F : Type)
    (beast : E)
    (earth third sixth : F)
    (rangesIn furnishes : E → F → Prop)
    (distinguishedOn adornedOn : F → F → Prop)
    (corresponds : F → F → Prop)
    (habitat : rangesIn beast earth)
    (inhabitant : ∀ x r, rangesIn x r → furnishes x r)
    (domain : distinguishedOn earth third)
    (animalDay : adornedOn earth sixth)
    (order : ∀ r d e, distinguishedOn r d → adornedOn r e → corresponds e d)
    : furnishes beast earth ∧ corresponds sixth third := ⟨inhabitant beast earth habitat, order earth third sixth domain animalDay⟩

/-- ST I.73.1. Integrity of the whole and its ultimate end. -/
theorem substantial_integrity_precedes_the_final_operation
    (E F : Type)
    (cosmos : E)
    (endOfAge : F)
    (allParts firstPerfection : E → Prop)
    (finalBeatitude : E → F → Prop)
    (future : F → Prop)
    (integrity : allParts cosmos)
    (substance : ∀ x, allParts x → firstPerfection x)
    (endState : finalBeatitude cosmos endOfAge)
    (temporal : ∀ x t, finalBeatitude x t → future t)
    : firstPerfection cosmos ∧ future endOfAge := ⟨substance cosmos integrity, temporal cosmos endOfAge endState⟩

/-- ST I.73.2. Two senses of divine rest. -/
theorem seventh_day_rest_and_divine_sufficiency
    (E : Type)
    (subsequent institutedInPrinciple neededForBeatitude : E → Prop)
    (enjoysSelf : Prop)
    (continuity : ∀ x, subsequent x → institutedInPrinciple x)
    (selfEnjoyment : enjoysSelf)
    (fullness : enjoysSelf → ∀ x, ¬ neededForBeatitude x)
    : ¬ (∃ x, subsequent x ∧ ¬ institutedInPrinciple x) ∧ (∀ x, ¬ neededForBeatitude x) := ⟨fun ⟨x, later, novel⟩ => novel (continuity x later), fullness selfEnjoyment⟩

/-- ST I.73.3. Blessing and sanctification. -/
theorem benediction_and_sanctification_of_the_seventh_day
    (E : Type)
    (seventh : E)
    (governs multiplies blessed restsInGod holy : E → Prop)
    (administration : governs seventh)
    (propagation : ∀ d, governs d → multiplies d)
    (benediction : ∀ d, multiplies d → blessed d)
    (dedication : restsInGod seventh)
    (sanctification : ∀ d, restsInGod d → holy d)
    : blessed seventh ∧ holy seventh := ⟨benediction seventh (propagation seventh administration), sanctification seventh dedication⟩

/-- ST I.74.1. Three distinguished regions and three furnished regions. -/
theorem three_regions_pair_the_works_of_distinction_and_adornment
    (E F : Type)
    (heavens waters land : E)
    (first second third fourth fifth sixth : F)
    (distinguished furnished : E → F)
    (matching : F → F)
    (law : ∀ r, matching (distinguished r) = furnished r)
    (d1 : distinguished heavens = first)
    (d2 : distinguished waters = second)
    (d3 : distinguished land = third)
    (f4 : furnished heavens = fourth)
    (f5 : furnished waters = fifth)
    (f6 : furnished land = sixth)
    : matching first = fourth ∧ matching second = fifth ∧ matching third = sixth := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [d1, f4] using law heavens
  · simpa only [d2, f5] using law waters
  · simpa only [d3, f6] using law land

/-- ST I.74.2. One cognition and several orders of the things known. -/
theorem distinct_works_can_be_known_in_one_angelic_day
    (E F : Type)
    (light plants : E)
    (oneDay : F)
    (knownIn : E → F)
    (placeInOrder : E → F)
    (simultaneousLight : knownIn light = oneDay)
    (simultaneousPlants : knownIn plants = oneDay)
    (distinction : placeInOrder light ≠ placeInOrder plants)
    : knownIn light = knownIn plants ∧ light ≠ plants := ⟨simultaneousLight.trans simultaneousPlants.symm, fun h => distinction (congrArg placeInOrder h)⟩

/-- ST I.74.3. Reply 1. A command and its recipient. -/
theorem genesis_command_presupposes_a_created_subject
    (E F : Type)
    (command : F)
    (capable : E → Prop)
    (addressedTo : F → E → Prop)
    (priorTo : E → F → Prop)
    (imperative : ∃ c, addressedTo command c)
    (obedience : ∀ c, addressedTo command c → capable c)
    (presupposition : ∀ c, capable c → addressedTo command c → priorTo c command)
    : ∃ c, capable c ∧ priorTo c command := by
  obtain ⟨c, addressed⟩ := imperative
  have ready := obedience c addressed
  exact ⟨c, ready, presupposition c ready addressed⟩

/-- ST I.74.3. Reply 2. The scope of heaven and earth. -/
theorem heaven_and_earth_exhaust_augustines_two_classes
    (E : Type)
    (spiritual bodily namedHeaven namedEarth : E → Prop)
    (division : ∀ x, spiritual x ∨ bodily x)
    (heaven : ∀ x, spiritual x → namedHeaven x)
    (earth : ∀ x, bodily x → namedEarth x)
    : ∀ x, namedHeaven x ∨ namedEarth x := fun x => (division x).elim (fun s => Or.inl (heaven x s)) (fun b => Or.inr (earth x b))

/-- ST I.74.3. Reply 3. The approval of goodness. -/
theorem approval_of_a_completed_work_extends_to_its_beginning
    (E : Type)
    (second third : E)
    (begunIn completedIn approvedIn : E → Prop)
    (belongsTo : E → E → Prop)
    (includedInApproval : E → Prop)
    (beginning : begunIn second)
    (completion : completedIn third)
    (bond : belongsTo second third)
    (approval : approvedIn third)
    (whole : ∀ x y, begunIn x → belongsTo x y → completedIn y → approvedIn y → includedInApproval x)
    : includedInApproval second := whole second third beginning bond completion approval

/-- ST I.74.3. Reply 4. The Spirit over the waters. -/
theorem the_hovering_spirit_and_the_exclusion_of_need
    (E : Type)
    (creator creation : E)
    (dominates dependentLove : E → E → Prop)
    (hovering : dominates creator creation)
    (need : ∀ x y, dependentLove x y → dominates y x)
    (superior : ∀ x y, dominates x y → ¬ dominates y x)
    : ¬ dependentLove creator creation := fun needs => superior creator creation hovering (need creator creation needs)

/-- ST I.74.3. Reply 5. Fiat, completion and making. -/
theorem the_making_clause_excludes_a_rival_creator
    (E F : Type)
    (god : E)
    (visible : F)
    (created : E → F → Prop)
    (angel : E → Prop)
    (making : created god visible)
    (authorship : ∀ a b x, created a x → created b x → a = b)
    (distinction : ∀ a, angel a → a ≠ god)
    : ∀ a, angel a → ¬ created a visible := fun a spirit claim => distinction a spirit (authorship a god visible claim making)

/-- ST I.74.3. Reply 6. Evening and morning. -/
theorem evening_precedes_the_following_morning_in_a_cycle
    (E : Type)
    (firstLight evening morning : E)
    (nextBoundary : E → E)
    (before : E → E → Prop)
    (firstEnd : nextBoundary firstLight = evening)
    (nightEnd : nextBoundary evening = morning)
    (succession : ∀ t, before t (nextBoundary t))
    : before firstLight evening ∧ before evening morning := by
  constructor
  · simpa only [firstEnd] using succession firstLight
  · simpa only [nightEnd] using succession evening

/-- ST I.74.3. Reply 7. Why Genesis says one day. -/
theorem the_eighth_day_returns_to_the_weekly_beginning
    (E : Type)
    (first seventh eighth : E)
    (nextDay : E → E)
    (weeklyName : E → E)
    (next : nextDay seventh = eighth)
    (cycle : weeklyName (nextDay seventh) = weeklyName first)
    : weeklyName eighth = weeklyName first := by simpa only [next] using cycle

end Aquinas.Prima
