import Scholasticism.Aquinas.TheTimeOfTheEventAndTheTimeOfItsFruit

namespace Aquinas.SacredPlacesTheSuitabilityOfMaterialsAndTheFormOfTheRite

/-- III.83.3, arg. 1. Hebrews 13:12 places the Passion outside the gate. An inference to an open-air rule for the memorial must identify representation of an event with imitation of its setting. -/
theorem the_outside_location_in_hebrews_would_preclude_indoor_celebration_if_representation_required_identical_surroundings
    {E : Type}
    (celebration passion : E)
    (outside : E → Prop)
    (represents : E → E → Prop)
    (history : outside passion)
    (memorial : represents celebration passion)
    (copying : ∀ a e, represents a e → outside e → outside a) :
    outside celebration := copying _ _ memorial history

/-- III.83.3, ad 1. The inhabited world can stand as the house related to the Passion, while a particular building signifies the Church. One can therefore affirm the correspondence without requiring every rite to take place beyond a city gate. -/
theorem the_house_figure_and_the_open_setting_of_the_passion_can_both_express_the_geographical_scope_of_the_church
    {S : Type}
    (house world church : S)
    (signifies : S → S → Prop)
    (outsideGate : S → Prop)
    (ecclesial : signifies house church)
    (universal : signifies world church)
    (settings : outsideGate world ∧ ¬ outsideGate house) :
    (signifies house church ∧ signifies world church) ∧ ¬ (∀ x y, signifies x church → signifies y church → (outsideGate x ↔ outsideGate y)) := ⟨⟨ecclesial,universal⟩,fun h => settings.2 ((h _ _ universal ecclesial).mp settings.1)⟩

/-- III.83.3, arg. 2. The objection contrasts Luke 22 and Acts 2 with a later rule on dedicated buildings. An inference to present practice requires chronological continuity of the rule. -/
theorem the_upper_room_and_the_apostolic_households_supply_a_counterexample_if_the_rule_about_dedicated_places_is_claimed_for_every_period
    {L : Type}
    (upperRoom : L)
    (used dedicated : L → Prop)
    (supper : used upperRoom)
    (ordinaryRoom : ¬ dedicated upperRoom) :
    ¬ (∀ l, used l → dedicated l) := fun h => ordinaryRoom (h _ supper)

/-- III.83.3, ad 2. The house signifies the sanctified Church, the altar Christ as source of its sanctity. The rule for the traveling altar and a permitted place in necessity exhibits an asymmetric dependence of the two consecrations. -/
theorem a_dedicated_altar_can_stand_without_a_dedicated_house_although_a_dedicated_house_presupposes_an_altar
    {L : Type}
    (place : L)
    (dedicatedBuilding hasAltar necessity episcopalLeave permitted : L → Prop)
    (travel : necessity place)
    (permission : episcopalLeave place)
    (portable : hasAltar place)
    (site : ¬ dedicatedBuilding place)
    (ordinary : ∀ p, dedicatedBuilding p → hasAltar p)
    (exceptionRule : ∀ p, necessity p → episcopalLeave p → hasAltar p → permitted p) :
    (permitted place ∧ ¬ dedicatedBuilding place) ∧ (∀ p, dedicatedBuilding p → hasAltar p) ∧ ¬ (∀ p, hasAltar p → dedicatedBuilding p) := ⟨⟨exceptionRule _ travel permission portable,site⟩,ordinary,fun h => site (h _ portable)⟩

/-- III.83.3, arg. 3. The objection argues from the incapacity of an inanimate object for grace or spiritual power to pointless dedication. Its intermediate premise specifies the supposed exclusive subject of the effect. -/
theorem the_futility_objection_assumes_that_the_only_purpose_of_consecrating_an_object_is_grace_in_the_object_itself
    {O : Type}
    (altar : O)
    (capable personallyReceivesGrace hasPurpose : O → Prop)
    (inanimate : ¬ capable altar)
    (reception : ∀ x, personallyReceivesGrace x → capable x)
    (onlyPurpose : ∀ x, hasPurpose x → personallyReceivesGrace x) :
    ¬ hasPurpose altar := fun h => inanimate (reception _ (onlyPurpose _ h))

/-- III.83.3, ad 3. Aquinas places the acquired fitness in the object and the disposition to approach divine things in persons. Irreverence can impede that personal effect. The stronger remission claim is only reported as probable. -/
theorem fitness_for_worship_in_a_dedicated_place_and_devotion_in_a_person_can_supply_an_end_without_grace_in_the_stone
    {L P : Type}
    (place : L)
    (devout careless : P)
    (dedicated fit receivesGrace : L → Prop)
    (reverent disposed : P → Prop)
    (dedication : dedicated place)
    (use : ∀ l, dedicated l → fit l)
    (inanimate : ¬ receivesGrace place)
    (attention : reverent devout)
    (effect : ∀ p, fit place → reverent p → disposed p)
    (obstacle : ¬ disposed careless) :
    (fit place ∧ ¬ receivesGrace place) ∧ disposed devout ∧ ¬ (∀ p, fit place → disposed p) := by
  have h := use _ dedication
  exact ⟨⟨h,inanimate⟩,effect _ h attention,fun all => obstacle (all _ h)⟩

/-- III.83.3, arg. 4. The objection compares dedication with other humanly performed acts and reads the Psalm as restricting solemn remembrance to God’s works. It then presumes a human minister excludes divine action. -/
theorem a_commemoration_restricted_to_divine_works_would_exclude_dedication_if_human_and_divine_agency_were_mutually_exclusive
    {A : Type}
    (dedication : A)
    (byMinister divineWork anniversary : A → Prop)
    (human : byMinister dedication)
    (exclusion : ∀ a, byMinister a → ¬ divineWork a)
    (limit : ∀ a, anniversary a → divineWork a) :
    ¬ anniversary dedication := fun h => exclusion _ human (limit _ h)

/-- III.83.3, ad 4. The consecrated altar figures Christ’s holiness, the church building that of his members. The octave unites these referents in a figurative reading of resurrection, following the precedent given for the dedication of the temple. -/
theorem the_altar_and_the_house_have_distinct_representative_grounds_for_an_anniversary_kept_by_the_same_church
    {A : Type}
    (altar house : A)
    (christHoliness churchHoliness solemn : A → Prop)
    (head : christHoliness altar)
    (members : churchHoliness house)
    (ground : ∀ a, christHoliness a ∨ churchHoliness a → solemn a) :
    solemn altar ∧ solemn house := ⟨ground _ (Or.inl head),ground _ (Or.inr members)⟩

/-- III.83.3, arg. 5. The objection adduces earthen altars, unhewn stone and wood covered with metal from Exodus. Its universal inference depends on material identity between figure and fulfillment. -/
theorem the_materials_of_old_altars_challenge_an_exclusive_stone_rule_only_if_the_new_rite_must_retain_every_material_allowed_by_the_type
    {M : Type}
    (wood : M)
    (permittedOld stone permittedNew : M → Prop)
    (witness : permittedOld wood)
    (nature : ¬ stone wood)
    (correspondence : ∀ m, permittedOld m → permittedNew m) :
    ¬ (∀ m, permittedNew m → stone m) := fun h => nature (h _ (correspondence _ witness))

/-- III.83.3, ad 5. Paul identifies the rock with Christ and the burial narrative gives a stone tomb. Aquinas also invokes solidity and availability across many sites. He explains the earlier prohibition on hewing by the concern with idolatry. -/
theorem stone_can_serve_both_the_rock_figure_and_the_widespread_use_of_new_altars_without_making_every_old_material_obligatory
    {M : Type}
    (stone wood : M)
    (figuresRock sound accessible oldAllowed suitable : M → Prop)
    (symbol : figuresRock stone)
    (use : sound stone ∧ accessible stone)
    (rule : ∀ m, figuresRock m → sound m → accessible m → suitable m)
    (earlier : oldAllowed wood)
    (differentCase : ¬ figuresRock wood) :
    suitable stone ∧ ¬ (∀ m, oldAllowed m → figuresRock m) := ⟨rule _ symbol use.1 use.2,fun h => differentCase (h _ earlier)⟩

/-- III.83.3, arg. 6. The objection reasons from the stone tomb and the chalice and paten’s representation of it. The inference requires a rule transferring the materials of represented things to signs. -/
theorem the_stone_tomb_would_determine_the_chalices_material_only_if_a_vessel_had_to_copy_the_material_of_what_it_represents
    {O M : Type}
    (tomb chalice : O)
    (stone : M)
    (material : O → M)
    (represents : O → O → Prop)
    (burial : material tomb = stone)
    (figure : represents chalice tomb)
    (copying : ∀ x y, represents x y → material x = material y) :
    material chalice = stone := (copying _ _ figure).trans burial

/-- III.83.3, ad 6. The reply distinguishes the old practice and the later prescriptions. Its reasoning about the cup concerns holding the liquid securely. A resemblance to the tomb alone cannot settle suitability. -/
theorem a_symbolically_apt_material_can_lack_the_ordinary_fitness_required_of_a_cup_for_its_contents
    {M : Type}
    (stone wood : M)
    (resemblesTomb fragile porous admitted : M → Prop)
    (stoneFigure : resemblesTomb stone)
    (stoneRisk : fragile stone)
    (woodRisk : porous wood)
    (security : ∀ m, admitted m → ¬ fragile m ∧ ¬ porous m) :
    (¬ admitted stone ∧ ¬ admitted wood) ∧ ¬ (∀ m, resemblesTomb m → admitted m) := by
  have no : ¬ admitted stone := fun h => (security _ h).1 stoneRisk
  exact ⟨⟨no,fun h => (security _ h).2 woodRisk⟩,fun h => no (h _ stoneFigure)⟩

/-- III.83.3, arg. 7. The objection parallels precious gold among vessel materials with precious silk among textiles. A rule carrying expense across both kinds of object is needed to reach a requirement for silk. -/
theorem the_argument_for_silk_requires_gold_and_silk_to_be_chosen_by_a_common_rule_of_maximal_price
    {M : Type}
    (gold silk : M)
    (precious prescribed : M → Prop)
    (vessel : precious gold ∧ prescribed gold)
    (fabric : precious silk)
    (criterion : ∀ m n, prescribed m → precious m → precious n → prescribed n) :
    prescribed silk := criterion _ _ vessel.2 vessel.1 fabric

/-- III.83.3, ad 7. The cloth under the body and the vessel for the blood face different practical conditions. The burial sheet permits linen as a direct figure. Aquinas adds the figures of clean conscience and the labor of preparation. -/
theorem the_linen_burial_cloth_supplies_a_safe_resemblance_where_using_stone_for_the_chalice_would_not
    {M : Type}
    (linen stone : M)
    (resembles safe selectedForFigure : M → Prop)
    (figures : resembles linen ∧ resembles stone)
    (conditions : safe linen ∧ ¬ safe stone)
    (selection : ∀ m, selectedForFigure m ↔ (resembles m ∧ safe m)) :
    (selectedForFigure linen ∧ ¬ selectedForFigure stone) ∧ ¬ (∀ m, resembles m → selectedForFigure m) := by
  have no : ¬ selectedForFigure stone := fun h => conditions.2 ((selection _).mp h).2
  exact ⟨⟨(selection _).mpr ⟨figures.1,conditions.1⟩,no⟩,fun h => no (h _ figures.2)⟩

/-- III.83.3, arg. 8. The objector generalizes the temporal ruler’s competence to the Church’s regulation of sacramental administration. The generalization would make a properly constituted consecration depend on every surrounding prescription. -/
theorem the_political_analogy_would_make_the_sacrament_void_if_every_violation_of_a_ministerial_statute_invalidated_the_act
    {A : Type}
    (rite : A)
    (omitsStatute adequate valid : A → Prop)
    (omission : omitsStatute rite)
    (form : adequate rite)
    (analogy : ∀ a, omitsStatute a → ¬ valid a) :
    adequate rite ∧ ¬ valid rite := ⟨form,analogy _ omission⟩

/-- III.83.3, ad 8. Aquinas limits the Church’s regulation here to mode of celebration and use. The priest can consecrate with the requisite matter, words and intention despite violating an ancillary requirement. -/
theorem the_form_matter_and_intention_of_consecration_can_be_present_while_the_minister_breaks_a_rule_governing_its_use
    {A : Type}
    (act : A)
    (byPriest matter words intent observesAncillaries valid licit : A → Prop)
    (ministry : byPriest act)
    (material : matter act)
    (formula : words act)
    (intention : intent act)
    (violation : ¬ observesAncillaries act)
    (institution : ∀ a, byPriest a → matter a → words a → intent a → valid a)
    (norm : ∀ a, licit a → observesAncillaries a) :
    (valid act ∧ ¬ licit act) ∧ ¬ (∀ a, valid a → observesAncillaries a) := by
  have yes := institution _ ministry material formula intention
  exact ⟨⟨yes,fun h => violation (norm _ h)⟩,fun h => violation (h _ yes)⟩

/-- III.83.3, s. c.. Matthew 18:20 supplies the promise of Christ’s presence in the assembly. An additional premise relates the enactments of the Church acting in his name to Christ’s ordering. -/
theorem the_matthaean_promise_and_the_churchs_act_of_ordering_are_two_premises_in_the_appeal_to_christs_authority
    {A : Type}
    (assembled : A)
    (inName present orders warranted : A → Prop)
    (meeting : inName assembled)
    (promise : ∀ a, inName a → present a)
    (action : orders assembled)
    (authority : ∀ a, present a → orders a → warranted a) :
    warranted assembled := authority _ (promise _ meeting) action

/-- III.83.3, co.. Reverence is directed to Christ understood to be truly present. The representation of sanctification concerns the people for whom he suffered according to Hebrews 13. The same material object can carry both aspects. -/
theorem the_reverence_due_to_the_one_contained_and_the_holiness_received_by_the_people_are_distinct_terms_of_dedication
    {O P : Type}
    (vessel : O)
    (christ people : P)
    (dedicated reverent figuresHoliness : O → Prop)
    (honors depicts : O → P → Prop)
    (rite : dedicated vessel)
    (reference : ∀ x, dedicated x → reverent x)
    (figure : ∀ x, dedicated x → figuresHoliness x)
    (honor : ∀ x, reverent x → honors x christ)
    (effect : ∀ x, figuresHoliness x → depicts x people) :
    honors vessel christ ∧ depicts vessel people := by
  have h := Aquinas.Tertia.the_consecration_of_ritual_objects_can_signify_the_sanctification_of_the_faithful O vessel dedicated reverent figuresHoliness rite reference figure
  exact ⟨honor _ h.1,effect _ h.2⟩

end Aquinas.SacredPlacesTheSuitabilityOfMaterialsAndTheFormOfTheRite
