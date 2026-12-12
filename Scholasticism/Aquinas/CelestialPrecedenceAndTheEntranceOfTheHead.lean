import Scholasticism.Aquinas.TheSubjectAndThePowerOfTheAscension

namespace Aquinas.CelestialPrecedenceAndTheEntranceOfTheHead

/-- III.57.4, arg. 1. The objection reads the throne in heaven as a subject enclosed within a greater body. With this meaning of inclusion a superior containing heaven would remain. -/
theorem being_in_heaven_would_exclude_being_above_the_heavens_if_the_psalm_meant_being_enclosed
    {P : Type}
    (lord heaven : P)
    (encloses above : P → P → Prop)
    (reading : encloses heaven lord)
    (criterion : ∀ a b, encloses a b → ¬ above b a) :
    ¬ above lord heaven := criterion _ _ reading

/-- III.57.4, ad 1. Aquinas reverses the direction of dependence. On his reading heaven is contained by God. One cannot infer from this that God is enclosed by it. The inference needs a symmetric relation, contrary to this account. -/
theorem the_location_of_the_throne_in_heaven_does_not_make_the_heavens_a_container_of_god
    {P : Type}
    (lord heaven : P)
    (contains : P → P → Prop)
    (dominion : contains lord heaven)
    (asymmetric : ∀ a b, contains a b → ¬ contains b a) :
    contains lord heaven ∧ ¬ contains heaven lord := ⟨dominion,asymmetric _ _ dominion⟩

/-- III.57.4, arg. 2. In the scholastic cosmology, passage through a solid intervening body would require division or colocation. The objector rules out both alternatives and infers the impossibility of passage. -/
theorem a_barrier_to_all_bodily_passage_would_follow_from_the_objections_assumptions_about_the_intervening_heavens
    {E : Type}
    (ascent : E)
    (passes division sharesPlace : E → Prop)
    (conditions : ∀ e, passes e → division e ∨ sharesPlace e)
    (first : ¬ division ascent)
    (second : ¬ sharesPlace ascent) :
    ¬ passes ascent := fun h => (conditions _ h).elim first second

/-- III.57.4, ad 2. The reply expressly uses Gregory on the closed doors and the Virgin’s childbirth. The argument for III.54.1 distinguishes divine causation of a particular event from a universal bodily property. Aquinas appeals to the same distinction here. -/
theorem a_miraculous_passage_through_the_intervening_heavens_does_not_require_an_intrinsic_capacity_common_to_bodies
    {E : Type}
    (passage : E)
    (actual byDivinity : E → Prop)
    (event : actual passage)
    (explanation : ∀ e, actual e → byDivinity e) :
    byDivinity passage ∧ (∃ capacities : E → Prop, ¬ capacities passage ∧ byDivinity passage) := (Aquinas.BodilyRealityGloryAndTheWitnessOfTheScars.a_divinely_effected_event_need_not_be_an_intrinsic_capacity_of_all_glorified_bodies passage actual byDivinity event explanation).imp_right And.left

/-- III.57.4, arg. 3. Acts describes a cloud withdrawing Christ from the disciples’ sight. The objection infers a limit on his ascent by treating the cloud as the vehicle for the entire motion. -/
theorem the_clouds_altitude_would_bound_christs_ascent_if_it_carried_him_for_the_entire_journey
    {E : Type}
    (cloud christ : E)
    (reachesAbove : E → Prop)
    (limit : ¬ reachesAbove cloud)
    (vehicle : reachesAbove christ → reachesAbove cloud) :
    ¬ reachesAbove christ := fun h => limit (vehicle h)

/-- III.57.4, ad 3. The reply reads the cloud by the tabernacle type. Its role in the account is to indicate divine glory. The cloud’s significance therefore offers no general premise that a visible sign caused the motion. -/
theorem the_cloud_in_acts_can_signify_divinity_without_being_the_vehicle_or_source_of_motion
    {E : Type}
    (cloud : E)
    (signifies transports : E → Prop)
    (typology : signifies cloud)
    (account : ¬ transports cloud) :
    ¬ (∀ e, signifies e → transports e) := fun all => account (all _ typology)

/-- III.57.4, arg. 4. The objector extends the natural tendency of earth to a glorious body. Since a permanently forced state is excluded in this physics, retaining the initial premise about the state would preclude lasting rest. -/
theorem perpetual_rest_above_the_heavens_would_be_excluded_if_such_rest_remained_against_nature
    {S : Type}
    (heavenlyRest : S)
    (forced perpetual : S → Prop)
    (premise : forced heavenlyRest)
    (physics : ∀ s, forced s → ¬ perpetual s) :
    ¬ perpetual heavenlyRest := physics _ premise

/-- III.57.4, ad 4. Aquinas distinguishes elementary tendency from the state of glory. In that state conformity to the blessed soul makes rest following ascent willing. The argument used against perpetual forced rest then lacks its premise. -/
theorem a_glorified_bodys_obedience_to_the_soul_removes_the_supposed_violence_of_its_heavenly_rest
    {B : Type}
    (body : B)
    (conformed restingWillingly forcedRest : B → Prop)
    (glory : conformed body)
    (soul : ∀ b, conformed b → restingWillingly b)
    (willing : ∀ b, restingWillingly b → ¬ forcedRest b) :
    restingWillingly body ∧ ¬ forcedRest body := ⟨soul _ glory,willing _ (soul _ glory)⟩

/-- III.57.4, s. c.. Aquinas takes the plural in Ephesians 4:10 universally. A particular heaven falls under the comparison to the ascended Christ on that reading. -/
theorem the_universal_in_ephesians_four_includes_each_of_the_heavens_in_its_assertion
    {H : Type}
    (h : H)
    (heavenly exceeded : H → Prop)
    (ephesians : ∀ x, heavenly x → exceeded x)
    (caseGiven : heavenly h) :
    exceeded h := ephesians _ caseGiven

/-- III.57.5, arg. 1. The objection distinguishes the local presence of a body from the presence of a spirit. Its inference bars a comparison of ranks only under an extra requirement of exactly the same mode of presence. -/
theorem the_comparison_of_body_and_spirit_would_fail_if_every_comparison_required_univocal_location
    {R : Type}
    (body spirit : R)
    (localMode : R → R)
    (comparable : R → R → Prop)
    (difference : localMode body ≠ localMode spirit)
    (criterion : ∀ a b, comparable a b → localMode a = localMode b) :
    ¬ comparable body spirit := fun h => difference (criterion _ _ h)

/-- III.57.5, ad 1. Aquinas grants different senses of place and supplies the common rule fitting a higher place to a greater dignity. Having different modes of presence does not refute a comparison calculated with that rule. -/
theorem different_modes_of_presence_can_still_admit_a_comparison_by_dignity
    {R : Type}
    (body spirit : R)
    (mode : R → R)
    (greater higher : R → R → Prop)
    (distinction : mode body ≠ mode spirit)
    (dignity : greater body spirit)
    (fitting : ∀ a b, greater a b → higher a b) :
    higher body spirit ∧ mode body ≠ mode spirit := ⟨fitting _ _ dignity,distinction⟩

/-- III.57.5, arg. 2. Aquinas’s objector cites Augustine on the natural priority of spirit over body and applies an order of place to that ranking. It would give the desired result under an exclusive natural criterion. -/
theorem augustines_natural_precedence_of_spirit_would_determine_the_result_if_natural_rank_were_the_only_measure
    {E : Type}
    (body angel : E)
    (naturallyHigher above : E → E → Prop)
    (augustine : naturallyHigher angel body)
    (criterion : ∀ a b, naturallyHigher a b → ¬ above b a) :
    ¬ above body angel := criterion _ _ augustine

/-- III.57.5, ad 2. The natural rank of bodies is conceded. The reply invokes the dignity of the body personally united to the Word, which the article’s theorem applies to this comparison with a spiritual creature. -/
theorem the_dignity_of_personal_union_furnishes_a_ground_of_comparison_additional_to_natural_bodily_rank
    {E : Type}
    (christ angel : E)
    (union creature : E → Prop)
    (superior naturalPrecedence : E → E → Prop)
    (assumed : union christ)
    (angelic : creature angel)
    (dignity : ∀ x y, union x → creature y → superior x y)
    (natural : naturalPrecedence angel christ) :
    superior christ angel ∧ naturalPrecedence angel christ := ⟨Aquinas.Tertia.superiority_over_spiritual_creatures_belongs_to_the_personal_union E christ angel union superior creature assumed angelic dignity,natural⟩

/-- III.57.5, arg. 3. In the physical model of the objection every place contains a body and no naturally situated body exceeds the spiritual order. Taken together, those conditions exclude a place exceeding spirits in that physical comparison. -/
theorem the_absence_of_an_empty_higher_place_rules_out_ascent_only_on_the_proposed_physical_interpretation
    {L B : Type}
    (occupies : B → L → Prop)
    (higher : L → Prop)
    (noVacuum : ∀ l, ∃ b, occupies b l)
    (order : ∀ b l, occupies b l → ¬ higher l) :
    ∀ l, ¬ higher l := fun l => (noVacuum l).elim fun b hb => order b l hb

/-- III.57.5, ad 3. No location considered as a location has the dignity of a spiritual substance. Aquinas’s positive comparison concerns the worth of the person whose body occupies a place. A difference in these comparisons suffices to block the physical inference. -/
theorem the_worth_of_a_place_and_the_dignity_of_its_occupant_have_distinct_objects
    {E : Type}
    (place occupant spirit : E)
    (aboveInWorth : E → E → Prop)
    (placeOrder : ¬ aboveInWorth place spirit)
    (union : aboveInWorth occupant spirit) :
    occupant ≠ place := fun same => placeOrder (same ▸ union)

/-- III.57.5, s. c.. Ephesians 1 names principalities and powers and adds the names of this age and the age to come. The relevant angelic case is included in this scriptural scope. -/
theorem ephesians_one_extends_christs_precedence_to_the_principalities_and_powers_it_names
    {E : Type}
    (angel : E)
    (principality placedAbove : E → Prop)
    (ephesians : ∀ x, principality x → placedAbove x)
    (caseGiven : principality angel) :
    placedAbove angel := ephesians _ caseGiven

/-- III.57.6, arg. 1. The Ascension belongs to the reward of the way already completed. The objection must add that every saving cause earns salvation as a merit. Then the nonmeritorious reward would indeed lack all saving causality. -/
theorem being_the_reward_of_exaltation_would_exclude_saving_causality_if_merit_exhausted_causality
    {E : Type}
    (ascension : E)
    (reward merits saves : E → Prop)
    (exalted : reward ascension)
    (distinction : ∀ e, reward e → ¬ merits e)
    (exclusive : ∀ e, saves e → merits e) :
    ¬ saves ascension := fun h => distinction _ exalted (exclusive _ h)

/-- III.57.6, ad 1. Aquinas reuses the account of resurrection. The effect of the glorified humanity depends on divine power, so the Ascension can be causally effective after the way of meriting is complete. -/
theorem a_nonmeritorious_effective_cause_can_contribute_to_salvation_on_the_same_distinction_used_for_resurrection
    {E : Type}
    (ascension divinity salvation : E)
    (instrumentOf produces : E → E → Prop)
    (merits : E → Prop)
    (union : instrumentOf ascension divinity)
    (principal : produces divinity salvation)
    (instrument : ∀ x y z, instrumentOf x y → produces y z → produces x z)
    (reward : ¬ merits ascension) :
    (produces ascension salvation ∧ produces divinity salvation) ∧ ¬ merits ascension := ⟨Aquinas.Tertia.instrumental_human_action_does_not_displace_the_principal_divine_cause E ascension divinity salvation instrumentOf produces union principal instrument,reward⟩

/-- III.57.6, arg. 2. The objection cites Hebrews 10 and grants the Passion as a cause of access. Its exclusion of the Ascension depends on counting the modes of causing access as one exclusive office. -/
theorem the_attribution_of_access_to_the_blood_in_hebrews_excludes_the_ascension_only_if_the_cause_of_access_is_unique
    {E : Type}
    (passion ascension : E)
    (opens : E → Prop)
    (hebrews : opens passion)
    (difference : passion ≠ ascension)
    (uniqueness : ∀ a b, opens a → opens b → a = b) :
    ¬ opens ascension := fun h => difference (uniqueness _ _ hebrews h)

/-- III.57.6, ad 2. The Passion removes sin as an obstacle and merits access. The Ascension begins possession in the head whom the members follow. Reapplying the conclusion in III.49.5 gives a saving contribution of each under the relevant description. -/
theorem the_removal_of_the_barrier_in_the_passion_and_the_heads_actual_entrance_both_contribute_to_the_members_access
    {E : Type}
    (passion ascension : E)
    (removes leads contributes : E → Prop)
    (redemption : removes passion)
    (entrance : leads ascension)
    (causeA : ∀ e, removes e → contributes e)
    (causeB : ∀ e, leads e → contributes e)
    (difference : passion ≠ ascension) :
    (contributes passion ∧ contributes ascension) ∧ ¬ (∀ a b, contributes a → contributes b → a = b) := Aquinas.PriorLoveOpenedAccessAndTheGloryOfTheBody.removing_the_obstacle_and_leading_into_possession_can_be_assigned_to_distinct_events passion ascension removes leads contributes redemption entrance causeA causeB difference

/-- III.57.6, arg. 3. Acts promises a return and relates Christ’s appearance to Paul. Inferring that heavenly dignity cannot be permanent requires identifying it with uninterrupted local absence from the earth. -/
theorem the_return_in_acts_would_conflict_with_permanent_heavenly_reign_if_permanence_excluded_every_other_appearance
    {T : Type}
    (appearance : T)
    (onEarth dignity : T → Prop)
    (acts : onEarth appearance)
    (restriction : ∀ t, dignity t → ¬ onEarth t) :
    ¬ (∀ t, dignity t) := fun all => restriction _ (all _) acts

/-- III.57.6, ad 3. Aquinas distinguishes enduring right and dignity from local presence at every instant. He reads Paul in Acts 9 and 1 Corinthians 15 as attesting bodily presence. This case leaves the dignity intact on his stated premises. -/
theorem an_appearance_to_paul_is_compatible_with_a_permanent_right_to_the_heavenly_dwelling
    {T : Type}
    (damascus : T)
    (heavenlyRight earthlyAppearance : T → Prop)
    (permanent : ∀ t, heavenlyRight t)
    (paul : earthlyAppearance damascus) :
    (∃ t, heavenlyRight t ∧ earthlyAppearance t) ∧ ¬ (∀ t, heavenlyRight t → ¬ earthlyAppearance t) := ⟨⟨damascus,permanent _,paul⟩,fun all => all _ (permanent _) paul⟩

/-- III.57.6, s. c.. The counterauthority interprets departure in John 16:7 in relation to the Ascension. Under the identification, the benefit attached to departure belongs to the Ascension. -/
theorem the_benefit_of_christs_departure_is_asserted_for_the_disciples_in_john_sixteen
    {E : Type}
    (departure ascension : E)
    (benefits : E → Prop)
    (john : benefits departure)
    (reading : departure = ascension) :
    benefits ascension := reading ▸ john

end Aquinas.CelestialPrecedenceAndTheEntranceOfTheHead
