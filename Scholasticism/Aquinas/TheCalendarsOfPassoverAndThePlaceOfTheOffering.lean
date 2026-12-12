import Scholasticism.Lombard.ResurrectionMemoryAndSuffragesArguments
import Scholasticism.Aquinas.TheSubjectOfSufferingAndThePowerOfFruition

namespace Aquinas.TheCalendarsOfPassoverAndThePlaceOfTheOffering

/-- III.46.9, arg. 1. The objection places the meal on the day of the lamb and the Passion on the following day. The proposed identity of dates cannot then stand. Paul’s typological application and Exodus 12 do not by themselves state an identity of dates. -/
theorem the_next_day_of_the_passion_and_the_date_of_the_lamb_challenge_an_exact_date_identity
    {D : Type}
    (meal lamb passion : D)
    (commonDay : meal = lamb)
    (nextDay : passion ≠ meal) :
    passion ≠ lamb := fun eq => nextDay (eq.trans commonDay.symm)

/-- III.46.9, ad 1. Aquinas weighs anticipatory celebration, a delay by others, and simultaneous observance. His preferred account distinguishes the natural day from a feast beginning on the preceding evening. It also distinguishes the particular lamb from the food or span called Passover in John. The paired reading tests the temporal distinction without dating the historical event. -/
theorem the_same_evening_can_precede_a_festive_day_by_one_reckoning_and_begin_its_observance_by_another
    {T : Type}
    (meal : T)
    (beforeFestiveDay partOfObservance : T → Prop)
    (isPrecedingEvening : T → Prop)
    (dating : isPrecedingEvening meal)
    (naturalDay : ∀ t, isPrecedingEvening t → beforeFestiveDay t)
    (festivalRule : ∀ t, isPrecedingEvening t → partOfObservance t) :
    (beforeFestiveDay meal ∧ partOfObservance meal) ∧ ¬ (∀ t, beforeFestiveDay t → ¬ partOfObservance t) := by
  have beforeDay := naturalDay _ dating
  have belongs := festivalRule _ dating
  exact ⟨⟨beforeDay,belongs⟩,fun exclude => exclude _ beforeDay belongs⟩

/-- III.46.9, arg. 2. The objection compares Mark’s third hour with a proposed sixth hour drawn from the image of the exalted sun. Identifying one timestamp and one reckoning across the reports is a condition of the conflict. -/
theorem one_timestamp_cannot_be_both_the_third_hour_and_the_sixth_hour_under_a_single_reckoning
    {T : Type}
    (hour : T)
    (third sixth : T)
    (distinctHours : T → T → Prop)
    (mark : hour = third)
    (difference : distinctHours third sixth)
    (exclusion : ∀ a b, distinctHours a b → a ≠ b) :
    hour ≠ sixth := fun eq => exclusion _ _ difference (mark.symm.trans eq)

/-- III.46.9, ad 2. Aquinas cites Augustine Harmony III.13 for readings relating Mark 15:25 and John 19:14. One attaches the time of the appeal for condemnation to one report and the later handing over to another. He also reports counting hours from the preparation and a suggested Greek numeral error. The formal reading only establishes the consistency of distinguishing stages. -/
theorem different_stages_of_the_account_can_carry_different_hour_references_without_two_dates_for_one_stage
    {E T : Type}
    (demand handover : E)
    (third nearSixth : T)
    (time : E → T)
    (early : time demand = third)
    (late : time handover = nearSixth)
    (distinct : third ≠ nearSixth) :
    demand ≠ handover := fun eq => distinct (early.symm.trans ((congrArg time eq).trans late))

/-- III.46.9, arg. 3. The objector carries the noon comparison over into the year by choosing the summer solstice. If maximum annual height were a necessary criterion of fittingness, the spring equinox would be excluded. -/
theorem taking_the_suns_greatest_annual_height_as_the_only_correspondence_would_exclude_the_equinox
    {T : Type}
    (spring : T)
    (atMaximum fits : T → Prop)
    (season : ¬ atMaximum spring)
    (criterion : ∀ t, fits t → atMaximum t) :
    ¬ fits spring := fun f => season (criterion _ f)

/-- III.46.9, ad 3. The reply adopts the historical Christian analogy between creation and renewal at the equinox. Increasing daylight figures the passage from darkness to light. Summer in Matthew 24 figures the fullness assigned to the second advent. The use of two seasons thus depends on different stages of the signified good. -/
theorem a_season_of_growing_light_and_the_season_signifying_full_light_can_correspond_to_different_advents
    {S A : Type}
    (spring summer : S)
    (first second : A)
    (figures : S → A → Prop)
    (begins : figures spring first)
    (fullness : figures summer second)
    (stages : first ≠ second) :
    (∃ s, figures s first) ∧ (∃ s, figures s second) ∧ ¬ (∀ s t a b, figures s a → figures t b → a = b) := ⟨⟨spring,begins⟩,⟨summer,fullness⟩,fun all => stages (all _ _ _ _ begins fullness)⟩

/-- III.46.9, arg. 4. John 9:5 supplies the image of light in the world. The objection orders lengths of earthly presence according to a continuation of that particular benefit. A rule giving exclusive weight to duration yields the proposed preference. -/
theorem assigning_more_earthly_time_to_a_light_would_favor_a_longer_life_on_that_single_measure
    {T : Type}
    (later earlier : T)
    (longerPresence longerBenefit preferable : T → T → Prop)
    (extension : longerPresence later earlier)
    (light : ∀ a b, longerPresence a b → longerBenefit a b)
    (criterion : ∀ a b, longerBenefit a b → preferable a b) :
    preferable later earlier := criterion _ _ (light _ _ extension)

/-- III.46.9, ad 4. Aquinas invokes Ephesians 4:13 for the third reason, the maturity prefigured by Christ’s death and resurrection. Lombard IV.44 c.1 uses the same text to distinguish a common mature state from identical bodily measures. His result applied to the two persons yields the limit of the exemplar. Aquinas’s two further reasons concern the gift of life at its prime and the absence of senile decline. -/
theorem taking_christs_mature_age_as_an_exemplar_does_not_require_every_restored_body_to_share_his_stature
    {P : Type}
    (christ another : P)
    (age ownMeasure restoredMeasure : P → Nat)
    (maturity : age christ = age another)
    (personal : ∀ p, restoredMeasure p = ownMeasure p)
    (difference : ownMeasure christ ≠ ownMeasure another) :
    (age christ = age another ∧ restoredMeasure christ ≠ restoredMeasure another) ∧ ¬ (∀ a b, age a = age b → restoredMeasure a = restoredMeasure b) := by
  have master := Lombard.a_common_mature_age_is_consistent_with_distinct_bodily_measures christ another age ownMeasure restoredMeasure maturity personal difference
  exact ⟨master,fun uniform => master.2 (uniform _ _ master.1)⟩

/-- III.46.9, s. c.. The authority joins John 2 and John 13. On Augustine’s interpretation the hour follows what Christ judged sufficient to accomplish in the interval. Differing truth values at two occasions are consistent and distinguish those occasions. The text makes the appointed hour one of willing action. -/
theorem an_hour_announced_as_not_yet_come_at_one_event_can_have_come_at_a_later_event
    {T : Type}
    (cana supper : T)
    (appointedHourCome : T → Prop)
    (early : ¬ appointedHourCome cana)
    (late : appointedHourCome supper) :
    cana ≠ supper ∧ (∃ t, appointedHourCome t) := ⟨fun same => early (same.symm ▸ late),⟨supper,late⟩⟩

/-- III.46.10, arg. 1. The objection appeals to Nazareth as the place of conception and Bethlehem as the place of birth. Its geographic conclusion presupposes that these exhaust fitting sites of the Passion. -/
theorem requiring_the_place_of_suffering_to_be_one_of_the_places_of_origin_would_exclude_jerusalem
    {L : Type}
    (jerusalem nazareth bethlehem : L)
    (fits : L → Prop)
    (distinct : jerusalem ≠ nazareth ∧ jerusalem ≠ bethlehem)
    (rule : ∀ l, fits l → l = nazareth ∨ l = bethlehem) :
    ¬ fits jerusalem := fun h => (rule _ h).elim distinct.1 distinct.2

/-- III.46.10, ad 1. Aquinas offers four grounds for Jerusalem: its place in sacrificial worship, the symbolic center of the world in the psalm, public humility, and the presence of actors in the Passion narrative. Leo’s contrast with Bethlehem supplies the selected deduction. Distinct ends can have distinct fitting places. -/
theorem a_city_may_be_chosen_in_relation_to_sacrifice_while_another_was_chosen_for_birth
    {L E : Type}
    (jerusalem bethlehem : L)
    (passion birth : E)
    (fits : L → E → Prop)
    (sacrifice : fits jerusalem passion)
    (nativity : fits bethlehem birth)
    (locations : jerusalem ≠ bethlehem) :
    (∃ l, fits l passion) ∧ (∃ l, fits l birth) ∧ ¬ (∀ a b, fits a passion → fits b birth → a = b) := ⟨⟨jerusalem,sacrifice⟩,⟨bethlehem,nativity⟩,fun only => locations (only _ _ sacrifice nativity)⟩

/-- III.46.10, arg. 2. The objection localizes the sacrifice at the temple and extends this location to the fulfillment. The incompatibility of inside and outside would exclude the latter, provided the comparison does concern one and the same stage. The reply differentiates stages of the type. -/
theorem locating_every_stage_of_a_sacrifice_at_its_sanctuary_would_conflict_with_the_outside_gate_reference
    {E : Type}
    (passion : E)
    (inside outside : E → Prop)
    (comparison : inside passion)
    (opposite : ∀ e, inside e → ¬ outside e) :
    ¬ outside passion := opposite _ comparison

/-- III.46.10, ad 2. Leviticus 16 and Hebrews 13 attach the blood and the bodies to different places in the rite. Hebrews explicitly makes the outside the camp a figure of the outside the gate. Two stages of one offering therefore refute a universal restriction of every stage to the sanctuary. -/
theorem leviticus_and_hebrews_distinguish_the_interior_and_exterior_stages_of_one_offering
    {E : Type}
    (blood body : E)
    (stage inside outside : E → Prop)
    (rite : stage blood ∧ inside blood)
    (remaining : stage body ∧ outside body)
    (separation : ∀ e, outside e → ¬ inside e) :
    (∃ e, stage e ∧ inside e) ∧ (∃ e, stage e ∧ outside e) ∧ ¬ (∀ e, stage e → inside e) := ⟨⟨blood,rite⟩,⟨body,remaining⟩,fun all => separation _ remaining.2 (all _ remaining.1)⟩

/-- III.46.10, arg. 3. The objection takes the Latin Joshua 14:15 as naming Adam and treats his tomb as a required site of the remedy. The Nova Vulgata describes Arba as a great man among the Anakim. The theorem is conditional on the objection’s identification and proposed matching rule. -/
theorem the_hebron_argument_requires_reading_the_named_great_man_as_adam_and_a_rule_of_geographical_matching
    {L : Type}
    (hebron jerusalem : L)
    (adamsTomb placeOfRemedy : L → Prop)
    (reading : adamsTomb hebron)
    (unique : ∀ l, adamsTomb l → l = hebron)
    (matching : ∀ l, placeOfRemedy l → adamsTomb l)
    (separatePlaces : jerusalem ≠ hebron) :
    (∃ l, adamsTomb l) ∧ ¬ placeOfRemedy jerusalem := ⟨⟨hebron,reading⟩,fun h => separatePlaces (unique _ (matching _ h))⟩

/-- III.46.10, ad 3. Jerome on Matthew 27:33 rejects the popular identification of Calvary with Adam’s tomb. Aquinas explains the site in relation to the many whom the Passion concerns. If an additional person falls under this benefit, the benefit cannot be limited to the burial place’s individual occupant. The argument uses no finding about the location of a tomb. -/
theorem a_remedy_extending_beyond_adams_personal_fault_cannot_be_adequately_explained_by_that_fault_alone
    {P : Type}
    (adam another : P)
    (benefits : P → Prop)
    (universal : ∀ p, benefits p)
    (anotherPerson : another ≠ adam) :
    (benefits adam ∧ benefits another) ∧ ¬ (∀ p, benefits p → p = adam) := ⟨⟨universal _,universal _⟩,fun sole => anotherPerson (sole _ (universal _))⟩

/-- III.46.10, s. c.. Luke 13:33 supplies the prophetic premise. Under Aquinas’s application of the saying to Christ’s departure, an outside-Jerusalem reading conflicts with it. The interpretation pertains to the prophetic death described in Luke. -/
theorem lukes_saying_concerning_the_prophet_has_a_conditional_geographic_consequence
    {P : Type}
    (christ : P)
    (diesAsProphet outside : P → Prop)
    (luke : ∀ p, diesAsProphet p → ¬ outside p)
    (application : diesAsProphet christ) :
    ¬ outside christ := luke _ application

end Aquinas.TheCalendarsOfPassoverAndThePlaceOfTheOffering
