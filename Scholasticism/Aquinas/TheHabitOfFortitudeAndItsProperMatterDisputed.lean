import Scholasticism.Aquinas.ParentageAndTheGeneralClaimsOfNeighborsInTheDecalogueDisputed

namespace Aquinas.TheHabitOfFortitudeAndItsProperMatterDisputed

/-- II-II.123.1, arg. 1. The objection reads 2 Corinthians 12 as locating the perfection of virtue in weakness, then takes fortitude to exclude weakness. The opposition yields its conclusion only when the same predicate of weakness occurs in both premises. -/
theorem pauls_saying_appears_to_exclude_fortitude_only_if_strength_and_weakness_are_attributed_in_one_respect
    {H : Type}
    (perfectedVirtue requiresWeakness : H → Prop)
    (fortitude : H)
    (paulineReading : ∀ h, perfectedVirtue h → requiresWeakness h)
    (sameRespect : ¬ requiresWeakness fortitude) :
    ¬ perfectedVirtue fortitude := fun h => sameRespect (paulineReading fortitude h)

/-- II-II.123.1, arg. 2. The objection cites persons who seem courageous through ignorance, expectation, expertise, or a passion. Where the outward action occurs without choice of its proper end, its appearance fails to prove moral virtue. -/
theorem the_outward_appearance_of_courage_alone_does_not_establish_the_choice_required_by_a_moral_virtue
    {A : Type}
    (appearsCourageous choosesDueEnd fromVirtue : A → Prop)
    (act : A)
    (appearance : appearsCourageous act)
    (otherCause : ¬ choosesDueEnd act)
    (rationalChoice : ∀ a, fromVirtue a → choosesDueEnd a) :
    ∃ a, appearsCourageous a ∧ ¬ fromVirtue a := ⟨act,appearance,fun h => otherCause (rationalChoice act h)⟩

/-- II-II.123.1, arg. 3. The objection assigns fortitude to the body on account of temperament. Its conclusion needs a premise stronger than bodily influence, namely that the disposition in question belongs exclusively to the body. -/
theorem an_exclusively_bodily_location_would_exclude_the_virtue_of_the_mind
    {H : Type}
    (qualityOfMind virtueOfPerson : H → Prop)
    (strength : H)
    (mental : ∀ h, virtueOfPerson h → qualityOfMind h)
    (exclusive : ¬ qualityOfMind strength) :
    ¬ virtueOfPerson strength := fun h => exclusive (mental strength h)

/-- II-II.123.1, s. c.. The contrary attributes the enumeration of courage among the virtues to Augustine. The answer explains what makes the act beneficial by tracing resistance to displacing fear through the rational good preserved. -/
theorem augustines_enumeration_and_the_preservation_of_a_rational_good_supply_distinct_grounds_for_classifying_fortitude
    {A : Type}
    (resists preserves beneficial : A → Prop)
    (deed : A)
    (steadfast : resists deed)
    (reason : ∀ a, resists a → preserves a)
    (worth : ∀ a, preserves a → beneficial a) :
    beneficial deed := Aquinas.CourageAndReason.firmness_can_preserve_the_good_of_reason_against_an_obstacle resists preserves beneficial deed steadfast reason worth

/-- II-II.123.1, ad 1. Aquinas reads Paul as speaking of the weakness of the flesh. He distinguishes the patience that bears it from the humility that acknowledges it. A witness with weakness of body and steadiness of mind refutes their alleged incompatibility. -/
theorem paul_can_describe_bodily_weakness_in_someone_who_endures_it_with_strength_of_mind
    {P : Type}
    (weakInBody strongInMind : P → Prop)
    (sufferer : P)
    (frailty : weakInBody sufferer)
    (endurance : strongInMind sufferer) :
    ¬ (∀ p, weakInBody p → ¬ strongInMind p) := fun h => h sufferer frailty endurance

/-- II-II.123.1, ad 2. The three ways difficulty can appear diminished are three of five grounds for apparent courage. -/
inductive GroundOfApparentCourage where
  | ignorance | confidenceFromExperience | learnedSkill | passion | choiceOfAnotherEnd
  deriving DecidableEq

inductive ExplanationOfAppearance where
  | diminishedDifficulty | impulse | differentEnd
  deriving DecidableEq

def explanationOf : GroundOfApparentCourage → ExplanationOfAppearance
  | .ignorance | .confidenceFromExperience | .learnedSkill => .diminishedDifficulty
  | .passion => .impulse
  | .choiceOfAnotherEnd => .differentEnd

theorem five_grounds_of_apparent_courage_fall_under_three_distinct_kinds_of_explanation (g : GroundOfApparentCourage) :
    (explanationOf g = .diminishedDifficulty ↔
      g = .ignorance ∨ g = .confidenceFromExperience ∨ g = .learnedSkill) ∧
    (explanationOf g = .impulse ↔ g = .passion) ∧
    (explanationOf g = .differentEnd ↔ g = .choiceOfAnotherEnd) := by
  cases g <;> decide

/-- II-II.123.1, ad 3. Aquinas takes bodily strength as an analogy and temperament as a possible natural inclination. The earlier result on natural aptitude distinguishes a fixed disposition from a complete capacity for fitting choice across circumstances. -/
theorem a_bodily_temperament_can_supply_an_inclination_without_constituting_the_completed_virtue_of_courage
    {H : Type}
    (naturalBeginning fixedMode complete : H → Prop)
    (temperament : H)
    (aptitude : naturalBeginning temperament)
    (determination : ∀ h, naturalBeginning h → fixedMode h)
    (circumstances : ∀ h, complete h → ¬ fixedMode h) :
    naturalBeginning temperament ∧ ¬ complete temperament := Aquinas.MoralVirtueOrigins.natural_aptitude_leaves_variable_action_to_formation naturalBeginning fixedMode complete temperament aptitude determination circumstances

/-- II-II.123.2, arg. 1. The objector reads Wisdom 8 as using the common word for virtue to designate fortitude. If a common word could only have a common use, this would exclude a special use. The extra linguistic premise is stated explicitly. -/
theorem the_common_name_for_virtue_in_wisdom_does_not_by_itself_identify_all_its_particular_uses
    {W : Type}
    (commonName particularUse : W → Prop)
    (wordUsed : W)
    (shared : commonName wordUsed)
    (restrictive : ∀ w, commonName w → ¬ particularUse w) :
    ¬ particularUse wordUsed := restrictive wordUsed shared

/-- II-II.123.2, arg. 2. The objection cites the wide range of difficulties covered by Ambrose. Its inference supposes that no determinate excellence can assist the exercise of all the virtues. -/
theorem ambroses_description_of_defending_all_virtues_excludes_a_special_virtue_only_under_an_exclusivity_premise
    {V : Type}
    (protectsAll special : V → Prop)
    (fortitude : V)
    (ambrose : protectsAll fortitude)
    (exclusion : ∀ v, special v → ¬ protectsAll v) :
    ¬ special fortitude := fun h => exclusion fortitude h ambrose

/-- II-II.123.2, arg. 3. The objection appeals to the derivation from firmness and to Aristotle on stable activity. The inference supports a general condition wherever an action proceeds from virtue. -/
theorem the_stability_required_for_all_virtuous_action_gives_the_term_fortitude_a_general_use
    {A : Type}
    (fromVirtue firm bearsBroadDescription : A → Prop)
    (stability : ∀ a, fromVirtue a → firm a)
    (usage : ∀ a, firm a → bearsBroadDescription a) :
    ∀ a, fromVirtue a → bearsBroadDescription a := fun a h => usage a (stability a h)

/-- II-II.123.2, s. c.. Gregory enumerates fortitude alongside other virtues. The distinction already drawn for the cardinal virtues shows how two habits can both be firm while differing in their proper matter. -/
theorem gregory_can_enumerate_fortitude_separately_even_though_firmness_belongs_to_temperance_as_well
    {H O : Type}
    (firm : H → Prop)
    (matter : H → O)
    (courage temperance : H)
    (first : firm courage)
    (second : firm temperance)
    (objects : matter courage ≠ matter temperance) :
    firm courage ∧ firm temperance ∧ courage ≠ temperance := Aquinas.MoralCardinalVirtues.special_matter_distinguishes_cardinal_habits firm matter courage temperance first second objects

/-- II-II.123.2, ad 1. The reply explains the name through two senses of power. Excellence of a principle of action has a general use. Excellence specifically in resistance has a narrower use. A good operation outside that special matter distinguishes their extensions. -/
theorem the_use_of_virtue_for_resisting_corruption_is_narrower_than_its_use_for_acting_well
    {A : Type}
    (wellDone resistsCorruption : A → Prop)
    (ordinary : A)
    (good : wellDone ordinary)
    (differentMatter : ¬ resistsCorruption ordinary) :
    ¬ (∀ a, wellDone a → resistsCorruption a) := fun h => differentMatter (h ordinary good)

/-- II-II.123.2, ad 2. Aquinas reads Ambrose first in the broad sense. In the strict sense, he still distinguishes the determinate matter of the virtue from the assistance its exercise can provide in lesser difficulties. The transfer requires a downward-closure premise. -/
theorem ability_to_hold_firm_at_the_greater_difficulty_can_assist_under_a_lesser_one
    {D : Type}
    (noHarderThan : D → D → Prop)
    (canStandFirm : D → Prop)
    (lesser greater : D)
    (order : noHarderThan lesser greater)
    (demanding : canStandFirm greater)
    (transfer : ∀ a b, noHarderThan a b → canStandFirm b → canStandFirm a) :
    canStandFirm lesser ∧ canStandFirm greater := ⟨transfer lesser greater order demanding,demanding⟩

/-- II-II.123.2, ad 3. Aquinas assigns the objection specifically to the first meaning of fortitude. An ordinary good act can be firm without involving grave danger, and hence without exercising the virtue in its strict matter. -/
theorem the_argument_from_firmness_establishes_a_general_condition_without_exhausting_the_strict_meaning
    {A : Type}
    (firm graveDanger strictlyCourageous : A → Prop)
    (ordinary : A)
    (stability : firm ordinary)
    (safe : ¬ graveDanger ordinary)
    (matter : ∀ a, strictlyCourageous a → graveDanger a) :
    ∃ a, firm a ∧ ¬ strictlyCourageous a := Aquinas.CourageAndReason.general_firmness_extends_beyond_fortitude_in_its_specific_matter firm graveDanger strictlyCourageous ordinary stability safe matter

/-- II-II.123.3, arg. 1. The objection compares Gregory’s account of opposing pleasures with the proposed account of fear and daring. Moving from the former to an exclusion of the latter requires an exclusivity premise about every sense of fortitude. -/
theorem gregorys_description_of_resisting_pleasure_excludes_fear_only_if_the_two_kinds_of_matter_are_mutually_exclusive
    {V : Type}
    (concernsPleasure concernsFear : V → Prop)
    (courage : V)
    (gregory : concernsPleasure courage)
    (excludes : ∀ v, concernsPleasure v → ¬ concernsFear v) :
    ¬ concernsFear courage := excludes courage gregory

/-- II-II.123.3, arg. 2. The objection appeals to Cicero on dangers and labors. Its exclusion of passions requires assuming that an outward object cannot also be encountered through a passion directed toward it. -/
theorem describing_a_danger_as_external_does_not_establish_that_fear_has_no_role_in_facing_it
    {A : Type}
    (meetsExternalDanger orderedThroughFear : A → Prop)
    (act : A)
    (outward : meetsExternalDanger act)
    (exclusive : ∀ a, meetsExternalDanger a → ¬ orderedThroughFear a) :
    ¬ orderedThroughFear act := exclusive act outward

/-- II-II.123.3, arg. 3. The objection recalls the earlier treatment of the passions in order to ask why daring should be preferred to hope. That earlier argument identifies hoped-for good and feared evil as distinct objects under the assumed contrariety of their aspects. -/
theorem opposition_of_hope_and_fear_can_be_established_by_their_different_formal_objects
    {A G : Type}
    (object : A → G)
    (apprehendedGood apprehendedEvil : G → Prop)
    (fear hope : A)
    (evil : apprehendedEvil (object fear))
    (good : apprehendedGood (object hope))
    (contraries : ∀ g, apprehendedGood g → ¬ apprehendedEvil g) :
    object fear ≠ object hope := Aquinas.MoralFear.fear_and_hope_distinguished_by_object object apprehendedGood apprehendedEvil fear hope evil good contraries

/-- II-II.123.3, s. c.. The contrary cites Books II and III of the Ethics. The answer distinguishes what must be done with each passion to maintain rational order in an act of fortitude. -/
theorem aristotles_two_passions_of_fortitude_require_restraint_of_fear_and_moderation_of_daring
    {A : Type}
    (courageous checksFear moderatesDaring : A → Prop)
    (act : A)
    (virtue : courageous act)
    (fear : ∀ a, courageous a → checksFear a)
    (daring : ∀ a, courageous a → moderatesDaring a) :
    checksFear act ∧ moderatesDaring act := Aquinas.CourageAndReason.fortitude_moderates_both_recoil_and_excessive_daring courageous checksFear moderatesDaring act virtue fear daring

/-- II-II.123.3, ad 1. Aquinas distinguishes Gregory’s opening examples of temperance from his account of bearing adversity for an eternal good. An act described as generally firm can therefore have different proper matter from another act equally firm. -/
theorem the_broader_description_in_gregory_can_include_exercises_of_temperance_as_well_as_strict_fortitude
    {A : Type}
    (generallyFirm strictFortitude : A → Prop)
    (temperate courageous : A)
    (broad : generallyFirm temperate ∧ generallyFirm courageous)
    (matter : ¬ strictFortitude temperate ∧ strictFortitude courageous) :
    generallyFirm temperate ∧ generallyFirm courageous ∧ temperate ≠ courageous := ⟨broad.1,broad.2,fun h => matter.1 (h ▸ matter.2)⟩

/-- II-II.123.3, ad 2. The reply assigns the immediate regulation to the passions and the mediate relation to their objects. If an external difficulty draws a person back only through fear, the absence of fear prevents just that route of withdrawal. -/
theorem a_danger_can_draw_the_will_away_from_reason_through_the_fear_it_arouses
    {P D : Type}
    (drawsBack fears : P → D → Prop)
    (person : P)
    (danger : D)
    (mediation : ∀ p d, drawsBack p d → fears p d)
    (noFear : ¬ fears person danger) :
    ¬ drawsBack person danger := fun h => noFear (mediation person danger h)

/-- II-II.123.3, ad 3. The pairing of fear and daring fixes the common object of their contrary movements. -/
theorem fear_and_daring_share_an_arduous_evil_whereas_hope_looks_to_an_arduous_good :
    Aquinas.MoralPassions.objectOf .fear = Aquinas.MoralPassions.objectOf .daring ∧
    Aquinas.MoralPassions.objectOf .fear ≠ Aquinas.MoralPassions.objectOf .hope :=
  ⟨Aquinas.MoralDaring.fear_and_daring_pair.2, by decide⟩

end Aquinas.TheHabitOfFortitudeAndItsProperMatterDisputed
