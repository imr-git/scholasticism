import Scholasticism.Aquinas.DecalogueAndJustice

namespace Aquinas.CourageAndReason

/-- II-II.123.1, co.. Fortitude belongs to virtue through its work of keeping the will in what reason directs despite an obstacle. -/
theorem firmness_can_preserve_the_good_of_reason_against_an_obstacle
    {A : Type}
    (resistsDisplacingFear preservesReasonedGood beneficialToAgent : A → Prop)
    (act : A)
    (resistance : resistsDisplacingFear act)
    (firmness : ∀ a, resistsDisplacingFear a → preservesReasonedGood a)
    (good : ∀ a, preservesReasonedGood a → beneficialToAgent a) :
    beneficialToAgent act := good act (firmness act resistance)

/-- II-II.123.2, co.. Firm action belongs to every virtue, while fortitude in its strict sense concerns special difficulty. -/
theorem general_firmness_extends_beyond_fortitude_in_its_specific_matter
    {A : Type}
    (firm graveDanger strictlyCourageous : A → Prop)
    (honestReturn : A)
    (stability : firm honestReturn)
    (ordinary : ¬ graveDanger honestReturn)
    (properMatter : ∀ a, strictlyCourageous a → graveDanger a) :
    ∃ a, firm a ∧ ¬ strictlyCourageous a := ⟨honestReturn, stability, fun h => ordinary (properMatter honestReturn h)⟩

/-- II-II.123.3, co.. Aquinas assigns to fortitude the complementary work of restraining fear and directing daring according to reason. -/
theorem fortitude_moderates_both_recoil_and_excessive_daring
    {A : Type}
    (courageous restrainsFear moderatesDaring : A → Prop)
    (act : A)
    (virtue : courageous act)
    (fear : ∀ a, courageous a → restrainsFear a)
    (daring : ∀ a, courageous a → moderatesDaring a) :
    restrainsFear act ∧ moderatesDaring act := ⟨fear act virtue, daring act virtue⟩

/-- II-II.123.4, co.. Aquinas identifies death as the greatest bodily deprivation and tests steadfastness there. -/
theorem the_threat_of_death_falls_under_fortitudes_defense_of_rational_good
    {E : Type}
    (destroysBodilyLife gravestBodilyLoss properTestOfCourage : E → Prop)
    (death : E)
    (loss : destroysBodilyLife death)
    (completeness : ∀ e, destroysBodilyLife e → gravestBodilyLoss e)
    (firmness : ∀ e, gravestBodilyLoss e → properTestOfCourage e) :
    properTestOfCourage death := firmness death (completeness death loss)

/-- II-II.123.5, co.. Aquinas includes the risk accepted in serving a sick friend among dangers encountered because of a virtuous good. -/
theorem care_for_an_ill_friend_can_exemplify_courage_outside_war
    {A : Type}
    (servesFriend facesMortalDanger forVirtuousEnd exemplifiesCourage : A → Prop)
    (care : A)
    (service : servesFriend care)
    (risk : facesMortalDanger care)
    (friendship : ∀ a, servesFriend a → forVirtuousEnd a)
    (virtue : ∀ a, forVirtuousEnd a → facesMortalDanger a → exemplifiesCourage a) :
    exemplifiesCourage care := virtue care (friendship care service) risk

/-- II-II.123.6, co.. Danger increases the very fear to be restrained, while checking daring, giving the act of standing firm its special difficulty. -/
theorem the_pressure_of_danger_explains_the_priority_of_endurance
    {A : Type}
    (checksFear increasedByDanger harderPrincipalAct : A → Prop)
    (endurance : A)
    (object : checksFear endurance)
    (pressure : increasedByDanger endurance)
    (comparison : ∀ a, checksFear a → increasedByDanger a → harderPrincipalAct a) :
    harderPrincipalAct endurance := comparison endurance object pressure

/-- II-II.123.7, co.. The habit is expressed in the immediate act while the act remains ordered to a further end. -/
theorem a_proximate_virtuous_end_is_compatible_with_a_further_end_in_beatitude
    {A E : Type}
    (proximateEnd finalEnd : A → E → Prop)
    (deed : A)
    (fitness beatitude : E)
    (expression : proximateEnd deed fitness)
    (ultimate : finalEnd deed beatitude)
    (levels : fitness ≠ beatitude) :
    ∃ a x y, proximateEnd a x ∧ finalEnd a y ∧ x ≠ y := ⟨deed, fitness, beatitude, expression, ultimate, levels⟩

/-- II-II.123.8, co.. Aquinas distinguishes sensory pain in endangering circumstances from the will’s adherence to a good of reason. -/
theorem bodily_pain_can_coexist_with_adherence_to_a_virtuous_good
    {A : Type}
    (suffersBodilyPain choosesReasonedGood : A → Prop)
    (endurance : A)
    (pain : suffersBodilyPain endurance)
    (choice : choosesReasonedGood endurance) :
    ¬ (∀ a, suffersBodilyPain a → ¬ choosesReasonedGood a) := fun h => h endurance pain choice

/-- II-II.123.9, co.. Aquinas uses the difference between deliberate preparation and sudden response to assess evidence of stable fortitude. -/
theorem prior_preparation_can_produce_firm_behavior_without_an_established_habit
    {P : Type}
    (prepared behavesFirmly stableCourage : P → Prop)
    (person : P)
    (rehearsal : prepared person)
    (preparation : ∀ p, prepared p → behavesFirmly p)
    (unstable : ¬ stableCourage person) :
    ¬ (∀ p, behavesFirmly p → stableCourage p) := fun h => unstable (h person (preparation person rehearsal))

/-- II-II.123.10, co.. Aquinas resolves part of the dispute over passion by distinguishing moderate anger from the disordered condition disapproved by the Stoics. -/
theorem reasoned_moderation_and_the_presence_of_anger_are_compatible
    {A : Type}
    (angerPresent measuredByReason angerAsDisorder : A → Prop)
    (response : A)
    (passion : angerPresent response)
    (measure : measuredByReason response)
    (disorder : ∀ a, angerAsDisorder a → ¬ measuredByReason a) :
    ∃ a, angerPresent a ∧ ¬ angerAsDisorder a := ⟨response, passion, fun h => disorder response h measure⟩

/-- II-II.123.11, co.. The article locates a common condition of virtue in an especially difficult representative case. -/
theorem fortitude_is_cardinal_through_a_characteristic_perfection_of_firmness
    {V : Type}
    (preservesFirmnessInGravestCase exemplifiesGeneralCondition cardinal : V → Prop)
    (fortitude : V)
    (hardship : preservesFirmnessInGravestCase fortitude)
    (excellence : ∀ v, preservesFirmnessInGravestCase v → exemplifiesGeneralCondition v)
    (cardinality : ∀ v, exemplifiesGeneralCondition v → cardinal v) :
    cardinal fortitude := cardinality fortitude (excellence fortitude hardship)

/-- II-II.123.12, co.. Aquinas compares justice with fortitude by the distinction between constituting a rightly ordered act and removing an impediment to it. -/
theorem producing_the_good_of_order_and_preserving_it_have_different_priority
    {V : Type}
    (producesRightOrder protectsRightOrder : V → Prop)
    (priorInOrder : V → V → Prop)
    (justice fortitude : V)
    (productive : producesRightOrder justice)
    (preservative : protectsRightOrder fortitude)
    (principle : ∀ v w, producesRightOrder v → protectsRightOrder w → priorInOrder v w) :
    priorInOrder justice fortitude := principle justice fortitude productive preservative

end Aquinas.CourageAndReason
