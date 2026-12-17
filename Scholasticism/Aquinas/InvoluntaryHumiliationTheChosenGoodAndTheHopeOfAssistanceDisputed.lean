import Scholasticism.Aquinas.ConcretePredication
import Scholasticism.Aquinas.ModestyTheCommonNameOfMeasureAndItsFourFieldsDisputed

namespace Aquinas.InvoluntaryHumiliationTheChosenGoodAndTheHopeOfAssistanceDisputed

/-- II-II.161.1, arg. 1. The objection takes the Psalm’s description of feet in fetters as proof that humility is a penal evil. A lowering imposed on a person without their choosing it distinguishes the predicament from the inward act that Aquinas calls a virtue. -/
theorem the_psalm_episode_of_being_brought_low_can_be_a_suffering_without_an_act_of_virtue
    {A : Type}
    (broughtLow chosen humbleAct : A → Prop)
    (captivity : A)
    (psalm : broughtLow captivity)
    (imposed : ¬ chosen captivity)
    (virtue : ∀ a, humbleAct a → chosen a) :
    ∃ a, broughtLow a ∧ ¬ humbleAct a := ⟨captivity,psalm,fun h => imposed (virtue captivity h)⟩

/-- II-II.161.1, arg. 2. The objection invokes Sirach 19. A deed of self-abasement undertaken to gain glory may have the appearance of humility while lacking the inward choice proper to it. -/
theorem sirachs_wicked_self_abasement_blocks_a_universal_inference_from_humble_appearance_to_virtue
    {A : Type}
    (selfAbasement seeksGlory genuineHumility : A → Prop)
    (display : A)
    (sirach : selfAbasement display)
    (motive : seeksGlory display)
    (exclusion : ∀ a, genuineHumility a → ¬ seeksGlory a) :
    ¬ (∀ a, selfAbasement a → genuineHumility a) := fun h => exclusion display (h display sirach) motive

/-- II-II.161.1, arg. 3. The objection treats every movement toward greatness as something humility must oppose. An undertaking within reason’s measure can avoid presumption and avoid despair at the same time. -/
theorem humility_and_magnanimity_can_regulate_the_same_proportionate_undertaking_from_different_sides
    {A : Type}
    (checksExcess resistsDespair fits : A → Prop)
    (undertaking : A)
    (humble : checksExcess undertaking)
    (firm : resistsDespair undertaking)
    (due : fits undertaking) :
    ∃ a, fits a ∧ checksExcess a ∧ resistsDespair a := Aquinas.HumilityAndAspiration.humility_and_magnanimity_can_concur_on_the_same_due_undertaking checksExcess resistsDespair fits undertaking humble firm due

/-- II-II.161.1, arg. 4. The objector invokes Aristotle’s definition of virtue as a disposition of what is perfect. A creature can have the perfection due to its state while remaining dependent on God. Under Aquinas’s premise about absolute perfection this gives a counterexample to equating the two. -/
theorem perfection_appropriate_to_a_human_state_does_not_imply_perfection_without_limit
    {P : Type}
    (perfectInState dependsOnGod absolutelyPerfect : P → Prop)
    (person : P)
    (virtue : perfectInState person)
    (creature : dependsOnGod person)
    (absolute : ∀ p, absolutelyPerfect p → ¬ dependsOnGod p) :
    ∃ p, perfectInState p ∧ ¬ absolutelyPerfect p := ⟨person,virtue,fun h => absolute person h creature⟩

/-- II-II.161.1, arg. 5. The objector appeals to Aristotle’s lists. Applying a list ordered to civic life to the creature’s dependence on God requires every virtue of that latter relation also to appear in the civic catalogue. -/
theorem absence_from_a_catalogue_of_civic_virtues_only_excludes_humility_if_the_catalogue_is_exhaustive_for_every_moral_relation
    {V : Type}
    (listed moralVirtue : V → Prop)
    (humility : V)
    (omission : ¬ listed humility)
    (exhaustiveness : ∀ v, moralVirtue v → listed v) :
    ¬ moralVirtue humility := fun h => omission (exhaustiveness humility h)

/-- II-II.161.1, s. c.. The contrary reads Luke’s Magnificat together with Christ’s invitation in Matthew 11. The classificatory conclusion depends on taking the same named disposition as exemplary in the invitation, rather than reading lowliness as the person’s station alone. -/
theorem origens_reading_connects_marys_humility_with_the_virtue_christ_presents_for_imitation
    {V : Type}
    (commendedInLuke proposedForImitation virtue : V → Prop)
    (humility : V)
    (magnificat : commendedInLuke humility)
    (christ : proposedForImitation humility)
    (reading : ∀ v, commendedInLuke v → proposedForImitation v → virtue v) :
    virtue humility := reading humility magnificat christ

/-- II-II.161.1, ad 1. Aquinas distinguishes external humiliation, a person’s truthful estimate of created limits, and a false lowering that disregards human dignity. Abraham’s address to God in Genesis 18 exemplifies the middle possibility. -/
theorem abrahams_description_of_himself_as_dust_and_ashes_illustrates_voluntary_truthful_lowliness
    {P : Type}
    (acknowledgesLimits freelySpeaks disregardsDignity : P → Prop)
    (abraham : P)
    (genesis : acknowledgesLimits abraham)
    (speech : freelySpeaks abraham)
    (truth : ¬ disregardsDignity abraham) :
    ∃ p, acknowledgesLimits p ∧ freelySpeaks p ∧ ¬ disregardsDignity p := ⟨abraham,genesis,speech,truth⟩

/-- II-II.161.1, ad 2. The reply identifies a false humility that seeks distinction for its display. If that is its intention, the outward signs by themselves cannot establish the inward choice essential to humility. -/
theorem outwardly_similar_acts_of_self_abasement_can_differ_by_the_inward_end_that_is_chosen
    {A S G : Type}
    (sign : A → S)
    (chosenEnd : A → G)
    (feigned sincere : A)
    (appearance : sign feigned = sign sincere)
    (motive : chosenEnd feigned ≠ chosenEnd sincere) :
    ¬ (∀ a b, sign a = sign b → chosenEnd a = chosenEnd b) := fun h => motive (h feigned sincere appearance)

/-- II-II.161.1, ad 3. Humility checks going beyond reason while magnanimity impels a person toward what reason measures as due. In the ordered numerical illustration the due level is neither above nor below the measure, so the two demands are jointly satisfiable. -/
theorem a_single_rational_measure_can_check_both_overreaching_and_refusal_of_a_due_good
    (actual due : Nat)
    (proportion : actual = due) :
    ¬ actual < due ∧ ¬ due < actual := (Aquinas.MoralVirtueMean.agreement_with_measure actual due).mp proportion

/-- II-II.161.1, ad 4. Aquinas expressly limits humility in Christ to the assumed nature. The earlier theorem on concrete predication preserves that qualification. Given the distinct natures and humility as grounded in the assumed humanity, the personal predication leaves the divine nature without that exclusive property. -/
theorem predicating_humility_of_christ_through_the_assumed_nature_does_not_predicate_subjection_of_the_divine_nature
    {H N : Type}
    (son : H)
    (human divine : N)
    (humbleByNature : N → Prop)
    (grounded : H → N → Prop)
    (assumption : grounded son human)
    (exclusive : ∀ n, humbleByNature n → n = human)
    (distinction : divine ≠ human) :
    (∃ n, grounded son n) ∧ ¬ humbleByNature divine := Aquinas.ConcretePredication.an_exclusive_property_does_not_pass_between_abstract_natures son human divine humbleByNature grounded assumption exclusive distinction

/-- II-II.161.1, ad 5. The reply gives a scope for Aristotle’s civic inquiry. Its account of lawful relations among human beings leaves a distinct theological object for humility, namely the relation of the person to God. -/
theorem the_civic_regulation_of_human_subordination_does_not_exhaust_the_distinct_relation_to_god
    {P : Type}
    (human : P → Prop)
    (subjectTo : P → P → Prop)
    (person god : P)
    (agent : human person)
    (divine : ¬ human god)
    (humility : subjectTo person god) :
    ∃ p q, human p ∧ subjectTo p q ∧ ¬ human q := ⟨person,god,agent,humility,divine⟩

/-- II-II.161.2, arg. 1. The objector combines Gregory on lifted eyes with the Psalm and the eye’s role in knowing. An organ can express a disposition while its characteristic cognitive activity is different from that disposition’s essential act. -/
theorem the_eye_as_a_sign_of_pride_does_not_locate_the_essence_of_the_opposed_virtue_in_cognition
    {A : Type}
    (expressesPride actOfKnowing : A → Prop)
    (gesture : A)
    (sign : expressesPride gesture)
    (expressiveOnly : ¬ actOfKnowing gesture) :
    ¬ (∀ a, expressesPride a → actOfKnowing a) := fun h => expressiveOnly (h gesture sign)

/-- II-II.161.2, arg. 2. The objection combines Augustine’s praise with First Corinthians 12 on seeking higher gifts. In the particular dispute over presumption, hope relying on help does not claim unaided sufficiency. If what humility opposes here is that self-confidence, a greater aspiration need not be prohibited. -/
theorem pauls_call_to_seek_the_better_gifts_only_conflicts_with_humility_if_humility_prohibits_every_great_aspiration
    {A : Type}
    (seeksGreater claimsUnaided opposedByHumility : A → Prop)
    (aspiration : A)
    (paul : seeksGreater aspiration)
    (trust : ¬ claimsUnaided aspiration)
    (presumption : ∀ a, opposedByHumility a → claimsUnaided a) :
    ¬ (∀ a, seeksGreater a → opposedByHumility a) := fun h => trust (presumption aspiration (h aspiration paul))

/-- II-II.161.2, arg. 3. The objection appeals to courage in the face of fear and excess of boldness. The conclusion that humility and magnanimity are one habit requires their operations to be classified by the same ground. Distinct grounds defeat that identity test. -/
theorem the_fortitude_analogy_requires_opposite_movements_to_be_regulated_for_the_same_formal_reason
    {V G : Type}
    (ground : V → G)
    (humility magnanimity : V)
    (difference : ground humility ≠ ground magnanimity) :
    humility ≠ magnanimity := fun h => difference (congrArg ground h)

/-- II-II.161.2, arg. 4. The objection invokes Andronicus on spending and preparations. An example linking outward expense with its inward motive permits both descriptions of an action and does not restrict the virtue exclusively to the visible one. -/
theorem moderation_of_outward_expense_can_express_an_inward_restraint_of_boasting
    {A : Type}
    (outward measuredPurpose showsModeration : A → Prop)
    (occasion : A)
    (visible : outward occasion)
    (endOfAct : measuredPurpose occasion)
    (expression : ∀ a, outward a → measuredPurpose a → showsModeration a) :
    ∃ a, outward a ∧ measuredPurpose a ∧ showsModeration a := ⟨occasion,visible,endOfAct,expression occasion visible endOfAct⟩

/-- II-II.161.2, s. c.. The contrary reads a preference for the lesser place in God’s house as a choice. The earlier theory assigns choice to appetite while retaining its rational form. The Dominican edition identifies the passage as Sermon 351 under the Latin attribution to Augustine. -/
theorem the_choice_in_the_psalm_cited_by_the_penitential_author_is_appetitive_while_informed_by_judgment
    {A : Type}
    (chosen movesToGood orderedByReason appetitive rationalForm : A → Prop)
    (preference : A)
    (elements : ∀ a, chosen a → movesToGood a ∧ orderedByReason a)
    (substance : ∀ a, movesToGood a → appetitive a)
    (form : ∀ a, orderedByReason a → rationalForm a)
    (psalm : chosen preference) :
    appetitive preference ∧ rationalForm preference := Aquinas.MoralChoice.choice_is_appetite_informed_by_reason chosen movesToGood orderedByReason appetitive rationalForm preference elements substance form psalm

/-- II-II.161.2, ad 1. The reply treats the posture of the eyes as an outward sign of reverence or reserve. The distinction between a sign and its object allows separate outward signs to refer to the same inward disposition. -/
theorem a_lowered_gaze_can_signify_reverence_without_being_the_inward_movement_it_signifies
    {A P : Type}
    (signifies : A → P → Prop)
    (speech gesture : A)
    (person : P)
    (word : signifies speech person)
    (gaze : signifies gesture person)
    (difference : speech ≠ gesture) :
    ∃ a b p, signifies a p ∧ signifies b p ∧ a ≠ b := Aquinas.HumilityAndAspiration.a_disposition_can_be_manifested_by_different_outward_signs signifies speech gesture person word gaze difference

/-- II-II.161.2, ad 2. The reply distinguishes presuming on one’s own power from aiming at a greater good in reliance on divine help. The earlier analysis of magnanimity explains how a credible promise can be a ground for confidence. -/
theorem confidence_in_promised_assistance_explains_an_aspiration_that_need_not_rest_on_a_claim_of_personal_sufficiency
    {P : Type}
    (trustsPromise hopes confident : P → Prop)
    (person : P)
    (trust : trustsPromise person)
    (expectation : ∀ p, trustsPromise p → hopes p)
    (firmness : ∀ p, hopes p → confident p) :
    confident person := Aquinas.MagnanimityAndHonor.credible_promised_assistance_can_strengthen_hope trustsPromise hopes confident person trust expectation firmness

/-- II-II.161.2, ad 3. The reply sets the ground of restraining presumption in reverence for God, and the ground of resisting despair in the due good that would otherwise be lost. These explanatory relations can support different virtues aimed at the same undertaking. -/
theorem reverence_for_the_giver_and_steadfastness_in_pursuing_a_due_good_explain_distinct_acts
    {V G A : Type}
    (motive : V → G)
    (regulates : V → A → Prop)
    (humility magnanimity : V)
    (task : A)
    (humble : regulates humility task)
    (firm : regulates magnanimity task)
    (difference : motive humility ≠ motive magnanimity) :
    ∃ v w, regulates v task ∧ regulates w task ∧ v ≠ w := ⟨humility,magnanimity,humble,firm,fun h => difference (congrArg motive h)⟩

/-- II-II.161.2, ad 4. Aquinas treats the outward preparation as a sign of the wish to boast. If that motive is checked, the display that would require it is ruled out in the particular case. The reasoning concerns ostentatious display and gives no rule that every outward expense reveals pride. -/
theorem restricting_ostentatious_display_can_be_a_secondary_effect_of_humilitys_immediate_work
    {P : Type}
    (checkedBoasting seeksDistinction ostentatiousDisplay : P → Prop)
    (person : P)
    (humble : checkedBoasting person)
    (measure : ∀ p, checkedBoasting p → ¬ seeksDistinction p)
    (purpose : ∀ p, ostentatiousDisplay p → seeksDistinction p) :
    ¬ ostentatiousDisplay person := fun h => measure person humble (purpose person h)

end Aquinas.InvoluntaryHumiliationTheChosenGoodAndTheHopeOfAssistanceDisputed
