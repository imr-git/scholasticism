import Scholasticism.Aquinas.DevotionAsReadinessAndReciprocalNourishmentDisputed

namespace Aquinas.AccessibleObjectsOfMeditationAndTheTearsOfReunionDisputed

/-- II-II.82.3, arg. 1. The objection observes that subtle study can impede devotion. The case challenges an unqualified claim about all reflection. -/
theorem one_distracting_reflection_refutes_an_unrestricted_claim_about_every_meditation
    {A : Type}
    (meditation impedesDevotion : A → Prop)
    (distractingStudy : A)
    (study : meditation distractingStudy)
    (distraction : impedesDevotion distractingStudy) :
    ¬ (∀ a, meditation a → ¬ impedesDevotion a) := fun h => h distractingStudy study distraction

/-- II-II.82.3, arg. 2. The objection notes that contemplation of Christ’s Passion can stir devotion more than consideration of divine greatness. That ordering can reverse the proposed ranking by sublimity. -/
theorem the_passion_example_challenges_a_uniform_increase_of_devotion_with_the_sublimity_of_what_is_considered
    {A : Type}
    (sublimity elicitedDevotion : A → Nat)
    (divineGreatness passion : A)
    (objects : sublimity passion < sublimity divineGreatness)
    (observed : elicitedDevotion divineGreatness < elicitedDevotion passion) :
    ¬ (∀ a b, sublimity a < sublimity b → elicitedDevotion a < elicitedDevotion b) := fun h => (Nat.lt_asymm observed) (h passion divineGreatness objects)

/-- II-II.82.3, arg. 3. The objector invokes a historical generalization about women and the unlearned. The proof isolates the proposed ranking and the individual counterexample it would require, without assuming that demographic generalization. -/
theorem the_objection_from_differences_among_people_targets_a_strict_ranking_of_devotion_by_contemplative_aptitude
    {P : Type}
    (contemplativeAptitude observedDevotion : P → Nat)
    (firstPerson secondPerson : P)
    (aptitude : contemplativeAptitude firstPerson < contemplativeAptitude secondPerson)
    (observation : observedDevotion secondPerson < observedDevotion firstPerson) :
    ¬ (∀ p q, contemplativeAptitude p < contemplativeAptitude q → observedDevotion p < observedDevotion q) := fun h => (Nat.lt_asymm observation) (h firstPerson secondPerson aptitude)

/-- II-II.82.3, s. c.. The contrary interprets the psalmist’s kindled fire spiritually. This interpretation supplies a mediating condition between reflection and devotion. -/
theorem the_psalms_fire_of_meditation_is_read_as_a_spiritual_ardor_leading_to_devotion
    {P : Type}
    (meditates kindledSpirit devoted : P → Prop)
    (worshipper : P)
    (meditation : meditates worshipper)
    (psalm : ∀ p, meditates p → kindledSpirit p)
    (spiritualReading : ∀ p, kindledSpirit p → devoted p) :
    devoted worshipper := spiritualReading worshipper (psalm worshipper meditation)

/-- II-II.82.3, ad 1. Aquinas distinguishes reflection capable of awakening love of God from consideration that draws attention away from it. Two cases of reflection can have contrary effects. -/
theorem the_matter_considered_can_distinguish_devotion_stirring_reflection_from_distraction
    {A : Type}
    (considered stirsLove divertsAttention : A → Prop)
    (helpful distracting : A)
    (first : considered helpful)
    (love : stirsLove helpful)
    (second : considered distracting)
    (diversion : divertsAttention distracting) :
    (∃ a, considered a ∧ stirsLove a) ∧ (∃ a, considered a ∧ divertsAttention a) := ⟨⟨helpful, first, love⟩, ⟨distracting, second, diversion⟩⟩

/-- II-II.82.3, ad 2. Aquinas appeals to the liturgical preface on visible knowledge leading to invisible love. The earlier account of a sensible sign supplies the intermediate movement of attention. -/
theorem a_sensible_mystery_of_christs_humanity_can_lead_the_worshipper_to_inward_reverence
    {S P : Type}
    (perceived evokesAttention : P → S → Prop)
    (inwardReverence : P → Prop)
    (worshipper : P)
    (sensibleMystery : S)
    (sense : perceived worshipper sensibleMystery)
    (recollection : ∀ p s, perceived p s → evokesAttention p s)
    (disposition : ∀ p s, evokesAttention p s → inwardReverence p) :
    inwardReverence worshipper := Aquinas.ReligionAsVirtue.an_outward_sign_can_dispose_the_person_to_inward_reverence perceived evokesAttention inwardReverence worshipper sensibleMystery sense recollection disposition

/-- II-II.82.3, ad 3. The reply qualifies the proposed relation by occasion and orientation. Knowledge entrusted to God supplies an alternative to proud self-reliance in its account. -/
theorem knowledge_can_be_an_occasion_of_self_reliance_or_be_placed_at_the_service_of_devotion
    {P : Type}
    (learned presumesSelfSufficiency entrustsKnowledgeToGod encouragedInDevotion : P → Prop)
    (scholar : P)
    (knowledge : learned scholar)
    (dedication : entrustsKnowledgeToGod scholar)
    (humility : ∀ p, entrustsKnowledgeToGod p → ¬ presumesSelfSufficiency p)
    (increase : ∀ p, learned p → entrustsKnowledgeToGod p → encouragedInDevotion p) :
    encouragedInDevotion scholar ∧ ¬ presumesSelfSufficiency scholar := ⟨increase scholar knowledge dedication, humility scholar dedication⟩

/-- II-II.82.4, arg. 1. The objection reads Lamentations 3 in relation to the Passion. The presence of sorrow rules out joy only under an added exclusivity assumption. -/
theorem the_lamentations_objection_reaches_its_conclusion_only_by_excluding_joy_in_a_sorrowful_contemplation
    {C : Type}
    (evokesSorrow evokesJoy : C → Prop)
    (passion : C)
    (lament : evokesSorrow passion)
    (exclusivity : ∀ c, evokesSorrow c → ¬ evokesJoy c) :
    ¬ evokesJoy passion := exclusivity passion lament

/-- II-II.82.4, arg. 2. The objector cites the psalm describing a contrite spirit as sacrifice. It provides an instance where devotional sacrifice and affliction occur together. -/
theorem a_contrite_spirit_supplies_an_instance_of_sorrow_within_interior_sacrifice
    {A : Type}
    (interiorSacrifice contrite afflicted : A → Prop)
    (spirit : A)
    (psalm : interiorSacrifice spirit ∧ contrite spirit)
    (sorrow : ∀ a, contrite a → afflicted a) :
    ∃ a, interiorSacrifice a ∧ afflicted a := ⟨spirit, psalm.1, sorrow spirit psalm.2⟩

/-- II-II.82.4, arg. 3. The objection cites an authority associating tears and groans with sadness. Ruling out joy from devotional tears requires both a reading of the sign and exclusion of mixed affection. -/
theorem the_objection_from_tears_must_move_from_an_outward_sign_to_sorrow_and_then_exclude_joy
    {P : Type}
    (weeps grieves rejoices : P → Prop)
    (worshipper : P)
    (tears : weeps worshipper)
    (sign : ∀ p, weeps p → grieves p)
    (excludesJoy : ∀ p, grieves p → ¬ rejoices p) :
    ¬ rejoices worshipper := excludesJoy worshipper (sign worshipper tears)

/-- II-II.82.4, s. c.. The contrary reads the liturgical petition as asking for gladness for the same people who fast. A petition records the good sought rather than its universal fulfillment. -/
theorem the_collect_asks_that_those_disciplined_by_fasting_may_rejoice_through_devotion
    {P : Type}
    (disciplinedByFast gladnessRequested : P → Prop)
    (worshipper : P)
    (fast : disciplinedByFast worshipper)
    (collect : ∀ p, disciplinedByFast p → gladnessRequested p) :
    ∃ p, disciplinedByFast p ∧ gladnessRequested p := ⟨worshipper, fast, collect worshipper fast⟩

/-- II-II.82.4, ad 1. Aquinas distinguishes the human defect for which Christ suffered from the divine kindness providing liberation. They supply different grounds within the same meditation. -/
theorem reflection_on_the_passion_can_give_occasion_for_sorrow_over_human_defect_and_joy_over_divine_kindness
    {A : Type}
    (recallsDefect recallsDivineKindness givesGroundForSorrow givesGroundForJoy : A → Prop)
    (passion : A)
    (humanCondition : recallsDefect passion)
    (redemption : recallsDivineKindness passion)
    (sorrow : ∀ a, recallsDefect a → givesGroundForSorrow a)
    (joy : ∀ a, recallsDivineKindness a → givesGroundForJoy a) :
    givesGroundForSorrow passion ∧ givesGroundForJoy passion := ⟨sorrow passion humanCondition, joy passion redemption⟩

/-- II-II.82.4, ad 2. The reply applies the earlier two-object account to the psalm’s contrite spirit. Sorrow and joy can both belong to the worshipper. -/
theorem the_contrite_worshipper_can_grieve_at_present_defects_and_rejoice_in_the_hope_of_aid
    {P : Type}
    (hopesInDivineAid seesDefect rejoices grieves : P → Prop)
    (person : P)
    (hope : hopesInDivineAid person)
    (defect : seesDefect person)
    (consolation : ∀ p, hopesInDivineAid p → rejoices p)
    (sorrow : ∀ p, seesDefect p → grieves p) :
    rejoices person ∧ grieves person := Aquinas.ReligionAndDevotion.joy_in_divine_help_can_coexist_with_sorrow_over_ones_defects hopesInDivineAid seesDefect rejoices grieves person hope defect consolation sorrow

/-- II-II.82.4, ad 3. Aquinas’s example is reunion with a child or friend thought lost. Tears of tenderness can accompany joy at recovery while the former loss still affects the person. -/
theorem tears_at_the_reunion_with_a_loved_one_defeat_a_universal_inference_from_tears_to_the_absence_of_joy
    {P : Type}
    (weeps rejoices : P → Prop)
    (reunitedParent : P)
    (tenderness : weeps reunitedParent)
    (recovery : rejoices reunitedParent) :
    ¬ (∀ p, weeps p → ¬ rejoices p) := fun h => h reunitedParent tenderness recovery

end Aquinas.AccessibleObjectsOfMeditationAndTheTearsOfReunionDisputed
