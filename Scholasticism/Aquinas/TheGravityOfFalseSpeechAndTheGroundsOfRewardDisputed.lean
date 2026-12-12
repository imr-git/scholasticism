import Scholasticism.Aquinas.ScripturalTestimonyMoralObjectsAndConditionalPromisesDisputed
import Scholasticism.Aquinas.ThePrinciplesAndConsequencesOfCharityDisputed

namespace Aquinas.TheGravityOfFalseSpeechAndTheGroundsOfRewardDisputed

/-- II-II.110.4, arg. 1. The objector reads the Psalm and Wisdom 1 as applying death of soul to every instance of lying and takes such death to indicate mortal sin. The reply disputes the scope assigned in the first premise. -/
theorem a_universal_conclusion_from_the_psalm_and_wisdom_depends_on_the_scope_of_their_language_of_death
    {A : Type}
    (lies deathOfSoul grave : A → Prop)
    (unrestrictedReading : ∀ a, lies a → deathOfSoul a)
    (moralDeath : ∀ a, deathOfSoul a → grave a) :
    ∀ a, lies a → grave a := fun a h => moralDeath a (unrestrictedReading a h)

/-- II-II.110.4, arg. 2. The objection argues from the Decalogue’s prohibition of false witness. Its universal conclusion depends on classifying every lie under that prohibition in the morally grave sense. -/
theorem extending_the_decalogues_prohibition_of_false_testimony_to_every_lie_is_the_decisive_premise
    {A : Type}
    (lie breachesDecalogue mortal : A → Prop)
    (extensionRule : ∀ a, lie a → breachesDecalogue a)
    (gravity : ∀ a, breachesDecalogue a → mortal a) :
    ∀ a, lie a → mortal a := fun a h => gravity a (extensionRule a h)

/-- II-II.110.4, arg. 3. The objection appeals to Augustine on the faith expected of the hearer and breached by the speaker. Its last step depends on the scope of the term inequity. -/
theorem the_inference_from_inequity_to_grave_fault_requires_that_the_term_exclude_venial_injustice
    {A : Type}
    (lie faithBroken inequity venial : A → Prop)
    (speaker : ∀ a, lie a → faithBroken a)
    (unsuitable : ∀ a, faithBroken a → inequity a)
    (narrowSense : ∀ a, inequity a → ¬ venial a) :
    ∀ a, lie a → ¬ venial a := fun a h => narrowSense a (unsuitable a (speaker a h))

/-- II-II.110.4, arg. 4. The objection reads Gregory as claiming that the midwives lost an eternal reward by the act. Its argument requires treating receipt of a temporal benefit as evidence of an earlier reward forfeited. -/
theorem gregorys_account_yields_a_mortal_fault_only_if_temporal_reward_implies_forfeiture_of_an_eternal_one
    {A : Type}
    (temporal eternalForfeited mortal : A → Prop)
    (act : A)
    (houses : temporal act)
    (interpretation : ∀ a, temporal a → eternalForfeited a)
    (measure : ∀ a, eternalForfeited a → mortal a) :
    mortal act := measure act (interpretation act houses)

/-- II-II.110.4, arg. 5. The objection takes Augustine’s wording as an assertion about the perfect and then extends that measure of gravity to everyone. The reply questions that reading of Augustine as well as the transition. -/
theorem extending_a_special_precept_of_the_perfect_to_every_speaker_requires_a_transfer_rule
    {P : Type}
    (perfect graveInCase : P → Prop)
    (exemplar : P)
    (station : perfect exemplar)
    (interpretation : ∀ p, perfect p → graveInCase p)
    (sameForAll : ∀ p q, graveInCase p → graveInCase q) :
    ∀ q, graveInCase q := fun q => sameForAll exemplar q (interpretation exemplar station)

/-- II-II.110.4, s. c.. The contrary cites Augustine on jocose and helpful lies. On his description, a fault can be real and lack the gravity required of mortal sin. -/
theorem augustines_small_but_real_fault_supplies_a_counterexample_to_universal_mortal_gravity
    {A : Type}
    (culpable grave mortal : A → Prop)
    (exampleAct : A)
    (culpa : culpable exampleAct)
    (light : ¬ grave exampleAct)
    (mortalCondition : ∀ a, mortal a → grave a) :
    ∃ a, culpable a ∧ ¬ mortal a := ⟨exampleAct,culpa,fun h => light (mortalCondition exampleAct h)⟩

/-- II-II.110.4, ad 1. The Gloss reads the Psalm’s threat as pertaining to injurious lies. Its conclusion may thus be applied to an injurious case, while its application to other cases requires a further premise. -/
theorem the_restriction_in_the_gloss_to_injurious_lies_leaves_other_cases_outside_the_cited_proofs_scope
    {A : Type}
    (injurious threatened : A → Prop)
    (harmful other : A)
    (gloss : ∀ a, injurious a → threatened a)
    (injury : injurious harmful)
    (different : ¬ injurious other) :
    threatened harmful ∧ ¬ (∀ a, injurious a) := ⟨gloss harmful injury,fun h => different (h other)⟩

/-- II-II.110.4, ad 2. Aquinas returns to the end of the Decalogue. Applying the earlier theorem on charity identifies that end for the prohibition of false testimony. This accounts for the importance assigned to the phrase against one’s neighbor. -/
theorem the_decalogues_prohibition_of_false_witness_is_ordered_to_charity_as_are_its_other_precepts
    {C E : Type}
    (numbered : C → Prop)
    (isEndOf : E → C → Prop)
    (charity : E)
    (falseWitness other : C)
    (two : numbered falseWitness ∧ numbered other)
    (order : ∀ c, numbered c → isEndOf charity c) :
    isEndOf charity falseWitness ∧ isEndOf charity other := Aquinas.ThePrinciplesAndConsequencesOfCharityDisputed.an_end_to_which_every_decalogue_precept_is_ordered_need_not_be_one_more_numbered_entry numbered isEndOf charity falseWitness other two order

/-- II-II.110.4, ad 3. The reply cites 1 John 3 on every sin as inequity and distinguishes departure from rectitude from the particular measure of gravity. A venial case then witnesses the wider scope of the word. -/
theorem the_broad_sense_of_inequity_in_first_john_can_include_a_venial_fault
    {A : Type}
    (sinful broadInequity grave : A → Prop)
    (venialAct : A)
    (fault : sinful venialAct)
    (light : ¬ grave venialAct)
    (johannineReading : ∀ a, sinful a → broadInequity a) :
    ¬ (∀ a, broadInequity a → grave a) := fun h => light (h venialAct (johannineReading venialAct fault))

/-- II-II.110.4, ad 4. Aquinas reads Jerome’s spiritual houses as a reward for the midwives’ earlier benevolence and reverence. Gregory’s assessment of the later outward act can stand with that attribution. The proof distinguishes failure to earn a new reward from cancelling a previous title. -/
theorem failure_of_a_later_deed_to_earn_a_reward_does_not_imply_forfeiture_of_a_reward_for_an_earlier_disposition
    {A : Type}
    (earnsEternal cancelsEarlier : A → Prop)
    (priorAffection laterAct : A)
    (merit : earnsEternal priorAffection)
    (defect : ¬ earnsEternal laterAct)
    (preserved : ¬ cancelsEarlier laterAct) :
    earnsEternal priorAffection ∧ ¬ (∀ a, ¬ earnsEternal a → cancelsEarlier a) := ⟨merit,fun h => preserved (h laterAct defect)⟩

/-- II-II.110.4, ad 5. Aquinas considers vows, official teaching or judgment, and scandal as possible qualifications. The formalization isolates the argument against inferring a change of moral species from the person’s perfection alone. Augustine’s tentative phrasing is a further textual consideration. -/
theorem personal_station_changes_the_moral_species_only_through_some_further_specifying_feature
    {A : Type}
    (speakerPerfect specifiesFurther differentSpecies : A → Prop)
    (ordinary : A)
    (station : speakerPerfect ordinary)
    (noAdditional : ¬ specifiesFurther ordinary)
    (condition : ∀ a, differentSpecies a → specifiesFurther a) :
    speakerPerfect ordinary ∧ ¬ differentSpecies ordinary := ⟨station,fun h => noAdditional (condition ordinary h)⟩

end Aquinas.TheGravityOfFalseSpeechAndTheGroundsOfRewardDisputed
