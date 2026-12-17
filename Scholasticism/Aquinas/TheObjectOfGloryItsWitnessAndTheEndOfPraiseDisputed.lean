import Scholasticism.Aquinas.TheDesertOfHonorOfficeAndTheEndOfRecognitionDisputed

namespace Aquinas.TheObjectOfGloryItsWitnessAndTheEndOfPraiseDisputed

/-- II-II.132.1, arg. 1. The objector connects Ephesians 5 and Isaiah 43. Applying the injunction to imitate God requires that the human search for recognition reproduce the relevant purpose of divine manifestation. -/
theorem imitation_of_divine_self_manifestation_requires_a_relevant_likeness_in_the_end_sought
    {A : Type}
    (sameEnd imitation commendable : A → Prop)
    (selfDisclosure : A)
    (comparison : sameEnd selfDisclosure)
    (ruleOfImitation : ∀ a, sameEnd a → imitation a)
    (norm : ∀ a, imitation a → commendable a) :
    commendable selfDisclosure := norm selfDisclosure (ruleOfImitation selfDisclosure comparison)

/-- II-II.132.1, arg. 2. The objection combines the glory that moves people to study in Cicero with the glory promised in Romans 2. Aquinas distinguishes the witnesses. A promise about one kind extends to the other only on an appropriate identification. -/
theorem ciceros_incentive_and_pauls_promised_glory_require_an_identification_of_what_is_sought_to_yield_one_evaluation
    {G : Type}
    (aHumanAudience divineJudgment : G)
    (promised : G → Prop)
    (romans : promised divineJudgment)
    (assimilation : aHumanAudience = divineJudgment) :
    promised aHumanAudience := assimilation ▸ romans

/-- II-II.132.1, arg. 3. Sirach 41 and Romans 12 support concern for a good name. A reputation cultivated for neighbors’ benefit supplies a counterexample to treating every such choice as terminating in praise. -/
theorem a_good_name_commended_in_sirach_can_be_maintained_for_a_reason_other_than_resting_in_the_praise
    {A : Type}
    (caresForName restsInPraise : A → Prop)
    (caseAct : A)
    (consideration : caresForName caseAct)
    (intention : ¬ restsInPraise caseAct) :
    ¬ (∀ a, caresForName a → restsInPraise a) := fun h => intention (h caseAct consideration)

/-- II-II.132.1, s. c.. The contrary attributes to Augustine the judgment that love of praise can be a vice. A single instance so evaluated rules out universal approval. -/
theorem augustines_diagnosis_of_love_of_praise_excludes_a_blanket_approval_of_every_such_desire
    {A : Type}
    (seeksPraise disordered commendable : A → Prop)
    (desire : A)
    (object : seeksPraise desire)
    (augustine : disordered desire)
    (measure : ∀ a, disordered a → ¬ commendable a) :
    ¬ (∀ a, seeksPraise a → commendable a) := fun h => measure desire augustine (h desire object)

/-- II-II.132.1, ad 1. Aquinas reads John 13 and Matthew 5 through the direction of benefit. His theological premises of divine independence and the need for self-disclosure give a beneficiary distinct in the argument from the one made known. -/
theorem the_divine_manifestation_can_benefit_the_one_who_comes_to_know_while_the_knower_who_manifests_himself_needs_no_gain
    {P : Type}
    (benefits : P → Prop)
    (requiresDisclosure learnsFromDisclosure : P → Prop)
    (God hearer : P)
    (divineIndependence : ¬ benefits God)
    (need : requiresDisclosure hearer)
    (revelation : ∀ p, requiresDisclosure p → learnsFromDisclosure p)
    (fruit : ∀ p, learnsFromDisclosure p → benefits p) :
    benefits hearer ∧ hearer ≠ God := ⟨fruit hearer (revelation hearer need),fun e => divineIndependence (e ▸ fruit hearer (revelation hearer need))⟩

/-- II-II.132.1, ad 2. The promised recognition from God in 2 Corinthians 10 has a different witness. In the case of human applause the prior result about the end of a virtuous act blocks the inference from a work’s outward character to the virtue of its choice. -/
theorem praise_as_an_external_incentive_can_explain_an_outward_work_while_its_agent_lacks_the_due_end_of_virtue
    {A : Type}
    (outwardWork choosesDueEnd fromVirtue : A → Prop)
    (deed : A)
    (outward : outwardWork deed)
    (praiseAlone : ¬ choosesDueEnd deed)
    (norm : ∀ a, fromVirtue a → choosesDueEnd a) :
    ∃ a, outwardWork a ∧ ¬ fromVirtue a := Aquinas.TheHabitOfFortitudeAndItsProperMatterDisputed.the_outward_appearance_of_courage_alone_does_not_establish_the_choice_required_by_a_moral_virtue outwardWork choosesDueEnd fromVirtue deed outward praiseAlone norm

/-- II-II.132.1, ad 3. Aquinas distinguishes knowing a good from being known by others. In his third instrumental use the praise of others can provide evidence to its recipient and encourage perseverance. The two other uses he names are God’s glory and a neighbor’s progress. -/
theorem a_witnesses_praise_can_help_perseverance_by_making_the_recipient_aware_of_a_good
    {P G : Type}
    (attested known encouragedToPreserve : P → G → Prop)
    (recipient : P)
    (good : G)
    (witness : attested recipient good)
    (evidence : ∀ p g, attested p g → known p g)
    (encouragement : ∀ p g, known p g → encouragedToPreserve p g) :
    known recipient good ∧ encouragedToPreserve recipient good := let k := evidence recipient good witness; ⟨k,encouragement recipient good k⟩

/-- II-II.132.2, arg. 1. The objection assigns nonexistent objects of glory to falsehood. The prior account of the object of recognition already shows a failure of its measure, although public recognition can actually occur. -/
theorem false_boasting_challenges_magnanimity_as_well_as_truth_if_an_absent_good_is_treated_as_a_great_one
    {G : Type}
    (recognized possessed soundObjectOfGlory : G → Prop)
    (excellence : G)
    (reputation : recognized excellence)
    (absent : ¬ possessed excellence)
    (reality : ∀ g, soundObjectOfGlory g → possessed g) :
    ∃ g, recognized g ∧ ¬ soundObjectOfGlory g := Aquinas.VaingloryAndManifestation.seeking_recognition_of_a_nonexistent_good_fails_even_if_recognition_occurs recognized possessed soundObjectOfGlory excellence reputation absent reality

/-- II-II.132.2, arg. 2. The objector points to presumption and ambition as already occupying the side of excess. The inference requires their exhaustive enumeration. -/
theorem existing_excesses_exclude_vainglory_only_if_their_list_exhausts_every_excess
    {V : Type}
    (excess : V → Prop)
    (presumption ambition vainglory : V)
    (fromPresumption : vainglory ≠ presumption)
    (fromAmbition : vainglory ≠ ambition)
    (enumeration : ∀ v, excess v → v = presumption ∨ v = ambition) :
    ¬ excess vainglory := fun h => (enumeration vainglory h).elim fromPresumption fromAmbition

/-- II-II.132.2, arg. 3. The Gloss on Philippians 2 describes disagreement arising from vainglory. The objection needs the additional principle that the opposition of a cause must be exactly the opposition exhibited in its effect. -/
theorem the_glosss_account_of_contention_as_an_effect_cannot_locate_vainglory_by_itself
    {V : Type}
    (causes : V → V → Prop)
    (opposesMagnanimity : V → Prop)
    (vainglory contention : V)
    (gloss : causes vainglory contention)
    (effect : ¬ opposesMagnanimity contention)
    (transfer : ∀ a b, causes a b → opposesMagnanimity a → opposesMagnanimity b) :
    ¬ opposesMagnanimity vainglory := fun h => effect (transfer vainglory contention gloss h)

/-- II-II.132.2, s. c.. Cicero holds that craving glory takes away the liberty of mind magnanimity seeks to preserve. The conclusion uses the incompatibility of these dispositions. -/
theorem ciceros_loss_of_liberty_of_mind_excludes_the_freedom_required_by_magnanimity
    {A : Type}
    (cravesGlory freeInMind magnanimous : A → Prop)
    (appetite : A)
    (craving : cravesGlory appetite)
    (cicero : ∀ a, cravesGlory a → ¬ freeInMind a)
    (required : ∀ a, magnanimous a → freeInMind a) :
    ¬ magnanimous appetite := fun h => cicero appetite craving (required appetite h)

/-- II-II.132.2, ad 1. Aquinas locates a common defect across examples of falsehood, transient goods and human testimony. An act already defective in one respect can also treat a small object as great. -/
theorem overvaluing_a_small_good_can_add_a_defect_in_magnanimity_to_an_independent_fault_of_falsehood
    {A : Type}
    (overvaluesSmall defectiveInTruth againstMagnanimity : A → Prop)
    (boast : A)
    (appraisal : overvaluesSmall boast)
    (otherFault : defectiveInTruth boast)
    (formalGround : ∀ a, overvaluesSmall a → againstMagnanimity a) :
    againstMagnanimity boast ∧ defectiveInTruth boast := ⟨formalGround boast appraisal,otherFault⟩

theorem a_claim_for_small_glory_can_be_below_the_true_standard_and_above_the_claimants_desert : ∃ actual great estimated desert : Nat, actual < great ∧ great ≤ estimated ∧ desert < estimated := ⟨1,4,5,2,by decide⟩

/-- II-II.132.2, ad 3. Aquinas distinguishes effects of the vice from its formal opposition. Applying the structure of the earlier reply about rashness allows contention to arise and the original misjudgment to persist. -/
theorem seeking_to_win_a_contention_can_also_exhibit_a_defect_in_the_value_assigned_to_the_issue
    {A : Type}
    (overvaluesSmall provokesContention againstMagnanimity : A → Prop)
    (desire : A)
    (defect : overvaluesSmall desire)
    (outwardEffect : provokesContention desire)
    (measure : ∀ a, overvaluesSmall a → againstMagnanimity a) :
    againstMagnanimity desire ∧ provokesContention desire := Aquinas.DaringAfterCounselAndTheDirectOppositionOfAViceDisputed.an_injurious_effect_can_coexist_with_a_distinct_formal_defect_in_daring_itself overvaluesSmall provokesContention againstMagnanimity desire defect outwardEffect measure

/-- II-II.132.3, arg. 1. The objection reads Matthew 6 as an exclusion from eternal reward. Its inference to mortal gravity depends on taking the exclusion without qualification. -/
theorem matthews_warning_about_losing_reward_establishes_grave_fault_under_the_reading_that_all_reward_is_lost
    {A : Type}
    (forPublicDisplay excludesEveryReward mortal : A → Prop)
    (deed : A)
    (purpose : forPublicDisplay deed)
    (readingOfMatthew : ∀ a, forPublicDisplay a → excludesEveryReward a)
    (criterion : ∀ a, excludesEveryReward a → mortal a) :
    mortal deed := criterion deed (readingOfMatthew deed purpose)

/-- II-II.132.3, arg. 2. The objection cites Isaiah 42 and 1 Timothy 1. To conclude universally it must identify the kind of praise sought in each case with honor belonging to God alone. -/
theorem isaiahs_prohibition_would_reach_every_vain_claim_only_if_the_glory_claimed_were_always_exclusively_divine
    {A : Type}
    (seeksVainGlory appropriatesDivineAlone mortal : A → Prop)
    (identification : ∀ a, seeksVainGlory a → appropriatesDivineAlone a)
    (norm : ∀ a, appropriatesDivineAlone a → mortal a) :
    ∀ a, seeksVainGlory a → mortal a := fun a h => norm a (identification a h)

/-- II-II.132.3, arg. 3. The objection cites the Gloss and Chrysostom on pleasure in received praise. A warning about how readily the appetite can corrupt conduct would settle its present gravity only under a rule identifying danger with present gravity. -/
theorem the_warning_about_praises_subtle_danger_yields_gravity_only_if_every_danger_measures_a_present_fault
    {A : Type}
    (subtleDanger presentlyGrave : A → Prop)
    (appetite : A)
    (warning : subtleDanger appetite)
    (transfer : ∀ a, subtleDanger a → presentlyGrave a) :
    presentlyGrave appetite := transfer appetite warning

/-- II-II.132.3, s. c.. The argument assumes both Chrysostom’s example and the stated account of servant of Christ in respect of charity. Together they yield a counterexample to universal mortality. -/
theorem chrysostoms_case_of_vainglory_among_christs_servants_blocks_its_classification_as_always_mortal
    {A : Type}
    (vainGlory inServant mortal : A → Prop)
    (caseAct : A)
    (chrysostom : vainGlory caseAct ∧ inServant caseAct)
    (charity : ∀ a, inServant a → ¬ mortal a) :
    ¬ (∀ a, vainGlory a → mortal a) := fun h => charity caseAct chrysostom.2 (h caseAct chrysostom.1)

/-- II-II.132.3, ad 1. The reply distinguishes one act deprived of merit by its end from an unqualified loss of reward. Two differently intended acts model why the local privation has no universal entailment. -/
theorem loss_of_merit_for_a_work_done_for_display_leaves_open_the_merit_of_another_work
    {A : Type}
    (meritorious : A → Prop)
    (display other : A)
    (wrongEnd : ¬ meritorious display)
    (otherWork : meritorious other) :
    display ≠ other ∧ ¬ (∀ a, ¬ meritorious a) := ⟨fun e => wrongEnd (e ▸ otherWork),fun h => h other otherWork⟩

/-- II-II.132.3, ad 2. Aquinas distinguishes who can rightly receive each kind of honor. In the case of a human honor vainly sought by excess, usurpation of an exclusively divine honor does not follow from the excess. -/
theorem seeking_a_recognition_due_to_a_human_being_need_not_usurp_a_glory_reserved_to_god
    {A : Type}
    (vainlySought humanlyDue reservedToGod : A → Prop)
    (recognition : A)
    (excess : vainlySought recognition)
    (proportion : humanlyDue recognition)
    (exclusive : ∀ a, humanlyDue a → ¬ reservedToGod a) :
    ¬ (∀ a, vainlySought a → reservedToGod a) := fun h => exclusive recognition proportion (h recognition excess)

/-- II-II.132.3, ad 3. Aquinas assigns the danger to the tendency toward presumption and overconfidence. Given a present case free from grave opposition, its disposition toward graver wrong establishes danger while its present classification is preserved. -/
theorem a_venial_love_of_recognition_can_be_dangerous_by_disposing_to_presumption
    {A : Type}
    (predisposesToPresumption dangerous presentlyMortal : A → Prop)
    (appetite : A)
    (disposition : predisposesToPresumption appetite)
    (danger : ∀ a, predisposesToPresumption a → dangerous a)
    (presentCase : ¬ presentlyMortal appetite) :
    ∃ a, dangerous a ∧ ¬ presentlyMortal a := ⟨appetite,danger appetite disposition,presentCase⟩

end Aquinas.TheObjectOfGloryItsWitnessAndTheEndOfPraiseDisputed
