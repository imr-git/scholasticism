import Scholasticism.Aquinas.TheWitnessOfTheInnocentsAndTheVirtuesOfTestimonyDisputed

namespace Aquinas.CharityTheLimitsOfHumanJudgmentAndWitnessByDeedsDisputed

/-- II-II.124.3, arg. 1. The objector juxtaposes Romans 10 on confession with 1 John 3 on love. The conclusion excluding perfection requires the assumption that no act required in the situation can also be an act of perfection. -/
theorem the_argument_from_a_precept_to_the_exclusion_of_perfection_requires_a_strict_division_between_counsel_and_precept
    {A : Type}
    (obligatory belongsToPerfection : A → Prop)
    (witness : A)
    (requirement : obligatory witness)
    (disjointness : ∀ a, obligatory a → ¬ belongsToPerfection a) :
    ¬ belongsToPerfection witness := disjointness witness requirement

/-- II-II.124.3, arg. 2. The objector cites Gregory on obedience as the offering of the soul and supposes that martyrdom concerns the body alone. If rank follows this partition, obedience is preferred. The reply disputes the supposition that martyrdom lacks the higher obedience. -/
theorem the_ranking_by_what_is_offered_requires_treating_the_two_offerings_as_exhaustively_distinct
    {A : Type}
    (offersWill offersBodyOnly : A → Prop)
    (higherThan : A → A → Prop)
    (obedience witness : A)
    (partition : offersWill obedience ∧ offersBodyOnly witness)
    (rank : ∀ a b, offersWill a → offersBodyOnly b → higherThan a b) :
    higherThan obedience witness := rank obedience witness partition.1 partition.2

/-- II-II.124.3, arg. 3. The objector appeals to the common good and compares benefit to one person with the wider benefit of teaching. The ranking follows under that measure. The reply asks which formal comparison is being made. -/
theorem the_objections_comparison_with_teaching_ranks_acts_by_the_breadth_of_their_direct_benefit
    {A : Type}
    (benefitsMore ranksHigher : A → A → Prop)
    (teaching testimony : A)
    (breadth : benefitsMore teaching testimony)
    (criterion : ∀ a b, benefitsMore a b → ranksHigher a b) :
    ranksHigher teaching testimony := criterion teaching testimony breadth

/-- II-II.124.3, s. c.. The contrary invokes Augustine’s comparison with virginity. The answer then explains perfection as a sign with Colossians 3 and John 15. Endurance has this sign-value under the premise concerning the charity expressed. Perfection measured solely by the exterior deed is a separate question. -/
theorem augustines_comparison_with_virginity_leaves_open_the_distinct_worth_of_martyrdom_as_a_sign_of_charity
    {A : Type}
    (enduresDeath expressesGreatCharity excellentAsSign : A → Prop)
    (testimony : A)
    (endurance : enduresDeath testimony)
    (charity : expressesGreatCharity testimony)
    (sign : ∀ a, expressesGreatCharity a → excellentAsSign a) :
    ∃ a, enduresDeath a ∧ excellentAsSign a := Aquinas.MartyrdomAndWitness.the_value_of_martyrdom_as_a_sign_depends_on_the_charity_it_expresses enduresDeath expressesGreatCharity excellentAsSign testimony endurance charity sign

/-- II-II.124.3, ad 1. Aquinas cites Augustine’s circumstantial example of continence. He also interprets the scriptural precepts through readiness. The circumstance-sensitive model refutes a universal exclusion of any act from counsel merely because it can sometimes be required. -/
theorem an_act_can_be_counseled_in_one_circumstance_and_required_in_another
    {A C : Type}
    (counseled required : A → C → Prop)
    (act : A)
    (first second : C)
    (counsel : counseled act first)
    (obligation : required act second) :
    ¬ (∀ a, (∃ c, required a c) → ¬ (∃ c, counseled a c)) := fun h => h act ⟨second,obligation⟩ ⟨first,counsel⟩

/-- II-II.124.3, ad 2. Aquinas cites Philippians 2 as his example of obedience maintained to the end. Under that reading the act includes obedience in its highest degree, which counters the division used by the second objection. -/
theorem the_obedience_attributed_to_christ_in_philippians_refutes_the_assumption_that_suffering_and_obedience_exclude_each_other
    {A : Type}
    (enduresToDeath obedientToGod : A → Prop)
    (christAct : A)
    (endurance : enduresToDeath christAct)
    (philippians : obedientToGod christAct) :
    ¬ (∀ a, enduresToDeath a → ¬ obedientToGod a) := fun h => h christAct endurance philippians

/-- II-II.124.3, ad 3. The reply grants the objection’s restricted treatment of acts by species. A comparison by immediate benefit and a comparison by signification of love can rank two acts differently. -/
theorem preeminence_as_a_sign_of_charity_does_not_require_preeminence_under_the_comparison_of_eliciting_virtues
    {A : Type}
    (higherInImmediateBenefit greaterAsSign : A → A → Prop)
    (teaching witness : A)
    (benefit : higherInImmediateBenefit teaching witness)
    (sign : greaterAsSign witness teaching)
    (asymmetry : ∀ a b, greaterAsSign a b → ¬ greaterAsSign b a) :
    ¬ (∀ a b, higherInImmediateBenefit a b → greaterAsSign a b) := fun h => asymmetry witness teaching sign (h teaching witness benefit)

/-- II-II.124.4, arg. 1. The objector cites the texts about Mary and about spiritual perseverance in peace. A peaceful instance called martyrdom in these texts refutes a demand that every use of this word designate the external circumstance in the strict definition. -/
theorem the_peaceful_witness_in_jerome_and_gregory_challenges_a_universal_requirement_attached_to_every_use_of_martyrdom
    {A : Type}
    (calledMartyrdom externallyPersecuted : A → Prop)
    (peaceful : A)
    (usage : calledMartyrdom peaceful)
    (peace : ¬ externallyPersecuted peaceful) :
    ¬ (∀ a, calledMartyrdom a → externallyPersecuted a) := fun h => peace (h peaceful usage)

/-- II-II.124.4, arg. 2. The objection adduces Lucy’s conviction about the reward of an involuntary injury and compares goods at stake. Its proposed conclusion about public witness requires weighting the evidential classification by this ranking of goods. The mathematical implication neither assigns culpability for an injury nor endorses that rule. -/
theorem the_objection_about_lucy_ranks_testimony_by_the_good_held_dear_to_the_witness
    {G : Type}
    (heldHigher strongerPublicSign : G → G → Prop)
    (integrity life : G)
    (comparison : heldHigher integrity life)
    (ranking : ∀ g h, heldHigher g h → strongerPublicSign g h) :
    strongerPublicSign integrity life := ranking integrity life comparison

/-- II-II.124.4, arg. 3. The objection invokes Hebrews 10 on confiscation and other adversities, with the liturgical commemoration of Marcellus. The proof concerns a nonfatal loss borne in faith as a counterexample to a universal requirement across all forms of courageous witness. -/
theorem hebrews_on_enduring_loss_establishes_a_wider_class_of_faithful_witness_than_a_class_limited_to_death
    {A : Type}
    (witnessInHardship lifeLost : A → Prop)
    (deprivation : A)
    (faithful : witnessInHardship deprivation)
    (survives : ¬ lifeLost deprivation) :
    ¬ (∀ a, witnessInHardship a → lifeLost a) := fun h => survives (h deprivation faithful)

/-- II-II.124.4, arg. 4. The objection observes that the meritorious act cannot first be performed after death. If a modeled act falls at or before the endpoint of life, its time cannot be strictly later. The further claim that death cannot complete the description needs more than this order. -/
theorem merit_during_life_does_not_by_itself_settle_what_completes_a_description_of_the_witness
    (actTime endOfLife : Nat)
    (duringLife : actTime ≤ endOfLife) :
    ¬ endOfLife < actTime := by omega

/-- II-II.124.4, s. c.. The contrary quotes Maximus’s description of a witness dying for faith. The answer examines the completion of that outward sign. Under the article’s strict definition faithful testimony can be present while that condition of completion has yet to be fulfilled. -/
theorem maximuss_description_of_completed_witness_distinguishes_it_from_the_witness_of_someone_still_living
    {A : Type}
    (completeMartyrdom lifeLost survives : A → Prop)
    (testimony : A)
    (definition : ∀ a, completeMartyrdom a → lifeLost a)
    (living : survives testimony)
    (exclusion : ∀ a, survives a → ¬ lifeLost a) :
    ¬ completeMartyrdom testimony := Aquinas.MartyrdomAndWitness.a_surviving_witness_does_not_meet_the_articles_strict_sense_of_martyrdom completeMartyrdom lifeLost survives testimony definition living exclusion

/-- II-II.124.4, ad 1. Aquinas assigns the cited authorities to the use by likeness. If a peaceful witness receives that description but lacks a condition required by the strict sense, its analogy is no counterexample to the strict definition. -/
theorem an_analogical_application_of_martyrdom_can_extend_beyond_the_strict_sense
    {A : Type}
    (analogical strict meetsCondition : A → Prop)
    (peaceful : A)
    (likeness : analogical peaceful)
    (distinction : ¬ meetsCondition peaceful)
    (strictSense : ∀ a, strict a → meetsCondition a) :
    analogical peaceful ∧ ¬ strict peaceful := ⟨likeness,fun h => distinction (strictSense peaceful h)⟩

/-- II-II.124.4, ad 2. Aquinas distinguishes the limits of public testimony from divine knowledge of the heart and allows the reward Lucy describes. The earlier result on rash judgment rules out an adverse verdict from an injury that supplies insufficient evidence of intention. -/
theorem the_public_evidence_of_an_injury_cannot_establish_a_verdict_about_the_hidden_intention_of_its_victim
    {C : Type}
    (outwardAppearance sufficientEvidence warrantedCondemnation : C → Prop)
    (report : C)
    (appearance : outwardAppearance report)
    (insufficiency : ∀ c, outwardAppearance c → ¬ sufficientEvidence c)
    (ruleOfEvidence : ∀ c, warrantedCondemnation c → sufficientEvidence c) :
    ¬ warrantedCondemnation report := Aquinas.TheJudgesActItsGroundsAndItsLimitsDisputed.matthews_warning_against_rash_judgment_can_prohibit_a_verdict_about_a_hidden_intention_on_slender_evidence outwardAppearance sufficientEvidence warrantedCondemnation report appearance insufficiency ruleOfEvidence

/-- II-II.124.4, ad 3. Aquinas allows imprisonment, exile and loss of goods within the broader reach of courage. Whether in an instance death follows is a separate question for the strict account of martyrdom. Two cases of detention with different outcomes refute inference from the mere form of hardship. -/
theorem the_form_of_persecution_and_its_eventual_outcome_are_distinct_questions_in_classifying_a_witness
    {A : Type}
    (detention deathFollows : A → Prop)
    (first second : A)
    (firstCase : detention first ∧ deathFollows first)
    (secondCase : detention second ∧ ¬ deathFollows second) :
    (∃ a, detention a ∧ deathFollows a) ∧ ¬ (∀ a, detention a → deathFollows a) := ⟨⟨first,firstCase⟩,fun h => secondCase.2 (h second secondCase.1)⟩

/-- II-II.124.4, ad 4. Aquinas locates merit in voluntary endurance while the witness lives. He distinguishes a continued interval of suffering from its later endpoint. The ordered example demonstrates their compatibility and makes no claim about the length of a particular interval. -/
theorem the_meritorious_endurance_can_precede_the_event_that_completes_the_outward_testimony
    (start endpoint : Nat)
    (continues : start < endpoint) :
    ∃ t, start ≤ t ∧ t < endpoint := ⟨start,Nat.le_refl _,continues⟩

/-- II-II.124.5, arg. 1. The objector uses 1 Peter 4 to contrast suffering as a Christian with suffering for wrongdoing and then restricts the Christian description to confession of belief. That narrowing premise is necessary to exclude other expressions of faith. -/
theorem the_restriction_to_verbal_profession_requires_a_narrow_reading_of_suffering_as_a_christian_in_first_peter
    {A : Type}
    (witnessForChrist suffersAsChristian verbalProfession : A → Prop)
    (peter : ∀ a, witnessForChrist a → suffersAsChristian a)
    (restriction : ∀ a, suffersAsChristian a → verbalProfession a) :
    ∀ a, witnessForChrist a → verbalProfession a := fun a h => restriction a (peter a h)

/-- II-II.124.5, arg. 2. The objector takes a truth of geometry as the example of a true statement whose speculative content does not, merely as such, constitute religious witness. The example refutes the equivalence of truth and the article’s proper cause of martyrdom. -/
theorem geometrical_truth_exposes_the_excess_breadth_of_defining_martyrdom_as_testimony_to_any_truth
    {T : Type}
    (trueStatement directGroundOfWitness : T → Prop)
    (geometrical : T)
    (truth : trueStatement geometrical)
    (subjectMatter : ¬ directGroundOfWitness geometrical) :
    ¬ (∀ t, trueStatement t → directGroundOfWitness t) := fun h => subjectMatter (h geometrical truth)

/-- II-II.124.5, arg. 3. The objector compares service to the civic common good with the liturgical status of martyrs. Its negative example shows that serving a highly ranked human good alone does not identify every instance with martyrdom. -/
theorem the_objection_from_civic_service_treats_its_human_end_as_sufficient_for_religious_commemoration
    {A : Type}
    (servesCommonGood commemoratedAsMartyrdom : A → Prop)
    (civic : A)
    (service : servesCommonGood civic)
    (liturgicalDistinction : ¬ commemoratedAsMartyrdom civic) :
    ¬ (∀ a, servesCommonGood a → commemoratedAsMartyrdom a) := fun h => liturgicalDistinction (h civic service)

/-- II-II.124.5, s. c.. The contrary appeals to the gloss on Matthew 5. The answer gives John the Baptist as its example of testimony through a deed of justice rather than a demand to deny the creed verbally. James 2 supplies the relation of deeds to faith. -/
theorem matthew_on_persecution_for_justice_allows_a_just_deed_to_profess_faith_without_a_verbal_creedal_demand
    {A : Type}
    (standsForJustice expressesFaith explicitCreedalDemand : A → Prop)
    (johnsWitness : A)
    (justice : standsForJustice johnsWitness)
    (profession : ∀ a, standsForJustice a → expressesFaith a)
    (circumstance : ¬ explicitCreedalDemand johnsWitness) :
    ∃ a, expressesFaith a ∧ ¬ explicitCreedalDemand a := Aquinas.MartyrdomAndWitness.witness_by_a_just_deed_can_express_faith_without_a_verbal_denial_being_demanded standsForJustice expressesFaith explicitCreedalDemand johnsWitness justice profession circumstance

/-- II-II.124.5, ad 1. Aquinas reads Romans 8 and Galatians 5 as identifying belonging to Christ by a life ordered through his Spirit. In that reading doing good and avoiding wrong for Christ’s sake can each constitute a profession of faith. -/
theorem romans_and_galatians_extend_profession_of_faith_to_a_good_deed_or_refusal_of_wrong_for_christs_sake
    {A : Type}
    (doesGoodForChrist avoidsWrongForChrist expressesFaith : A → Prop)
    (good : ∀ a, doesGoodForChrist a → expressesFaith a)
    (abstention : ∀ a, avoidsWrongForChrist a → expressesFaith a) :
    ∀ a, doesGoodForChrist a ∨ avoidsWrongForChrist a → expressesFaith a := fun a h => h.elim (good a) (abstention a)

/-- II-II.124.5, ad 2. Aquinas expressly refers to the earlier result that lying is wrong. The speculative content is not the direct religious ground. The refusal of a lie as contrary to divine law can supply that ground under the further theological premise. -/
theorem refusal_to_lie_about_a_geometrical_proposition_has_a_distinct_moral_ground_from_the_geometry_itself
    {A : Type}
    (lies hasDueSignification goodAct refusalForDivineLaw groundsWitness : A → Prop)
    (proposedStatement refusal : A)
    (defect : ∀ a, lies a → ¬ hasDueSignification a)
    (integrity : ∀ a, goodAct a → hasDueSignification a)
    (falseSign : lies proposedStatement)
    (forTheLaw : refusalForDivineLaw refusal)
    (profession : ∀ a, refusalForDivineLaw a → groundsWitness a) :
    ¬ goodAct proposedStatement ∧ groundsWitness refusal := ⟨Aquinas.LyingAndSignification.a_good_purpose_cannot_supply_a_missing_due_object lies hasDueSignification goodAct defect integrity proposedStatement falseSign,profession refusal forTheLaw⟩

/-- II-II.124.5, ad 3. Aquinas ranks the civic common good among human goods. He then allows an act concerning such a good to testify to faith when referred to God. The earlier account of charity supplies the role of the final end in giving moral form to the act. -/
theorem a_civic_good_can_acquire_a_distinct_religious_description_from_the_end_to_which_it_is_referred
    {A E : Type}
    (civic : A → Prop)
    (directs moralFormFrom : A → E → Prop)
    (act : A)
    (divineEnd : E)
    (humanGood : civic act)
    (intention : directs act divineEnd)
    (form : ∀ a e, directs a e → moralFormFrom a e) :
    civic act ∧ (∃ e, directs act e ∧ moralFormFrom act e) := ⟨humanGood,Aquinas.CharityAsFriendship.the_final_end_gives_form_to_acts_of_other_virtues directs moralFormFrom act divineEnd intention form⟩

end Aquinas.CharityTheLimitsOfHumanJudgmentAndWitnessByDeedsDisputed
