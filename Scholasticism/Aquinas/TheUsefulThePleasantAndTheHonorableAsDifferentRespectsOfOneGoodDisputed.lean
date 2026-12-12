import Scholasticism.Aquinas.HonestasInInteriorChoiceItsOutwardSignsAndTheClarityOfRationalOrderDisputed

namespace Aquinas.TheUsefulThePleasantAndTheHonorableAsDifferentRespectsOfOneGoodDisputed

/-- II-II.145.3, arg. 1. The objection uses Ethics 10 on pleasure as sought for itself. An agreeable object that lacks the rational order Aquinas requires of the honorable leaves one inclusion intact while refuting its converse. -/
theorem shared_desire_for_its_own_sake_does_not_make_every_sensory_pleasure_honorable
    {A : Type}
    (honorable pleasant : A → Prop)
    (disorderedDelight : A)
    (attraction : pleasant disorderedDelight)
    (limit : ¬ honorable disorderedDelight)
    (rationalFit : ∀ a, honorable a → pleasant a) :
    (∀ a, honorable a → pleasant a) ∧ ¬ (∀ a, pleasant a → honorable a) := Aquinas.MoralBeautyAndHonor.honorable_and_pleasant_can_coincide_without_being_coextensive honorable pleasant disorderedDelight attraction limit rationalFit

/-- II-II.145.3, arg. 2. The objection brings Cicero on money as a means together with the use of honestas for riches in Sirach 11 and 13. These premises give a common instance under the economic sense of the name. -/
theorem money_can_be_useful_and_called_honorable_without_the_two_expressions_having_the_same_criterion
    {A : Type}
    (useful calledHonorable : A → Prop)
    (money : A)
    (cicero : useful money)
    (sirach : calledHonorable money) :
    ∃ a, useful a ∧ calledHonorable a := ⟨money,cicero,sirach⟩

/-- II-II.145.3, arg. 3. The objection takes Cicero and Ambrose to exclude what conflicts with honestas from genuine usefulness. Even reading this as inclusion of all useful things gives no equality in the absence of the return implication. -/
theorem even_a_universal_inclusion_of_the_truly_useful_within_the_honorable_does_not_give_the_converse
    {A : Type}
    (genuinelyUseful honorable : A → Prop)
    (counterInstance : A)
    (inclusion : ∀ a, genuinelyUseful a → honorable a)
    (intrinsic : honorable counterInstance)
    (lacksInstrumentalRole : ¬ genuinelyUseful counterInstance) :
    (∀ a, genuinelyUseful a → honorable a) ∧ ¬ (∀ a, honorable a → genuinelyUseful a) := ⟨inclusion,fun h => lacksInstrumentalRole (h counterInstance intrinsic)⟩

/-- II-II.145.3, s. c.. The contrary distinguishes the honorable sought for itself and the useful referred to another. The earlier analysis of the term of appetite completes that division by distinguishing rest in what is possessed. The predicates express relevant respects and allow overlap. -/
theorem augustines_distinction_of_the_sought_and_the_referred_fits_the_earlier_threefold_analysis_of_appetite
    {A : Type}
    (good means endOfAppetite forItsOwnWorth repose : A → Prop)
    (division : ∀ a, good a → means a ∨ endOfAppetite a)
    (terminal : ∀ a, endOfAppetite a → forItsOwnWorth a ∨ repose a) :
    ∀ a, good a → means a ∨ forItsOwnWorth a ∨ repose a := Aquinas.Prima.three_terminations_of_appetite A good means endOfAppetite forItsOwnWorth repose division terminal

/-- II-II.145.3, ad 1. The reply specifies the appetite implicit in the words for itself. Given a sensory attraction without the rational congruence required by the honorable, the former can terminate in an object lacking the latter. -/
theorem rational_appetite_and_sensory_appetite_can_seek_their_objects_as_ends_on_different_grounds
    {A : Type}
    (sensiblySought rationallyFitting honorable : A → Prop)
    (attraction : A)
    (sensory : sensiblySought attraction)
    (limit : ¬ rationallyFitting attraction)
    (rational : ∀ a, honorable a → rationallyFitting a) :
    ∃ a, sensiblySought a ∧ ¬ honorable a := ⟨attraction,sensory,fun h => limit (rational attraction h)⟩

/-- II-II.145.3, ad 2. The reply gives popular esteem and the instrumental ordering of riches to acts of virtue as alternative grounds for naming. Either can account for that usage without making both grounds necessary. -/
theorem two_distinct_accounts_can_explain_the_transfer_of_an_honorific_name_to_wealth
    {A : Type}
    (esteemedByMany helpsVirtue receivesName : A → Prop)
    (wealth : A)
    (alternative : esteemedByMany wealth ∨ helpsVirtue wealth)
    (custom : ∀ a, esteemedByMany a → receivesName a)
    (instrument : ∀ a, helpsVirtue a → receivesName a) :
    receivesName wealth := alternative.elim (custom wealth) (instrument wealth)

/-- II-II.145.3, ad 3. Aquinas reads Cicero and Ambrose as restricting true usefulness by the ultimate end. An action can serve one limited purpose and still conflict with that final good. This refutes an unrestricted inference from local utility to utility without qualification. -/
theorem something_that_serves_one_particular_purpose_can_conflict_with_the_final_rational_good_and_therefore_lack_unqualified_utility
    {A E : Type}
    (advances frustrates : A → E → Prop)
    (trulyUseful : A → Prop)
    (act : A)
    (privateEnd finalEnd : E)
    (effective : advances act privateEnd)
    (impediment : frustrates act finalEnd)
    (criterion : ∀ a, trulyUseful a → ¬ frustrates a finalEnd) :
    advances act privateEnd ∧ ¬ trulyUseful act := ⟨effective,fun h => criterion act h impediment⟩

/-- II-II.145.4, arg. 1. The objection invokes Cicero’s placing temperance under honestum and the impossibility of being both whole and part in the same respect. A single asymmetric relation would indeed rule out its reversal. -/
theorem reciprocal_part_relations_contradict_asymmetry_only_if_both_are_taken_in_the_same_respect
    {A : Type}
    (containedAsSpecies : A → A → Prop)
    (temperance honestum : A)
    (cicero : containedAsSpecies temperance honestum)
    (asymmetric : ∀ x y, containedAsSpecies x y → ¬ containedAsSpecies y x) :
    ¬ containedAsSpecies honestum temperance := asymmetric temperance honestum cicero

/-- II-II.145.4, arg. 2. The objection joins the language of honor in 3 Esdras with the effects of wine. Calling people honorable in their own estimation need imply genuine honor only under a reliability premise. -/
theorem the_passage_in_third_esdras_conflicts_with_temperance_only_if_the_reported_self_estimation_is_a_true_judgment_of_worth
    {P : Type}
    (considersSelfHonorable trulyHonorable : P → Prop)
    (drinker : P)
    (estimate : considersSelfHonorable drinker)
    (reliability : ∀ p, considersSelfHonorable p → trulyHonorable p) :
    trulyHonorable drinker := reliability drinker estimate

/-- II-II.145.4, arg. 3. The objection cites 2 Maccabees 6 and Aristotle on public esteem for justice and fortitude. Eleazar’s act, narrated as courageous and honorable, supplies a common instance of both forms of praise. -/
theorem eleazars_honorable_end_gives_an_instance_of_honestas_in_fortitude_without_settling_every_relation_to_temperance
    {A : Type}
    (courageous honorable : A → Prop)
    (witness : A)
    (steadfast : courageous witness)
    (maccabees : honorable witness) :
    ∃ a, courageous a ∧ honorable a := ⟨witness,steadfast,maccabees⟩

/-- II-II.145.4, s. c.. The contrary cites Macrobius and Ambrose. The body interprets their classification by the work of love of moral beauty in rejecting the contrary deformity. -/
theorem the_condition_of_loving_rational_beauty_can_explain_the_part_macrobius_and_ambrose_assign_to_temperance
    {A : Type}
    (temperate lovesBeauty rejectsDeformity : A → Prop)
    (act : A)
    (virtue : temperate act)
    (condition : ∀ a, temperate a → lovesBeauty a)
    (opposition : ∀ a, lovesBeauty a → rejectsDeformity a) :
    rejectsDeformity act := Aquinas.MoralBeautyAndHonor.moral_beauty_can_be_integral_to_temperance_as_a_condition temperate lovesBeauty rejectsDeformity act virtue condition opposition

theorem temperance_as_a_kind_of_the_honorable_and_love_of_beauty_as_a_condition_of_temperance_can_run_in_opposite_directions : Aquinas.PartsOfTemperance.relation .moralBeauty = .integral ∧ (∃ (asSpecies asCondition : Bool → Bool → Prop), asSpecies false true ∧ asCondition true false ∧ ¬ asSpecies true false) :=
  ⟨rfl,fun x y => x = false ∧ y = true,fun x y => x = true ∧ y = false,by decide⟩

/-- II-II.145.4, ad 2. Aquinas construes the Esdras passage as reporting the drinker’s estimate of greatness. A recognized excellence which is absent falls under the earlier analysis of a mistaken object of glory. -/
theorem the_honor_that_drinkers_imagine_themselves_to_possess_can_be_an_appearance_without_the_excellence_it_presupposes
    {G : Type}
    (esteemed possessed justified : G → Prop)
    (imaginedGreatness : G)
    (opinion : esteemed imaginedGreatness)
    (missing : ¬ possessed imaginedGreatness)
    (standard : ∀ g, justified g → possessed g) :
    ∃ g, esteemed g ∧ ¬ justified g := Aquinas.VaingloryAndManifestation.seeking_recognition_of_a_nonexistent_good_fails_even_if_recognition_occurs esteemed possessed justified imaginedGreatness opinion missing standard

/-- II-II.145.4, ad 3. The reply grants justice and fortitude preeminence in the good realized and credits temperance in a distinct respect for removing especially disgraceful excess. The public-usefulness argument in question 141 yields the first comparison, leaving the second measure independent. -/
theorem justice_can_take_precedence_by_the_good_realized_while_temperance_receives_special_honor_for_what_it_prevents
    {V : Type}
    (servesWiderGood priorByGood removesMoreDisgrace : V → V → Prop)
    (justice temperance : V)
    (reach : servesWiderGood justice temperance)
    (standard : ∀ x y, servesWiderGood x y → priorByGood x y)
    (restraint : removesMoreDisgrace temperance justice) :
    priorByGood justice temperance ∧ removesMoreDisgrace temperance justice := ⟨Aquinas.TheNeedOfLifeTheGoodOfTheWorkAndTheReachOfTemperanceDisputed.aristotles_public_usefulness_standard_gives_justice_priority_in_the_respect_by_which_it_serves_others servesWiderGood priorByGood justice temperance reach standard,restraint⟩

end Aquinas.TheUsefulThePleasantAndTheHonorableAsDifferentRespectsOfOneGoodDisputed
