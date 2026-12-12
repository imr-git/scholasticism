import Scholasticism.Aquinas.FirstPracticalPrinciplesAndTheirParticularApplications
import Scholasticism.Aquinas.TheEternalMeasureTheWrittenHeartAndTheTwoCovenants
import Scholasticism.Aquinas.WrittenLawEquityAndPublicJurisdictionDisputed
import Scholasticism.Aquinas.PracticalJudgmentTheMakingOfStatutesAndTheirClassification

namespace Aquinas.GeneralRulesParticularJudgmentsAndTheSourcesOfCivilLaw

/-- I-II.95.1, arg. 2. Ethics V.4 calls going to the judge going to justice. The judge restores equality by assigning the excess over the equal part to the party initially short of it. An equal redistribution can be described without concluding that every decision of a living judge overrides general law. -/
theorem restoring_the_mean_between_an_unequal_gain_and_loss_explains_why_aristotles_judge_is_called_living_justice
    (half excess : Nat)
    (positive : 0 < excess)
    (enough : excess ≤ half) :
    (half + excess - excess = half ∧ half - excess + excess = half) ∧ half - excess < half + excess := by omega

/-- I-II.95.1, ad 2. Aristotle compares arousing irrelevant passions to warping a carpenter’s rule. He contrasts the factual question the litigants must prove with a verdict distorted by an extraneous appeal. The proof holds the material evidence fixed while comparing a verdict with and without that distortion. -/
theorem a_rule_about_the_issue_to_be_decided_can_be_kept_fixed_while_irrelevant_passions_change_a_judges_verdict
    {T E V : Type}
    (calm affected : T)
    (evidence : T → E)
    (correct : E → V)
    (verdict : T → V)
    (sameEvidence : evidence calm = evidence affected)
    (sound : verdict calm = correct (evidence calm))
    (distorted : verdict affected ≠ correct (evidence affected)) :
    verdict calm ≠ verdict affected ∧ ¬ (∀ s t, evidence s = evidence t → verdict s = verdict t) := by
  have ne : verdict calm ≠ verdict affected := fun eq => distorted (eq.symm.trans (sound.trans (congrArg correct sameEvidence)))
  exact ⟨ne,fun all => ne (all _ _ sameEvidence)⟩

/-- I-II.95.1, ad 3. The statute fixes the same general implication before either case occurs. Aristotle leaves whether the fact happened to judgment. Applying the earlier II–II.60.5 test to the unresolved case distinguishes evidence of occurrence from the legislator’s settlement of the normative consequence. -/
theorem two_cases_can_be_governed_by_the_same_conditional_statute_while_the_occurrence_of_its_condition_remains_for_the_judge
    {C : Type}
    (proved unresolved : C)
    (settlesFact needsJudgment occurrence liable : C → Prop)
    (evidence : occurrence proved)
    (ruleOfLaw : ∀ c, occurrence c → liable c)
    (issue : needsJudgment unresolved)
    (openFact : ¬ settlesFact unresolved) :
    (liable proved ∧ needsJudgment unresolved ∧ ¬ settlesFact unresolved) ∧ ¬ (∀ c, needsJudgment c → settlesFact c) := by
  have reserved := Aquinas.WrittenLawEquityAndPublicJurisdictionDisputed.a_general_written_rule_that_leaves_a_singular_case_undetermined_cannot_by_itself_determine_every_particular_judgment settlesFact needsJudgment unresolved issue openFact
  exact ⟨⟨ruleOfLaw _ evidence,issue,openFact⟩,reserved⟩

/-- I-II.95.1, co.. Aquinas compares the work that produces clothing with the formation that completes a natural aptitude for virtue. The same person can have the means of provision before and after acquiring a covering. The comparison separates enabling capacities from the presence of the completed good. -/
theorem the_natural_possession_of_hands_and_reason_can_make_provision_for_a_cloak_possible_before_the_cloak_has_been_made
    {T : Type}
    (bare clothed : T)
    (hands reason canProvide hasCover : T → Prop)
    (powers : ∀ t, hands t ∧ reason t)
    (means : ∀ t, hands t → reason t → canProvide t)
    (need : ¬ hasCover bare)
    (made : hasCover clothed) :
    (canProvide bare ∧ ¬ hasCover bare) ∧ (canProvide clothed ∧ hasCover clothed) ∧ ¬ (∀ t, canProvide t → hasCover t) := by
  have h := fun t => means t (powers t).1 (powers t).2
  exact ⟨⟨h _,need⟩,⟨h _,made⟩,fun all => need (all _ (h _))⟩

/-- I-II.95.2, arg. 1. Ethics V.7 names a fixed amount for ransom and an alternative civic offering. The reply on determination applies to the former. The amount selected acquires a juridical status that was not uniquely fixed by prior admissibility. -/
theorem aristotles_fixed_ransom_can_be_binding_after_enactment_while_the_unchosen_amount_was_initially_admissible
    {A : Type}
    (mina alternative : A)
    (allowed selected binding : A → Prop)
    (initial : allowed mina ∧ allowed alternative)
    (decree : selected mina ∧ ¬ selected alternative)
    (enactment : ∀ a, binding a ↔ selected a) :
    (allowed mina ∧ binding mina) ∧ (allowed alternative ∧ ¬ binding alternative) ∧ mina ≠ alternative := by
  have h := Aquinas.PracticalJudgmentTheMakingOfStatutesAndTheirClassification.determination_can_give_a_selected_option_legal_force_when_the_natural_requirement_also_allowed_an_alternative mina alternative allowed selected binding initial decree enactment
  exact ⟨⟨initial.1,h.2.1⟩,⟨initial.2,h.2.2⟩,h.1.1⟩

/-- I-II.95.2, arg. 4. The Digest puts Aquinas’s citation from Julian directly before a distinct passage from Neratius on the danger of unsettling established matters by inquiry. A known reason for one rule and the acknowledged lack of an available explanation for another establish Julian’s restricted quantifier without requiring universal opacity. -/
theorem julians_limit_on_giving_reasons_and_neratiuss_caution_against_unsettling_established_rules_do_not_entail_that_every_rule_is_reasonless
    {R : Type}
    (unexplainedRule clear : R)
    (inherited canGiveReason settled : R → Prop)
    (both : inherited unexplainedRule ∧ inherited clear)
    (unavailable : ¬ canGiveReason unexplainedRule)
    (reasonGiven : canGiveReason clear)
    (established : settled unexplainedRule) :
    (settled unexplainedRule ∧ ¬ canGiveReason unexplainedRule) ∧ ¬ (∀ r, inherited r → canGiveReason r) ∧ ¬ (∀ r, inherited r → ¬ canGiveReason r) := by
  exact ⟨⟨established,unavailable⟩,fun all => unavailable (all _ both.1),fun all => all _ both.2 reasonGiven⟩

/-- I-II.95.2, s. c.. Cicero distinguishes custom’s approval and legislative sanction. The earlier proof on proposal and approval preserves the difference between a practice brought forward and one received. An approved practice with a natural basis can receive a positive sanction without ceasing to have that basis. -/
theorem ciceros_approved_custom_can_receive_the_added_force_of_an_enactment_while_the_mere_proposal_of_another_practice_proves_no_such_sanction
    {R : Type}
    (adopted rejected : R)
    (natural putForward approved sanctioned : R → Prop)
    (both : putForward adopted ∧ putForward rejected)
    (assent : approved adopted ∧ ¬ approved rejected)
    (enactment : sanctioned adopted)
    (testing : ∀ r, sanctioned r → approved r)
    (source : natural adopted) :
    (natural adopted ∧ approved adopted ∧ sanctioned adopted) ∧ (putForward rejected ∧ ¬ sanctioned rejected) ∧ ¬ (∀ r, putForward r → sanctioned r) := by
  have h := Aquinas.TheEternalMeasureTheWrittenHeartAndTheTwoCovenants.putting_forward_a_practice_and_its_approval_through_usage_are_distinct_tests_before_legislative_sanction adopted rejected putForward approved sanctioned both assent enactment testing
  exact ⟨⟨source,h.1.2⟩,h.2.1,fun all => h.2.1.2 (all _ h.2.1.1)⟩

/-- I-II.95.2, co.. Augustine himself voices the maxim denying the full name of law to an unjust rule at I.5.11. Evodius replies at I.5.12, distinguishing the public aim of the law from the agent’s attachment to goods that can be lost. The same permitted act can be considered under both judgments. -/
theorem evodiuss_distinction_between_a_temporal_laws_just_public_end_and_a_private_agents_motive_leaves_those_two_judgments_independent
    {A : Type}
    (act : A)
    (permitted publicOrder blameworthyMotive blameless : A → Prop)
    (permission : permitted act)
    (publicEnd : ∀ a, permitted a → publicOrder a)
    (privateAim : blameworthyMotive act)
    (criterion : ∀ a, blameworthyMotive a → ¬ blameless a) :
    (permitted act ∧ publicOrder act ∧ ¬ blameless act) ∧ ¬ (∀ a, permitted a → blameless a) := by
  have n := criterion _ privateAim
  exact ⟨⟨permission,publicEnd _ permission,n⟩,fun all => n (all _ permission)⟩

/-- I-II.95.2, co.. Aquinas makes the designer’s selection of a particular outline his example of determination. Cajetan observes that one can also describe the outline as more specific than the common shape. A determinate design must still be chosen for the work, and mere admission of two designs cannot identify the one selected. -/
theorem two_house_designs_can_realize_the_same_general_form_while_neither_specific_outline_is_forced_by_that_form
    {D : Type}
    (design other : D)
    (realizes chosen : D → Prop)
    (commonShape : realizes design ∧ realizes other)
    (plan : chosen design ∧ ¬ chosen other) :
    (realizes design ∧ chosen design) ∧ (realizes other ∧ ¬ chosen other) ∧ design ≠ other ∧ ¬ (∀ d, realizes d → chosen d) := by
  exact ⟨⟨commonShape.1,plan.1⟩,⟨commonShape.2,plan.2⟩,fun eq => plan.2 (eq ▸ plan.1),fun all => plan.2 (all _ commonShape.2)⟩

/-- I-II.95.2, ad 4. Aristotle Ethics VI.11 contrasts the first terms of demonstration with perception of a last variable fact in practical reasoning. One universal conditional can govern both cases and a person who knows it can still need experience to identify which fulfils the minor premise. -/
theorem recognition_of_a_variable_minor_premise_by_experience_can_join_a_demonstrable_universal_without_itself_being_derived_from_that_universal
    {C : Type}
    (actual other : C)
    (meets shouldDo perceived : C → Prop)
    (majorRule : ∀ c, meets c → shouldDo c)
    (experience : perceived actual)
    (recognition : ∀ c, perceived c → meets c)
    (contrast : ¬ meets other) :
    (meets actual ∧ shouldDo actual) ∧ actual ≠ other ∧ ¬ (∀ c, meets c) := by
  have h := recognition _ experience
  exact ⟨⟨h,majorRule _ h⟩,fun eq => contrast (eq ▸ h),fun all => contrast (all _)⟩

/-- I-II.95.3, co.. Physics II.9 discusses the material required if sawing is to take place. A piece of the specified material without the appropriate form distinguishes a necessary condition of making the instrument from a sufficient cause of its function. Aquinas uses proportion to the end as one measure of a human law. -/
theorem the_material_requirement_of_a_saw_given_its_work_does_not_make_every_piece_of_that_material_a_saw_or_sufficient_for_its_work
    {I : Type}
    (saw stock : I)
    (iron suitableForm accomplishesWork : I → Prop)
    (useCase : accomplishesWork saw)
    (intended : ∀ x, accomplishesWork x → iron x ∧ suitableForm x)
    (stockCase : iron stock ∧ ¬ suitableForm stock) :
    (iron saw ∧ suitableForm saw ∧ ¬ accomplishesWork stock) ∧ ¬ (∀ x, iron x → accomplishesWork x) := by
  have no := fun h => stockCase.2 (intended _ h).2
  exact ⟨⟨(intended _ useCase).1,(intended _ useCase).2,no⟩,fun all => no (all _ stockCase.1)⟩

/-- I-II.95.3, co.. Aquinas interprets necessary in relation to the removal of evils, useful in relation to acquiring goods, and clarity as protecting against injury arising from the rule itself. Two different policies can pass different tests before the additional demands of clarity and the common good are checked. -/
theorem removing_a_present_danger_and_procuring_a_further_good_are_distinct_tests_in_isidores_requirements_for_legislation
    {R : Type}
    (restraint provision : R)
    (removesHarm gainsGood clear : R → Prop)
    (first : removesHarm restraint ∧ ¬ gainsGood restraint)
    (second : gainsGood provision ∧ ¬ removesHarm provision)
    (expression : clear restraint ∧ clear provision) :
    (clear restraint ∧ clear provision) ∧ restraint ≠ provision ∧ ¬ (∀ r, removesHarm r ↔ gainsGood r) := by
  exact ⟨expression,fun eq => second.2 (eq ▸ first.1),fun all => first.2 ((all restraint).1 first.1)⟩

/-- I-II.95.4, arg. 2. Institutes I.3 relates that patricians had denied being bound by plebiscites because they did not participate. The Hortensian law made these decisions bind the whole people. The extension of binding force does not change the composition of the assembly that made them. -/
theorem gaiuss_account_of_the_hortensian_law_distinguishes_the_people_bound_by_a_plebiscite_from_the_people_who_participated_in_making_it
    {P : Type}
    (patrician commoner : P)
    (participates citizen bound : P → Prop)
    (membership : citizen patrician ∧ citizen commoner)
    (assembly : ¬ participates patrician ∧ participates commoner)
    (hortensia : ∀ p, citizen p → bound p) :
    (bound patrician ∧ ¬ participates patrician) ∧ (bound commoner ∧ participates commoner) ∧ ¬ (∀ p, bound p → participates p) := by
  exact ⟨⟨hortensia _ membership.1,assembly.1⟩,⟨hortensia _ membership.2,assembly.2⟩,fun all => assembly.1 (all _ (hortensia _ membership.1))⟩

/-- I-II.95.4, arg. 4. Isidore V.15 names the tribune and identifies the rule for legacies. Institutes II.22.1 specifically distinguishes the share of an individual heir from an aggregate reservation. In the example of two equal shares of forty, zero and twenty retained sum to a quarter of the whole while one heir receives less than a quarter of that heir’s own share. -/
theorem the_falcidian_quarter_protects_the_share_of_each_heir_even_when_another_heirs_receipt_already_exceeds_a_quarter_of_the_whole
    (firstShare secondShare firstKeeps secondKeeps : Nat)
    (shares : firstShare = 40 ∧ secondShare = 40)
    (amounts : firstKeeps = 0 ∧ secondKeeps = 20) :
    (4 * (firstKeeps + secondKeeps) = firstShare + secondShare) ∧ (4 * firstKeeps < firstShare ∧ secondShare ≤ 4 * secondKeeps) := by omega

/-- I-II.95.4, co.. The printed text names just purchases and sales as activities conducive to common life. The apparatus has killings for purchases in a series of witnesses. The following sale remains. Treating the first item as a lawful purchase requires the main reading, and the variant cannot license applying that predicate indiscriminately to every act of another kind. -/
theorem the_reading_about_purchases_and_the_reading_about_killings_share_the_reference_to_sales_but_supply_different_pairs_of_examples
    {W A : Type}
    (printed variant : W)
    (purchase sale killing : A)
    (cites : W → A → Prop)
    (edition : cites printed purchase ∧ cites printed sale)
    (otherText : cites variant killing ∧ cites variant sale)
    (missing : ¬ cites variant purchase) :
    (cites printed sale ∧ cites variant sale) ∧ (cites printed purchase ∧ ¬ cites variant purchase) ∧ printed ≠ variant ∧ purchase ≠ killing := by
  exact ⟨⟨edition.2,otherText.2⟩,⟨edition.1,missing⟩,fun eq => missing (eq ▸ edition.1),fun eq => missing (eq.symm ▸ otherText.1)⟩

/-- I-II.95.4, co.. Cajetan addresses the potential conflict with Aquinas’s defense of unified government. He distinguishes one criterion of constitutional simplicity and excellence from the mixed government considered under the conditions of ordinary human administration. A reversal under two criteria prevents transferring an unrestricted superlative from one to the other. -/
theorem the_constitution_classed_as_best_among_human_mixed_governments_does_not_by_that_comparison_alone_rank_above_every_completely_different_form_of_government
    {G : Type}
    (single mixed : G)
    (superiorInUnity preferableForHumanRule : G → G → Prop)
    (unity : superiorInUnity single mixed)
    (design : preferableForHumanRule mixed single)
    (order : ∀ x y, superiorInUnity x y → ¬ superiorInUnity y x) :
    (preferableForHumanRule mixed single ∧ ¬ superiorInUnity mixed single) ∧ ¬ (∀ a b, preferableForHumanRule a b → superiorInUnity a b) := by
  have n := order _ _ unity
  exact ⟨⟨design,n⟩,fun all => n (all _ _ design)⟩

/-- I-II.95.3, arg. 1. The Leonine apparatus says the codices omit citizens from the end of Isidore’s list. The remaining contrast between private advantage and common usefulness still excludes a rule that benefits a single private interest alone. Specifying the citizen body identifies a constituency in addition. -/
theorem omitting_the_word_citizens_from_the_public_benefit_clause_does_not_turn_a_private_gain_into_the_common_good_of_the_group
    {R : Type}
    (civic privateCase : R)
    (benefitsAllCitizens servesCommon privateAlone : R → Prop)
    (publicCase : benefitsAllCitizens civic)
    (range : ∀ r, benefitsAllCitizens r → servesCommon r)
    (selfInterest : privateAlone privateCase)
    (exclusion : ∀ r, privateAlone r → ¬ servesCommon r) :
    (servesCommon civic ∧ ¬ servesCommon privateCase) ∧ civic ≠ privateCase ∧ ¬ benefitsAllCitizens privateCase := by
  have y := range _ publicCase
  have n := exclusion _ selfInterest
  exact ⟨⟨y,n⟩,fun eq => n (eq ▸ y),fun h => n (range _ h)⟩

/-- I-II.95.4, ad 1. The preceding treatment of natural inclination derived the pursuit of social life from the specifically rational order. The argument about the law of nations adds that just exchange is requisite for human association. This gives a rational derivation while leaving the universal animal sense of natural inapplicable. -/
theorem just_exchange_can_follow_the_precept_of_living_together_without_belonging_to_the_class_of_inclinations_shared_by_all_animals
    {G : Type}
    (life upbringing truth society exchange : G)
    (substantial animal rational recognized pursue : G → Prop)
    (first : substantial life)
    (second : animal upbringing)
    (third : rational truth ∧ rational society)
    (levels : ∀ g, substantial g ∨ animal g ∨ rational g → recognized g)
    (practical : ∀ g, recognized g → pursue g)
    (limit : ¬ animal truth)
    (traffic : pursue society → pursue exchange)
    (humanScope : ¬ animal exchange) :
    (pursue society ∧ pursue exchange ∧ ¬ animal exchange) ∧ ¬ (∀ g, pursue g → animal g) := by
  have h := Aquinas.FirstPracticalPrinciplesAndTheirParticularApplications.the_three_orders_of_inclination_include_life_and_the_education_of_children_while_the_inquiry_about_god_and_the_order_of_life_together_are_properly_rational life upbringing truth society substantial animal rational recognized pursue first second third levels practical limit
  exact ⟨⟨h.1.2.2.2,traffic h.1.2.2.2,humanScope⟩,h.2⟩

/-- I-II.95.4, co.. Aquinas’s second axis concerns special direct responsibility for the common good. Public prayer and governance give two different examples of that responsibility. A private trade can contribute to common life without receiving the same classification on account of that contribution alone. -/
theorem rules_for_those_who_pray_for_the_people_and_those_who_govern_them_can_be_classified_by_public_service_without_classifying_every_trade_as_a_public_office
    {P : Type}
    (priest governor tradesman : P)
    (prays governs speciallyEntrusted contributes : P → Prop)
    (roles : prays priest ∧ governs governor)
    (duty : ∀ p, prays p ∨ governs p → speciallyEntrusted p)
    (publicService : ∀ p, speciallyEntrusted p → contributes p)
    (craft : contributes tradesman ∧ ¬ speciallyEntrusted tradesman) :
    (speciallyEntrusted priest ∧ speciallyEntrusted governor ∧ contributes priest ∧ contributes governor) ∧ ¬ (∀ p, contributes p → speciallyEntrusted p) := by
  have a := duty _ (Or.inl roles.1)
  have b := duty _ (Or.inr roles.2)
  exact ⟨⟨a,b,publicService _ a,publicService _ b⟩,fun all => craft.2 (all _ craft.1)⟩

/-- I-II.95.2, co.. Aquinas distinguishes the force a natural conclusion already possesses from the force a particular specification receives in virtue of enactment alone. Hold the natural facts fixed and compare before and after withdrawal of the civic rule. Both rules can bind in the first situation while only the natural conclusion retains the grounds specified here. -/
theorem removing_the_enactment_leaves_a_natural_conclusions_force_intact_while_removing_the_sole_ground_of_a_particular_civic_specification
    {R T : Type}
    (conclusion detail : R)
    (enacted withdrawn : T)
    (naturalForce : R → Prop)
    (statute binds : T → R → Prop)
    (natural : naturalForce conclusion ∧ ¬ naturalForce detail)
    (adopted : statute enacted conclusion ∧ statute enacted detail)
    (repealed : ¬ statute withdrawn conclusion ∧ ¬ statute withdrawn detail)
    (grounds : ∀ t r, binds t r ↔ naturalForce r ∨ statute t r) :
    (binds enacted conclusion ∧ binds enacted detail) ∧ (binds withdrawn conclusion ∧ ¬ binds withdrawn detail) ∧ conclusion ≠ detail := by
  have n : ¬ binds withdrawn detail := fun h => ((grounds _ _).1 h).elim natural.2 repealed.2
  exact ⟨⟨(grounds _ _).2 (Or.inr adopted.1),(grounds _ _).2 (Or.inr adopted.2)⟩,⟨(grounds _ _).2 (Or.inl natural.1),n⟩,fun eq => natural.2 (eq ▸ natural.1)⟩

end Aquinas.GeneralRulesParticularJudgmentsAndTheSourcesOfCivilLaw
