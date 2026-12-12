import Scholasticism.Aquinas.MoralMerit
import Scholasticism.Aquinas.TheComparativeGreatnessAndMiraculousModeOfConversion

namespace Aquinas.TheDivineOrderAdoptionAndTheGroundOfMerit

/-- I-II.114.1, arg. 1. Luke 17:10 describes the commanded work as what the servants owed. The objection generalizes the incompatibility of duty and reward. -/
theorem if_every_performance_of_a_debt_excluded_reward_then_the_servants_obedience_in_luke_would_exclude_merit
    {A : Type}
    (service : A)
    (commanded owed meritorious : A → Prop)
    (parable : commanded service)
    (obligation : ∀ a, commanded a → owed a)
    (exclusion : ∀ a, owed a → ¬ meritorious a) :
    owed service ∧ ¬ meritorious service := ⟨obligation service parable,exclusion service (obligation service parable)⟩

/-- I-II.114.1, ad 1. The reply tests the universal exclusion against the voluntary performance of a just act. -/
theorem a_voluntary_act_of_justice_in_paying_a_debt_can_also_be_meritorious
    {A : Type}
    (repayment : A)
    (owed voluntary justAct meritorious : A → Prop)
    (debt : owed repayment)
    (decision : voluntary repayment)
    (justice : ∀ a, voluntary a → owed a → justAct a)
    (merit : ∀ a, voluntary a → justAct a → meritorious a) :
    (justAct repayment ∧ meritorious repayment) ∧ ¬ (∀ a, owed a → ¬ meritorious a) := by
  have j := justice repayment decision debt
  have w := merit repayment decision j
  exact ⟨⟨j,w⟩,fun all => all repayment debt w⟩

/-- I-II.114.1, arg. 2. Job 35 distinguishes human benefit from an addition to God. The objection makes such an addition a condition of merit. -/
theorem jobs_denial_of_a_benefit_added_to_god_excludes_merit_only_on_a_benefit_to_the_payer_rule
    {A : Type}
    (act : A)
    (benefitsHuman addsToGod merits : A → Prop)
    (job : benefitsHuman act ∧ ¬ addsToGod act)
    (claim : ∀ a, merits a → addsToGod a) :
    benefitsHuman act ∧ ¬ merits act := ⟨job.1,fun h => job.2 (claim act h)⟩

/-- I-II.114.1, ad 2. Aquinas distinguishes glorifying God by manifestation from increasing a perfection in God. He attributes the benefit of worship to the worshipper. -/
theorem the_manifestation_of_divine_goodness_can_be_the_end_of_worship_without_an_increment_in_god
    {A : Type}
    (worship : A)
    (manifests benefitsPerson addsToGod orderedToGlory : A → Prop)
    (act : manifests worship ∧ benefitsPerson worship ∧ ¬ addsToGod worship)
    (purpose : ∀ a, manifests a → orderedToGlory a) :
    (orderedToGlory worship ∧ benefitsPerson worship) ∧ ¬ (∀ a, orderedToGlory a → addsToGod a) := by
  have g := purpose worship act.1
  exact ⟨⟨g,act.2.1⟩,fun all => act.2.2 (all worship g)⟩

/-- I-II.114.1, arg. 3. Romans 11:35 denies an antecedent contribution calling for repayment. The objection assumes that every merit would make the giver a debtor in this sense. -/
theorem pauls_question_about_a_prior_giver_excludes_a_merit_that_would_make_god_absolutely_indebted_to_a_creature
    {P : Type}
    (disciple : P)
    (firstGiver strictCreditor merits : P → Prop)
    (paul : ¬ firstGiver disciple)
    (debt : ∀ p, strictCreditor p → firstGiver p)
    (proposed : ∀ p, merits p → strictCreditor p) :
    ¬ merits disciple := fun h => paul (debt disciple (proposed disciple h))

/-- I-II.114.1, ad 3. The divine ordinance accounts for a debt to the giver’s own order. The worker did not make a prior contribution to God. -/
theorem fidelity_to_a_freely_established_order_and_absolute_indebtedness_to_the_worker_have_different_grounds
    {W : Type}
    (reward : W)
    (promised dueByOrder priorContribution debtToCreature : W → Prop)
    (ordinance : promised reward)
    (fidelity : ∀ w, promised w → dueByOrder w)
    (gift : ¬ priorContribution reward)
    (personalDebt : ∀ w, debtToCreature w → priorContribution w) :
    (dueByOrder reward ∧ ¬ debtToCreature reward) ∧ ¬ (∀ w, dueByOrder w → debtToCreature w) := by
  have due := fidelity reward ordinance
  have n : ¬ debtToCreature reward := fun h => gift (personalDebt reward h)
  exact ⟨⟨due,n⟩,fun all => n (all reward due)⟩

/-- I-II.114.1, s. c.. Jeremiah 31:16 addresses Rachel mourning her children and announces their return. The counterauthority applies its vocabulary of a recompense for work. -/
theorem the_promise_to_rachels_labor_supplies_a_scriptural_case_of_reward_for_an_act
    {A R : Type}
    (labor : A)
    (returnGift : R)
    (rewarded merited : A → R → Prop)
    (jeremiah : rewarded labor returnGift)
    (sense : ∀ a r, rewarded a r → merited a r) :
    ∃ a r, merited a r := ⟨labor,returnGift,sense labor returnGift jeremiah⟩

/-- I-II.114.1, co.. Aquinas compares the order of natural activity with the free self-direction of rational agents. The order assigning an end is common; the voluntary character adds a distinct basis of merit. -/
theorem a_rational_work_can_have_a_reward_under_divine_ordination_while_an_assigned_natural_end_alone_is_insufficient_for_merit
    {A R : Type}
    (voluntaryAct naturalProcess : A)
    (reward : R)
    (freeWork : A → Prop)
    (assigned merit : A → R → Prop)
    (agency : freeWork voluntaryAct)
    (divineOrder : assigned voluntaryAct reward)
    (justice : ∀ x y, freeWork x → assigned x y → merit x y)
    (naturalEnds : assigned naturalProcess reward ∧ ¬ freeWork naturalProcess)
    (needsFreedom : ∀ x y, merit x y → freeWork x) :
    merit voluntaryAct reward ∧ ¬ (∀ x y, assigned x y → merit x y) := ⟨Aquinas.MoralMerit.merit_before_god_presupposes_divine_ordination freeWork assigned merit voluntaryAct reward agency divineOrder justice,fun all => naturalEnds.2 (needsFreedom naturalProcess reward (all naturalProcess reward naturalEnds.1))⟩

/-- I-II.114.2, arg. 1. The objection transfers the natural desire of beatitude to the natural power to merit its supernatural realization. -/
theorem an_innate_desire_for_happiness_would_establish_natural_sufficiency_only_if_desiring_an_end_supplied_the_power_to_merit_it
    {P : Type}
    (person : P)
    (desires ordained meritsUnaided : P → Prop)
    (inclination : desires person)
    (orientation : ∀ p, desires p → ordained p)
    (transfer : ∀ p, ordained p → meritsUnaided p) :
    meritsUnaided person := transfer person (orientation person inclination)

/-- I-II.114.2, ad 1. Aquinas specifies the way in which human nature is ordained to this end. The governing distinction is between a calling and the source of the power that fulfills it. -/
theorem ordination_to_eternal_life_through_help_need_not_give_the_unaided_power_to_merit_it
    {P : Type}
    (disciple : P)
    (ordained needsHelp sufficientAlone : P → Prop)
    (orderOfEnd : ordained disciple)
    (route : ∀ p, ordained p → needsHelp p)
    (independent : ∀ p, sufficientAlone p → ¬ needsHelp p) :
    (ordained disciple ∧ needsHelp disciple) ∧ ¬ sufficientAlone disciple := ⟨⟨orderOfEnd,route disciple orderOfEnd⟩,fun h => independent disciple h (route disciple orderOfEnd)⟩

/-- I-II.114.2, arg. 2. It argues that one who received less owed less and thus deserved more for an equal work. -/
theorem the_objection_from_smaller_prior_benefits_needs_a_comparison_of_the_same_work_on_both_sides
    {P : Type}
    (natural graced : P)
    (fewer owesLess greaterMerit sameWork : P → P → Prop)
    (gifts : fewer natural graced)
    (debt : ∀ x y, fewer x y → owesLess x y)
    (equalAct : sameWork natural graced)
    (comparison : ∀ x y, owesLess x y → sameWork x y → greaterMerit x y) :
    greaterMerit natural graced := comparison natural graced (debt natural graced gifts) equalAct

/-- I-II.114.2, ad 2. The answer denies the presupposed equality of acts, because the more perfect principle produces a more perfect act in the relevant respect. -/
theorem a_difference_in_the_perfection_of_the_principle_can_defeat_the_equal_work_premise
    {P A : Type}
    (natural graced : P)
    (work : P → A)
    (greaterPrinciple : P → P → Prop)
    (greaterAct : A → A → Prop)
    (grace : greaterPrinciple graced natural)
    (effect : ∀ x y, greaterPrinciple x y → greaterAct (work x) (work y))
    (strict : ∀ a, ¬ greaterAct a a) :
    greaterAct (work graced) (work natural) ∧ work graced ≠ work natural := by
  have g := effect graced natural grace
  exact ⟨g,fun eq => strict (work natural) (eq ▸ g)⟩

/-- I-II.114.2, arg. 3. Prior friendship is not required in the human case imagined. The objection transfers this feature to divine reward. -/
theorem greater_divine_liberality_yields_the_analogy_only_if_the_human_example_and_the_divine_gift_have_the_same_presuppositions
    {R : Type}
    (human divine : R)
    (rewardsBeforeFavor moreLiberal : R → Prop)
    (humanCase : rewardsBeforeFavor human)
    (divineGift : moreLiberal divine)
    (transfer : ∀ x y, rewardsBeforeFavor x → moreLiberal y → rewardsBeforeFavor y) :
    rewardsBeforeFavor divine := transfer human divine humanCase divineGift

/-- I-II.114.2, ad 3. A human patron and the divine giver differ in the origin of the worker’s power. A prior offense requiring reconciliation is a second and analogous consideration. -/
theorem receiving_the_power_to_act_from_god_leaves_room_for_a_human_beneficiary_who_did_not_give_that_power
    {P : Type}
    (patron giver : P)
    (suppliedPower canRewardWithoutPriorGift offended requiresReconciliation : P → Prop)
    (sources : suppliedPower giver ∧ ¬ suppliedPower patron)
    (humanCase : canRewardWithoutPriorGift patron)
    (dependence : ∀ p, suppliedPower p → ¬ canRewardWithoutPriorGift p)
    (rupture : offended patron)
    (repair : ∀ p, offended p → requiresReconciliation p) :
    (canRewardWithoutPriorGift patron ∧ ¬ canRewardWithoutPriorGift giver) ∧ requiresReconciliation patron ∧ patron ≠ giver := ⟨⟨humanCase,dependence giver sources.1⟩,repair patron rupture,fun eq => sources.2 (eq.symm ▸ sources.1)⟩

/-- I-II.114.2, s. c.. Romans 6:23 contrasts the wages of sin with the gift of eternal life. Aquinas takes this as excluding an unaided natural claim. -/
theorem the_rendition_of_eternal_life_as_gods_gift_in_romans_situates_it_on_the_grace_side_of_pauls_comparison
    {G : Type}
    (eternalLife : G)
    (freelyBestowed naturalDue : G → Prop)
    (paul : freelyBestowed eternalLife)
    (interpretation : ∀ g, freelyBestowed g → ¬ naturalDue g) :
    freelyBestowed eternalLife ∧ ¬ naturalDue eternalLife := ⟨paul,interpretation eternalLife paul⟩

/-- I-II.114.2, co.. The disproportion to eternal life applies to both states. The sinner also stands in need of reconciliation for a prior offense. -/
theorem unassisted_works_in_integral_and_fallen_nature_share_one_limit_while_unremitted_offense_adds_a_second
    {A : Type}
    (unfallen fallen : A)
    (natural proportioned merits reconciled offense : A → Prop)
    (cases : natural unfallen ∧ natural fallen)
    (disproportion : ∀ a, natural a → ¬ proportioned a)
    (merit : ∀ a, merits a → proportioned a)
    (fault : offense fallen)
    (rupture : ∀ a, offense a → ¬ reconciled a) :
    (¬ merits unfallen ∧ ¬ merits fallen) ∧ ¬ reconciled fallen := ⟨⟨Aquinas.MoralMerit.a_merely_natural_act_cannot_merit_eternal_life natural proportioned merits unfallen cases.1 disproportion merit,Aquinas.MoralMerit.a_merely_natural_act_cannot_merit_eternal_life natural proportioned merits fallen cases.2 disproportion merit⟩,rupture fallen fault⟩

/-- I-II.114.3, arg. 1. The objection reads Romans 8:18 quantitatively and takes saintly suffering as an upper bound on human acts. -/
theorem if_the_greatest_sufferings_fall_short_no_lesser_human_work_can_equal_glory_on_the_same_measure
    {A : Type}
    (suffering : A)
    (equalsGlory : A → Prop)
    (atMost : A → A → Prop)
    (paul : ¬ equalsGlory suffering)
    (upper : ∀ a, atMost a suffering)
    (comparison : ∀ x y, atMost x y → equalsGlory x → equalsGlory y) :
    ∀ a, ¬ equalsGlory a := fun a h => paul (comparison a suffering (upper a) h)

/-- I-II.114.3, ad 1. Aquinas restricts Romans 8:18 to the substance of sufferings. It does not answer the question about their value under divine motion. -/
theorem pauls_comparison_can_be_true_of_sufferings_in_themselves_while_their_source_in_the_spirit_has_another_measure
    {A : Type}
    (suffering : A)
    (equalInItself fromSpirit sufficientBySpirit : A → Prop)
    (paul : ¬ equalInItself suffering)
    (grace : fromSpirit suffering)
    (source : ∀ a, fromSpirit a → sufficientBySpirit a) :
    (¬ equalInItself suffering ∧ sufficientBySpirit suffering) ∧ ¬ (∀ a, sufficientBySpirit a → equalInItself a) := by
  have s := source suffering grace
  exact ⟨⟨paul,s⟩,fun all => paul (all suffering s)⟩

/-- I-II.114.3, arg. 2. The gloss on Romans 6:23 stresses mercy as the reason for eternal life. The objection takes an exclusive reading of that explanation. -/
theorem a_reading_that_makes_mercy_and_merit_exclusive_would_exclude_condign_reward_from_pauls_language_of_grace
    {G : Type}
    (life : G)
    (byMercy condignReward : G → Prop)
    (gloss : byMercy life)
    (exclusive : ∀ g, byMercy g → ¬ condignReward g) :
    ¬ condignReward life := exclusive life gloss

/-- I-II.114.3, ad 2. The reply qualifies the gloss by distinguishing order of causes. Lombard’s commentary on this same verse also adds the premise that God gives the merits he crowns. -/
theorem divine_mercy_as_first_cause_and_wrought_merit_as_subsequent_cause_can_both_bear_on_eternal_life
    {C : Type}
    (mercy merit : C)
    (causeOfLife : C → Prop)
    (before : C → C → Prop)
    (first : causeOfLife mercy)
    (later : causeOfLife merit)
    (orderOfCauses : before mercy merit)
    (strict : ∀ c, ¬ before c c) :
    (causeOfLife mercy ∧ causeOfLife merit) ∧ mercy ≠ merit := ⟨⟨first,later⟩,fun eq => strict merit (eq ▸ orderOfCauses)⟩

/-- I-II.114.3, arg. 3. This objection measures glory against the quantity of the present act and present charity. -/
theorem strict_equality_in_present_size_would_exclude_every_current_act_from_condignity
    {A : Type}
    (equalsGlory condign : A → Prop)
    (excess : ∀ a, ¬ equalsGlory a)
    (standard : ∀ a, condign a → equalsGlory a) :
    ∀ a, ¬ condign a := fun a h => excess a (standard a h)

/-- I-II.114.3, ad 3. Aquinas distinguishes equality in act from equality of causal power. The indwelling Spirit as pledge supports its application to glory. -/
theorem a_seed_can_lack_the_actual_size_of_the_tree_while_having_the_power_to_grow_to_that_size
    {G : Type}
    (seed grace : G)
    (equalInAct sufficientInPower : G → Prop)
    (seedCase : ¬ equalInAct seed ∧ sufficientInPower seed)
    (pledge : sufficientInPower grace ∧ ¬ equalInAct grace) :
    (sufficientInPower grace ∧ ¬ equalInAct grace) ∧ ¬ (∀ g, sufficientInPower g → equalInAct g) := ⟨pledge,fun all => seedCase.1 (all seed seedCase.2)⟩

/-- I-II.114.3, s. c.. Second Timothy 4:8 identifies the promiser as a just judge. The argument construes the crown as eternal life. -/
theorem the_just_judges_crown_in_second_timothy_supplies_a_case_of_reward_under_justice
    {R : Type}
    (crown : R)
    (awardedByJustJudge dueByJustice : R → Prop)
    (paul : awardedByJustJudge crown)
    (interpretation : ∀ r, awardedByJustJudge r → dueByJustice r) :
    ∃ r, awardedByJustJudge r ∧ dueByJustice r := ⟨crown,paul,interpretation crown paul⟩

/-- I-II.114.3, co.. Romans 8 connects adoption and inheritance. John 4:14 grounds the other line in the Spirit moving to eternal life. Congruity under free agency alone has a different measure. -/
theorem the_dignity_of_adoption_and_the_power_of_the_moving_spirit_give_two_grounds_for_the_gift_of_glory
    {P : Type}
    (believer : P)
    (graced adopted heir movedBySpirit orderedToLife : P → Prop)
    (gift : graced believer)
    (participation : ∀ p, graced p → adopted p)
    (inheritance : ∀ p, adopted p → heir p)
    (indwelling : movedBySpirit believer)
    (livingWater : ∀ p, movedBySpirit p → orderedToLife p) :
    (adopted believer ∧ heir believer) ∧ orderedToLife believer := ⟨⟨participation believer gift,Aquinas.MoralMerit.adoption_supplies_a_title_to_the_inheritance graced adopted heir believer gift participation inheritance⟩,livingWater believer indwelling⟩

end Aquinas.TheDivineOrderAdoptionAndTheGroundOfMerit
