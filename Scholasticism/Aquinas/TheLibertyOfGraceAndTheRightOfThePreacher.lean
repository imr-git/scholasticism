import Scholasticism.Aquinas.ADelegatedMinistryBusinessForANeighborAndWorkForSupportDisputed
import Scholasticism.Aquinas.MoralGospelPrecepts
import Scholasticism.Aquinas.WhatTheSeedContainsAndHowLoveBearsTheYoke

namespace Aquinas.TheLibertyOfGraceAndTheRightOfThePreacher

/-- I-II.108.1, arg. 1. Luke 17 and Romans 14 characterize the kingdom by its inward presence, righteousness, peace and joy. The objection excludes outward conditions by supposing commands can concern only what constitutes the kingdom. -/
theorem identifying_the_kingdom_with_inward_justice_excludes_outward_obligations_only_if_only_its_constituents_can_be_commanded
    {A : Type}
    (meals : A)
    (outward constitutive commanded : A → Prop)
    (food : outward meals)
    (interior : ∀ a, outward a → ¬ constitutive a)
    (scope : ∀ a, commanded a → constitutive a) :
    ¬ commanded meals := fun h => interior meals food (scope meals h)

/-- I-II.108.1, ad 1. The reply distinguishes an outward choice indifferent to justice and peace from an action incompatible with an interior good. The difference bears on the scope of prohibition. -/
theorem an_external_deed_that_undoes_peace_and_a_choice_of_food_that_does_not_can_have_different_relations_to_the_kingdom
    {A : Type}
    (strife meal : A)
    (destroysPeace opposedToKingdom : A → Prop)
    (injury : destroysPeace strife)
    (innerGood : ∀ a, destroysPeace a → opposedToKingdom a)
    (food : ¬ opposedToKingdom meal) :
    opposedToKingdom strife ∧ strife ≠ meal := by
  have o := innerGood strife injury
  exact ⟨o, fun h => food (h ▸ o)⟩

/-- I-II.108.1, arg. 2. The objection pairs Romans 8 with Second Corinthians 3:17. Its disputed step transfers the freedom of the Spirit to absence of all obligations. -/
theorem freedom_in_second_corinthians_excludes_every_external_duty_only_under_a_definition_of_duty_as_external_compulsion
    {P : Type}
    (believer : P)
    (hasSpirit freeFromCompulsion hasDuty : P → Prop)
    (romans : hasSpirit believer)
    (corinthians : ∀ p, hasSpirit p → freeFromCompulsion p)
    (assumption : ∀ p, hasDuty p → ¬ freeFromCompulsion p) :
    ¬ hasDuty believer := fun h => assumption believer h (corinthians believer romans)

/-- I-II.108.1, ad 2. The Aristotelian criterion of acting from oneself concerns the source of action. An infused habit conformable to nature can provide this, even in a commanded act. The second ground of liberty limits the scope of prescriptions. -/
theorem an_obligatory_act_can_be_freely_done_when_a_fitting_interior_habit_is_its_principle
    {A : Type}
    (action choice : A)
    (required fittingHabit fromWithin freeAct indifferent : A → Prop)
    (law : required action)
    (grace : fittingHabit action)
    (principle : ∀ a, fittingHabit a → fromWithin a)
    (freedom : ∀ a, fromWithin a → freeAct a)
    (contingent : indifferent choice)
    (scope : ∀ a, indifferent a → ¬ required a) :
    (required action ∧ freeAct action) ∧ ¬ required choice ∧ ¬ (∀ a, required a → ¬ freeAct a) := by
  have f := freedom action (principle action grace)
  exact ⟨⟨law,f⟩,scope choice contingent,fun all => all action law f⟩

/-- I-II.108.1, arg. 3. The objector construes the contrast between the two laws as exclusive governance of mind or hand. -/
theorem the_hand_and_heart_contrast_excludes_joint_governance_only_if_the_two_scopes_are_mutually_exclusive
    {L : Type}
    (gospel : L)
    (ordersMind ordersHand : L → Prop)
    (inward : ordersMind gospel)
    (exclusivity : ∀ l, ordersMind l → ¬ ordersHand l) :
    ¬ ordersHand gospel := exclusivity gospel inward

/-- I-II.108.1, ad 3. The reply treats the act as an effect of interior movement. The explicit necessity premise restricts the result to an action depending upon that movement. -/
theorem restraining_an_inordinate_inward_source_can_restrain_the_outward_act_that_depends_on_it
    {P : Type}
    (disciple : P)
    (assentsOutOfOrder doesDeed : P → Prop)
    (restraint : ¬ assentsOutOfOrder disciple)
    (source : ∀ p, doesDeed p → assentsOutOfOrder p) :
    ¬ doesDeed disciple := fun h => restraint (source disciple h)

/-- I-II.108.1, s. c.. John 12 supplies the appellation and Ephesians 5 the corresponding obligation of conduct. Two scriptural functions combine in the conclusion. -/
theorem belief_in_the_light_entails_a_duty_about_deeds_if_those_called_children_of_light_must_walk_accordingly
    {P : Type}
    (believer : P)
    (trustsLight childOfLight owesDeeds rejectsDarkness : P → Prop)
    (john : trustsLight believer)
    (adoption : ∀ p, trustsLight p → childOfLight p)
    (ephesians : ∀ p, childOfLight p → owesDeeds p ∧ rejectsDarkness p) :
    childOfLight believer ∧ owesDeeds believer ∧ rejectsDarkness believer := by
  have c := adoption believer john
  exact ⟨c,ephesians believer c⟩

/-- I-II.108.1, co.. John 1 links the incarnate Word’s fullness to what believers receive. Matthew 10 supplies the opposed public acts of confession and denial. The earlier rule about contingent acts handles a third case. -/
theorem public_confession_and_denial_have_opposed_relations_to_faith_while_a_contingent_external_choice_can_be_left_for_determination
    {A : Type}
    (confession denial custom : A)
    (accords contradicts commanded forbidden fixed necessary discretionary : A → Prop)
    (witness : accords confession ∧ contradicts denial)
    (affirmation : ∀ a, accords a → commanded a)
    (negation : ∀ a, contradicts a → forbidden a)
    (indifferent : ¬ necessary custom)
    (limits : ∀ a, fixed a → necessary a)
    (judgment : ∀ a, ¬ fixed a → discretionary a) :
    (commanded confession ∧ forbidden denial) ∧ discretionary custom := by
  have openChoice := Aquinas.MoralGospelPrecepts.some_outward_determinations_are_left_to_human_judgment fixed necessary discretionary custom indifferent limits judgment
  exact ⟨⟨affirmation confession witness.1,negation denial witness.2⟩,openChoice⟩

/-- I-II.108.2, arg. 1. The objection pairs belief and action from Galatians 5. The novelty of the explicit doctrinal object alone does not determine how many new moral acts are required. -/
theorem new_explicit_teaching_about_the_trinity_demands_new_outward_moral_norms_only_if_every_new_article_requires_a_new_moral_deed
    {D A : Type}
    (trinity : D)
    (newlyExplicit : D → Prop)
    (newMoralRule : A → Prop)
    (corresponds : A → D → Prop)
    (revelation : newlyExplicit trinity)
    (transfer : ∀ d, newlyExplicit d → (∃ a, newMoralRule a ∧ corresponds a d)) :
    ∃ a, newMoralRule a ∧ corresponds a trinity := transfer trinity revelation

/-- I-II.108.2, ad 1. Aquinas distinguishes what exceeds reason and is disclosed by grace from naturally accessible practical principles. His point concerns moral requirements and allows subsequent determinations. -/
theorem an_article_beyond_natural_reason_and_an_act_governed_by_practical_reason_have_distinct_conditions_of_disclosure
    {I : Type}
    (trinity justice : I)
    (exceedsReason naturalRule : I → Prop)
    (mystery : exceedsReason trinity)
    (reason : naturalRule justice)
    (distinction : ∀ i, exceedsReason i → ¬ naturalRule i) :
    ¬ naturalRule trinity ∧ trinity ≠ justice := by
  have n := distinction trinity mystery
  exact ⟨n,fun h => n (h ▸ reason)⟩

/-- I-II.108.2, arg. 2. The objector compares the consecration of a temple or vessels and the celebration of a feast with the sacraments. The comparison assumes that completeness requires the same institutor for each. -/
theorem the_presence_of_sacraments_and_absence_of_a_dominical_rite_for_each_sacred_object_would_be_a_defect_only_under_a_uniform_institution_rule
    {R : Type}
    (altar : R)
    (sacred dominicallyDetermined : R → Prop)
    (completeOrder : Prop)
    (object : sacred altar)
    (missing : ¬ dominicallyDetermined altar)
    (uniformity : completeOrder → (∀ r, sacred r → dominicallyDetermined r)) :
    ¬ completeOrder := fun h => missing (uniformity h altar object)

/-- I-II.108.2, ad 2. The manner of instituting a sacrament is grounded in the source of sacramental grace. A sacred dedication is a different external observance and may be established by the faithful. -/
theorem an_altar_consecration_can_be_sacred_without_conferring_the_grace_that_requires_a_sacraments_institution_by_christ
    {R : Type}
    (baptism altar : R)
    (confers requiresChrist establishedByFaithful : R → Prop)
    (washing : confers baptism)
    (source : ∀ r, confers r → requiresChrist r)
    (dedication : establishedByFaithful altar ∧ ¬ confers altar) :
    requiresChrist baptism ∧ (establishedByFaithful altar ∧ ¬ confers altar) ∧ baptism ≠ altar := ⟨source baptism washing,dedication,fun h => dedication.2 (h ▸ washing)⟩

/-- I-II.108.2, arg. 3. The missions in Matthew 10 and Luke 9 and 10 have named recipients. The objector extends the argument from observances for ministers to a corresponding class for the people. -/
theorem a_rule_for_apostles_on_a_mission_entails_a_corresponding_rule_for_every_hearer_only_under_a_parity_of_offices
    {P : Type}
    (apostle hearer : P)
    (sent hearerOfGospel subjectToObservance : P → Prop)
    (commission : sent apostle ∧ subjectToObservance apostle)
    (audience : hearerOfGospel hearer)
    (parity : ∀ p q, sent p → subjectToObservance p → hearerOfGospel q → subjectToObservance q) :
    subjectToObservance hearer := parity apostle hearer commission.1 commission.2 audience

/-- I-II.108.2, ad 3. Augustine reads the mission instruction as conferring a right. Paul’s refusal of support in First Corinthians 9 supplies the witness. The alternative in the reply reads a temporary rule for the pre-Passion mission. -/
theorem pauls_waiver_of_his_right_to_support_explains_why_the_mission_instruction_need_not_command_every_preacher_to_take_maintenance
    {A : Type}
    (occasion : A)
    (works hasRight waives avoidsBurden takesMaintenance : A → Prop)
    (labor : works occasion)
    (support : hasRight occasion ∧ waives occasion)
    (rationale : ∀ a, hasRight a → waives a → avoidsBurden a)
    (effectOfWaiver : ∀ a, waives a → ¬ takesMaintenance a) :
    (hasRight occasion ∧ avoidsBurden occasion ∧ ¬ takesMaintenance occasion) ∧ ¬ (∀ a, hasRight a → takesMaintenance a) := by
  have ministry := Aquinas.ADelegatedMinistryBusinessForANeighborAndWorkForSupportDisputed.pauls_manual_work_on_one_occasion_may_avoid_a_burden_even_when_support_could_rightfully_be_received works hasRight waives avoidsBurden occasion labor support rationale
  have waiver := effectOfWaiver occasion support.2
  exact ⟨⟨ministry.2.1,ministry.2.2,waiver⟩,fun all => waiver (all occasion ministry.2.1)⟩

/-- I-II.108.2, arg. 4. The objection introduces the judicial class beside the earlier moral and ceremonial requirements. Its premise concerns a determinate further promulgation. -/
theorem the_lack_of_a_new_positive_judicial_code_is_a_defect_only_if_sufficiency_requires_such_a_code
    {L : Type}
    (gospel : L)
    (hasNewCode sufficient : L → Prop)
    (absence : ¬ hasNewCode gospel)
    (requirement : ∀ l, sufficient l → hasNewCode l) :
    ¬ sufficient gospel := fun h => absence (requirement gospel h)

/-- I-II.108.2, ad 4. Aquinas distinguishes a specification of what justice requires in a particular polity from justice as such. Offices with responsibility for subjects supply the determinations. -/
theorem different_positive_determinations_can_preserve_the_same_general_claim_of_justice_and_leave_a_decision_to_the_office_charged_with_it
    {R S : Type}
    (first second : R)
    (commonJustice : S)
    (standard : R → S)
    (assignedToRuler : R → Prop)
    (standards : standard first = commonJustice ∧ standard second = commonJustice)
    (alternatives : first ≠ second)
    (government : assignedToRuler first ∧ assignedToRuler second) :
    (standard first = standard second ∧ assignedToRuler first ∧ assignedToRuler second) ∧ ¬ (∀ x y, standard x = standard y → x = y) := by
  have equality := standards.1.trans standards.2.symm
  exact ⟨⟨equality,government⟩,fun all => alternatives (all first second equality)⟩

/-- I-II.108.2, s. c.. Matthew 7 concerns hearing and doing. The analogy assumes a wise builder has provided all the necessary components of the house, and identifies what counts as necessary in the interpreted domain. -/
theorem the_wise_builders_omission_of_no_essential_element_connects_matthews_rock_to_the_sufficiency_of_practical_teaching
    {R : Type}
    (necessary supplied : R → Prop)
    (builderWise : Prop)
    (matthew : builderWise)
    (craftsmanship : builderWise → (∀ r, necessary r → supplied r)) :
    ¬ (∃ r, necessary r ∧ ¬ supplied r) := fun ⟨r,n,missing⟩ => missing (craftsmanship matthew r n)

/-- I-II.108.2, co.. The article distinguishes two grounds for express prescription. Confirmation is associated with the promised Spirit, and Mark 6 with the apostles’ anointing. The sufficiency inference concerns necessities and does not canonize every later custom. -/
theorem baptism_as_entry_and_a_moral_act_required_by_charity_fall_within_institution_while_a_local_custom_may_lack_that_necessity
    {A : Type}
    (baptism act custom : A)
    (introduces required determined : A → Prop)
    (entry : introduces baptism)
    (useOfGrace : required act)
    (direction : ∀ a, introduces a ∨ required a → determined a)
    (choice : ¬ determined custom) :
    (determined baptism ∧ determined act) ∧ ¬ (introduces custom ∨ required custom) := by
  have two := Aquinas.MoralGospelPrecepts.exterior_commands_are_explained_by_entry_into_and_use_of_grace introduces required determined baptism act entry useOfGrace direction
  exact ⟨two,fun h => choice (direction custom h)⟩

end Aquinas.TheLibertyOfGraceAndTheRightOfThePreacher
