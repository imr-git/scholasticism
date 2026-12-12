import Scholasticism.Aquinas.TheWitnessOfTheInnocentsAndTheVirtuesOfTestimonyDisputed
import Scholasticism.Aquinas.TheDivineOrderAdoptionAndTheGroundOfMerit

namespace Aquinas.CharityFirstGraceAndIntercessionForAnother

/-- I-II.114.4, arg. 1. Matthew 20:8 connects wage to work. Every virtue is operative, but the comparison of their priority needs a further premise. -/
theorem each_virtues_production_of_an_act_would_give_all_virtues_equal_priority_only_if_productivity_set_their_whole_order
    {V : Type}
    (love courage : V)
    (productive : V → Prop)
    (equalInMerit : V → V → Prop)
    (acts : productive love ∧ productive courage)
    (equalBasis : ∀ x y, productive x → productive y → equalInMerit x y) :
    equalInMerit love courage := equalBasis love courage acts.1 acts.2

/-- I-II.114.4, ad 1. Aquinas applies the relation between an end and the means to commanding and elicited acts. -/
theorem a_virtue_that_acts_about_a_means_can_receive_its_direction_from_the_virtue_of_the_end
    {V A : Type}
    (love courage : V)
    (deed : A)
    (commands : V → V → Prop)
    (elicits orders : V → A → Prop)
    (endOverMeans : commands love courage)
    (act : elicits courage deed)
    (direction : ∀ x y a, commands x y → elicits y a → orders x a) :
    elicits courage deed ∧ orders love deed := ⟨act,direction love courage deed endOverMeans act⟩

/-- I-II.114.4, arg. 2. First Corinthians 3:8 speaks of labor. The objection reads love’s easing of toil as a uniform diminution of merit. -/
theorem the_ease_that_comes_from_love_would_reduce_reward_if_every_kind_of_difficulty_were_its_measure
    {A : Type}
    (deed : A)
    (madeEasier lessLabor lessMerit : A → Prop)
    (love : madeEasier deed)
    (burden : ∀ a, madeEasier a → lessLabor a)
    (measure : ∀ a, lessLabor a → lessMerit a) :
    lessMerit deed := measure deed (burden deed love)

/-- I-II.114.4, ad 2. Magnitude of the task and reluctance in the worker explain different senses of difficulty. Gregory’s remark about love doing great things bears on the magnitude of the undertaking. -/
theorem love_can_remove_reluctant_toil_while_enabling_a_greater_undertaking
    {A : Type}
    (deed : A)
    (doneInLove greatAct reluctantToil : A → Prop)
    (willing : doneInLove deed)
    (undertaking : greatAct deed)
    (prompt : ∀ a, doneInLove a → ¬ reluctantToil a) :
    (greatAct deed ∧ ¬ reluctantToil deed) ∧ ¬ (∀ a, greatAct a → reluctantToil a) := by
  have n := prompt deed willing
  exact ⟨⟨undertaking,n⟩,fun all => n (all deed undertaking)⟩

/-- I-II.114.4, arg. 3. The objection cites faithful and courageous endurance to death as exemplary meritorious action. -/
theorem the_action_of_the_martyr_would_make_fortitude_the_principal_source_if_eliciting_the_act_were_the_sole_criterion
    {V A : Type}
    (courage : V)
    (witness : A)
    (exemplary : A → Prop)
    (elicits : V → A → Prop)
    (principal : V → Prop)
    (martyr : exemplary witness ∧ elicits courage witness)
    (criterion : ∀ v a, exemplary a → elicits v a → principal v) :
    principal courage := criterion courage witness martyr.1 martyr.2

/-- I-II.114.4, ad 3. Galatians 5:6 qualifies faith by working through love; 1 Corinthians 13:3 tests even bodily surrender. The separate treatment of martyrdom supplies the elicited and commanded orders of one act. -/
theorem the_martyrs_act_can_be_elicited_by_fortitude_while_charity_orders_it_to_a_reward
    {A : Type}
    (witness : A)
    (courageous loved directed meritorious : A → Prop)
    (strength : courageous witness)
    (charity : loved witness)
    (endOfLove : ∀ a, loved a → directed a)
    (orderOfMerit : ∀ a, loved a → directed a → meritorious a) :
    (courageous witness ∧ meritorious witness) ∧ directed witness := ⟨Aquinas.TheWitnessOfTheInnocentsAndTheVirtuesOfTestimonyDisputed.an_act_elicited_by_fortitude_can_receive_its_meritorious_order_from_charity courageous loved directed meritorious witness strength charity endOfLove orderOfMerit,endOfLove witness charity⟩

/-- I-II.114.4, s. c.. John 14:21 promises manifestation to the one who loves; John 17:3 identifies eternal life with knowledge of God. -/
theorem joining_the_two_johannine_sayings_connects_love_divine_manifestation_and_eternal_life
    {P : Type}
    (disciple : P)
    (loves receivesManifestation knowsGod orderedToLife : P → Prop)
    (love : loves disciple)
    (promise : ∀ p, loves p → receivesManifestation p)
    (disclosure : ∀ p, receivesManifestation p → knowsGod p)
    (life : ∀ p, knowsGod p → orderedToLife p) :
    receivesManifestation disciple ∧ orderedToLife disciple := by
  have m := promise disciple love
  exact ⟨m,life disciple (disclosure disciple m)⟩

/-- I-II.114.4, co.. The act’s direction to divine fruition and its voluntary character are distinct grounds. Charity bears on both. -/
theorem charity_orders_other_virtues_to_the_end_of_merit_and_intensifies_the_voluntary_character_required_for_merit
    {A : Type}
    (deed : A)
    (commanded directed meritorious ready : A → Prop)
    (love : commanded deed)
    (endOfLove : ∀ a, commanded a → directed a)
    (merit : ∀ a, commanded a → directed a → meritorious a)
    (voluntariness : ∀ a, commanded a → ready a) :
    (directed deed ∧ meritorious deed) ∧ ready deed := ⟨⟨endOfLove deed love,Aquinas.MoralMerit.charity_orders_acts_of_other_virtues_to_the_merited_end commanded directed meritorious deed love endOfLove merit⟩,voluntariness deed love⟩

/-- I-II.114.5, arg. 1. The objection quotes a claim attributed to Augustine. Aquinas subsequently distinguishes believing when justified from previously earning the cause of belief. -/
theorem identifying_the_justifying_gift_with_first_grace_gives_the_objection_only_if_faith_merits_that_gift
    {G : Type}
    (justification firstGrace : G)
    (earnedByFaith : G → Prop)
    (attributed : earnedByFaith justification)
    (identity : justification = firstGrace) :
    earnedByFaith firstGrace := identity ▸ attributed

/-- I-II.114.5, ad 1. Aquinas reads Augustine’s reconsideration of his earlier account. The beginning of faith is given and the movement of faith can be present in justification without causing first grace as wages. -/
theorem the_beginning_of_faith_received_from_god_cannot_earn_its_own_prior_principle
    {E : Type}
    (gift assent : E)
    (before earns : E → E → Prop)
    (initiation : before gift assent)
    (orderOfReward : ∀ a r, earns a r → before a r)
    (asymmetric : ∀ x y, before x y → ¬ before y x) :
    before gift assent ∧ ¬ earns assent gift := ⟨initiation,fun h => asymmetric gift assent initiation (orderOfReward assent gift h)⟩

/-- I-II.114.5, arg. 2. The argument assumes that divine giving to the worthy refers to an antecedent desert. -/
theorem requiring_a_recipient_to_be_worthy_beforehand_would_supply_the_objections_claim_of_condign_merit
    {P : Type}
    (recipient : P)
    (receives worthyBefore earned : P → Prop)
    (gift : receives recipient)
    (priority : ∀ p, receives p → worthyBefore p)
    (meaning : ∀ p, worthyBefore p → earned p) :
    earned recipient := meaning recipient (priority recipient gift)

/-- I-II.114.5, ad 2. The reply locates worthiness as an effect of the gift. A claim about those made worthy cannot be converted into a claim of prior worthiness. -/
theorem grace_can_make_the_recipient_worthy_whose_worthiness_did_not_precede_the_gift
    {P : Type}
    (recipient : P)
    (receives worthyAfter worthyBefore : P → Prop)
    (gift : receives recipient)
    (effect : ∀ p, receives p → worthyAfter p)
    (unworthy : ¬ worthyBefore recipient) :
    worthyAfter recipient ∧ ¬ (∀ p, receives p → worthyBefore p) := ⟨effect recipient gift,fun all => unworthy (all recipient gift)⟩

/-- I-II.114.5, arg. 3. A servant already possessing a horse serves the donor with it. The objection transfers that human transaction to first grace. -/
theorem the_horse_example_would_apply_if_a_later_use_could_earn_even_the_gift_that_makes_every_meritorious_use_possible
    {G : Type}
    (horse grace : G)
    (acceptedThenUsed retrospectivelyEarned : G → Prop)
    (gifts : acceptedThenUsed horse ∧ acceptedThenUsed grace)
    (analogy : ∀ x y, acceptedThenUsed x → acceptedThenUsed y → retrospectivelyEarned x → retrospectivelyEarned y)
    (service : retrospectivelyEarned horse) :
    retrospectivelyEarned grace := analogy horse grace gifts.1 gifts.2 service

/-- I-II.114.5, ad 3. Aquinas places a universal dependence on first grace. A human gift lacks that universal role. -/
theorem service_with_a_received_horse_does_not_make_the_horse_the_principle_of_every_good_act_of_its_rider
    {A G : Type}
    (horse grace : G)
    (otherGood : A)
    (good : A → Prop)
    (depends : A → G → Prop)
    (work : good otherGood)
    (limited : ¬ depends otherGood horse)
    (principle : ∀ a, good a → depends a grace) :
    (depends otherGood grace ∧ ¬ depends otherGood horse) ∧ horse ≠ grace := ⟨⟨principle otherGood work,limited⟩,fun eq => limited (eq.symm ▸ principle otherGood work)⟩

/-- I-II.114.5, s. c.. Romans 4:4 contrasts what is reckoned by debt and what is bestowed as grace. -/
theorem pauls_difference_between_crediting_as_a_gift_and_crediting_as_wages_excludes_first_grace_as_earned_wages
    {G : Type}
    (firstGift : G)
    (freeGift dueAsWages merited : G → Prop)
    (freely : freeGift firstGift)
    (distinction : ∀ g, freeGift g → ¬ dueAsWages g)
    (reward : ∀ g, merited g → dueAsWages g) :
    ¬ merited firstGift := fun h => distinction firstGift freely (reward firstGift h)

/-- I-II.114.5, co.. Before grace an act lacks proportion, with an additional impediment under sin. After grace, the gift that makes meritorious action possible cannot be that same action’s earned terminus. -/
theorem a_later_reward_can_presuppose_a_grace_but_that_grace_cannot_be_its_own_first_earned_gift
    {G : Type}
    (firstGift later : G)
    (first merited hasEarlierGrace : G → Prop)
    (beginning : first firstGift)
    (orderOfFirst : ∀ g, first g → ¬ hasEarlierGrace g)
    (principle : ∀ g, merited g → hasEarlierGrace g)
    (laterReward : merited later) :
    (¬ merited firstGift ∧ hasEarlierGrace later) ∧ firstGift ≠ later := by
  have n := Aquinas.MoralMerit.first_grace_cannot_be_the_reward_of_an_earlier_graced_work first merited hasEarlierGrace firstGift beginning orderOfFirst principle
  exact ⟨⟨n,principle later laterReward⟩,fun eq => n (eq.symm ▸ laterReward)⟩

/-- I-II.114.6, arg. 1. The gloss on Matthew 9:2 describes exterior and interior healing. Efficacy on behalf of someone else does not specify the kind of claim involved. -/
theorem the_friends_faith_in_the_paralytics_healing_requires_a_further_step_to_establish_strict_merit_for_another
    {P : Type}
    (friend patient : P)
    (aids strictClaim : P → P → Prop)
    (forgiven : P → Prop)
    (gospel : aids friend patient ∧ forgiven patient)
    (transfer : ∀ p q, aids p q → forgiven q → strictClaim p q) :
    strictClaim friend patient := transfer friend patient gospel.1 gospel.2

/-- I-II.114.6, ad 1. The reply classifies the benefit named in the gloss under congruity. -/
theorem the_efficacy_of_anothers_faith_can_be_explained_by_congruity_while_condign_entitlement_requires_a_further_title
    {P : Type}
    (friend patient : P)
    (helps fitting strictClaim hasTitle : P → P → Prop)
    (healing : helps friend patient)
    (fittingness : ∀ p q, helps p q → fitting p q)
    (limited : ¬ hasTitle friend patient)
    (strictness : ∀ p q, strictClaim p q → hasTitle p q) :
    fitting friend patient ∧ ¬ strictClaim friend patient := ⟨fittingness friend patient healing,fun h => limited (strictness friend patient h)⟩

/-- I-II.114.6, arg. 2. James 5:16 joins mutual prayer and healing. The objection bridges an answered petition and merit for the grace necessary to salvation. -/
theorem the_effective_prayer_for_anothers_salvation_in_james_would_yield_strict_merit_under_a_transfer_from_petition_to_title
    {P : Type}
    (intercessor neighbor : P)
    (prays savingAid strictMerit : P → P → Prop)
    (james : prays intercessor neighbor)
    (answer : ∀ p q, prays p q → savingAid p q)
    (transfer : ∀ p q, savingAid p q → strictMerit p q) :
    strictMerit intercessor neighbor := transfer intercessor neighbor (answer intercessor neighbor james)

/-- I-II.114.6, ad 2. Daniel 9:18 appeals to mercy in presenting the petition. Aquinas distinguishes the principles of impetration and condign merit. -/
theorem daniels_appeal_to_mercy_gives_a_case_of_a_petition_granted_without_an_entitlement_under_justice
    {G : Type}
    (requested : G)
    (grantedInMercy entitledInJustice obtained : G → Prop)
    (gift : grantedInMercy requested ∧ ¬ entitledInJustice requested)
    (mercy : ∀ g, grantedInMercy g → obtained g) :
    obtained requested ∧ ¬ (∀ g, obtained g → entitledInJustice g) := by
  have g := mercy requested gift.1
  exact ⟨g,fun all => gift.2 (all requested g)⟩

/-- I-II.114.6, arg. 3. The objection infers from Luke 16:9 and the need for grace that the friends have merited that grace for the giver of alms. -/
theorem the_friends_in_lukes_parable_would_transfer_first_grace_if_every_reception_into_the_dwellings_were_a_strict_claim_for_another
    {P : Type}
    (poor donor : P)
    (welcomes meritsGrace : P → P → Prop)
    (needsGrace : P → Prop)
    (parable : welcomes poor donor)
    (condition : ∀ p q, welcomes p q → needsGrace q)
    (transfer : ∀ p q, welcomes p q → needsGrace q → meritsGrace p q) :
    meritsGrace poor donor := transfer poor donor parable (condition poor donor parable)

/-- I-II.114.6, ad 3. Aquinas allows an intercessory, an additional congruous and a material interpretation of being received by the poor. -/
theorem prayer_the_fittingness_of_other_works_and_the_donors_own_mercy_supply_three_readings_of_the_poor_receiving_the_giver
    {P : Type}
    (donor : P)
    (prayer otherWorks ownAlms obtainedByMercy congruity ownMerit : P → Prop)
    (possibilities : prayer donor ∨ otherWorks donor ∨ ownAlms donor)
    (petition : ∀ p, prayer p → obtainedByMercy p)
    (fitting : ∀ p, otherWorks p → congruity p)
    (personal : ∀ p, ownAlms p → ownMerit p) :
    obtainedByMercy donor ∨ congruity donor ∨ ownMerit donor := possibilities.elim (fun h => Or.inl (petition donor h)) (fun h => Or.inr (h.elim (fun a => Or.inl (fitting donor a)) (fun a => Or.inr (personal donor a))))

/-- I-II.114.6, s. c.. Jeremiah 15:1 supposes even these intercessors standing before God and denies the favored outcome for the people. The argument tests a universal guarantee within that supposition. -/
theorem jeremiahs_counterfactual_about_moses_and_samuel_qualifies_an_unrestricted_guarantee_for_creaturely_intercession
    {P : Type}
    (moses samuel : P)
    (stands granted : P → Prop)
    (suppose : stands moses ∧ stands samuel)
    (refusal : ¬ granted moses ∧ ¬ granted samuel) :
    (stands moses ∧ ¬ granted moses) ∧ ¬ (∀ p, stands p → granted p) := ⟨⟨suppose.1,refusal.1⟩,fun all => refusal.2 (all samuel suppose.2)⟩

/-- I-II.114.6, co.. Aquinas singles out Christ’s mission as head, invoking Hebrews 2:10. An ordinary friend may obtain a benefit for another under congruity while lacking the same title. -/
theorem the_heads_mission_to_lead_many_to_glory_exceeds_the_ordinary_scope_of_personal_merit_and_leaves_room_for_intercession
    {P : Type}
    (friend christ : P)
    (prayer fitting entitled headTitle leadsOthers : P → Prop)
    (intercession : prayer friend)
    (friendship : ∀ p, prayer p → fitting p)
    (ordinary : ¬ headTitle friend)
    (entitlement : ∀ p, entitled p → headTitle p)
    (christology : leadsOthers christ)
    (mission : ∀ p, leadsOthers p → entitled p) :
    (fitting friend ∧ ¬ entitled friend) ∧ entitled christ ∧ friend ≠ christ := by
  have f := Aquinas.MoralMerit.a_friends_intercession_gives_congruity_without_an_enforceable_claim prayer fitting entitled headTitle friend intercession friendship ordinary entitlement
  have c := mission christ christology
  exact ⟨f,c,fun eq => f.2 (eq.symm ▸ c)⟩

end Aquinas.CharityFirstGraceAndIntercessionForAnother
