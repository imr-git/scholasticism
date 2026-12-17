import Scholasticism.Aquinas.CharityFirstGraceAndIntercessionForAnother

namespace Aquinas.TheInterruptedMovementGrowthAndPerseverance

/-- I-II.114.7, arg. 1. Psalm 70:9 asks not to be forsaken as strength fails. The objection reads the righteousness of asking as a title to what is sought. -/
theorem a_just_request_for_restoration_would_supply_previous_merit_for_it_only_if_all_just_petitions_were_claims
    {R : Type}
    (restoration : R)
    (rightlyAsked deserved : R → Prop)
    (prayer : rightlyAsked restoration)
    (generalization : ∀ r, rightlyAsked r → deserved r) :
    deserved restoration := generalization restoration prayer

/-- I-II.114.7, ad 1. A desire directed to righteousness is called right according to its end. That description need not assign a prior title in justice. -/
theorem a_prayer_can_be_right_in_its_end_and_rely_on_mercy_for_what_it_asks
    {R : Type}
    (restoration : R)
    (seeksJustice rightRequest fromMercy previouslyDue : R → Prop)
    (purpose : seeksJustice restoration)
    (endOfPrayer : ∀ r, seeksJustice r → rightRequest r)
    (source : fromMercy restoration ∧ ¬ previouslyDue restoration) :
    (rightRequest restoration ∧ fromMercy restoration) ∧ ¬ (∀ r, rightRequest r → previouslyDue r) := by
  have p := endOfPrayer restoration purpose
  exact ⟨⟨p,source.1⟩,fun all => source.2 (all restoration p)⟩

/-- I-II.114.7, arg. 2. The objection considers another’s benefit and assumes work benefits the worker at least as much. -/
theorem transfer_from_successful_intercession_for_another_to_self_restoration_requires_a_common_status_of_the_intercessor
    {P : Type}
    (worker other : P)
    (fittingFor : P → P → Prop)
    (intercession : fittingFor worker other)
    (transfer : ∀ p q, fittingFor p q → fittingFor p p) :
    fittingFor worker worker := transfer worker other intercession

/-- I-II.114.7, ad 2. In intercession for a different person there can be an impediment in the recipient and none in the intercessor. Identifying them makes that configuration impossible. -/
theorem when_recipient_and_intercessor_coincide_the_recipients_own_lapse_also_affects_the_intercessor
    {P : Type}
    (friend fallen : P)
    (impaired : P → Prop)
    (intercession : ¬ impaired friend)
    (lapse : impaired fallen) :
    (¬ impaired friend ∧ impaired fallen) ∧ friend ≠ fallen ∧ ¬ (impaired fallen ∧ ¬ impaired fallen) := ⟨⟨intercession,lapse⟩,(fun eq => intercession (eq.symm ▸ lapse)),fun h => h.2 h.1⟩

/-- I-II.114.7, arg. 3. The objection supposes a later fall and infers prior merit for restoration from the need to be restored to attain the end. -/
theorem prior_merit_for_eternal_life_would_earn_a_future_restoration_if_desert_always_transferred_to_a_later_required_condition
    {R : Type}
    (glory restoration : R)
    (merited : R → Prop)
    (thenRequires : R → R → Prop)
    (earlier : merited glory)
    (subsequent : thenRequires glory restoration)
    (transfer : ∀ x y, merited x → thenRequires x y → merited y) :
    merited restoration := transfer glory restoration earlier subsequent

/-- I-II.114.7, ad 3. Aquinas rejects reserving absolute merit for the very last act. Illness may render that last act less intense than an earlier one. A later obstacle can still impede an effect. -/
theorem a_preceding_act_of_charity_can_truly_merit_life_although_a_subsequent_impediment_prevents_its_effect
    {A : Type}
    (earlier finalAct : A)
    (fromCharity meritsLife impeded yieldsReward : A → Prop)
    (stronger : A → A → Prop)
    (history : fromCharity earlier ∧ stronger earlier finalAct)
    (merit : ∀ a, fromCharity a → meritsLife a)
    (laterFault : impeded earlier)
    (intervention : ∀ a, impeded a → ¬ yieldsReward a) :
    (stronger earlier finalAct ∧ meritsLife earlier ∧ ¬ yieldsReward earlier) ∧ ¬ (∀ a, meritsLife a → yieldsReward a) := by
  have m := merit earlier history.1
  have n := intervention earlier laterFault
  exact ⟨⟨history.2,m,n⟩,fun all => n (all earlier m)⟩

/-- I-II.114.7, s. c.. Ezekiel 18:24 considers prior righteousness under a subsequent abandonment of justice. The counterauthority applies its nonremembrance to a claimed right to rise again. -/
theorem ezekiels_case_of_the_just_person_who_turns_away_blocks_a_claim_on_the_strength_of_works_no_longer_credited
    {P : Type}
    (fallen : P)
    (turnsAway meritsStillCredited restorationSecured : P → Prop)
    (lapse : turnsAway fallen)
    (ezekiel : ∀ p, turnsAway p → ¬ meritsStillCredited p)
    (claim : ∀ p, restorationSecured p → meritsStillCredited p) :
    ¬ restorationSecured fallen := fun h => ezekiel fallen lapse (claim fallen h)

/-- I-II.114.7, co.. The two negative conclusions have different grounds. One is the break in the prior motion; the other concerns the identity of the meriting person and the recipient who impedes the effect. -/
theorem a_future_lapse_interrupts_condign_merit_and_places_the_obstacle_to_congruity_in_the_same_person
    {P : Type}
    (person : P)
    (broken continuing strictRestoration obstacle fittingRestoration : P → Prop)
    (fall : broken person)
    (breakInOrder : ∀ p, broken p → ¬ continuing p)
    (title : ∀ p, strictRestoration p → continuing p)
    (obstacleInBoth : obstacle person)
    (congruity : ∀ p, fittingRestoration p → ¬ obstacle p) :
    ¬ strictRestoration person ∧ ¬ fittingRestoration person := ⟨Aquinas.MoralMerit.a_later_fall_interrupts_the_order_on_which_an_earlier_merit_depended broken continuing strictRestoration person fall breakInOrder title,fun h => congruity person h obstacleInBoth⟩

/-- I-II.114.8, arg. 1. Matthew 6:2 describes doing good for human notice. The objection transfers that exhausted reward to a gift of growth. -/
theorem matthews_already_received_reward_would_exhaust_all_reward_if_increase_were_itself_the_final_end
    {G : Type}
    (increase : G)
    (received finalReward furtherDue : G → Prop)
    (gift : received increase)
    (finality : finalReward increase)
    (exhausts : ∀ g, received g → finalReward g → ¬ furtherDue g) :
    ¬ furtherDue increase := exhausts increase gift finality

/-- I-II.114.8, ad 1. Growth is an intermediate terminus, whereas the person who sets the final end in human praise receives that end under the description used in Matthew. -/
theorem an_intermediate_reward_can_end_one_stage_and_begin_another_while_praise_sought_as_an_end_exhausts_the_claim
    {G : Type}
    (increase applause : G)
    (endsStage beginsNext final : G → Prop)
    (progress : endsStage increase ∧ beginsNext increase)
    (audience : final applause)
    (last : ∀ g, final g → ¬ beginsNext g) :
    (endsStage increase ∧ ¬ final increase) ∧ ¬ beginsNext applause := ⟨⟨progress.1,fun h => last increase h progress.2⟩,last applause audience⟩

/-- I-II.114.8, arg. 2. The objection presupposes that an agent cannot act beyond its species and takes greater quantity as an instance. -/
theorem growth_would_exceed_the_principles_power_if_an_increase_in_quantity_were_always_an_excess_of_kind
    {G : Type}
    (increase : G)
    (larger exceedsPower earned : G → Prop)
    (gain : larger increase)
    (transfer : ∀ g, larger g → exceedsPower g)
    (limit : ∀ g, earned g → ¬ exceedsPower g) :
    ¬ earned increase := fun h => limit increase h (transfer increase gain)

/-- I-II.114.8, ad 2. The analogy distinguishes size from operative power, removing the objection against growth beyond the present quantity of grace. -/
theorem a_trees_quantity_exceeding_the_seeds_does_not_place_the_tree_outside_the_seeds_power
    {G : Type}
    (tree increase : G)
    (larger withinPower : G → Prop)
    (seed : larger tree ∧ withinPower tree)
    (application : larger increase ∧ withinPower increase) :
    (larger increase ∧ withinPower increase) ∧ ¬ (∀ g, larger g → ¬ withinPower g) := ⟨application,fun all => all tree seed.1 seed.2⟩

/-- I-II.114.8, arg. 3. A tepid act and the absence of a measured increase challenge the universal claim of immediate realization. -/
theorem the_objection_to_growth_with_every_act_uses_immediate_receipt_as_a_bridge_from_merit_to_actual_increase
    {A : Type}
    (tepid : A)
    (meritorious earnsGrowth growsNow : A → Prop)
    (act : meritorious tepid ∧ ¬ growsNow tepid)
    (immediate : ∀ a, earnsGrowth a → growsNow a) :
    ¬ (∀ a, meritorious a → earnsGrowth a) := fun all => act.2 (immediate tepid (all tepid act.1))

/-- I-II.114.8, ad 3. Aquinas distinguishes the act giving a title to growth from actual increase at the proper time of sufficient disposition. -/
theorem meriting_growth_with_an_act_does_not_set_the_time_at_which_the_recipient_is_ready_for_the_increase
    {A : Type}
    (presentAct : A)
    (meritorious earnsGrowth readyNow receivesNow : A → Prop)
    (work : meritorious presentAct)
    (merit : ∀ a, meritorious a → earnsGrowth a)
    (readiness : ¬ readyNow presentAct)
    (timing : ∀ a, receivesNow a → readyNow a) :
    (earnsGrowth presentAct ∧ ¬ receivesNow presentAct) ∧ ¬ (∀ a, earnsGrowth a → receivesNow a) := by
  have earned := merit presentAct work
  have n : ¬ receivesNow presentAct := fun h => readiness (timing presentAct h)
  exact ⟨⟨earned,n⟩,fun all => n (all presentAct earned)⟩

/-- I-II.114.8, s. c.. Aquinas attributes the maxim to a commentary on John’s epistle. The Leonine margin points to Letter 186, where the subject is grace itself and the same sentence expressly excludes preceding human merit. -/
theorem grace_that_can_be_increased_and_subsequently_perfected_yields_an_intermediate_reward_without_antecedent_merit_for_its_origin
    {G : Type}
    (increase perfection firstGift : G)
    (meritable first : G → Prop)
    (stages : meritable increase ∧ meritable perfection)
    (gift : first firstGift)
    (initiative : ∀ g, first g → ¬ meritable g) :
    (meritable increase ∧ meritable perfection) ∧ increase ≠ firstGift := ⟨stages,fun eq => initiative firstGift gift (eq ▸ stages.1)⟩

/-- I-II.114.8, co.. Proverbs 4:18 compares the just person’s path with a light brightening to full day. The metaphysical premise includes intermediate progress in the movement. -/
theorem the_motion_to_glory_includes_growth_on_the_way_as_well_as_the_final_goal
    {G : Type}
    (growth glory : G)
    (progress withinMotion meritable : G → Prop)
    (increase : progress growth)
    (stages : ∀ g, progress g → withinMotion g)
    (reward : ∀ g, withinMotion g → meritable g)
    (finalEnd : withinMotion glory) :
    (withinMotion growth ∧ meritable growth) ∧ meritable glory := ⟨⟨stages growth increase,Aquinas.MoralMerit.growth_in_grace_belongs_to_progress_toward_glory progress withinMotion meritable growth increase stages reward⟩,reward glory finalEnd⟩

/-- I-II.114.9, arg. 1. Augustine interprets petitions of the Lord’s Prayer as requesting perseverance. The objection adds a universal rule relating prayer and merit. -/
theorem the_petitions_for_perseverance_earn_it_only_if_what_is_obtained_by_prayer_is_always_earned
    {G : Type}
    (perseverance : G)
    (obtainedByPrayer earned : G → Prop)
    (petition : obtainedByPrayer perseverance)
    (transfer : ∀ g, obtainedByPrayer g → earned g) :
    earned perseverance := transfer perseverance petition

/-- I-II.114.9, ad 1. Augustine qualifies the healed man’s statement in John 9:31 by Luke 18:13. Aquinas applies the distinction to prayers for perseverance for oneself or someone else. -/
theorem the_tax_collectors_answered_prayer_is_a_counterexample_to_every_answered_prayer_being_earned
    {G : Type}
    (pardon perseverance : G)
    (obtainedByPrayer earned : G → Prop)
    (publican : obtainedByPrayer pardon ∧ ¬ earned pardon)
    (gift : obtainedByPrayer perseverance) :
    obtainedByPrayer perseverance ∧ ¬ (∀ g, obtainedByPrayer g → earned g) := ⟨gift,fun all => publican.2 (all pardon publican.1)⟩

/-- I-II.114.9, arg. 2. The objection puts stability in glory above present avoidance of sin and transfers merit down that scale. -/
theorem the_argument_from_impeccability_requires_the_rule_that_a_merited_greater_good_confers_merit_for_every_lesser_good
    {G : Type}
    (stableGlory avoidance : G)
    (greater : G → G → Prop)
    (meritable : G → Prop)
    (glory : meritable stableGlory)
    (measure : greater stableGlory avoidance)
    (transfer : ∀ x y, greater x y → meritable x → meritable y) :
    meritable avoidance := transfer stableGlory avoidance measure glory

/-- I-II.114.9, ad 2. Stability in glory is an attained end. Continuing divine motion on the way is a principle. This distinction addresses the comparison by magnitude. -/
theorem stability_in_glory_and_sustaining_guidance_on_the_way_have_different_relations_to_the_meriting_movement
    {G : Type}
    (glory way : G)
    (goal sustaining meritable : G → Prop)
    (modes : goal glory ∧ sustaining way)
    (endRule : ∀ g, goal g → meritable g)
    (beginningRule : ∀ g, sustaining g → ¬ meritable g) :
    (meritable glory ∧ ¬ meritable way) ∧ glory ≠ way := by
  have e := endRule glory modes.1
  have n := beginningRule way modes.2
  exact ⟨⟨e,n⟩,fun eq => n (eq ▸ e)⟩

/-- I-II.114.9, arg. 3. The third objection compares increase of grace with continued possession of the existing degree. -/
theorem the_greater_value_assigned_to_growth_does_not_transfer_merit_to_perseverance_without_a_lesser_goods_principle
    {G : Type}
    (growth perseverance : G)
    (greater : G → G → Prop)
    (meritable : G → Prop)
    (increase : meritable growth)
    (comparison : greater growth perseverance)
    (transfer : ∀ x y, greater x y → meritable x → meritable y) :
    meritable perseverance := transfer growth perseverance comparison increase

/-- I-II.114.9, s. c.. The alleged impediment to reward is here the very lapse that the gift, if obtained, would prevent. The counterauthority tests a guarantee against an actual case. -/
theorem a_person_who_has_done_meritorious_works_and_yet_falls_challenges_the_universal_earning_of_final_perseverance
    {P : Type}
    (fallen : P)
    (priorGood perseveres guaranteed : P → Prop)
    (caseOfFall : priorGood fallen ∧ ¬ perseveres fallen)
    (protection : ∀ p, guaranteed p → perseveres p) :
    ¬ (∀ p, priorGood p → guaranteed p) := fun all => caseOfFall.2 (protection fallen (all fallen caseOfFall.1))

/-- I-II.114.9, co.. Aquinas distinguishes consummated grace, fixing the will in good, from the divine motion accompanying a still mutable will to the end. -/
theorem the_perseverance_of_glory_can_be_merited_as_a_terminus_while_divine_protection_on_the_way_is_a_principle
    {G : Type}
    (way glory : G)
    (sustaining endpoint earned : G → Prop)
    (preserving : sustaining way)
    (orderOfMotion : ∀ g, sustaining g → ¬ endpoint g)
    (reward : ∀ g, earned g → endpoint g)
    (arrival : earned glory) :
    (¬ earned way ∧ endpoint glory) ∧ glory ≠ way := by
  have n := Aquinas.MoralMerit.perseverance_as_preserving_motion_is_a_principle_of_merit sustaining endpoint earned way preserving orderOfMotion reward
  exact ⟨⟨n,reward glory arrival⟩,fun eq => n (eq ▸ arrival)⟩

end Aquinas.TheInterruptedMovementGrowthAndPerseverance
