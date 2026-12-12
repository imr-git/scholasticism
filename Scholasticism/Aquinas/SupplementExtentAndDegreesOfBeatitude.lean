import Scholasticism.Aquinas.SupplementExtentOfBlessedKnowledge

import Scholasticism.Aquinas.EmbodimentAndHappiness
import Scholasticism.Lombard.DegreesOfBeatitudeAndFinalWillArguments

namespace Aquinas.Supplement

/-- ST Suppl. 93.1, arg. 1 Likeness to God through incorporeality. -/
theorem ranking_likeness_by_separation_from_body_would_rank_the_intermediate_state_above_the_resurrected_state
    (Kind : Type)
    (before after : Kind)
    (likeness happiness : Kind → Nat)
    (separation : likeness after < likeness before)
    (measure : ∀ x y, likeness x < likeness y → happiness x < happiness y)
    : happiness after < happiness before := measure _ _ separation

/-- ST Suppl. 93.1, arg. 2 United active power. -/
theorem a_gain_in_unity_would_give_greater_happiness_under_the_two_proposed_monotonicities
    (Kind : Type)
    (joined apart : Kind)
    (unity strength joy : Kind → Nat)
    (separate : unity joined < unity apart)
    (concentration : ∀ x y, unity x < unity y → strength x < strength y)
    (exercise : ∀ x y, strength x < strength y → joy x < joy y)
    : joy joined < joy apart := exercise _ _ (concentration _ _ separate)

/-- ST Suppl. 93.1, arg. 3 Understanding without a bodily organ. -/
theorem the_absence_of_a_bodily_organ_excludes_an_increase_only_if_all_bodily_cooperation_is_directly_organic
    (increases cooperates usesOrgan : Prop)
    (freedom : ¬ usesOrgan)
    (required : increases → cooperates)
    (organicOnly : cooperates → usesOrgan)
    : ¬ increases := fun h => freedom (organicOnly (required h))

/-- ST Suppl. 93.1, arg. 4 The infinite object and a further finite good. -/
theorem fixing_joy_entirely_by_its_highest_object_would_leave_it_unchanged_when_another_good_is_added
    (Kind : Type)
    (before after : Kind)
    (highest : Kind → Nat)
    (joy : Kind → Nat)
    (same : highest before = highest after)
    (objectOnly : ∀ x y, highest x = highest y → joy x = joy y)
    : joy before = joy after := objectOnly _ _ same

/-- ST Suppl. 93.1, s. c. 1 The souls beneath the altar. -/
theorem the_gloss_on_the_souls_beneath_the_altar_yields_a_future_increase_if_lesser_dignity_marks_a_lesser_share
    (Kind : Type)
    (now after : Kind)
    (dignity share : Kind → Nat)
    (gloss : dignity now < dignity after)
    (measure : ∀ x y, dignity x < dignity y → share x < share y)
    : share now < share after := measure _ _ gloss

/-- ST Suppl. 93.1, s. c. 2 Reward and penalty in the whole person. -/
theorem the_extension_to_the_body_in_the_case_of_punishment_supports_a_parallel_extension_in_reward_only_with_the_analogy
    (Kind : Type)
    (body : Kind)
    (punishedBefore punishedAfter rewardedBefore rewardedAfter : Kind → Prop)
    (prior : ¬ punishedBefore body ∧ ¬ rewardedBefore body)
    (penalty : punishedAfter body)
    (analogy : punishedAfter body → rewardedAfter body)
    : (∃ k, punishedAfter k ∧ ¬ punishedBefore k) ∧ (∃ k, rewardedAfter k ∧ ¬ rewardedBefore k) := ⟨⟨body,penalty,prior.1⟩,⟨body,analogy penalty,prior.2⟩⟩

/-- ST Suppl. 93.1, co. Two extensions. -/
theorem the_reunited_body_adds_both_a_subject_of_happiness_and_an_object_of_the_souls_joy
    (Kind : Type)
    (body goodOfBody : Kind)
    (sharedBefore sharedAfter rejoicedBefore rejoicedAfter : Kind → Prop)
    (preservation : (∀ k, sharedBefore k → sharedAfter k) ∧ (∀ k, rejoicedBefore k → rejoicedAfter k))
    (participation : sharedAfter body ∧ ¬ sharedBefore body)
    (objectAdded : rejoicedAfter goodOfBody ∧ ¬ rejoicedBefore goodOfBody)
    : ((∀ k, sharedBefore k → sharedAfter k) ∧ (∃ k, sharedAfter k ∧ ¬ sharedBefore k)) ∧ ((∀ k, rejoicedBefore k → rejoicedAfter k) ∧ (∃ k, rejoicedAfter k ∧ ¬ rejoicedBefore k)) := ⟨⟨preservation.1,⟨body,participation⟩⟩,⟨preservation.2,⟨goodOfBody,objectAdded⟩⟩⟩

/-- ST Suppl. 93.1, co. The additional claim about intensity. -/
theorem increased_intensity_follows_on_the_earlier_accounts_additional_premises_about_natural_completeness_and_operation
    (Kind : Type)
    (apart risen : Kind)
    (completeness operation joy : Kind → Nat)
    (restored : completeness apart < completeness risen)
    (efficacy : ∀ x y, completeness x < completeness y → operation x < operation y)
    (delight : ∀ x y, operation x < operation y → joy x < joy y)
    : joy apart < joy risen := delight _ _ (efficacy _ _ restored)

/-- ST Suppl. 93.1, co. The different determination in Prima Secundae 4.5. -/
theorem strict_extension_of_participation_does_not_entail_strict_intensity_without_the_additional_premise

    : ¬ (∀ (degree : Bool → Nat) (shares : Bool → Bool → Prop), (¬ shares false true) → shares true true → degree false < degree true) := by
  obtain ⟨degree,shares,same,_,_,missing,added,_⟩ := Aquinas.EmbodimentAndHappiness.bodily_participation_can_increase_the_extension_with_equal_intensity
  intro always
  exact (Nat.ne_of_lt (always degree shares missing added)) same

/-- ST Suppl. 93.1, co. The intermediate state in the Sentences. -/
theorem lombards_increase_of_joy_after_reunion_is_compatible_with_a_soul_already_joyful_in_the_intermediate_state
    (Kind : Type)
    (apart risen : Kind)
    (joy knowledge : Kind → Nat)
    (initial : 0 < joy apart)
    (growth : joy apart < joy risen)
    (learning : knowledge apart < knowledge risen)
    : 0 < joy risen ∧ knowledge apart < knowledge risen := by
  obtain ⟨⟨pos,_⟩,k⟩ := Lombard.the_joy_of_the_intermediate_state_leaves_room_for_the_glory_of_resurrection _ _ _ _ initial growth learning
  exact ⟨pos,k⟩

/-- ST Suppl. 93.1, ad 1 A moving heart and an unmoving God. -/
theorem the_motion_of_a_healthy_heart_shows_that_likeness_by_perfection_need_not_copy_immobility
    (Kind : Type)
    (beating still : Kind)
    (perfection likeness : Kind → Nat)
    (vitality : perfection still < perfection beating)
    (measure : ∀ x y, perfection x < perfection y → likeness x < likeness y)
    : likeness still < likeness beating := measure _ _ vitality

/-- ST Suppl. 93.1, ad 2 The qualification of the unity principle. -/
theorem a_power_naturally_ordered_to_matter_can_operate_more_strongly_in_matter_than_apart
    (Kind : Type)
    (power : Kind)
    (apart joined : Kind → Nat)
    (embodied : apart power < joined power)
    : ¬ (∀ k, joined k ≤ apart k) := fun h => (Nat.not_le_of_lt embodied) (h _)

/-- ST Suppl. 93.1, ad 3 An indirect instrument. -/
theorem the_improvement_of_the_whole_subject_can_aid_intellectual_activity_without_making_the_body_its_direct_organ
    (Kind : Type)
    (body : Kind)
    (completes aids directOrgan : Kind → Prop)
    (union : completes body)
    (indirect : ∀ k, completes k → aids k)
    (intellect : ¬ directOrgan body)
    : aids body ∧ ¬ directOrgan body := ⟨indirect _ union,intellect⟩

/-- ST Suppl. 93.1, ad 4 More objects and greater joy in one object. -/
theorem adding_a_distinct_finite_good_gives_two_objects_of_joy_without_enlarging_the_infinite_object
    (Kind : Type)
    (god bodyGood : Kind)
    (joyfulBefore joyfulAfter : Kind → Prop)
    (first : joyfulBefore god ∧ joyfulAfter god)
    (added : joyfulAfter bodyGood ∧ ¬ joyfulBefore bodyGood)
    : god ≠ bodyGood ∧ (∃ x y, x ≠ y ∧ joyfulAfter x ∧ joyfulAfter y) := by
  have neq : god ≠ bodyGood := fun h => added.2 (h ▸ first.1)
  exact ⟨neq,⟨god,bodyGood,neq,first.2,added.1⟩⟩

/-- ST Suppl. 93.2, arg. 1 Does a dwelling signify a reward?. -/
theorem a_term_lacking_every_relation_to_reward_would_fail_as_a_name_for_grades_of_reward
    (Kind : Type)
    (mansion : Kind)
    (namesGrade signifiesReward : Kind → Prop)
    (denial : ¬ signifiesReward mansion)
    (requirement : ∀ k, namesGrade k → signifiesReward k)
    : ¬ namesGrade mansion := fun h => denial (requirement _ h)

/-- ST Suppl. 93.2, arg. 2 One place and several dwellings. -/
theorem one_spiritual_place_allows_only_one_dwelling_if_every_dwelling_is_individuated_by_its_place_alone
    (Kind : Type)
    (first second : Kind)
    (place : Kind → Nat)
    (one : place first = place second)
    (individuation : ∀ x y, place x = place y → x = y)
    : first = second := individuation _ _ one

/-- ST Suppl. 93.2, arg. 3 Different merits in intermediate states. -/
theorem inferring_no_final_dwellings_from_their_absence_in_purgatory_requires_equivalence_across_the_two_states
    (intermediate final : Prop)
    (transient : ¬ intermediate)
    (parity : final → intermediate)
    : ¬ final := fun h => transient (parity h)

/-- ST Suppl. 93.2, s. c. 1 John 14.2 and Augustine. -/
theorem augustines_reading_of_many_mansions_gives_a_real_difference_of_reward
    (Person : Type)
    (first second : Person)
    (dignity grade : Person → Nat)
    (augustine : dignity first ≠ dignity second)
    (meaning : ∀ x y, grade x = grade y → dignity x = dignity y)
    : grade first ≠ grade second := fun h => augustine (meaning _ _ h)

/-- ST Suppl. 93.2, s. c. 2 The heavenly city. -/
theorem the_city_analogy_provides_an_ordered_distinction_if_its_relevant_structure_is_preserved
    (Kind : Type)
    (low high : Kind)
    (civic heavenly : Kind → Nat)
    (city : civic low < civic high)
    (analogy : ∀ x y, civic x < civic y → heavenly x < heavenly y)
    : heavenly low ≠ heavenly high := Nat.ne_of_lt (analogy _ _ city)

/-- ST Suppl. 93.2, co. From local motion to the end of desire. -/
theorem one_final_object_allows_distinct_modes_of_repose_in_it
    (Person Kind : Type)
    (first second : Person)
    (god : Kind)
    (endOf : Person → Kind)
    (degree : Person → Nat)
    (house : endOf first = god ∧ endOf second = god)
    (differences : degree first < degree second)
    : endOf first = endOf second ∧ degree first ≠ degree second := ⟨house.1.trans house.2.symm,Nat.ne_of_lt differences⟩

/-- ST Suppl. 93.2, ad 1 An indirect signification. -/
theorem dwelling_connotes_reward_through_the_end_to_which_merit_is_ordered
    (Kind : Type)
    (attained reward : Kind)
    (denotesEnd : Kind → Prop)
    (rest : denotesEnd attained)
    (finality : attained = reward)
    : denotesEnd reward := finality ▸ rest

/-- ST Suppl. 93.2, ad 2 The one spiritual place. -/
theorem unequal_degrees_of_approach_do_not_multiply_the_spiritual_terminus

    : ∃ first second : Nat, first < second ∧ 0 < first := ⟨1,2,by decide,by decide⟩

/-- ST Suppl. 93.2, ad 3 Purgatory and limbo. -/
theorem a_state_that_is_still_on_the_way_fails_the_finality_required_by_a_permanent_dwelling
    (Kind : Type)
    (purgatory limbo : Kind)
    (atEnd hasMansion : Kind → Prop)
    (intermediate : ¬ atEnd purgatory ∧ ¬ atEnd limbo)
    (senseOfTerm : ∀ k, hasMansion k → atEnd k)
    : ¬ hasMansion purgatory ∧ ¬ hasMansion limbo := ⟨fun h => intermediate.1 (senseOfTerm _ h),fun h => intermediate.2 (senseOfTerm _ h)⟩

/-- ST Suppl. 93.3, arg. 1 The talents in Matthew 25. -/
theorem a_natural_rank_would_determine_the_grade_if_virtue_in_the_parable_meant_natural_capacity_alone
    (Person : Type)
    (low high : Person)
    (capacity gift : Person → Nat)
    (parable : ∀ x y, capacity x < capacity y → gift x < gift y)
    (distinct : capacity low < capacity high)
    : gift low < gift high := parable _ _ distinct

/-- ST Suppl. 93.3, arg. 2 The Psalm on recompense. -/
theorem recompense_according_to_works_excludes_charity_as_a_source_of_difference_only_if_works_are_considered_apart_from_it
    (Person : Type)
    (first second : Person)
    (externalAct reward : Person → Nat)
    (alike : externalAct first = externalAct second)
    (onlyWorks : ∀ x y, externalAct x = externalAct y → reward x = reward y)
    : reward first = reward second := onlyWorks _ _ alike

/-- ST Suppl. 93.3, arg. 3 The athlete who competes lawfully. -/
theorem crowning_the_contestant_gives_a_necessary_act_without_yet_identifying_its_meritorious_principle
    (Person : Type)
    (athlete : Person)
    (strong contested crowned : Person → Prop)
    (potential : strong athlete ∧ ¬ contested athlete)
    (rule : ∀ p, crowned p → contested p)
    : strong athlete ∧ ¬ crowned athlete := ⟨potential.1,fun h => potential.2 (rule _ h)⟩

/-- ST Suppl. 93.3, s. c. 1 The increasing degree of union. -/
theorem charity_orders_beatitude_through_the_intermediate_relation_of_union_with_god
    (Person : Type)
    (first second : Person)
    (charity union joy : Person → Nat)
    (difference : charity first < charity second)
    (closeness : ∀ x y, charity x < charity y → union x < union y)
    (happiness : ∀ x y, union x < union y → joy x < joy y)
    : joy first < joy second := happiness _ _ (closeness _ _ difference)

/-- ST Suppl. 93.3, s. c. 2 From more to more. -/
theorem mere_implication_from_charity_to_beatitude_does_not_supply_the_strict_grade_principle

    : ∃ reward : Nat → Nat, (∀ n, 0 < n → 0 < reward n) ∧ ¬ (∀ x y, x < y → reward x < reward y) := ⟨fun _ => 1,fun _ _ => Nat.zero_lt_succ 0,fun h => (Nat.lt_irrefl 1) (h 0 1 (Nat.zero_lt_succ 0))⟩

/-- ST Suppl. 93.3, co. Immediate disposition and remote merit. -/
theorem the_immediate_grade_of_vision_and_its_remote_meritorious_ground_use_charity_in_different_states
    (Person : Type)
    (first second : Person)
    (moreLove desire light clearer earthlyLove meritorious : Person → Person → Prop)
    (now : moreLove first second)
    (readiness : ∀ x y, moreLove x y → desire x y)
    (gift : ∀ x y, desire x y → light x y)
    (sight : ∀ x y, light x y → clearer x y)
    (way : earthlyLove first second)
    (merit : ∀ x y, earthlyLove x y → meritorious x y)
    : clearer first second ∧ meritorious first second := ⟨Aquinas.Prima.charity_and_degrees_of_vision _ _ _ _ _ readiness gift sight _ _ now,merit _ _ way⟩

/-- ST Suppl. 93.3, ad 1 Material reception and formal completion. -/
theorem a_disposition_of_capacity_and_striving_does_not_replace_charity_as_the_form_of_merit
    (Person : Type)
    (person : Person)
    (capacity strives love merits : Person → Prop)
    (material : capacity person ∧ strives person)
    (absent : ¬ love person)
    (form : ∀ p, merits p → love p)
    : (capacity person ∧ strives person) ∧ ¬ merits person := ⟨material,fun h => absent (form _ h)⟩

/-- ST Suppl. 93.3, ad 2 Recompense through formed action. -/
theorem reward_for_works_can_depend_on_charity_through_what_makes_the_works_meritorious
    (Kind : Type)
    (formed meritorious repaid : Kind → Prop)
    (award : ∀ k, repaid k → meritorious k)
    (form : ∀ k, meritorious k → formed k)
    : ∀ k, ¬ formed k → ¬ repaid k := fun k missing h => missing (form _ (award _ h))

/-- ST Suppl. 93.3, ad 3 Habit, act and two kinds of reward. -/
theorem different_accidental_rewards_can_accompany_an_equal_essential_reward_for_acts_of_different_kinds
    (Kind : Type)
    (first second : Kind)
    (charity essential incidental : Kind → Nat)
    (formedAlike : charity first = charity second)
    (commonRule : ∀ x y, charity x = charity y → essential x = essential y)
    (differentActs : incidental first ≠ incidental second)
    : essential first = essential second ∧ incidental first ≠ incidental second := ⟨commonRule _ _ formedAlike,differentActs⟩

end Aquinas.Supplement
