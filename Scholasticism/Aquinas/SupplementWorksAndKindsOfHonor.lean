import Scholasticism.Aquinas.SupplementTeachingExemplarityAndAngelicLife

namespace Aquinas.Supplement

/-- ST Suppl. 96.10, arg. 1 Essential and accidental rewards. -/
theorem a_bodily_share_in_an_essential_good_reaches_the_accidental_title_only_by_a_transfer_rule
    (Kind : Type)
    (endowment aureole : Kind)
    (sharedByBody : Kind → Prop)
    (worth : Kind → Nat)
    (higher : worth aureole < worth endowment)
    (bodily : sharedByBody endowment)
    (transfer : ∀ x y, worth x < worth y → sharedByBody y → sharedByBody x)
    : sharedByBody aureole := transfer _ _ higher bodily

/-- ST Suppl. 96.10, arg. 2 The bodily instrument of an act. -/
theorem the_analogy_between_punishment_and_reward_needs_a_common_distribution_over_the_bodily_agent
    (offenseThroughBody meritThroughBody punishmentInBody rewardInBody : Prop)
    (parallel : offenseThroughBody ∧ meritThroughBody)
    (penalty : offenseThroughBody → punishmentInBody)
    (transfer : punishmentInBody → meritThroughBody → rewardInBody)
    : rewardInBody := transfer (penalty parallel.1) parallel.2

/-- ST Suppl. 96.10, arg. 3 Augustine on the martyrs’ scars. -/
theorem an_outward_mark_of_virtue_would_locate_the_title_in_the_body_only_if_the_mark_were_its_primary_subject
    (Kind : Type)
    (scar : Kind)
    (visible sign seat : Kind → Prop)
    (supposed : visible scar ∧ sign scar)
    (bridge : ∀ k, visible k → sign k → seat k)
    : seat scar := bridge _ supposed.1 supposed.2

/-- ST Suppl. 96.10, s. c. 1 The separated soul. -/
theorem a_separated_soul_with_an_aureole_refutes_present_bodily_possession_as_necessary
    (Person : Type)
    (soul : Person)
    (crown embodied : Person → Prop)
    (intermediateState : crown soul ∧ ¬ embodied soul)
    : ¬ (∀ p, crown p → embodied p) := fun h => intermediateState.2 (h _ intermediateState.1)

/-- ST Suppl. 96.10, s. c. 2 The source of merit and its reward. -/
theorem locating_every_merit_in_the_soul_locates_every_reward_there_only_if_the_location_is_preserved
    (Kind : Type)
    (origin rewardedInSoul : Kind → Prop)
    (source : ∀ k, origin k)
    (preserves : ∀ k, origin k → rewardedInSoul k)
    : ∀ k, rewardedInSoul k := fun k => preserves _ (source _)

/-- ST Suppl. 96.10, co. A joy and its bodily expression. -/
theorem the_joy_of_a_work_can_be_primarily_in_the_mind_and_secondarily_manifested_in_the_body
    (Kind : Type)
    (mind body : Kind)
    (enjoys manifests : Kind → Prop)
    (principal : enjoys mind)
    (secondary : manifests body ∧ ¬ enjoys body)
    : mind ≠ body ∧ (∃ k, manifests k) := ⟨fun h => secondary.2 (h ▸ principal),⟨body,secondary.1⟩⟩

/-- ST Suppl. 96.10, ad 1 One response to the objections. -/
theorem a_martyr_with_no_wound_scars_is_a_counterexample_to_identifying_the_crown_with_its_visible_mark
    (Person : Type)
    (prisoner : Person)
    (hasCrown hasScar : Person → Prop)
    (caseGiven : hasCrown prisoner ∧ ¬ hasScar prisoner)
    : ¬ (∀ p, hasCrown p ↔ hasScar p) := fun h => caseGiven.2 ((h _).mp caseGiven.1)

/-- ST Suppl. 96.11, arg. 1 Justice and a proposed fourth distinction. -/
theorem the_fourth_cardinal_virtue_requires_a_fourth_crown_only_under_a_bijection_with_the_cardinal_virtues
    (Kind : Type)
    (justice first second third : Kind)
    (crownOf : Kind → Nat)
    (different : justice ≠ first ∧ justice ≠ second ∧ justice ≠ third)
    (uniqueKind : ∀ x y, crownOf x = crownOf y → x = y)
    : crownOf justice ≠ crownOf first ∧ crownOf justice ≠ crownOf second ∧ crownOf justice ≠ crownOf third := ⟨fun h => different.1 (uniqueKind _ _ h),fun h => different.2.1 (uniqueKind _ _ h),fun h => different.2.2 (uniqueKind _ _ h)⟩

/-- ST Suppl. 96.11, arg. 2 Matthew’s counsel to the rich man. -/
theorem the_glosss_description_of_voluntary_poverty_reaches_a_fourth_technical_title_only_on_a_narrow_reading_of_its_term
    (Kind : Type)
    (poverty : Kind)
    (glossName technical : Kind → Prop)
    (text : glossName poverty)
    (interpretation : ∀ k, glossName k → technical k)
    : technical poverty := interpretation _ text

/-- ST Suppl. 96.11, arg. 3 The vow of obedience. -/
theorem total_self_submission_supplies_another_title_only_if_every_such_perfection_is_sufficient
    (Kind : Type)
    (obedience : Kind)
    (total perfection extraTitle : Kind → Prop)
    (vow : total obedience)
    (standing : ∀ k, total k → perfection k)
    (rule : ∀ k, perfection k → extraTitle k)
    : extraTitle obedience := rule _ (standing _ vow)

/-- ST Suppl. 96.11, arg. 4 Joy in other excellent works. -/
theorem additional_good_works_give_additional_kinds_of_crown_only_if_each_joy_receives_a_distinct_kind
    (Kind : Type)
    (extra known : Kind)
    (title : Kind → Nat)
    (different : extra ≠ known)
    (exclusive : ∀ x y, title x = title y → x = y)
    : title extra ≠ title known := fun h => different (exclusive _ _ h)

/-- ST Suppl. 96.11, arg. 5 The claim for sacred authors. -/
theorem equally_spreading_the_faith_by_writing_and_speaking_does_not_by_itself_fix_the_number_of_titles
    (Kind : Type)
    (writing speaking : Kind)
    (medium title : Kind → Nat)
    (difference : medium writing ≠ medium speaking)
    (separates : ∀ x y, title x = title y → medium x = medium y)
    : title writing ≠ title speaking := fun h => difference (separates _ _ h)

inductive Crown96 where
  | virginity | martyrdom | teaching
  deriving DecidableEq
inductive Account96 where
  | conflict | faculty | imitation
  deriving DecidableEq
inductive Feature96 where
  | flesh | world | tempter | desire | courage | reason | purity | endurance | disclosure
  deriving DecidableEq
def featureOfCrown96 : Account96 → Crown96 → Feature96
  | .conflict, .virginity => .flesh
  | .conflict, .martyrdom => .world
  | .conflict, .teaching => .tempter
  | .faculty, .virginity => .desire
  | .faculty, .martyrdom => .courage
  | .faculty, .teaching => .reason
  | .imitation, .virginity => .purity
  | .imitation, .martyrdom => .endurance
  | .imitation, .teaching => .disclosure

/-- ST Suppl. 96.11, co. Three ways to order the same works. -/
theorem each_reported_classification_separates_the_same_three_crowns_by_its_own_distinctions

    : ∀ a : Account96, Function.Injective (featureOfCrown96 a) := by
  intro a x y eq
  cases a <;> cases x <;> cases y <;> first | rfl | contradiction

/-- ST Suppl. 96.11, ad 1 A virtue that moves and another that directs. -/
theorem the_earlier_account_of_spiritual_alms_supports_the_classification_of_teaching_as_mercy
    (Kind : Type)
    (food instruction hunger ignorance : Kind)
    (need : Kind → Kind)
    (mercy : Kind → Prop)
    (bodilyNeed : need food = hunger)
    (spiritualNeed : need instruction = ignorance)
    (distinctive : hunger ≠ ignorance)
    (alms : mercy instruction)
    : mercy instruction ∧ food ≠ instruction := teaching_can_be_a_spiritual_work_of_mercy_distinct_from_food_by_the_need_it_relieves _ _ _ _ _ _ _ bodilyNeed spiritualNeed distinctive alms

/-- ST Suppl. 96.11, ad 2 Poverty and the gift of judging. -/
theorem a_judicial_reward_for_poverty_does_not_add_a_new_crown_to_the_threefold_classification
    (Person : Type)
    (recipient : Person)
    (poor judges technical : Person → Prop)
    (job : poor recipient ∧ judges recipient)
    (limitation : ∀ p, poor p → ¬ technical p)
    : (∃ p, poor p ∧ judges p) ∧ ¬ technical recipient := ⟨job_supplies_a_textual_assignment_of_judgment_to_the_poor_without_individually_naming_its_recipients _ _ _ _ job,limitation _ job.1⟩

/-- ST Suppl. 96.11, ad 3 One reply to objections three and four. -/
theorem the_joint_reply_to_obedience_and_other_works_applies_the_same_broad_and_narrow_distinction
    (Kind : Type)
    (obedience other : Kind)
    (broad privileged : Kind → Prop)
    (excellent : broad obedience ∧ broad other)
    (beyondThree : ¬ privileged obedience ∧ ¬ privileged other)
    : (broad obedience ∧ ¬ privileged obedience) ∧ (broad other ∧ ¬ privileged other) := ⟨⟨excellent.1,beyondThree.1⟩,excellent.2,beyondThree.2⟩

/-- ST Suppl. 96.11, ad 4 Writing as a mode of teaching. -/
theorem including_sacred_writing_as_teaching_preserves_the_teachers_title_without_adding_a_fourth_kind
    (Kind : Type)
    (writing teaching : Kind)
    (kindOf : Kind → Nat)
    (titleFor : Nat → Nat)
    (modeOfTeaching : kindOf writing = kindOf teaching)
    : titleFor (kindOf writing) = titleFor (kindOf teaching) := congrArg titleFor modeOfTeaching

end Aquinas.Supplement
