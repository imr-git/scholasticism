import Scholasticism.Aquinas.SupplementWhoReceivesBridalGifts

namespace Aquinas.Supplement

inductive EndowmentList95 where
  | first | second | third
  deriving DecidableEq
inductive EndowmentOffice95 where
  | knowledge | affection | presence
  deriving DecidableEq
inductive EndowmentWord95 where
  | vision | love | fruition | possession | delight
  deriving DecidableEq

def wordForEndowment95 : EndowmentList95 → EndowmentOffice95 → EndowmentWord95
  | _, .knowledge => .vision
  | .first, .affection => .love
  | .first, .presence => .fruition
  | .second, .affection => .fruition
  | .second, .presence => .possession
  | .third, .affection => .delight
  | .third, .presence => .possession

/-- ST Suppl. 95.5, arg. 1 Memory, understanding and will. -/
theorem assigning_a_distinct_gift_to_each_faculty_would_require_another_item_for_memory_if_the_list_supplies_none
    (Kind : Type)
    (memory : Kind)
    (served faculty : Kind → Prop)
    (trinityImage : faculty memory)
    (omission : ¬ served memory)
    : ¬ (∀ k, faculty k → served k) := fun h => omission (h _ trinityImage)

/-- ST Suppl. 95.5, arg. 2 Faith, hope and charity. -/
theorem assigning_the_affective_reading_of_fruition_to_charity_would_leave_the_successor_of_hope_unaccounted_for
    (Kind : Type)
    (hope : Kind)
    (needsSuccessor covered : Kind → Prop)
    (theological : needsSuccessor hope)
    (initialReading : ¬ covered hope)
    : ¬ (∀ k, needsSuccessor k → covered k) := fun h => initialReading (h _ theological)

/-- ST Suppl. 95.5, arg. 3 Augustine on enjoying what is loved for itself. -/
theorem requiring_love_for_fruition_does_not_by_itself_identify_their_ranges
    (Kind : Type)
    (hopedFor : Kind)
    (loved enjoyed : Kind → Prop)
    (necessity : ∀ k, enjoyed k → loved k)
    (absent : loved hopedFor ∧ ¬ enjoyed hopedFor)
    : (∀ k, enjoyed k → loved k) ∧ ¬ (∀ k, loved k → enjoyed k) := ⟨necessity,fun h => absent.2 (h _ absent.1)⟩

/-- ST Suppl. 95.5, arg. 4 Run so that you may obtain. -/
theorem pauls_exhortation_requires_a_fourth_function_only_if_apprehension_is_absent_from_the_existing_three
    (Kind : Type)
    (takingHold : Kind)
    (necessary included : Kind → Prop)
    (paul : necessary takingHold)
    (separate : ¬ included takingHold)
    : ∃ k, necessary k ∧ ¬ included k := ⟨takingHold,paul,separate⟩

/-- ST Suppl. 95.5, arg. 5 The seven goods attributed to Anselm. -/
theorem anselms_seven_goods_expand_the_list_only_if_every_good_associated_with_beatitude_is_a_disposition_toward_its_act
    (Kind : Type)
    (friendship honor : Kind)
    (good endowment : Kind → Prop)
    (catalogue : good friendship ∧ good honor)
    (inference : ∀ k, good k → endowment k)
    : endowment friendship ∧ endowment honor := ⟨inference _ catalogue.1,inference _ catalogue.2⟩

/-- ST Suppl. 95.5, arg. 6 Praise without weariness. -/
theorem augustines_inclusion_of_praise_yields_an_additional_endowment_only_if_every_activity_in_glory_is_a_disposition
    (Kind : Type)
    (praise : Kind)
    (inGlory disposition : Kind → Prop)
    (augustine : inGlory praise)
    (inclusion : ∀ k, inGlory k → disposition k)
    : disposition praise := inclusion _ augustine

/-- ST Suppl. 95.5, arg. 7 Five goods sought in earthly happiness. -/
theorem boethiuss_five_conditions_count_as_endowments_only_with_a_rule_identifying_conditions_with_dispositions
    (Kind : Type)
    (security renown : Kind)
    (condition disposition : Kind → Prop)
    (boethius : condition security ∧ condition renown)
    (transfer : ∀ k, condition k → disposition k)
    : disposition security ∧ disposition renown := ⟨transfer _ boethius.1,transfer _ boethius.2⟩

/-- ST Suppl. 95.5, co. Three lists compared. -/
theorem each_of_the_three_lists_names_three_distinct_offices_although_fruition_changes_its_office_between_lists

    : (∀ l : EndowmentList95, Function.Injective (wordForEndowment95 l)) ∧ wordForEndowment95 .first .presence = wordForEndowment95 .second .affection := by
  constructor
  · intro l x y eq
    cases l <;> cases x <;> cases y <;> first | rfl | contradiction
  · rfl

/-- ST Suppl. 95.5, co. Why these three offices arise. -/
theorem a_delightful_vision_has_one_condition_on_the_act_and_two_on_its_object
    (actDelight objectDelight knownByHabit loved present : Prop)
    (exercise : actDelight → knownByHabit)
    (fitting : objectDelight → loved)
    (union : objectDelight → present)
    (perfectAct : actDelight ∧ objectDelight)
    : knownByHabit ∧ loved ∧ present := ⟨exercise perfectAct.1,fitting perfectAct.2,union perfectAct.2⟩

/-- ST Suppl. 95.5, ad 1 One operation and one cognitive habit. -/
theorem one_actual_operation_of_retained_understanding_can_explain_one_gift_for_memory_and_intellect
    (Kind : Type)
    (memory intellect : Kind)
    (actOf giftFor : Kind → Kind)
    (unity : actOf memory = actOf intellect)
    : giftFor (actOf memory) = giftFor (actOf intellect) := congrArg giftFor unity

/-- ST Suppl. 95.5, ad 2 Hope and attaining. -/
theorem presence_of_the_object_replaces_hope_in_its_character_as_a_good_still_absent
    (Kind : Type)
    (god : Kind)
    (held hoped loved : Kind → Prop)
    (present : held god ∧ loved god)
    (temporal : ∀ k, hoped k → ¬ held k)
    : loved god ∧ ¬ hoped god := ⟨present.2,fun h => temporal _ h present.1⟩

/-- ST Suppl. 95.5, ad 3 Possession and two positive habits. -/
theorem the_removal_of_an_obstacle_gives_a_third_condition_without_a_third_distinct_positive_habit
    (Kind : Type)
    (earlier later : Kind)
    (prepared absentObstacle : Kind → Prop)
    (habits : prepared earlier ∧ prepared later)
    (stages : ¬ absentObstacle earlier ∧ absentObstacle later)
    : ¬ (∀ k, prepared k → absentObstacle k) ∧ (∃ k, prepared k ∧ absentObstacle k) := ⟨fun h => stages.1 (h _ habits.1),⟨later,habits.2,stages.2⟩⟩

/-- ST Suppl. 95.5, ad 4 The explicit return to what precedes. -/
theorem the_first_lists_fruition_already_names_the_office_called_possession_in_the_second_list

    : wordForEndowment95 .first .presence = .fruition ∧ wordForEndowment95 .second .presence = .possession ∧ wordForEndowment95 .first .presence = wordForEndowment95 .second .affection := ⟨rfl,rfl,each_of_the_three_lists_names_three_distinct_offices_although_fruition_changes_its_office_between_lists.2⟩

/-- ST Suppl. 95.5, ad 5 The place of Anselm’s seven. -/
theorem dividing_companionship_authority_and_self_related_goods_does_not_make_them_all_immediate_principles_of_vision
    (Kind : Type)
    (friendship honor : Kind)
    (accompanies immediate : Kind → Prop)
    (peers : accompanies friendship)
    (rank : accompanies honor ∧ ¬ immediate honor)
    : (∃ k, accompanies k) ∧ ¬ (∀ k, accompanies k → immediate k) := ⟨⟨friendship,peers⟩,fun h => rank.2 (h _ rank.1)⟩

/-- ST Suppl. 95.5, ad 6 Praise follows the union. -/
theorem an_effect_of_beatific_union_does_not_serve_as_its_antecedent_disposition_in_the_same_order
    (Kind : Type)
    (union praise : Kind)
    (grounds : Kind → Kind → Prop)
    (consequence : grounds union praise)
    (asymmetric : ∀ x y, grounds x y → ¬ grounds y x)
    : ¬ grounds praise union := asymmetric _ _ consequence

/-- ST Suppl. 95.5, ad 7 The function of Boethius’s five. -/
theorem a_condition_characterizing_complete_happiness_need_not_be_a_disposition_producing_its_act
    (Kind : Type)
    (reverence : Kind)
    (marksFulfillment prepares : Kind → Prop)
    (character : marksFulfillment reverence ∧ ¬ prepares reverence)
    : ¬ (∀ k, marksFulfillment k → prepares k) := fun h => character.2 (h _ character.1)

end Aquinas.Supplement
