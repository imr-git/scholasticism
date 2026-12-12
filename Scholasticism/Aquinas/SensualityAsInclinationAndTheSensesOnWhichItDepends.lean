import Scholasticism.Aquinas.TheApprehendedObjectAndTheDifferenceBetweenTwoAppetites
import Scholasticism.Lombard.ConsentAndFreeJudgmentArguments

namespace Aquinas.Prima

inductive FunctionInSensitiveAction81 where
  | perceive | desire | execute
  deriving DecidableEq

def belongsEssentially81 : FunctionInSensitiveAction81 → Prop
  | .desire => True
  | _ => False

def requisiteOrExecutive81 : FunctionInSensitiveAction81 → Prop
  | .perceive | .execute => True
  | .desire => False

/-- ST I. 81.1, arg. 1 A movement which humans share with animals. -/
theorem a_movement_directed_toward_what_is_sensed_can_depend_on_perception_while_differing_from_perception
    (Person Kind : Type)
    (animal : Person)
    (perception pursuit : Kind)
    (senses desires discerns freelyJudges : Person → Prop)
    (sensitive appetitive : Kind → Prop)
    (recognizes : senses animal)
    (chases : desires animal)
    (animalCase : ¬ discerns animal)
    (judgment : ∀ x, freelyJudges x → discerns x)
    (shared : sensitive perception ∧ sensitive pursuit)
    (contrast : ¬ appetitive perception ∧ appetitive pursuit)
    : perception ≠ pursuit ∧ ¬ freelyJudges animal ∧ ¬ (∀ a, sensitive a → appetitive a) := by
  have h := Lombard.sensing_what_is_bodily_and_desiring_what_is_bodily_are_different_acts_of_the_same_sensitive_power animal perception pursuit senses desires discerns freelyJudges sensitive appetitive recognizes chases animalCase judgment shared contrast
  exact ⟨h.1.2.2,h.2.1.2.2,h.2.2⟩

/-- ST I. 81.1, arg. 2 The scope of Augustine’s division. -/
theorem the_distinction_of_higher_reason_lower_reason_and_sensuality_need_not_be_a_division_of_three_cognitive_powers
    (Person : Type)
    (higher lower appetite : Person)
    (ordersAction apprehends : Person → Prop)
    (roles : ordersAction higher ∧ ordersAction lower ∧ ordersAction appetite)
    (distinctions : apprehends higher ∧ apprehends lower ∧ ¬ apprehends appetite)
    : (ordersAction appetite ∧ ¬ apprehends appetite) ∧ ¬ (∀ p, ordersAction p → apprehends p) := by
  exact ⟨⟨roles.2.2,distinctions.2.2⟩,fun all => distinctions.2.2 (all _ roles.2.2)⟩

/-- ST I. 81.1, arg. 3 What the serpent proposes. -/
theorem a_speakers_proposal_and_its_power_to_incline_a_hearer_are_distinct_features_of_the_temptation
    (Person : Type)
    (serpent woman : Person)
    (proposes persuades eats : Person → Prop)
    (account : proposes serpent ∧ persuades serpent ∧ ¬ eats serpent)
    (response : eats woman)
    : (proposes serpent ∧ persuades serpent ∧ serpent ≠ woman) ∧ ¬ (∀ p, persuades p → eats p) := by
  exact ⟨⟨account.1,account.2.1,fun e => account.2.2 (e ▸ response)⟩,fun all => account.2.2 (all _ account.2.1)⟩

/-- ST I. 81.1, s. c. The definition in the Sentences. -/
theorem the_senses_typical_of_an_animal_and_a_lower_rational_office_can_concern_bodily_goods_in_distinct_ways
    (Person : Type)
    (sensible practical : Person)
    (animal lowerReason broad : Person → Prop)
    (shared : animal sensible)
    (practicalOffice : lowerReason practical)
    (exclusivelyHuman : ¬ animal practical)
    (usage : ∀ p, broad p ↔ (animal p ∨ lowerReason p))
    : (broad practical ∧ ¬ animal practical) ∧ sensible ≠ practical ∧ ¬ (∀ p, broad p → animal p) := by
  have h := Lombard.broad_scriptural_sensuality_can_include_an_operation_of_lower_reason_that_the_strict_sensitive_power_does_not_exercise sensible practical animal lowerReason broad shared practicalOffice exclusivelyHuman usage
  exact ⟨⟨h.1.2.1,h.1.2.2⟩,h.2.2,h.2.1⟩

/-- ST I. 81.1, co. Reception into the knower and inclination toward the thing. -/
theorem the_knowers_possession_of_a_representation_and_the_appetites_orientation_to_an_external_thing_are_differently_completed
    (Person Kind : Type)
    (animal : Person)
    (food : Kind)
    (represented desired reached : Person → Kind → Prop)
    (perception : represented animal food)
    (waiting : desired animal food ∧ ¬ reached animal food)
    : (represented animal food ∧ desired animal food ∧ ¬ reached animal food) ∧ ¬ (∀ p x, desired p x → reached p x) := by
  exact ⟨⟨perception,waiting⟩,fun all => waiting.2 (all _ _ waiting.1)⟩

/-- ST I. 81.1, co. Naming the power from its act. -/
theorem the_name_derived_from_sensual_motion_selects_the_power_for_inclination_to_a_good_apprehended_by_sense
    (Person Kind : Type)
    (sensuality appetite : Person)
    (motion seeing : Kind)
    (nameAct : Person → Kind)
    (kindOf : Kind → Person)
    (nameFrom : nameAct sensuality = motion)
    (classification : kindOf motion = appetite)
    (denomination : ∀ x, x = kindOf (nameAct x))
    (different : seeing ≠ motion)
    : sensuality = appetite ∧ nameAct sensuality ≠ seeing := by
  exact ⟨sensuality_is_named_from_inclination_toward_the_sensible_good Person Kind sensuality motion nameAct kindOf appetite nameFrom classification denomination,fun h => different (h.symm.trans nameFrom)⟩

/-- ST I. 81.1, ad 1 What belongs to sensuality and in what respect. -/
theorem essential_prerequisite_and_executive_roles_in_the_sensory_response_pick_out_different_operations

    : (∀ x, belongsEssentially81 x ↔ x = .desire) ∧ (∀ x, requisiteOrExecutive81 x ↔ x ≠ .desire) ∧ (requisiteOrExecutive81 .perceive ∧ requisiteOrExecutive81 .execute) := by
  constructor
  · intro x
    cases x <;> simp [belongsEssentially81]
  · constructor
    · intro x
      cases x <;> simp [requisiteOrExecutive81]
    · exact ⟨True.intro,True.intro⟩

/-- ST I. 81.1, ad 2 Sharing in motion. -/
theorem apprehension_and_appetite_can_both_help_move_an_agent_without_sharing_the_same_mode_of_causation
    (Person Kind : Type)
    (rationalAct appetite : Person)
    (desiredGood : Kind)
    (draws presents moves : Person → Kind → Prop)
    (office : presents rationalAct desiredGood ∧ ¬ draws rationalAct desiredGood)
    (impulse : draws appetite desiredGood)
    (byObject : ∀ p k, presents p k → moves p k)
    (byInclination : ∀ p k, draws p k → moves p k)
    : (moves rationalAct desiredGood ∧ moves appetite desiredGood) ∧ rationalAct ≠ appetite := by
  exact ⟨⟨byObject _ _ office.1,byInclination _ _ impulse⟩,fun e => office.2 (e ▸ impulse)⟩

/-- ST I. 81.1, ad 3 The feature that warrants the analogy. -/
theorem an_invitation_can_signify_inclination_in_one_mind_without_transferring_every_property_of_the_speaker
    (Person : Type)
    (serpent impulse : Person)
    (urges speaks : Person → Prop)
    (speaker : urges serpent ∧ speaks serpent)
    (analogy : urges impulse)
    (internal : ¬ speaks impulse)
    : (urges serpent ∧ urges impulse ∧ serpent ≠ impulse) ∧ ¬ (∀ p, urges p → speaks p) := by
  exact ⟨⟨speaker.1,analogy,fun e => internal (e ▸ speaker.2)⟩,fun all => internal (all _ analogy)⟩

end Aquinas.Prima
