import Scholasticism.Aquinas.IntellectualFaculty

namespace Aquinas.Prima

/-- ST I.80.1. Inclination following apprehended form. -/
theorem apprehended_forms_ground_appetite_beyond_natural_inclination
    (E F : Type)
    (animal : E)
    (food : F)
    (cognized naturallyFixed desired : E → F → Prop)
    (perceived : cognized animal food)
    (extension : ¬ naturallyFixed animal food)
    (inclination : ∀ x f, cognized x f → desired x f)
    : ∃ f, desired animal f ∧ ¬ naturallyFixed animal f := ⟨food, inclination animal food perceived, extension⟩

/-- ST I.80.2. The apprehended good as mover. -/
theorem intellectual_and_sensory_appetite_have_different_movers
    (E F : Type)
    (will senseAppetite : E)
    (universal particular : F)
    (motiveKind : E → F)
    (rational : motiveKind will = universal)
    (sensory : motiveKind senseAppetite = particular)
    (difference : universal ≠ particular)
    : will ≠ senseAppetite := fun h => difference (rational.symm.trans ((congrArg motiveKind h).trans sensory))

/-- ST I.81.1. Sensuality and sensitive appetite. -/
theorem sensuality_is_named_from_inclination_toward_the_sensible_good
    (E F : Type)
    (sensuality : E)
    (sensoryMovement : F)
    (namedFrom : E → F)
    (kindOf : F → E)
    (senseAppetite : E)
    (use : namedFrom sensuality = sensoryMovement)
    (motion : kindOf sensoryMovement = senseAppetite)
    (denomination : ∀ x, x = kindOf (namedFrom x))
    : sensuality = senseAppetite := by simpa only [use, motion] using denomination sensuality

/-- ST I.81.2. The irascible power in defense of the concupiscible. -/
theorem removing_an_obstacle_serves_the_concupiscible_end
    (E F : Type)
    (obstacle food : E)
    (irascible concupiscible : F)
    (blocks : E → E → Prop)
    (seeks removes : F → E → Prop)
    (defends : F → F → Prop)
    (hindrance : blocks obstacle food)
    (inclination : seeks concupiscible food)
    (combat : removes irascible obstacle)
    (service : ∀ x y p q, blocks x y → seeks p y → removes q x → defends q p)
    : defends irascible concupiscible := service obstacle food concupiscible irascible hindrance inclination combat

/-- ST I.81.3. Reason, will and the sensible impulse. -/
theorem sensitive_urge_alone_does_not_command_human_action
    (E : Type)
    (urge : E)
    (felt enacted consented : E → Prop)
    (impulse : felt urge)
    (refusal : ¬ consented urge)
    (voluntaryMotion : ∀ x, enacted x → consented x)
    : felt urge ∧ ¬ enacted urge := ⟨impulse, fun acted => refusal (voluntaryMotion urge acted)⟩

/-- ST I.82.1. Necessity of the end and necessity of a means. -/
theorem a_sole_necessary_means_inherits_a_willed_end
    (E : Type)
    (crossing vessel : E)
    (wills : E → Prop)
    (availableThrough : E → E → Prop)
    (desire : wills crossing)
    (soleWay : ∀ x, availableThrough crossing x → x = vessel)
    (practical : ∀ e, wills e → ∃ x, availableThrough e x ∧ wills x)
    : wills vessel := by
  obtain ⟨x, way, desireMeans⟩ := practical crossing desire
  exact soleWay x way ▸ desireMeans

/-- ST I.82.2. Particular goods and the necessary final end. -/
theorem an_optional_good_lacks_the_necessity_of_beatitude
    (E F : Type)
    (gift : E)
    (happy : F → Prop)
    (possesses : F → E → Prop)
    (necessaryForHappiness : E → Prop)
    (alternative : ∃ life, happy life ∧ ¬ possesses life gift)
    (necessity : ∀ g, necessaryForHappiness g → ∀ life, happy life → possesses life g)
    : ¬ necessaryForHappiness gift := fun h => alternative.elim (fun life ⟨endReached, absent⟩ => absent (necessity gift h life endReached))

/-- ST I.82.3. Absolute and relative nobility of intellect and will. -/
theorem love_and_knowledge_are_ranked_by_their_objects_and_modes
    (E : Type)
    (god material : E)
    (aboveSoul belowSoul preferLoving preferKnowing : E → Prop)
    (higher : aboveSoul god)
    (lower : belowSoul material)
    (loveReaches : ∀ x, aboveSoul x → preferLoving x)
    (intellectualMode : ∀ x, belowSoul x → preferKnowing x)
    : preferLoving god ∧ preferKnowing material := ⟨loveReaches god higher, intellectualMode material lower⟩

/-- ST I.82.4. Two modes of moving. -/
theorem intellect_and_will_move_each_other_under_different_causes
    (E : Type)
    (intellect will : E)
    (presentsGood directsExercise finalCause efficientCause : E → E → Prop)
    (presentation : presentsGood intellect will)
    (command : directsExercise will intellect)
    (endRule : ∀ x y, presentsGood x y → finalCause x y)
    (agentRule : ∀ x y, directsExercise x y → efficientCause x y)
    : finalCause intellect will ∧ efficientCause will intellect := ⟨endRule intellect will presentation, agentRule will intellect command⟩

/-- ST I.82.5. The will and the universal aspect of good. -/
theorem distinct_sensory_aspects_share_one_rational_appetite
    (E F : Type)
    (pleasant arduous : E)
    (universalGood : F)
    (intelligibleAspect : E → F)
    (facultyFor : F → E)
    (enjoyable : intelligibleAspect pleasant = universalGood)
    (difficult : intelligibleAspect arduous = universalGood)
    : facultyFor (intelligibleAspect pleasant) = facultyFor (intelligibleAspect arduous) := congrArg facultyFor (enjoyable.trans difficult.symm)

/-- ST I.83.1. Rational judgment and the openness of choice. -/
theorem rational_judgment_admits_opposed_particular_options
    (E : Type)
    (pursue avoid : E)
    (judgedPossible : E → Prop)
    (fixedTo : E → Prop)
    (distinct : pursue ≠ avoid)
    (deliberation : judgedPossible pursue ∧ judgedPossible avoid)
    (determination : ∀ x, fixedTo x → ∀ y, judgedPossible y → y = x)
    : ¬ (∃ x, fixedTo x) := fun ⟨x, fixed⟩ => distinct ((determination x fixed pursue deliberation.1).trans (determination x fixed avoid deliberation.2).symm)

/-- ST I.83.2. Choice, habit and the quality of exercise. -/
theorem free_choice_is_a_power_and_can_be_exercised_badly
    (E : Type)
    (freedom : E)
    (faculty habit fixesQuality openQuality : E → Prop)
    (division : faculty freedom ∨ habit freedom)
    (disposition : ∀ h, habit h → fixesQuality h)
    (openChoice : openQuality freedom)
    (contrast : ∀ h, openQuality h → ¬ fixesQuality h)
    : faculty freedom := division.resolve_right (fun h => contrast freedom openChoice (disposition freedom h))

/-- ST I.83.3. Choice as deliberative desire. -/
theorem choice_of_a_means_has_an_appetitive_formal_object
    (E : Type)
    (step : E)
    (means useful soughtAsGood : E → Prop)
    (appetitiveAct : E → Prop)
    (chosenMeans : means step)
    (instrument : ∀ x, means x → useful x)
    (object : ∀ x, useful x → soughtAsGood x)
    (specification : ∀ x, soughtAsGood x → appetitiveAct x)
    : appetitiveAct step := specification step (object step (instrument step chosenMeans))

/-- ST I.83.4. Willing the end and choosing the means. -/
theorem willing_and_choosing_share_the_same_appetitive_power
    (E F : Type)
    (willing choosing : E)
    (simple discursive : F)
    (cognitivePartner : E → F)
    (cognitivePower : F → F)
    (appetitivePower : E → E)
    (proportion : F → E)
    (endRelation : cognitivePartner willing = simple)
    (means : cognitivePartner choosing = discursive)
    (oneIntellect : cognitivePower simple = cognitivePower discursive)
    (parallel : ∀ a, appetitivePower a = proportion (cognitivePower (cognitivePartner a)))
    : appetitivePower willing = appetitivePower choosing := by rw [parallel willing, parallel choosing, endRelation, means, oneIntellect]

end Aquinas.Prima
