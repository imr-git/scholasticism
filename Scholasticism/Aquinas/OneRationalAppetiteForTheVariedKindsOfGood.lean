import Scholasticism.Aquinas.TheObjectOfWillingAndTheDirectionOfAttention

namespace Aquinas.Prima

/-- ST I. 82.5, arg. 1 The desire for wisdom in two biblical witnesses. -/
theorem the_desire_for_wisdom_and_for_a_sensible_good_need_not_belong_to_the_same_kind_of_mental_operation
    (Kind : Type)
    (wisdom food : Kind)
    (sought sensible intelligible : Kind → Prop)
    (rational : sought wisdom ∧ intelligible wisdom ∧ ¬ sensible wisdom)
    (sensory : sought food ∧ sensible food)
    : (sought wisdom ∧ sought food ∧ wisdom ≠ food) ∧ ¬ (∀ x, sought x → sensible x) := by
  exact ⟨⟨rational.1,sensory.1,fun e => rational.2.2 (e ▸ sensory.2)⟩,fun all => rational.2.2 (all _ rational.1)⟩

/-- ST I. 82.5, arg. 1 Jerome’s hatred of vices. -/
theorem a_reasoned_resolve_to_oppose_vice_can_bear_the_name_anger_without_the_bodily_perturbation_of_a_passion
    (Kind : Type)
    (resolve passion : Kind)
    (calledAnger disturbed opposesVice : Kind → Prop)
    (reasoned : calledAnger resolve ∧ opposesVice resolve ∧ ¬ disturbed resolve)
    (emotional : calledAnger passion ∧ disturbed passion)
    : (calledAnger resolve ∧ calledAnger passion ∧ resolve ≠ passion) ∧ ¬ (∀ x, calledAnger x → disturbed x) := by
  exact ⟨⟨reasoned.1,emotional.1,fun e => reasoned.2.2 (e ▸ emotional.2)⟩,fun all => reasoned.2.2 (all _ reasoned.1)⟩

/-- ST I. 82.5, arg. 2 The traditional assignment of charity and hope. -/
theorem the_distinct_aims_of_charity_and_hope_do_not_by_themselves_require_two_intellectual_appetites
    (Person Kind : Type)
    (charity hope : Person)
    (will : Kind)
    (bearer aspect : Person → Kind)
    (seats : bearer charity = will ∧ bearer hope = will)
    (offices : aspect charity ≠ aspect hope)
    : (bearer charity = bearer hope ∧ charity ≠ hope) ∧ ¬ (∀ x y, bearer x = bearer y → aspect x = aspect y) := by
  have same := seats.1.trans seats.2.symm
  exact ⟨⟨same,fun e => offices (congrArg aspect e)⟩,fun all => offices (all _ _ same)⟩

/-- ST I. 82.5, arg. 3 The claim of On Spirit and Soul. -/
theorem an_operation_which_requires_a_bodily_organ_cannot_be_assigned_to_a_soul_considered_apart_under_the_same_description
    (Kind : Type)
    (separateState : Kind)
    (hasOrgan exercisesSensory : Kind → Prop)
    (apart : ¬ hasOrgan separateState)
    (composite : ∀ s, exercisesSensory s → hasOrgan s)
    : ¬ exercisesSensory separateState ∧ ¬ (∀ s, ¬ hasOrgan s → exercisesSensory s) := by
  have n : ¬ exercisesSensory separateState := fun h => apart (composite _ h)
  exact ⟨n,fun all => n (all _ apart)⟩

/-- ST I. 82.5, s. c. The classifications in Aristotle, Nemesius and Damascene. -/
theorem the_distinction_between_reasoned_wish_and_nonrational_desire_and_anger_does_not_remove_the_latter_acts_from_the_human_soul
    (Person Kind : Type)
    (wish craving anger : Kind)
    (one : Person)
    (belongs : Person → Kind → Prop)
    (rational : Kind → Prop)
    (acts : belongs one wish ∧ belongs one craving ∧ belongs one anger)
    (classes : rational wish ∧ ¬ rational craving ∧ ¬ rational anger)
    : (belongs one craving ∧ belongs one anger ∧ rational wish) ∧ (wish ≠ craving ∧ wish ≠ anger) := by
  exact ⟨⟨acts.2.1,acts.2.2,classes.1⟩,fun e => classes.2.1 (e ▸ classes.1),fun e => classes.2.2 (e ▸ classes.1)⟩

/-- ST I. 82.5, co. The example of sight. -/
theorem differences_between_white_and_black_do_not_multiply_sight_when_the_formal_object_is_colour
    (Person Kind : Type)
    (white black : Person)
    (coloured : Kind)
    (formalObject specific : Person → Kind)
    (facultyFor : Kind → Person)
    (unity : formalObject white = coloured ∧ formalObject black = coloured)
    (difference : specific white ≠ specific black)
    : facultyFor (formalObject white) = facultyFor (formalObject black) ∧ white ≠ black := by
  exact ⟨congrArg facultyFor (unity.1.trans unity.2.symm),fun e => difference (congrArg specific e)⟩

/-- ST I. 82.5, co. Why the will remains one rational appetite. -/
theorem the_distinction_between_the_pleasant_and_the_arduous_can_survive_in_sense_while_one_rational_appetite_reaches_both
    (Person Kind : Type)
    (pleasant arduous : Person)
    (good : Kind)
    (rationalAspect sensoryAspect : Person → Kind)
    (facultyFor : Kind → Person)
    (appealing : rationalAspect pleasant = good)
    (difficult : rationalAspect arduous = good)
    (senses : sensoryAspect pleasant ≠ sensoryAspect arduous)
    : facultyFor (rationalAspect pleasant) = facultyFor (rationalAspect arduous) ∧ sensoryAspect pleasant ≠ sensoryAspect arduous := by
  exact ⟨distinct_sensory_aspects_share_one_rational_appetite Person Kind pleasant arduous good rationalAspect facultyFor appealing difficult,senses⟩

/-- ST I. 82.5, ad 1 Simple affection and sensible passion. -/
theorem attributing_an_affection_to_an_angel_or_to_god_does_not_imply_a_bodily_passion_in_its_subject
    (Person : Type)
    (angel : Person)
    (affection bodilyPassion embodied : Person → Prop)
    (nameApplies : affection angel)
    (immaterial : ¬ embodied angel)
    (passion : ∀ x, bodilyPassion x → embodied x)
    : (affection angel ∧ ¬ bodilyPassion angel) ∧ ¬ (∀ x, affection x → bodilyPassion x) := by
  have n : ¬ bodilyPassion angel := fun h => immaterial (passion _ h)
  exact ⟨⟨nameApplies,n⟩,fun all => n (all _ nameApplies)⟩

/-- ST I. 82.5, ad 2 The two names applied to the will. -/
theorem the_same_will_can_seek_a_good_and_oppose_an_evil_after_rational_judgment
    (Person Kind : Type)
    (seek resist : Person)
    (will : Kind)
    (bearer : Person → Kind)
    (seeksGood opposesEvil : Person → Prop)
    (acts : seeksGood seek ∧ opposesEvil resist)
    (different : ¬ opposesEvil seek)
    (one : bearer seek = will ∧ bearer resist = will)
    : (seeksGood seek ∧ opposesEvil resist ∧ seek ≠ resist) ∧ bearer seek = bearer resist := by
  exact ⟨⟨acts.1,acts.2,fun e => different (e ▸ acts.2)⟩,one.1.trans one.2.symm⟩

/-- ST I. 82.5, ad 2 Reading the order in On Spirit and Soul. -/
theorem priority_of_nature_does_not_entail_an_interval_in_which_the_soul_exercises_sensitive_powers_before_its_union
    (Kind : Type)
    (principle union : Kind)
    (start priority : Kind → Nat)
    (together : start principle = start union)
    (nature : priority principle < priority union)
    : (priority principle < priority union ∧ ¬ start principle < start union) ∧ ¬ (∀ a b, priority a < priority b → start a < start b) := by
  have n : ¬ start principle < start union := by simp [together]
  exact ⟨⟨nature,n⟩,fun all => n (all _ _ nature)⟩

end Aquinas.Prima
