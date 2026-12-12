import Scholasticism.Aquinas.PersonalUnion

namespace Aquinas.WhatCanBeMeritedBeforeTheIncarnation

/-- III.2.11 arg.1, co. The Psalm gloss links the prophet’s hope to the gift requested. Aquinas allows congruous merit where God fittingly hears the obedient fathers. This need not put personal union inside the proper range of the reward of virtue. -/
theorem an_answer_fitting_to_the_prayer_of_the_fathers_can_exceed_what_their_acts_strictly_earn {Good : Type}
    (union : Good)
    (fitting strictlyEarned withinReward : Good → Prop)
    (prayer : fitting union)
    (properReward : ∀ g, strictlyEarned g → withinReward g)
    (exceeds : ¬ withinReward union) :
    fitting union ∧ ¬ strictlyEarned union ∧ ¬ (∀ g, fitting g → strictlyEarned g) := by
  have beyond := fun h => exceeds (properReward union h)
  exact ⟨prayer,beyond,fun all => beyond (all _ prayer)⟩

/-- III.2.11 arg.2, ad 2. Gregory makes the advent necessary for entry into heavenly rest. A prerequisite of both meriting and attaining a reward cannot thereby be a later reward of the act that presupposes it. -/
theorem necessary_for_the_reward_does_not_mean_that_the_condition_is_earned_by_earning_the_reward {Act Good : Type}
    (act : Act)
    (life grace : Good)
    (earns : Act → Good → Prop)
    (neededFor : Good → Good → Prop)
    (priorToAct : Good → Act → Prop)
    (reward : earns act life)
    (needed : neededFor grace life)
    (source : priorToAct grace act)
    (order : ∀ a g, earns a g → ¬ priorToAct g a) :
    ¬ earns act grace ∧ ¬ (∀ a g pre, earns a g → neededFor pre g → earns a pre) := by
  have excludes := fun h => order act grace h source
  exact ⟨excludes,fun all => excludes (all _ _ _ reward needed)⟩

/-- III.2.11 arg.3 and ad 3. The Marian prayer speaks of bearing the Lord. The grace-given holiness fitting her for this office and the Incarnation on which it depends are different goods. A strict merit for the one would not extend to the other. -/
theorem meriting_fitness_to_bear_the_lord_gives_no_rule_for_meriting_every_condition_of_motherhood {Good : Type}
    (fitness union : Good)
    (merited requiredForOffice sanctifying precedesHerWork : Good → Prop)
    (preparation : merited fitness ∧ sanctifying fitness)
    (condition : requiredForOffice fitness ∧ requiredForOffice union)
    (sourceOfGrace : precedesHerWork union)
    (meritOrder : ∀ g, merited g → ¬ precedesHerWork g) :
    (merited fitness ∧ fitness ≠ union) ∧ ¬ (∀ g, requiredForOffice g → merited g) := by
  have independent := fun h => meritOrder union h sourceOfGrace
  exact ⟨⟨preparation.1,fun same => independent (same ▸ preparation.1)⟩,fun all => independent (all _ condition.2)⟩

/-- III.2.11 s.c. Titus 3:5 excludes saving regeneration by antecedent works. Augustine’s comparison supplies the conditional bridge from antecedent merit in the Head to antecedent merit for the regeneration of his members. -/
theorem augustines_head_and_members_comparison_excludes_merit_preceding_generation {Act Recipient : Type}
    (headRecipient members : Recipient)
    (antecedentWork : Act → Recipient → Prop)
    (bridge : (∃ a, antecedentWork a headRecipient) → ∃ b, antecedentWork b members)
    (titus : ∀ a, ¬ antecedentWork a members) :
    ¬ (∃ a, antecedentWork a headRecipient) := by
  intro hypothesis
  obtain ⟨a,worked⟩ := bridge hypothesis
  exact titus _ worked

/-- III.2.11 co. Luke 1 names the child Son of God from the beginning. Applying temporal priority to a proposed act of merit excludes an existential claim that at least one such act bought his personal union. -/
theorem an_act_already_presupposing_the_son_as_subject_cannot_be_an_earlier_price_of_union {Act : Type}
    (time : Act → Nat)
    (first : Nat)
    (hisAct merits : Act → Prop)
    (subject : ∀ a, hisAct a → first ≤ time a)
    (priority : ∀ a, merits a → time a < first) :
    ¬ (∃ a, hisAct a ∧ merits a) := by
  have none := Aquinas.PersonalUnion.no_prior_personal_merit time first hisAct merits subject priority
  rintro ⟨a,his,bought⟩
  exact none a his bought

/-- III.2.11 co., ad 2. John 1 treats Christ as the source of grace. An act arising from grace cannot in strict recompense explain the union that grounds the possibility of that very act. -/
theorem the_grounds_of_grace_and_meriting_cannot_reverse_their_explanatory_order {Ground : Type}
    (union grace work : Ground)
    (prior strictGround : Ground → Ground → Prop)
    (transitive : ∀ x y z, prior x y → prior y z → prior x z)
    (strict : ∀ x, ¬ prior x x)
    (gift : prior union grace)
    (principle : prior grace work)
    (due : ∀ x y, strictGround x y → prior x y) :
    ¬ strictGround work union := by
  have order := Aquinas.PersonalUnion.merit_cannot_ground_the_principle_of_grace prior union grace work transitive strict gift principle
  exact fun price => order (due _ _ price)

/-- III.2.11 co., third reason concerning the merit of another. Aquinas assumes a proportion between the scope of an adequate cause and the scope of the restoration. The principle applies to merely private human merit. -/
theorem a_good_of_one_private_person_cannot_strictly_ground_the_restoration_of_the_whole_nature {Good : Type}
    (work union : Good)
    (privateGood restoresAll : Good → Prop)
    (strictCause adequate : Good → Good → Prop)
    (limited : privateGood work)
    (restoration : restoresAll union)
    (cause : ∀ x y, strictCause x y → adequate x y)
    (proportion : ∀ x y, privateGood x → restoresAll y → ¬ adequate x y) :
    ¬ strictCause work union := by
  exact fun claim => proportion _ _ limited restoration (cause _ _ claim)

end Aquinas.WhatCanBeMeritedBeforeTheIncarnation
