import Scholasticism.Aquinas.WhichPartOfTheActRemainsVoluntary

namespace Aquinas.IgnoranceMercyAndTheScopeOfTheRomanGloss

/-- I-II.76.4, arg. 1. Aristotle’s dictum about the bad person supplies the purportedly universal condition. The objection adds its claim about mitigation. -/
theorem taking_ignorance_to_be_common_to_every_wrongdoer_excludes_mitigation_only_if_every_common_condition_is_incapable_of_mitigating
    {A : Type}
    (ignorant wrong mitigated : A → Prop)
    (universality : ∀ a, wrong a → ignorant a)
    (commonRule : (∀ a, wrong a → ignorant a) → ∀ a, wrong a → ¬ mitigated a) :
    ∀ a, wrong a → ¬ mitigated a := commonRule universality

/-- I-II.76.4, ad 1. Aquinas distinguishes the impaired judgment following the operative inclination from a privation that removes a prior restraint. -/
theorem ignorance_following_a_passion_or_habit_does_not_by_its_presence_establish_an_ignorance_that_caused_the_sin
    {A : Type}
    (episode : A)
    (fromPassion followsIgnorance remotion causesByIgnorance : A → Prop)
    (impulse : fromPassion episode)
    (sequel : ∀ a, fromPassion a → followsIgnorance a)
    (noRemoval : ¬ remotion episode)
    (necessity : ∀ a, causesByIgnorance a → remotion a) :
    (followsIgnorance episode ∧ ¬ causesByIgnorance episode) ∧ ¬ (∀ a, followsIgnorance a → causesByIgnorance a) := by
  have f := sequel _ impulse
  have n := fun h => noRemoval (necessity episode h)
  exact ⟨⟨f,n⟩,fun all => n (all _ f)⟩

/-- I-II.76.4, arg. 2. The objection assumes that what is added merely increases the gravity previously present. Aquinas asks whether the first episode changes the second. -/
theorem adding_a_culpable_ignorance_would_preclude_a_lighter_fault_if_the_gravity_of_the_subsequent_act_were_held_fixed
    (before added : Nat)
    (faultAdded : 0 < added) :
    before < before + added := by omega

/-- I-II.76.4, ad 2. Aquinas distinguishes having more sins from having a graver sum. An additive numerical example models only the comparison he explicitly makes. -/
theorem when_the_first_fault_diminishes_the_gravity_of_the_second_by_more_than_its_own_gravity_the_pair_can_be_lighter_than_the_second_would_have_been
    (first later reduction sober : Nat)
    (comparison : sober = later + reduction)
    (largerLoss : first < reduction) :
    first + later < sober ∧ ¬ sober ≤ first + later := by omega

/-- I-II.76.4, arg. 3. The gloss on Romans 2 distinguishes expecting impunity, despising goodness, and failing to recognize the contempt. Aquinas abbreviates the third degree in the objection attributed to Ambrose. -/
theorem the_gravest_grade_in_the_romans_gloss_concerns_ignorance_of_ones_contempt_and_refutes_a_claim_that_every_ignorance_mitigates
    {A : Type}
    (impunity contempt unrecognized : A)
    (grade : A → Nat)
    (ignorant mitigated : A → Prop)
    (steps : grade impunity < grade contempt ∧ grade contempt < grade unrecognized)
    (finalStage : ignorant unrecognized)
    (comparison : ∀ a, grade contempt < grade a → ¬ mitigated a) :
    (grade impunity < grade unrecognized ∧ ¬ mitigated unrecognized) ∧ ¬ (∀ a, ignorant a → mitigated a) := by
  have n := comparison _ steps.2
  exact ⟨⟨Nat.lt_trans steps.1 steps.2,n⟩,fun all => n (all _ finalStage)⟩

/-- I-II.76.4, ad 3. Aquinas offers alternatives: chosen ignorance; a highest degree within ingratitude; or unbelief undermining the spiritual foundation. A claim about one of these classes cannot be transferred to involuntary ignorance merely by the common term. -/
theorem deliberate_ignorance_ingratitude_for_benefits_and_unbelief_offer_three_distinct_possible_scopes_for_the_severe_roman_judgment
    {A : Type}
    (severe ordinary : A)
    (affected ungrateful unbelieving ignorant mitigated : A → Prop)
    (division : affected severe ∨ ungrateful severe ∨ unbelieving severe)
    (nameA : ∀ a, affected a → ignorant a)
    (nameB : ∀ a, ungrateful a → ignorant a)
    (nameC : ∀ a, unbelieving a → ignorant a)
    (judgment : ¬ mitigated severe)
    (limited : ignorant ordinary ∧ mitigated ordinary) :
    (ignorant severe ∧ ¬ mitigated severe) ∧ (ignorant ordinary ∧ mitigated ordinary) ∧ ¬ (∀ a, ignorant a → ¬ mitigated a) := by
  have i := division.elim (nameA _) (fun e => e.elim (nameB _) (nameC _))
  exact ⟨⟨i,judgment⟩,limited,fun all => all _ limited.1 limited.2⟩

/-- I-II.76.4, arg. 4. The objection reasons from heavier punishment to a denial of mitigation and gives a person with impaired judgment as its test case. -/
theorem a_double_penalty_for_the_drunk_person_would_exclude_mitigation_only_if_statutory_penalty_tracked_the_guilt_of_the_later_act_alone
    {A : Type}
    (drunk sober : A)
    (penalty blame : A → Nat)
    (mitigated : A → Prop)
    (law : penalty sober < penalty drunk)
    (transfer : ∀ x y, penalty x < penalty y → blame x < blame y)
    (test : mitigated drunk → blame drunk < blame sober) :
    ¬ mitigated drunk := fun h => Nat.lt_asymm (transfer _ _ law) (test h)

/-- I-II.76.4, ad 4. The second answer invokes Pittacus in Politics II. A provision adopted for public utility can rank penalties differently from culpability. The first answer counts two acts. -/
theorem a_legislators_heavier_penalty_can_respond_to_the_frequency_of_harm_even_where_the_agents_impaired_judgment_reduces_the_later_acts_imputability
    {A : Type}
    (drunk sober : A)
    (frequency penalty blame : A → Nat)
    (frequencyComparison : frequency sober < frequency drunk)
    (publicRule : ∀ x y, frequency x < frequency y → penalty x < penalty y)
    (excuse : blame drunk < blame sober) :
    (penalty sober < penalty drunk ∧ blame drunk < blame sober) ∧ ¬ (∀ x y, penalty x < penalty y → blame x < blame y) := by
  have p := publicRule _ _ frequencyComparison
  exact ⟨⟨p,excuse⟩,fun all => Nat.lt_asymm excuse (all _ _ p)⟩

/-- I-II.76.4, s. c.. The saving inference is restricted to his stated reason for obtaining mercy. It does not treat Paul as having committed no wrong. -/
theorem pauls_received_mercy_in_first_timothy_supplies_a_case_in_which_ignorance_counts_in_favor_of_the_offender
    {A : Type}
    (paul : A)
    (actedIgnorantly guilty ignoranceGroundForMercy alleviated : A → Prop)
    (testimony : actedIgnorantly paul ∧ guilty paul ∧ ignoranceGroundForMercy paul)
    (mercyRule : ∀ a, ignoranceGroundForMercy a → alleviated a) :
    (guilty paul ∧ alleviated paul) ∧ ¬ (∀ a, actedIgnorantly a → ¬ alleviated a) := by
  have m := mercyRule _ testimony.2.2
  exact ⟨⟨testimony.2.1,m⟩,fun all => all _ testimony.1 m⟩

/-- I-II.76.4, co.. Aquinas distinguishes affected ignorance from avoiding the labor of study or bringing about impairment without desiring ignorance for the sake of sinning. Complete excuse and concomitant ignorance occupy separate cases. -/
theorem indirectly_incurred_ignorance_can_reduce_willing_where_ignorance_sought_to_make_wrongdoing_easier_does_not
    {A : Type}
    (affected indirect : A)
    (seeksIgnorance diminished mitigated : A → Prop)
    (aim : seeksIgnorance affected)
    (chosen : ∀ a, seeksIgnorance a → ¬ diminished a)
    (condition : ∀ a, mitigated a → diminished a)
    (lesserWill : diminished indirect)
    (partialCause : ∀ a, diminished a → ¬ seeksIgnorance a → mitigated a)
    (indirectness : ¬ seeksIgnorance indirect) :
    (¬ mitigated affected ∧ mitigated indirect) ∧ ¬ (∀ a, mitigated a ↔ mitigated affected) := by
  have n := Aquinas.MoralIgnorance.sought_ignorance_does_not_mitigate_as_an_involuntary_defect seeksIgnorance diminished mitigated affected aim chosen condition
  have p := partialCause _ lesserWill indirectness
  exact ⟨⟨n,p⟩,fun all => n ((all indirect).mp p)⟩

end Aquinas.IgnoranceMercyAndTheScopeOfTheRomanGloss
