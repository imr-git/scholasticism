import Scholasticism.Lombard.SignsAndPermissionArguments
import Scholasticism.Aquinas.MoralNeedForGrace
import Scholasticism.Aquinas.PreparationOfTheHeartAndTheScopeOfEvangelicalCounsel

namespace Aquinas.TheLightOfTheMindAndTheBeginningOfDeliberation

/-- I-II.109.1, arg. 1. The objection combines the gloss ascribed to Ambrose on First Corinthians 12:3 with the Spirit’s indwelling through grace. The transfer changes the scope of the gloss. -/
theorem the_gloss_on_naming_jesus_lord_implies_indwelling_grace_for_every_true_saying_only_if_every_operation_of_the_spirit_is_indwelling
    {U : Type}
    (trueSaying fromSpirit indwelling : U → Prop)
    (maxim : ∀ u, trueSaying u → fromSpirit u)
    (assumedIdentity : ∀ u, fromSpirit u → indwelling u) :
    ∀ u, trueSaying u → indwelling u := fun u t => assumedIdentity u (maxim u t)

/-- I-II.109.1, ad 1. Ambrosiaster contrasts the title given to Jesus with flattery of an idol. Lombard I.46 c.7 uses the same maxim about truth. Aquinas distinguishes the giver of natural light and motion from the giver of an added habit. -/
theorem the_true_confession_in_ambrosiaster_and_an_ordinary_truth_can_both_depend_on_the_spirit_without_the_same_predicate_of_special_illumination
    {U : Type}
    (confession acclaim ordinary : U)
    (assignsDivineTitle corresponds trueSaying fromSpirit addedHabit : U → Prop)
    (address : assignsDivineTitle confession ∧ assignsDivineTitle acclaim)
    (objects : corresponds confession ∧ ¬ corresponds acclaim)
    (veracity : ∀ u, assignsDivineTitle u → (trueSaying u ↔ corresponds u))
    (maxim : ∀ u, trueSaying u → fromSpirit u)
    (naturalCase : trueSaying ordinary ∧ ¬ addedHabit ordinary) :
    (fromSpirit confession ∧ ¬ trueSaying acclaim) ∧ (fromSpirit ordinary ∧ ¬ addedHabit ordinary) ∧ ¬ (∀ u, fromSpirit u → addedHabit u) := by
  have reading := Lombard.calling_christ_lord_and_giving_an_idol_a_divine_name_share_a_form_of_address_but_differ_in_truth confession acclaim assignsDivineTitle corresponds trueSaying fromSpirit address objects veracity maxim
  have cause := maxim ordinary naturalCase.1
  exact ⟨reading.1,⟨cause,naturalCase.2⟩, fun all => naturalCase.2 (all ordinary cause)⟩

/-- I-II.109.1, arg. 2. The eye cannot see without illumination. Moving from this analogy to additional grace for every act of reason requires equating divine illumination with superadded light. -/
theorem the_solar_analogy_in_the_soliloquies_supports_a_need_for_illumination_while_an_added_light_requires_a_further_transfer
    {A : Type}
    (reasoning : A)
    (seesByMind illuminated added : A → Prop)
    (act : seesByMind reasoning)
    (sun : ∀ a, seesByMind a → illuminated a)
    (transfer : ∀ a, illuminated a → added a) :
    added reasoning := transfer reasoning (sun reasoning act)

/-- I-II.109.1, ad 2. Aquinas distinguishes the exterior bodily sun and the interior intelligible light. Created natural light itself is an illumination by God. -/
theorem an_implanted_light_can_explain_an_ordinary_act_while_a_truth_beyond_its_reach_calls_for_a_strengthening
    {A : Type}
    (ordinary mystery : A)
    (byNaturalLight illuminated needsAdditional beyondReach : A → Prop)
    (ordinaryCase : byNaturalLight ordinary ∧ ¬ needsAdditional ordinary)
    (interior : ∀ a, byNaturalLight a → illuminated a)
    (higher : beyondReach mystery)
    (proportion : ∀ a, beyondReach a → needsAdditional a) :
    (illuminated ordinary ∧ ¬ needsAdditional ordinary) ∧ needsAdditional mystery ∧ ordinary ≠ mystery := by
  have m := proportion mystery higher
  exact ⟨⟨interior ordinary ordinaryCase.1,ordinaryCase.2⟩,m,fun h => ordinaryCase.2 (h ▸ m)⟩

/-- I-II.109.1, arg. 3. Augustine On the Trinity XIV connects the exercise of understanding with thought, and Second Corinthians 3 denies sufficiency from oneself. The kind of aid is left open. -/
theorem from_the_need_for_aid_in_thought_the_objector_derives_a_need_for_aid_in_every_actual_knowledge
    {A : Type}
    (knowsInAct thinks fromSelfAlone : A → Prop)
    (thinking : ∀ a, knowsInAct a → thinks a)
    (paul : ∀ a, thinks a → ¬ fromSelfAlone a) :
    ∀ a, knowsInAct a → ¬ fromSelfAlone a := fun a k => paul a (thinking a k)

/-- I-II.109.1, ad 3. Active understanding is thought. Divine motion concerns that exercise and need not imply a further habitual elevation in every case. -/
theorem a_capacity_for_intellection_and_its_actual_exercise_must_be_distinguished_when_thinking_is_attributed_to_the_first_mover
    {A : Type}
    (ordinary : A)
    (actuallyUnderstands thinks moved newHabit : A → Prop)
    (act : actuallyUnderstands ordinary)
    (augustine : ∀ a, actuallyUnderstands a → thinks a)
    (motion : ∀ a, thinks a → moved a)
    (natural : ¬ newHabit ordinary) :
    (thinks ordinary ∧ moved ordinary) ∧ ¬ (∀ a, moved a → newHabit a) := by
  have t := augustine ordinary act
  have d := motion ordinary t
  exact ⟨⟨t,d⟩,fun all => natural (all ordinary d)⟩

/-- I-II.109.1, s. c.. Retractations I.4.2 says that many who are unclean know many truths. It adds that the earlier prayer had left both the truth and the sense of knowing undefined. -/
theorem augustines_retraction_of_a_restriction_to_the_clean_provides_an_existential_counterexample_without_calling_every_kind_of_knowledge_impure
    {P T : Type}
    (knower : P)
    (truth : T)
    (knows : P → T → Prop)
    (pure : P → Prop)
    (retraction : knows knower truth ∧ ¬ pure knower) :
    (∃ p t, knows p t ∧ ¬ pure p) ∧ ¬ (∀ p t, knows p t → pure p) := ⟨⟨knower,truth,retraction⟩,fun all => retraction.2 (all knower truth retraction.1)⟩

/-- I-II.109.1, co.. Aquinas distinguishes the originated intellectual power and its actual motion. He allows a miraculous gift even for a naturally accessible truth, while denying its necessity in all instances. -/
theorem needing_the_first_mover_for_both_ordinary_and_revealed_knowledge_does_not_make_an_added_light_necessary_for_both
    {A : Type}
    (ordinary higher : A)
    (understands moved added beyond : A → Prop)
    (ordinaryKnowledge : understands ordinary)
    (firstCause : ∀ a, understands a → moved a)
    (unaidedByAddition : ¬ added ordinary)
    (elevated : understands higher ∧ beyond higher)
    (proportion : ∀ a, understands a → beyond a → added a) :
    (moved ordinary ∧ ¬ added ordinary) ∧ (moved higher ∧ added higher) ∧ ¬ (∀ a, moved a → added a) := by
  have o := Aquinas.MoralNeedForGrace.divine_motion_and_further_illumination_have_different_scopes understands moved added ordinary ordinaryKnowledge firstCause unaidedByAddition
  exact ⟨o,⟨firstCause higher elevated.1,proportion higher elevated.1 elevated.2⟩,fun all => o.2 (all ordinary o.1)⟩

/-- I-II.109.2, arg. 1. The objection moves from a person’s mastery of voluntary acts to sufficiency in willing the good. The reply questions the inference to independence. -/
theorem dominion_over_the_choice_of_willing_would_establish_unaided_power_only_if_self_governance_excludes_every_higher_mover
    {A : Type}
    (choice : A)
    (governs willsGood independentOfAid : A → Prop)
    (choiceOfGood : governs choice ∧ willsGood choice)
    (independence : ∀ a, governs a → independentOfAid a) :
    willsGood choice ∧ independentOfAid choice := ⟨choiceOfGood.2,independence choice choiceOfGood.1⟩

/-- I-II.109.2, ad 1. The source refuses an infinite regress of deliberations about whether to deliberate. A natural-number rank makes that well-foundedness explicit. Identification of the exterior principle with God is Aquinas’s metaphysical premise. -/
theorem if_every_deliberation_not_moved_from_above_depends_on_an_earlier_deliberation_in_the_chain_a_finite_descent_reaches_a_moved_act
    {D : Type}
    (start : D)
    (rank : D → Nat)
    (inChain movedFromAbove : D → Prop)
    (beginning : inChain start)
    (regress : ∀ d, inChain d → ¬ movedFromAbove d → (∃ e, inChain e ∧ rank e < rank d)) :
    ∃ d, inChain d ∧ movedFromAbove d := by
  classical
  have descend (n : Nat) : ∀ d, inChain d → rank d = n → ∃ e, inChain e ∧ movedFromAbove e := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro d chain eqn
      by_cases h : movedFromAbove d
      · exact ⟨d,chain,h⟩
      · obtain ⟨e,member,smaller⟩ := regress d chain h
        exact ih (rank e) (eqn ▸ smaller) e member rfl
  exact descend (rank start) start beginning rfl

/-- I-II.109.2, arg. 2. The objection compares what is according to and against nature. It assumes the power to fall short entails a sufficient power to achieve what is fitting. -/
theorem the_ability_to_fail_in_a_contrary_act_supports_ability_to_do_the_good_only_under_a_comparison_of_active_powers
    {A : Type}
    (good fault : A)
    (contrary fitting canWithoutAid : A → Prop)
    (character : contrary fault ∧ fitting good)
    (defection : canWithoutAid fault)
    (transfer : ∀ a b, contrary a → fitting b → canWithoutAid a → canWithoutAid b) :
    canWithoutAid good := transfer fault good character.1 character.2 defection

/-- I-II.109.2, ad 2. Absence of an appropriate good and the positive conservation of the created subject differ causally. This models Aquinas’s answer to the transfer from sinful to virtuous acts. -/
theorem a_possible_defection_from_good_does_not_itself_supply_the_positive_conservation_that_continuing_in_good_requires
    {S : Type}
    (abandoned sustained : S)
    (deficient preserved continuesInGood : S → Prop)
    (defection : deficient abandoned ∧ ¬ preserved abandoned)
    (divineAid : preserved sustained)
    (condition : ∀ s, continuesInGood s → preserved s) :
    (deficient abandoned ∧ ¬ continuesInGood abandoned) ∧ preserved sustained ∧ ¬ (∀ s, deficient s → continuesInGood s) := by
  have n := fun (h : continuesInGood abandoned) => defection.2 (condition abandoned h)
  exact ⟨⟨defection.1,n⟩,divineAid,fun all => n (all abandoned defection.1)⟩

/-- I-II.109.2, arg. 3. Aristotle calls truth a good of intellect. The objector assumes the truth of one natural operation suffices to establish freedom from aid in willing a good. -/
theorem from_the_intellects_natural_truth_the_objector_transfers_self_sufficiency_to_the_appetites_operation
    {P : Type}
    (agent : P)
    (knowsTruth willsGoodUnaided : P → Prop)
    (intellect : knowsTruth agent)
    (comparison : ∀ p, knowsTruth p → willsGoodUnaided p) :
    willsGoodUnaided agent := comparison agent intellect

/-- I-II.109.2, ad 3. Aquinas refers to the preceding article and adds that the appetite for good is more impaired than knowledge of truth. The deduction concerns the failed cognitive example. -/
theorem an_act_of_natural_knowing_already_dependent_on_motion_supplies_no_example_of_an_act_wholly_independent_of_divine_aid
    {A : Type}
    (ordinary : A)
    (understands moved added independent : A → Prop)
    (knowing : understands ordinary)
    (cause : ∀ a, understands a → moved a)
    (light : ¬ added ordinary)
    (independence : ∀ a, independent a → ¬ moved a) :
    (moved ordinary ∧ ¬ added ordinary) ∧ ¬ independent ordinary := by
  have o := Aquinas.MoralNeedForGrace.divine_motion_and_further_illumination_have_different_scopes understands moved added ordinary knowing cause light
  exact ⟨o,fun h => independence ordinary h o.1⟩

/-- I-II.109.2, s. c.. Romans 9:16 and Augustine’s On Rebuke and Grace concern dependence on God. The inference preserves both the human agent’s act and the need for mercy. -/
theorem pauls_willing_and_running_and_augustines_account_of_good_action_deny_their_independence_from_divine_mercy
    {P : Type}
    (runner : P)
    (runsGood needsMercy autonomous : P → Prop)
    (humanAction : runsGood runner)
    (augustine : ∀ p, runsGood p → needsMercy p)
    (exclusion : ∀ p, autonomous p → ¬ needsMercy p) :
    (runsGood runner ∧ needsMercy runner) ∧ ¬ autonomous runner := by
  have m := augustine runner humanAction
  exact ⟨⟨humanAction,m⟩,fun h => exclusion runner h m⟩

end Aquinas.TheLightOfTheMindAndTheBeginningOfDeliberation
