import Scholasticism.Aquinas.ThreeConversionsAndTheFirstMotionTowardGrace
import Scholasticism.Lombard.AngelicNatureAndFault

namespace Aquinas.Prima

/-- ST I. 62.3, arg. 1 What does the creation of light supply?. -/
theorem the_later_light_excludes_grace_at_the_first_stage_only_when_light_in_this_argument_means_already_possessed_grace
    (Kind Person : Type)
    (origin formation : Kind)
    (nature grace : Person)
    (has : Kind → Person → Prop)
    (creation : has origin nature)
    (formless : ¬ has origin grace)
    (light : has formation grace)
    : (nature ≠ grace ∧ origin ≠ formation) ∧ ¬ (∀ t, has t nature → has t grace) := by
  have d := Lombard.AngelicNatureAndFault.the_creation_called_heaven_can_precede_the_formation_called_light origin formation nature grace has creation formless light
  exact ⟨d,fun f => formless (f _ creation)⟩

/-- ST I. 62.3, arg. 2 Inclination and indefectibility. -/
theorem a_fallen_angel_rules_out_initial_grace_only_if_a_graced_inclination_settles_every_subsequent_choice
    (Person : Type)
    (fallen : Person)
    (angel falls initialGrace inclined : Person → Prop)
    (caseOfFall : angel fallen ∧ falls fallen)
    (orientation : ∀ p, initialGrace p → inclined p)
    (necessity : ∀ p, inclined p → ¬ falls p)
    : ¬ initialGrace fallen ∧ ¬ (∀ p, angel p → initialGrace p) := by
  have h : ¬ initialGrace fallen := fun g => necessity _ (orientation _ g) caseOfFall.2
  exact ⟨h,fun f => h (f _ caseOfFall.1)⟩

/-- ST I. 62.3, arg. 3 Translating a middle term into a middle date. -/
theorem a_middle_term_cannot_arrive_at_creation_if_the_ordering_of_nature_grace_and_glory_must_be_strict_in_time
    (Kind : Type)
    (nature grace glory : Kind)
    (dependsOn : Kind → Kind → Prop)
    (date : Kind → Nat)
    (terms : dependsOn grace nature ∧ dependsOn glory grace)
    (chronological : ∀ x y, dependsOn x y → date y < date x)
    : date nature < date grace ∧ date nature < date glory := by
  have g := chronological _ _ terms.1
  exact ⟨g,Nat.lt_trans g (chronological _ _ terms.2)⟩

/-- ST I. 62.3, s. c. The giver of an angel’s good will. -/
theorem the_good_will_with_which_the_holy_angels_were_created_receives_its_origin_from_the_giver_of_their_nature
    (Person : Type)
    (god holy : Person)
    (creates bestowsGrace causesGoodWill : Person → Person → Prop)
    (adheres : Person → Prop)
    (creation : creates god holy)
    (gift : bestowsGrace god holy)
    (chasteLove : adheres holy)
    (source : ∀ p q, bestowsGrace p q → adheres q → causesGoodWill p q)
    : (creates god holy ∧ causesGoodWill god holy) ∧ (adheres holy ∧ bestowsGrace god holy) := by
  exact ⟨⟨creation,source _ _ gift chasteLove⟩,chasteLove,gift⟩

/-- ST I. 62.3, s. c. The two possibilities in Augustine’s next sentence. -/
theorem augustines_two_accounts_of_the_fallen_do_not_make_initial_inequality_of_grace_a_necessary_consequence_of_their_different_ends
    (Person : Type)
    (holy fallen : Person)
    (degree : Person → Nat)
    (perseveres laterHelp : Person → Prop)
    (initial : degree holy = degree fallen)
    (endings : perseveres holy ∧ ¬ perseveres fallen)
    (help : laterHelp holy)
    : (degree holy = degree fallen ∧ laterHelp holy) ∧ ¬ (∀ x y, perseveres x → ¬ perseveres y → degree x ≠ degree y) := by
  exact ⟨⟨initial,help⟩,fun f => f _ _ endings.1 endings.2 initial⟩

/-- ST I. 62.3, co. An initial seed and a later end. -/
theorem the_seed_analogy_places_the_principle_of_beatitude_at_the_origin_without_putting_its_completed_effect_there
    (Person Kind : Type)
    (angel : Person)
    (grace glory : Kind)
    (seed : Kind → Kind → Prop)
    (intended initiallyGiven : Person → Kind → Prop)
    (endInView : intended angel glory)
    (germ : seed grace glory)
    (analogy : ∀ x p e, intended x e → seed p e → initiallyGiven x p)
    (notYet : ¬ initiallyGiven angel glory)
    : (initiallyGiven angel grace ∧ ¬ initiallyGiven angel glory) ∧ grace ≠ glory := by
  have g := grace_at_creation_on_the_analogy_of_a_seed Person Kind angel glory grace seed intended initiallyGiven endInView germ analogy
  exact ⟨⟨g,notYet⟩,fun e => notYet (e ▸ g)⟩

/-- ST I. 62.3, co. What kind of conclusion the analogy yields. -/
theorem the_better_attested_hypothesis_and_the_more_common_hypothesis_can_be_different_while_the_actual_choice_of_the_creator_remains_contingent
    (Kind : Type)
    (naturalOnly initiallyGraced : Kind)
    (attestation circulation : Kind → Nat)
    (grantsAtOrigin : Kind → Prop)
    (support : attestation naturalOnly < attestation initiallyGraced)
    (common : circulation initiallyGraced < circulation naturalOnly)
    (alternatives : ¬ grantsAtOrigin naturalOnly ∧ grantsAtOrigin initiallyGraced)
    : naturalOnly ≠ initiallyGraced ∧ ¬ (∀ x y, attestation x < attestation y → circulation x < circulation y) ∧ (¬ grantsAtOrigin naturalOnly ∧ grantsAtOrigin initiallyGraced) := by
  exact ⟨fun e => alternatives.1 (e ▸ alternatives.2),fun f => Nat.lt_asymm common (f _ _ support),alternatives⟩

/-- ST I. 62.3, ad 1 Two readings of the earliest formlessness. -/
theorem the_formation_in_glory_and_the_formation_in_grace_have_different_relations_to_the_beginning_even_with_the_same_dependency_on_a_created_nature
    (Kind : Type)
    (nature grace glory : Kind)
    (presupposes : Kind → Kind → Prop)
    (date : Kind → Nat)
    (dependence : presupposes grace nature ∧ presupposes glory nature)
    (together : date nature = date grace)
    (later : date nature < date glory)
    : (date grace < date glory ∧ grace ≠ glory) ∧ ¬ (∀ x y, presupposes x y → date y < date x) := by
  have h : date grace < date glory := together ▸ later
  exact ⟨⟨h,fun e => Nat.ne_of_lt h (congrArg date e)⟩,fun f => Nat.ne_of_lt (f _ _ dependence.1) together⟩

/-- ST I. 62.3, ad 2 How a form inclines a free power. -/
theorem a_graced_inclination_acting_after_the_mode_of_a_free_power_does_not_remove_the_option_of_leaving_the_gift_unused
    (Person Kind : Type)
    (angel : Person)
    (use neglect : Kind)
    (graced inclined : Person → Prop)
    (available exercises : Person → Kind → Prop)
    (gift : graced angel)
    (form : ∀ x, graced x → inclined x)
    (courses : available angel use ∧ available angel neglect)
    (choice : exercises angel use ∧ ¬ exercises angel neglect)
    : (graced angel ∧ inclined angel) ∧ (∃ k, available angel k ∧ exercises angel k) ∧ ¬ (∀ p k, inclined p → available p k → exercises p k) := by
  have g := form _ gift
  exact ⟨⟨gift,g⟩,⟨use,courses.1,choice.1⟩,fun f => choice.2 (f _ _ g courses.2)⟩

/-- ST I. 62.3, ad 3 The principle of operation and its prize. -/
theorem a_graced_first_good_operation_cannot_itself_supply_the_habit_which_is_already_its_principle
    (Kind : Type)
    (habit action glory : Kind)
    (prior : Kind → Kind → Prop)
    (principle : prior habit action)
    (endOrder : prior action glory)
    (trans : ∀ x y z, prior x y → prior y z → prior x z)
    (strict : ∀ x, ¬ prior x x)
    : prior habit glory ∧ ¬ prior action habit := by
  exact ⟨trans _ _ _ principle endOrder,fun h => strict _ (trans _ _ _ principle h)⟩

end Aquinas.Prima
