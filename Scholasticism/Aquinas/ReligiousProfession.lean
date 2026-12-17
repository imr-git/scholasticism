import Scholasticism.Aquinas.EpiscopalOffice

namespace Aquinas.ReligiousProfession

/-- II-II.186.1, co.. Aquinas describes the religious state by the person’s undertaking to direct the whole life toward God’s service. -/
theorem a_stable_dedication_can_order_many_distinct_acts_to_divine_service
    {P A : Type}
    (professed : P → Prop)
    (undertakes directsToService : P → A → Prop)
    (religious : P)
    (dedication : professed religious)
    (scopeOfProfession : ∀ p a, professed p → undertakes p a → directsToService p a) :
    ∀ a, undertakes religious a → directsToService religious a := fun a h => scopeOfProfession religious a dedication h

/-- II-II.186.2, co.. Aquinas distinguishes the end common to religious life from the particular exercises determined by a professed rule. -/
theorem undertaking_one_rule_need_not_bind_a_person_to_every_permissible_exercise
    {A : Type}
    (useful writtenInRule bindingByProfession : A → Prop)
    (exercise : A)
    (benefit : useful exercise)
    (scope : ¬ writtenInRule exercise)
    (obligation : ∀ a, bindingByProfession a → writtenInRule a) :
    ¬ (∀ a, useful a → bindingByProfession a) := fun h => scope (obligation exercise (h exercise benefit))

/-- II-II.186.3, co.. Aquinas relates voluntary poverty to the removal of cares arising from ownership in the discipline of religious life. -/
theorem renouncing_property_can_remove_a_source_of_distraction_in_training_for_charity
    {A : Type}
    (renouncesProperty removesCare aidsAttention : A → Prop)
    (poverty : A)
    (practice : renouncesProperty poverty)
    (possessions : ∀ a, renouncesProperty a → removesCare a)
    (discipline : ∀ a, removesCare a → aidsAttention a) :
    aidsAttention poverty := discipline poverty (possessions poverty practice)

/-- II-II.186.4, co.. Aquinas’s Pauline argument concerns the availability of the professed person for undivided service under the obligations of a particular way of life. -/
theorem continence_can_release_someone_from_the_peculiar_cares_of_married_life
    {P : Type}
    (vowedContinence freeFromMaritalCares availableForService : P → Prop)
    (religious : P)
    (profession : vowedContinence religious)
    (care : ∀ p, vowedContinence p → freeFromMaritalCares p)
    (training : ∀ p, freeFromMaritalCares p → availableForService p) :
    availableForService religious := training religious (care religious profession)

/-- II-II.186.5, co.. Aquinas argues from the direction of a learner by a teacher toward the role of obedience in the chosen discipline. -/
theorem training_under_direction_gives_obedience_a_role_in_religious_discipline
    {P : Type}
    (undertakingTraining acceptsDirection underObedience : P → Prop)
    (learner : P)
    (school : undertakingTraining learner)
    (direction : ∀ p, undertakingTraining p → acceptsDirection p)
    (ruleOfLife : ∀ p, acceptsDirection p → underObedience p) :
    underObedience learner := ruleOfLife learner (direction learner school)

/-- II-II.186.6, co.. A voluntary act of renunciation and a standing dedication differ by a promise directed to God. -/
theorem a_vow_adds_a_standing_bond_to_the_work_undertaken
    {P A : Type}
    (promisesToGod bound : P → A → Prop)
    (religious : P)
    (work : A)
    (promise : promisesToGod religious work)
    (fidelity : ∀ p a, promisesToGod p a → bound p a) :
    ∃ a, promisesToGod religious a ∧ bound religious a := ⟨work, promise, fidelity religious work promise⟩

/-- II-II.186.7, co. Aquinas gives a threefold account of what the religious offers. Each named vow corresponds to a distinct domain and together they exhaust this division. -/
inductive VowOfProfession where
  | poverty | chastity | obedience
  deriving DecidableEq

inductive OfferingOfProfession where
  | property | bodilyUse | selfDirection
  deriving DecidableEq

def offering : VowOfProfession → OfferingOfProfession
  | .poverty => .property
  | .chastity => .bodilyUse
  | .obedience => .selfDirection

theorem the_three_vows_address_possessions_bodily_use_and_self_direction :
    (∀ a b, offering a = offering b → a = b) ∧ (∀ d, ∃ v, offering v = d) := by
  constructor
  · intro a b
    cases a <;> cases b <;> simp [offering]
  · intro d
    cases d with
    | property => exact ⟨.poverty, rfl⟩
    | bodilyUse => exact ⟨.chastity, rfl⟩
    | selfDirection => exact ⟨.obedience, rfl⟩

/-- II-II.186.8, co.. One of Aquinas’s three comparisons gives obedience precedence because it offers the directing will itself. -/
theorem obedience_can_reach_the_will_through_which_other_offerings_are_made
    {V : Type}
    (offersWill offersExternalGoods ranksPrior : V → Prop)
    (obedience poverty : V)
    (interior : offersWill obedience)
    (exterior : offersExternalGoods poverty)
    (ranking : ∀ v, offersWill v → ranksPrior v) :
    ranksPrior obedience ∧ offersExternalGoods poverty := ⟨ranking obedience interior, exterior⟩

/-- II-II.186.9, co.. Aquinas distinguishes a direction for training from an act separately commanded or binding by the vow. -/
theorem the_presence_of_a_practice_in_a_rule_does_not_alone_make_every_lapse_grave
    {A : Type}
    (inRule expresslyCommanded breachesVow gravelyWrongThroughObedience : A → Prop)
    (lapse : A)
    (customary : inRule lapse)
    (noCommand : ¬ expresslyCommanded lapse)
    (noVow : ¬ breachesVow lapse)
    (onThisGround : ∀ a, gravelyWrongThroughObedience a → expresslyCommanded a ∨ breachesVow a) :
    ∃ a, inRule a ∧ ¬ gravelyWrongThroughObedience a := ⟨lapse, customary, fun h => (onThisGround lapse h).elim noCommand noVow⟩

/-- II-II.186.10, co.. Aquinas’s comparison of the same kind of external offense identifies a further fault in departing from a vowed commitment. -/
theorem violation_of_a_vow_can_add_a_second_ground_of_fault
    {A : Type}
    (primaryWrong breachesVow additionalFault : A → Prop)
    (deed : A)
    (ordinaryFault : primaryWrong deed)
    (specialObligation : breachesVow deed)
    (infidelity : ∀ a, breachesVow a → additionalFault a) :
    primaryWrong deed ∧ additionalFault deed := ⟨ordinaryFault, infidelity deed specialObligation⟩

end Aquinas.ReligiousProfession
