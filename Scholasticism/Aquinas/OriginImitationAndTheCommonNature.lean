import Scholasticism.Lombard.AncestralDisorderArguments
import Scholasticism.Aquinas.MoralOriginalTransmission

namespace Aquinas.OriginImitationAndTheCommonNature

/-- I–II.81.1 s.c., with Lombard II.30 c.4 and Augustine, De peccatorum meritis I.9. If Paul named the unique first exemplar of imitation he would have named the devil, whom Wisdom invokes. The step to origin further requires the proposed disjunction of readings. -/
theorem the_argument_from_adam_and_the_devil_requires_the_two_readings_to_exhaust_the_alternatives {Person : Type}
    (adam devil : Person)
    (namedSource : Person → Prop)
    (byImitation byOrigin : Prop)
    (paul : namedSource adam)
    (exemplar : byImitation → namedSource devil)
    (uniqueness : ∀ x y, namedSource x → namedSource y → x = y)
    (distinct : adam ≠ devil)
    (alternatives : byImitation ∨ byOrigin) :
    ¬ byImitation ∧ byOrigin := by
  have exclude := Lombard.pauls_choice_of_adam_conflicts_with_the_prince_augustine_expects_on_an_imitation_only_reading adam devil namedSource byImitation paul exemplar uniqueness distinct
  exact ⟨exclude, alternatives.resolve_left exclude⟩

/-- I–II.81.1 arg. 5, co. and ad 5. Aristotle’s person blind from birth is an example of a condition for which bare origin does not warrant personal blame. It shows why modeled transmission of a defect, even were the parent’s soul transmitted, does not yet explain fault. -/
theorem being_born_with_a_condition_supplies_no_personal_volition_of_that_condition {Person : Type}
    (child : Person)
    (bornWith personallyWilled personallyBlamed : Person → Prop)
    (birth : bornWith child)
    (involuntary : ¬ personallyWilled child)
    (blameRequiresWill : ∀ p, personallyBlamed p → personallyWilled p) :
    (bornWith child ∧ ¬ personallyBlamed child) ∧ ¬ (∀ p, bornWith p → personallyBlamed p) := by
  have exempt : ¬ personallyBlamed child := fun h => involuntary (blameRequiresWill _ h)
  exact ⟨⟨birth,exempt⟩,fun rule => exempt (rule _ birth)⟩

/-- I–II.81.1 co., ad 1 and ad 5. Distinguish the child’s reception of the common nature, the will of its first principle, and the child’s own authorship of a personal act. These distinct premises articulate Aquinas’s account of voluntariness through the head. -/
theorem the_inherited_disorder_and_participation_in_a_head_do_not_make_the_child_the_author_of_the_act {Nature Person : Type}
    (first child : Person)
    (nature : Nature)
    (receives : Person → Nature → Prop)
    (deprived : Nature → Prop)
    (inherited personalAct headAct : Person → Prop)
    (memberOf : Person → Person → Prop)
    (throughHead : Person → Prop)
    (generation : receives child nature)
    (firstLoss : deprived nature)
    (propagation : ∀ p n, receives p n → deprived n → inherited p)
    (headWilled : headAct first)
    (membership : memberOf child first)
    (headship : ∀ p h, memberOf p h → headAct h → inherited p → throughHead p)
    (noPersonalAct : ¬ personalAct child) :
    inherited child ∧ throughHead child ∧ ¬ personalAct child := by
  have received := Aquinas.MoralOriginalTransmission.the_disorder_of_shared_nature_reaches_its_recipients receives deprived inherited child nature generation firstLoss propagation
  exact ⟨received,headship _ _ membership headWilled received,noPersonalAct⟩

/-- I–II.81.1 arg. 1 and ad 1. Ezekiel’s just son is spared. Aquinas reads the rule as excluding punishment for a parent’s sin where the child has no share in the fault. That rule alone leaves undecided how a share can arise. -/
theorem ezekiels_exclusion_of_punishment_for_anothers_fault_leaves_the_case_of_actual_participation_open {Person : Type}
    (justSon participant : Person)
    (shares punishedForFathersFault : Person → Prop)
    (prophet : ∀ p, ¬ shares p → ¬ punishedForFathersFault p)
    (justCase : ¬ shares justSon)
    (shared : shares participant) :
    ¬ punishedForFathersFault justSon ∧ ¬ (∀ p, ¬ shares p) := by
  exact ⟨prophet _ justCase,fun none => none _ shared⟩

/-- I–II.81.1 arg. 2, ad 2. The generation of a person and the production of the rational soul have different causal conditions for Aquinas. Disposition toward the soul suffices for the stated account of receiving nature. -/
theorem a_moving_cause_can_dispose_toward_a_rational_soul_without_producing_that_soul {Cause Person : Type}
    (origin : Cause)
    (child : Person)
    (generates prepares directlyCausesSoul : Cause → Person → Prop)
    (receivesHumanNature : Person → Prop)
    (generation : generates origin child)
    (disposition : ∀ c p, generates c p → prepares c p)
    (creation : ¬ directlyCausesSoul origin child)
    (communication : ∀ c p, generates c p → prepares c p → receivesHumanNature p) :
    receivesHumanNature child ∧ prepares origin child ∧ ¬ (∀ c p, prepares c p → directlyCausesSoul c p) := by
  have ready := disposition _ _ generation
  exact ⟨communication _ _ generation ready,ready,fun rule => creation (rule _ _ ready)⟩

/-- I–II.81.1 arg. 3 and ad 3. Aquinas distinguishes the power to communicate a human nature from actually being a subject possessing the rational capacity for fault. The premise about the deprived nature remains explicitly theological. -/
theorem what_communicates_a_nature_need_not_itself_be_a_subject_of_moral_fault {Person Source : Type}
    (source : Source)
    (child : Person)
    (communicates : Source → Person → Prop)
    (activeRational bearsFault : Source → Prop)
    (inheritsCondition : Person → Prop)
    (origin : communicates source child)
    (notRational : ¬ activeRational source)
    (faculty : ∀ x, bearsFault x → activeRational x)
    (transmission : ∀ s p, communicates s p → inheritsCondition p) :
    inheritsCondition child ∧ ¬ bearsFault source ∧ ¬ (∀ s p, communicates s p → bearsFault s) := by
  have lacks : ¬ bearsFault source := fun h => notRational (faculty _ h)
  exact ⟨transmission _ _ origin,lacks,fun rule => lacks (rule _ _ origin)⟩

/-- I–II.81.1 arg. 4 and ad 4. A comparative order of maturity transfers to a comparative order of causal power only under an additional monotonicity premise. Aquinas assigns propagation to the principle of generation and mature flesh to the existing person. -/
theorem power_in_generation_and_maturity_in_the_individual_can_have_different_orders {Stage : Type}
    (mature generative : Stage)
    (moreMature : Stage → Stage → Prop)
    (principleOfPropagation : Stage → Prop)
    (maturity : moreMature mature generative)
    (propagates : principleOfPropagation generative)
    (fixedToPerson : ¬ principleOfPropagation mature) :
    ¬ (∀ x y, moreMature x y → principleOfPropagation y → principleOfPropagation x) := by
  intro rule
  exact fixedToPerson (rule _ _ maturity propagates)

/-- I–II.81.1 co. The hand in the example has no separate rational willing. For Aquinas the member performs an act of a voluntary whole because the person wills and moves it. A community and a shared species illustrate unity but do not by themselves yield that imputation. -/
theorem a_members_deed_is_voluntary_under_the_will_moving_the_whole {Member Person : Type}
    (member : Member)
    (agent : Person)
    (belongs moves : Person → Member → Prop)
    (wills : Person → Prop)
    (memberWills imputedAsMember : Member → Prop)
    (part : belongs agent member)
    (motion : moves agent member)
    (choice : wills agent)
    (noSeparateWill : ¬ memberWills member)
    (attribution : ∀ p m, belongs p m → moves p m → wills p → imputedAsMember m) :
    imputedAsMember member ∧ ¬ (∀ m, imputedAsMember m → memberWills m) := by
  have imputed := attribution _ _ part motion choice
  exact ⟨imputed,fun rule => noSeparateWill (rule _ imputed)⟩

end Aquinas.OriginImitationAndTheCommonNature
