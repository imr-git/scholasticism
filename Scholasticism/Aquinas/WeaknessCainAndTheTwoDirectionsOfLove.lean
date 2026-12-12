import Scholasticism.Aquinas.AttentionAppearanceAndThePracticalRuleUnderPassion

namespace Aquinas.WeaknessCainAndTheTwoDirectionsOfLove

/-- I-II.77.3, arg. 1. The objection takes the local strength of a movement as a measure of the strength of the whole agent. -/
theorem the_force_of_a_passion_counts_against_weakness_only_if_strength_of_the_impulse_guarantees_strength_of_the_agents_governance
    {A : Type}
    (episode : A)
    (vehement weak : A → Prop)
    (passion : vehement episode)
    (identification : ∀ a, vehement a → ¬ weak a) :
    ¬ weak episode := identification _ passion

/-- I-II.77.3, ad 1. Aquinas’s analogy compares how far a movement exceeds natural or rational order with the ensuing impairment of operation. -/
theorem a_stronger_movement_outside_the_due_order_can_make_the_operating_subject_weaker
    {A : Type}
    (lesser greater : A)
    (disturbance impairment : A → Nat)
    (excess : disturbance lesser < disturbance greater)
    (effect : ∀ x y, disturbance x < disturbance y → impairment x < impairment y) :
    (disturbance lesser < disturbance greater ∧ impairment lesser < impairment greater) ∧ ¬ (∀ x y, disturbance x < disturbance y → impairment y ≤ impairment x) := by
  have i := effect _ _ excess
  exact ⟨⟨excess,i⟩,fun all => Nat.not_le_of_gt i (all _ _ excess)⟩

/-- I-II.77.3, arg. 2. Psalm 77:39 in the Latin Psalter supplies a reminder of bodily fragility. The objector transfers the image to the explanation of moral weakness. -/
theorem remembering_that_humans_are_flesh_locates_weakness_in_bodily_frailty_only_if_that_frailty_exhausts_the_relevant_comparison
    {P : Type}
    (flesh soul : P)
    (fragile relevant : P → Prop)
    (psalm : fragile flesh)
    (criterion : ∀ x, relevant x → x = flesh)
    (difference : soul ≠ flesh) :
    (fragile flesh ∧ ¬ relevant soul) := ⟨psalm,fun h => difference (criterion _ h)⟩

/-- I-II.77.3, ad 2. A person unable to carry out an act physically may be quite willing to act. The analogy concerns impairment of the relevant operation. -/
theorem bodily_infirmity_can_leave_a_will_ready_while_a_passion_can_hinder_its_exercise
    {A : Type}
    (sick passionate : A)
    (physicallyWeak ready impaired : A → Prop)
    (body : physicallyWeak sick ∧ ready sick)
    (mind : impaired passionate)
    (inconsistent : ∀ a, impaired a → ¬ ready a) :
    (physicallyWeak sick ∧ ¬ impaired sick) ∧ (impaired passionate ∧ ¬ ready passionate) := ⟨⟨body.1,fun h => inconsistent _ h body.2⟩,mind,inconsistent _ mind⟩

/-- I-II.77.3, arg. 3. The article reads Genesis as concerning control over one’s appetite. The further inference to immunity from weakness requires an additional premise. -/
theorem the_address_to_cain_excludes_weakness_only_if_what_a_person_can_rule_cannot_impede_the_rulers_exercise
    {P : Type}
    (cain : P)
    (canGovern impeded weak : P → Prop)
    (address : canGovern cain)
    (inference : ∀ p, canGovern p → ¬ impeded p)
    (criterion : ∀ p, weak p → impeded p) :
    ¬ weak cain := fun h => inference _ address (criterion _ h)

/-- I-II.77.3, ad 3. The reply preserves the agent’s power to assent or dissent while distinguishing the interference that makes that exercise difficult. -/
theorem the_capacity_to_withhold_assent_can_coexist_with_a_real_impediment_to_its_exercise
    {A : Type}
    (agent : A)
    (canRefuse obstructed automaticallyAssents : A → Prop)
    (facts : canRefuse agent ∧ obstructed agent)
    (distinction : ∀ a, canRefuse a → ¬ automaticallyAssents a) :
    (obstructed agent ∧ ¬ automaticallyAssents agent) ∧ ¬ (∀ a, canRefuse a → ¬ obstructed a) := ⟨⟨facts.2,distinction _ facts.1⟩,fun all => all _ facts.1 facts.2⟩

/-- I-II.77.3, s. c.. The counterauthority uses Cicero’s analogy. Tusculans IV.13–15 also distinguishes temporary movements from enduring dispositions. The comparison therefore leaves persistence open. -/
theorem a_disturbance_of_the_soul_can_prompt_the_comparison_with_illness_without_being_a_settled_disease_in_ciceros_technical_vocabulary
    {A : Type}
    (passion : A)
    (agitation disruptsReason illnessComparison settled : A → Prop)
    (moving : agitation passion ∧ ¬ settled passion)
    (impairment : ∀ a, agitation a → disruptsReason a)
    (analogy : ∀ a, disruptsReason a → illnessComparison a) :
    (illnessComparison passion ∧ ¬ settled passion) ∧ ¬ (∀ a, illnessComparison a → settled a) := by
  have i := analogy _ (impairment _ moving.1)
  exact ⟨⟨i,moving.2⟩,fun all => moving.2 (all _ i)⟩

/-- I-II.77.3, co.. In the analogy an eye that cannot see clearly is weak in its proper operation. The moral case is a disordered concupiscible or irascible movement that prevents due action. -/
theorem a_passion_counts_as_weakness_when_the_disordered_power_impedes_the_operation_rational_governance_calls_for
    {A : Type}
    (eye passion : A)
    (resists obstructed weak normalVision : A → Prop)
    (bodily : ¬ normalVision eye)
    (analogyForEye : ∀ a, ¬ normalVision a → obstructed a)
    (impulse : resists passion)
    (impairment : ∀ a, resists a → obstructed a)
    (analogy : ∀ a, obstructed a → weak a) :
    (obstructed eye ∧ weak eye) ∧ (obstructed passion ∧ weak passion) := by
  have p := Aquinas.MoralWeakness.weakness_is_the_impairment_of_due_governance resists obstructed weak passion impulse impairment analogy
  have eyeCase := analogyForEye _ bodily
  exact ⟨⟨eyeCase,analogy _ eyeCase⟩,impairment _ impulse,p⟩

/-- I-II.77.4, arg. 1. Leviticus 19:18 takes self-love as a measure for loving one’s neighbor. The objection treats this as an undifferentiated sense of self-love. -/
theorem the_levitical_command_excludes_self_love_as_a_cause_only_if_the_self_love_used_as_measure_is_identical_in_order_with_every_instance
    {L : Type}
    (measure : L)
    (due causesFault : L → Prop)
    (command : due measure)
    (principle : ∀ l, due l → ¬ causesFault l) :
    ¬ causesFault measure := principle _ command

/-- I-II.77.4, ad 1. Aquinas preserves due natural affection for one’s fitting good and assigns the causal claim to inordinate self-love. -/
theorem the_love_of_ones_due_good_and_the_love_that_leads_to_contempt_for_god_differ_in_order_while_both_are_self_love
    {L : Type}
    (fitting excessive : L)
    (lovesSelf due contempt : L → Prop)
    (paired : (lovesSelf fitting ∧ due fitting) ∧ (lovesSelf excessive ∧ contempt excessive))
    (order : ∀ l, contempt l → ¬ due l) :
    ((lovesSelf fitting ∧ due fitting) ∧ (lovesSelf excessive ∧ ¬ due excessive)) ∧ ¬ (∀ l, lovesSelf l → due l) := by
  have n := order _ paired.2.2
  exact ⟨⟨paired.1,paired.2.1,n⟩,fun all => n (all _ paired.2.1)⟩

/-- I-II.77.4, arg. 2. The Romans 7 gloss treats the prohibition of concupiscence as reaching every evil. The objection infers exclusivity because love and desire are distinct passions. -/
theorem attributing_every_fault_to_concupiscence_excludes_love_as_a_cause_only_if_the_nearer_movement_exhausts_the_causal_order
    {A P : Type}
    (act : A)
    (desire love : P)
    (causes : P → A → Prop)
    (first : causes desire act)
    (classes : desire ≠ love)
    (exclusivity : ∀ p q a, causes p a → causes q a → p = q) :
    ¬ causes love act := fun h => classes (exclusivity _ _ _ first h)

/-- I-II.77.4, ad 2. The object of concupiscence and the beneficiary of the desired good have different roles. Aquinas locates self-love in the beneficiary when a person wants the good for himself. -/
theorem desire_for_a_good_can_be_moved_by_love_for_the_person_for_whom_the_good_is_wanted
    {P G : Type}
    (person : P)
    (good : G)
    (desiresFor : P → G → P → Prop)
    (loves : P → P → Prop)
    (seeks : P → G → Prop)
    (pursuit : desiresFor person good person)
    (beneficiary : ∀ p g b, desiresFor p g b → loves p b)
    (objectOfDesire : ∀ p g b, desiresFor p g b → seeks p g) :
    loves person person ∧ seeks person good := ⟨beneficiary _ _ _ pursuit,objectOfDesire _ _ _ pursuit⟩

/-- I-II.77.4, arg. 3. The objector distinguishes love of a sought good and fear of an evil. One fear-motivated deed refutes an exclusively proximate account if fear and love must exclude one another at that level. -/
theorem the_psalms_two_motives_require_a_further_premise_to_exclude_a_common_source_in_love_of_self
    {A : Type}
    (frightened : A)
    (fear proximateLove : A → Prop)
    (caseOfFear : fear frightened)
    (separateMotives : ∀ a, fear a → ¬ proximateLove a) :
    ¬ (∀ a, proximateLove a) := fun all => separateMotives _ caseOfFear (all _)

/-- I-II.77.4, ad 3. Aquinas distinguishes loving wine or money as an object from loving the person for whom it is sought. Avoidance of threatened harm can share the latter source. -/
theorem both_pursuit_of_an_advantage_and_fear_of_losing_it_can_be_explained_by_love_for_the_intended_beneficiary
    {A : Type}
    (seeks flees lovesSelf : A → Prop)
    (division : ∀ a, seeks a ∨ flees a)
    (positive : ∀ a, seeks a → lovesSelf a)
    (negative : ∀ a, flees a → lovesSelf a) :
    ∀ a, lovesSelf a := fun a => (division a).elim (positive a) (negative a)

/-- I-II.77.4, arg. 4. The fourth objection appeals to wanting something for a friend as a distinct beneficiary. -/
theorem a_wrong_choice_for_a_friends_sake_excludes_self_love_only_if_a_motive_for_another_is_exclusive_of_every_self_regarding_motive
    {A : Type}
    (deed : A)
    (forFriend fromSelfLove : A → Prop)
    (friend : forFriend deed)
    (exclusive : ∀ a, forFriend a → ¬ fromSelfLove a) :
    ¬ (∀ a, fromSelfLove a) := fun all => exclusive _ friend (all _)

/-- I-II.77.4, ad 4. The reply uses likeness or identification in friendship to connect the two descriptions of motive. -/
theorem a_friend_counted_as_another_self_can_be_the_beneficiary_of_a_choice_accounted_for_under_self_love
    {P A : Type}
    (agent friend : P)
    (act : A)
    (otherSelf : P → P → Prop)
    (seeksFor motivatedAsForSelf : A → P → Prop)
    (friendship : otherSelf agent friend)
    (endOfAct : seeksFor act friend)
    (identification : ∀ a p q, otherSelf p q → seeksFor a q → motivatedAsForSelf a p) :
    seeksFor act friend ∧ motivatedAsForSelf act agent := ⟨endOfAct,identification _ _ _ friendship endOfAct⟩

/-- I-II.77.4, s. c.. City of God XIV.28 names the earthly city by the love making it. Aquinas calls it Babylon and adds a premise relating every sin to its city. -/
theorem augustines_two_cities_distinguish_self_love_reaching_contempt_for_god_from_an_unqualified_classification_of_every_self_regarding_affection
    {A : Type}
    (act : A)
    (sin earthly contemptuousLove : A → Prop)
    (caseOfSin : sin act)
    (participation : ∀ a, sin a → earthly a)
    (reading : ∀ a, earthly a → contemptuousLove a) :
    earthly act ∧ contemptuousLove act := by
  have e := participation _ caseOfSin
  exact ⟨e,reading _ e⟩

/-- I-II.77.4, co.. The conversion to a changeable good provides the immediate positive account. Willing this good to oneself in disordered measure explains the sense of self-love in the conclusion. -/
theorem the_reference_of_an_inordinate_temporal_pursuit_to_one_for_whom_the_good_is_wanted_explains_the_self_love_in_the_act
    {A : Type}
    (act : A)
    (sin pursues appropriates : A → Prop)
    (fault : sin act)
    (conversion : ∀ a, sin a → pursues a)
    (relation : ∀ a, pursues a → appropriates a) :
    pursues act ∧ appropriates act := by
  have r := Aquinas.MoralWeakness.inordinate_self_love_underlies_the_appropriation_of_apparent_good sin pursues appropriates act fault conversion relation
  exact ⟨conversion _ fault,r⟩

end Aquinas.WeaknessCainAndTheTwoDirectionsOfLove
