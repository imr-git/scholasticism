import Scholasticism.Aquinas.TheStoneTheLyrePlayerAndTheMovedMover
import Scholasticism.Lombard.FirstEvilAndPrivationArguments
import Scholasticism.Aquinas.MoralWounds
import Scholasticism.Aquinas.NaturalKnowledgeRevealedSignsAndKnowledgeThroughLove
import Scholasticism.Aquinas.TheSevenMotivesAndGregorysOrderingOfTheVices

namespace Aquinas.TheWoundedTravellerAndThreeSensesOfNaturalGood

/-- I-II.85.1, arg. 1. The argument appeals to Dionysius on retained angelic goods and compares the gravity of offenses. The comparison needs a transfer principle for whichever goods are in view. -/
theorem transferring_the_impairment_rule_from_an_angel_to_a_human_would_preserve_all_the_goods_only_if_the_rule_covered_them_all
    {G : Type}
    (intactAngel intactHuman : G → Prop)
    (sameOrLess : Prop)
    (preserved : ∀ g, intactAngel g)
    (grade : sameOrLess)
    (transfer : ∀ g, sameOrLess → intactAngel g → intactHuman g) :
    ∀ g, intactHuman g := fun g => transfer g grade (preserved g)

/-- I-II.85.1, ad 1. Dionysius affirms continued gifts and speaks of the demons’ diminished vision of the good. The reply restricts what remains intact to the first sense of natural good. -/
theorem the_persistence_of_being_life_and_intelligence_in_the_dionysian_demons_allows_a_failure_to_exercise_the_capacity_for_good
    {P K : Type}
    (fallen : P)
    (gift fact : K)
    (received retains knows : P → K → Prop)
    (attends hasBeing lives : P → Prop)
    (gifted : received fallen gift)
    (preservation : ∀ p g, received p g → retains p g)
    (act : ∀ p, retains p gift → knows p fact)
    (defect : ¬ attends fallen)
    (being : hasBeing fallen)
    (life : lives fallen) :
    (hasBeing fallen ∧ lives fallen) ∧ (∃ f, knows fallen f) ∧ ¬ (∀ p f, knows p f → attends p) := by
  have r := Aquinas.Prima.a_retained_natural_intellectual_gift_gives_an_instance_of_truth_even_when_the_will_no_longer_attends_to_its_good P K fallen gift fact received retains knows attends gifted preservation act defect
  exact ⟨⟨being,life⟩,r⟩

/-- I-II.85.1, arg. 2. The objection compares the substance through a change of accidents with nature through voluntary action. The argument reaches exactly the item treated as invariant. -/
theorem a_preexisting_subject_can_be_shielded_from_subsequent_change_if_every_earlier_constituent_is_assumed_invariant
    {S : Type}
    (nature action : S)
    (prior : S → S → Prop)
    (changes : S → Prop)
    (precedence : prior nature action)
    (act : changes action)
    (invariant : ∀ x y, prior x y → changes y → ¬ changes x) :
    ¬ changes nature := invariant _ _ precedence act

/-- I-II.85.1, ad 2. The same natural subject may be differently disposed with respect to an action. The changing item is a relation to a term. -/
theorem identity_of_the_subject_across_two_acts_does_not_force_identity_of_its_orientation_toward_the_end
    {T P : Type}
    (earlier later : T)
    (bearer : T → P)
    (ready : T → Prop)
    (persists : bearer earlier = bearer later)
    (earlierReady : ready earlier)
    (obstacle : ¬ ready later) :
    (bearer earlier = bearer later ∧ earlier ≠ later) ∧ ¬ (∀ t u, bearer t = bearer u → (ready t ↔ ready u)) := ⟨⟨persists,fun eq => obstacle (eq ▸ earlierReady)⟩,fun all => obstacle ((all _ _ persists).mp earlierReady)⟩

/-- I-II.85.1, arg. 3. The objector treats agent and patient as the same principle. This rule does not exclude receiving an effect through another power of the same person. -/
theorem excluding_self_action_in_one_respect_excludes_diminution_only_if_the_agent_and_recipient_of_every_effect_are_that_same_principle
    {P : Type}
    (agent : P)
    (actsOn : P → P → Prop)
    (diminished : P → Prop)
    (different : ∀ p, ¬ actsOn p p)
    (same : ∀ p, diminished p → actsOn p p) :
    ¬ diminished agent := fun h => different _ (same _ h)

/-- I-II.85.1, ad 3. The reply invokes the formation of habits. An active and a receptive principle can belong to one human agent, so a personal act can change the agent’s disposition. -/
theorem a_person_can_be_changed_through_one_power_being_moved_by_another_even_though_the_receiving_power_cannot_actualize_itself_in_the_same_respect
    {P R A : Type}
    (moves : P → P → R → Prop)
    (actual potential : P → R → Prop)
    (owner : P → A)
    (guide recipient : P)
    (respect : R)
    (disposed : P → Prop)
    (one : owner guide = owner recipient)
    (act : moves guide recipient respect)
    (transition : ∀ p q r, moves p q r → actual p r ∧ potential q r)
    (exclusive : ∀ p r, actual p r → ¬ potential p r)
    (habituation : ∀ p q r, moves p q r → disposed q) :
    (guide ≠ recipient ∧ (∃ p q, owner p = owner q ∧ moves p q respect) ∧ ¬ moves recipient recipient respect) ∧ disposed recipient := by
  have r := Aquinas.TheStoneTheLyrePlayerAndTheMovedMover.distinct_principles_of_one_person_can_move_one_another_without_same_respect_self_actualization moves actual potential owner guide recipient respect one act transition exclusive
  exact ⟨r,habituation _ _ _ act⟩

/-- I-II.85.1, arg. 4. The objection requires an efficient action to find the receiving subject potential for the very quality in which it is already actual. -/
theorem an_accident_cannot_produce_itself_in_its_already_actual_subject_by_the_same_efficient_transition
    {S Q : Type}
    (subject : S)
    (quality : Q)
    (actual potential efficientlyIntroduces : S → Q → Prop)
    (present : actual subject quality)
    (exclusivity : ∀ s q, actual s q → ¬ potential s q)
    (transition : ∀ s q, efficientlyIntroduces s q → potential s q) :
    ¬ efficientlyIntroduces subject quality := fun h => exclusivity _ _ present (transition _ _ h)

/-- I-II.85.1, ad 4. The act can be described as out of order by the disorder present in it. The later disposition of the person is explained by an object moving appetite, with appetite influencing another power. -/
theorem formal_disorder_in_the_act_and_the_efficient_motion_of_another_power_give_different_explanations_of_diminution
    {A P : Type}
    (act : A)
    (appetite will : P)
    (defective formallyDisordered : A → Prop)
    (moved : P → Prop)
    (affects : P → P → Prop)
    (form : defective act)
    (denomination : ∀ a, defective a → formallyDisordered a)
    (objectMotion : moved appetite)
    (interaction : affects appetite will)
    (reception : ∀ p q, moved p → affects p q → moved q) :
    formallyDisordered act ∧ moved will := ⟨denomination _ form,reception _ _ objectMotion interaction⟩

/-- I-II.85.1, s. c.. Luke distinguishes stripping and wounding. Bede explains retained reason, and Lombard’s two classes of good distinguish the injury from loss of the gift. Aquinas infers diminution of a natural good. -/
theorem the_wounded_travellers_retained_power_of_reason_allows_a_diminution_of_natural_good_without_losing_the_wounded_power
    {G : Type}
    (gift reason : G)
    (before after injured natural diminished : G → Prop)
    (original : before gift ∧ before reason)
    (robbery : ¬ after gift)
    (wound : injured reason)
    (remains : after reason)
    (rational : natural reason)
    (damage : ∀ g, natural g → injured g → diminished g) :
    ((∃ lost retained, before lost ∧ ¬ after lost ∧ after retained ∧ lost ≠ retained) ∧ ¬ (∀ g, injured g → ¬ after g)) ∧ (natural reason ∧ after reason ∧ diminished reason) := by
  have r := Lombard.the_wounded_traveler_reading_distinguishes_the_loss_of_a_gift_from_the_injury_of_a_remaining_natural_power gift reason before after injured original robbery wound remains
  exact ⟨r.2.2,⟨rational,remains,damage _ rational wound⟩⟩

/-- I-II.85.1, co.. Aquinas separates constitutive nature, inclination toward virtuous action and the gift originally given to the nature. Only the middle term is diminished through a contrary habit. -/
theorem the_integrity_of_constitutive_principles_the_weakening_of_readiness_and_the_loss_of_original_justice_have_three_distinct_logical_scopes
    {A : Type}
    (act : A)
    (sins inclinesContrary lessReady : A → Prop)
    (intellectSurvives justiceRetained : Prop)
    (wrong : sins act)
    (practice : ∀ a, sins a → inclinesContrary a)
    (opposition : ∀ a, inclinesContrary a → lessReady a)
    (principle : intellectSurvives)
    (originalLoss : ¬ justiceRetained) :
    intellectSurvives ∧ lessReady act ∧ ¬ justiceRetained := by
  have r := Aquinas.MoralWounds.contrary_practice_weakens_inclination_to_virtue sins inclinesContrary lessReady act wrong practice opposition
  exact ⟨principle,r,originalLoss⟩

end Aquinas.TheWoundedTravellerAndThreeSensesOfNaturalGood
