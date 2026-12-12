import Scholasticism.Aquinas.MoralWeakness
import Scholasticism.Aquinas.IgnoranceMercyAndTheScopeOfTheRomanGloss

namespace Aquinas.AttentionAppearanceAndThePracticalRuleUnderPassion

/-- I-II.77.1, arg. 1. The objection reasons from a passive power’s relation to its proper object. It needs exclusivity to extend the inference to every mode of influence. -/
theorem a_passion_that_is_not_the_wills_proper_object_cannot_move_it_in_the_same_manner_as_that_object
    {P : Type}
    (passion : P)
    (proper moves : P → Prop)
    (difference : ¬ proper passion)
    (exclusive : ∀ p, moves p → proper p) :
    ¬ moves passion := fun h => difference (exclusive _ h)

/-- I-II.77.1, ad 1. The formal object is a good apprehended by reason. An alteration in appraisal therefore explains an indirect effect. -/
theorem altering_the_judgment_by_which_a_good_is_presented_can_move_will_without_making_passion_the_object_of_will
    {P : Type}
    (passion : P)
    (changesJudgment properObject indirect : P → Prop)
    (judgment : changesJudgment passion)
    (objectDistinct : ¬ properObject passion)
    (mediation : ∀ p, changesJudgment p → indirect p) :
    (indirect passion ∧ ¬ properObject passion) ∧ ¬ (∀ p, indirect p → properObject p) := by
  have i := mediation _ judgment
  exact ⟨⟨i,objectDistinct⟩,fun all => objectDistinct (all _ i)⟩

/-- I-II.77.1, arg. 2. The objector takes the order between rational and sensitive appetite, likened to the motions of spheres, as a universal exclusion of inverse influence. -/
theorem the_superior_movers_rule_blocks_the_inverse_relation_only_in_the_kind_of_motion_to_which_the_rule_applies
    {P : Type}
    (will appetite : P)
    (superior moves : P → P → Prop)
    (order : superior will appetite)
    (exclusion : ∀ x y, superior x y → ¬ moves y x) :
    ¬ moves appetite will := exclusion _ _ order

/-- I-II.77.1, ad 2. Aquinas preserves the direction of direct governance while admitting indirect effects of the lower power. -/
theorem the_higher_appetite_can_direct_sense_while_a_sensory_state_indirectly_changes_the_higher_appetites_operation
    {P : Type}
    (will sense : P)
    (governs directs affectsAttention influences : P → P → Prop)
    (hierarchy : governs will sense ∧ ¬ directs sense will)
    (sensory : affectsAttention sense will)
    (bridge : ∀ x y, affectsAttention x y → influences x y) :
    (governs will sense ∧ influences sense will) ∧ ¬ (∀ x y, influences x y → directs x y) := by
  have i := bridge _ _ sensory
  exact ⟨⟨hierarchy.1,i⟩,fun all => hierarchy.2 (all _ _ i)⟩

/-- I-II.77.1, arg. 3. The third objection locates sense appetite in an organ and treats intellective appetite as independent of a bodily organ. -/
theorem the_material_organ_argument_excludes_direct_motion_of_an_immaterial_power_under_its_stated_causal_restriction
    {P : Type}
    (sense will : P)
    (embodied immaterial : P → Prop)
    (moves : P → P → Prop)
    (powers : embodied sense ∧ immaterial will)
    (rule : ∀ p q, embodied p → immaterial q → ¬ moves p q) :
    ¬ moves sense will := rule _ _ powers.1 powers.2

/-- I-II.77.1, s. c.. The words about the elder’s heart belong to Daniel’s examination of false testimony in Daniel 13:56. The inference asserts the possibility of a disordered judgment under desire. -/
theorem daniels_rebuke_to_the_second_elder_in_susannas_case_supplies_an_instance_of_desire_perverting_judgment
    {P : Type}
    (elder : P)
    (desire falseJudgment desireMisleads : P → Prop)
    (rebuke : desireMisleads elder)
    (witness : ∀ p, desireMisleads p → desire p ∧ falseJudgment p) :
    (∃ p, desire p ∧ falseJudgment p) ∧ ¬ (∀ p, desireMisleads p → ¬ falseJudgment p) := by
  have w := witness _ rebuke
  exact ⟨⟨elder,w⟩,fun all => all _ rebuke w.2⟩

/-- I-II.77.1, co.. Aquinas distinguishes the distraction of the powers sharing one soul from a changed apprehension of the object through imagination and particular evaluation. -/
theorem absorbed_attention_and_an_altered_estimate_provide_two_indirect_routes_from_sensible_passion_to_willing
    {A : Type}
    (distracted misled : A)
    (attentionTaken freeForReason fixed estimate willInfluenced : A → Prop)
    (absorption : attentionTaken distracted)
    (limitedFocus : ∀ a, attentionTaken a → ¬ freeForReason a)
    (imagination : fixed misled)
    (evaluation : ∀ a, fixed a → estimate a)
    (practical : ∀ a, estimate a → willInfluenced a) :
    (attentionTaken distracted ∧ ¬ freeForReason distracted) ∧ (estimate misled ∧ willInfluenced misled) := by
  have w := Aquinas.MoralWeakness.passion_can_move_the_will_through_judgment fixed estimate willInfluenced misled imagination evaluation practical
  exact ⟨⟨absorption,limitedFocus _ absorption⟩,evaluation _ imagination,w⟩

/-- I-II.77.2, arg. 1. The objection transfers comparative epistemic strength into an unqualified rule about overcoming a judgment in action. -/
theorem a_rank_order_of_certainty_would_protect_knowledge_from_passion_only_if_certainty_guaranteed_command_over_action
    {P : Type}
    (knowledge passion : P)
    (stronger prevails : P → P → Prop)
    (order : stronger knowledge passion)
    (purported : ∀ x y, stronger x y → ¬ prevails y x) :
    ¬ prevails passion knowledge := purported _ _ order

/-- I-II.77.2, ad 1. Actions concern singulars. The general knowledge may remain firm when its needed application is absent. -/
theorem the_certainty_of_a_universal_rule_does_not_remove_the_need_for_a_singular_judgment_before_it_guides_this_act
    {A : Type}
    (person : A)
    (certain applies guides : A → Prop)
    (knowledge : certain person)
    (blocked : ¬ applies person)
    (requires : ∀ a, guides a → applies a) :
    (certain person ∧ ¬ guides person) ∧ ¬ (∀ a, certain a → guides a) := by
  have n := fun h => blocked (requires person h)
  exact ⟨⟨knowledge,n⟩,fun all => n (all _ knowledge)⟩

/-- I-II.77.2, arg. 2. The objection treats an appearance to reason as sufficient knowledge of the good in the relevant respect. -/
theorem apparent_goodness_excludes_a_choice_against_knowledge_only_if_every_particular_appearance_agrees_with_the_universal_judgment
    {O : Type}
    (chosen apparent agrees : O → Prop)
    (will : ∀ x, chosen x → apparent x)
    (identification : ∀ x, apparent x → agrees x) :
    ∀ x, chosen x → agrees x := fun x h => identification x (will x h)

/-- I-II.77.2, ad 2. The particular appearance is variable with the passion. The universal rule retained by the person can give a different judgment. -/
theorem an_object_that_seems_good_under_passion_can_still_fall_under_a_universal_rule_prohibiting_it
    {O : Type}
    (deed : O)
    (underPassion seemsGood forbidden : O → Prop)
    (influence : underPassion deed)
    (judgment : ∀ x, underPassion x → seemsGood x)
    (standard : forbidden deed) :
    (seemsGood deed ∧ forbidden deed) ∧ ¬ (∀ x, seemsGood x → ¬ forbidden x) := by
  have a := judgment _ influence
  exact ⟨⟨a,standard⟩,fun all => all _ a standard⟩

/-- I-II.77.2, arg. 3. The objection concerns simultaneous contradictory opinions in act. A universal affirmative and a counterinstance cannot both be true. -/
theorem two_actual_judgments_cannot_jointly_affirm_a_universal_and_its_particular_contradictory
    {O : Type}
    (witness : O)
    (p : O → Prop)
    (negative : ¬ p witness) :
    ¬ (∀ x, p x) := fun all => negative (all _)

/-- I-II.77.2, ad 3. Aquinas places the universal in habit and the contrary singular appearance in act, while excluding simultaneous contrary actual judgments. -/
theorem retaining_the_universal_habit_and_currently_judging_a_particular_falsely_does_not_require_two_conflicting_actual_judgments
    {A : Type}
    (agent : A)
    (habitual activeUniversal contraryActual : A → Prop)
    (retention : habitual agent)
    (mistaken : contraryActual agent)
    (inconsistent : ∀ a, contraryActual a → ¬ activeUniversal a) :
    (habitual agent ∧ ¬ activeUniversal agent) ∧ ¬ (∀ a, habitual a → activeUniversal a) := by
  have n := inconsistent _ mistaken
  exact ⟨⟨retention,n⟩,fun all => n (all _ retention)⟩

/-- I-II.77.2, arg. 4. The objection invokes the principle in Posterior Analytics I.1. The mule example itself occurs in Prior Analytics II.21, which distinguishes possessing two premises from considering them jointly. The biological statement is a stated premise of the example. -/
theorem the_mule_syllogism_yields_a_singular_conclusion_when_the_universal_rule_and_the_animals_membership_are_both_applied
    {A : Type}
    (animal : A)
    (mule sterile : A → Prop)
    (universal : ∀ x, mule x → sterile x)
    (minor : mule animal) :
    sterile animal := universal animal minor

/-- I-II.77.2, ad 4. Aquinas supplies two rival practical universals. The agent subsumes the present act under the pleasant and draws its conclusion while passion prevents actual application of the prohibitory premise. -/
theorem the_alternative_rule_of_pursuing_pleasure_can_supply_the_major_premise_actually_used_while_the_prohibitory_major_is_retained_but_not_applied
    {A : Type}
    (act : A)
    (forbidden pleasant pursued appliesProhibition : A → Prop)
    (twoDescriptions : forbidden act ∧ pleasant act)
    (blocked : ¬ appliesProhibition act)
    (appetiteRule : ∀ a, pleasant a → pursued a) :
    (forbidden act ∧ pursued act ∧ ¬ appliesProhibition act) ∧ ¬ (∀ a, forbidden a → appliesProhibition a) := ⟨⟨twoDescriptions.1,appetiteRule _ twoDescriptions.2,blocked⟩,fun all => blocked (all _ twoDescriptions.1)⟩

/-- I-II.77.2, arg. 5. The objection appeals to speech as a sign of what is in the soul and to the incontinent agent’s actual words. -/
theorem uttering_the_prohibition_would_prove_actual_assent_only_if_each_utterance_reliably_signified_a_present_judgment
    {A : Type}
    (agent : A)
    (utters judges : A → Prop)
    (words : utters agent)
    (uniformSign : ∀ a, utters a → judges a) :
    judges agent := uniformSign _ words

/-- I-II.77.2, ad 5. The comparison with a drunk person reciting weighty sayings distinguishes possession or repetition of words from the judgment directing the current act. -/
theorem reciting_a_sound_proposition_without_currently_judging_its_content_breaks_the_inference_from_utterance_to_practical_assent
    {A : Type}
    (speaker : A)
    (utters weighs endorses : A → Prop)
    (recital : utters speaker ∧ ¬ weighs speaker)
    (condition : ∀ a, endorses a → weighs a) :
    (utters speaker ∧ ¬ endorses speaker) ∧ ¬ (∀ a, utters a → endorses a) := by
  have n := fun h => recital.2 (condition speaker h)
  exact ⟨⟨recital.1,n⟩,fun all => n (all _ recital.1)⟩

/-- I-II.77.2, s. c.. The counterargument uses Romans 7:23 and the interpretation linking the law in the members to concupiscence. Its conclusion is conflict with the law of the mind. -/
theorem pauls_law_in_the_members_provides_the_conflict_case_once_concupiscence_is_identified_as_a_passion
    {P : Type}
    (movement : P)
    (lawInMembers concupiscence passion opposesMind : P → Prop)
    (paul : lawInMembers movement ∧ opposesMind movement)
    (reading : ∀ p, lawInMembers p → concupiscence p)
    (species : ∀ p, concupiscence p → passion p) :
    (passion movement ∧ opposesMind movement) ∧ ¬ (∀ p, passion p → ¬ opposesMind p) := by
  have c := species _ (reading _ paul.1)
  exact ⟨⟨c,paul.2⟩,fun all => all _ c paul.2⟩

/-- I-II.77.2, co.. Aquinas accepts that a wrong must appear good in some respect. He rejects the Socratic inference that settled knowledge always governs action and distinguishes habitual possession from actual consideration. -/
theorem habitual_knowledge_of_a_prohibition_can_survive_both_the_loss_of_its_particular_application_and_the_attraction_of_an_apparent_good
    {A : Type}
    (agent : A)
    (knows disturbed applies appearance choice : A → Prop)
    (habit : knows agent)
    (interference : disturbed agent)
    (impediment : ∀ a, disturbed a → ¬ applies a)
    (seeming : appearance agent)
    (election : ∀ a, appearance a → disturbed a → choice a) :
    (knows agent ∧ choice agent ∧ ¬ applies agent) ∧ ¬ (∀ a, knows a → applies a) := by
  have n := Aquinas.MoralWeakness.knowledge_in_habit_does_not_entail_particular_application knows disturbed applies agent habit interference impediment
  exact ⟨⟨habit,election _ seeming interference,impediment _ interference⟩,n⟩

end Aquinas.AttentionAppearanceAndThePracticalRuleUnderPassion
