import Scholasticism.Lombard.PrideAndInitialKnowledgeArguments
import Scholasticism.Aquinas.ImageAndInnocence
import Scholasticism.Aquinas.FirstInAversionLastInReturnAndGregorysQueenOfVicesDisputed

namespace Aquinas.TheOrderOfSuggestionDesireBeliefAndActionInGenesisDisputed

/-- II-II.163.1, arg. 1. Romans 5 identifies the disobedience by which the many were constituted sinners. The earlier account of the Genesis act makes room for a prior interior aspiration. Naming one deed by its outward character leaves its inward order open. -/
theorem pauls_identification_of_disobedience_does_not_establish_that_the_exterior_disobedience_was_the_first_disorder
    {A : Type}
    (exceeding pride beforeBreach : A → Prop)
    (motive : A)
    (internal : exceeding motive)
    (kind : ∀ a, exceeding a → pride a)
    (prior : beforeBreach motive) :
    ∃ a, pride a ∧ beforeBreach a := Aquinas.FirstFaultAndPride.an_inward_disorder_can_precede_the_outward_act_of_disobedience exceeding pride beforeBreach motive internal kind prior

/-- II-II.163.1, arg. 2. The objection appeals to Ambrose’s comparison with Christ’s temptation concerning bread in Matthew 4. Lombard’s distinction applies directly to an unaccepted suggestion. A parallel in what was first proposed cannot by itself transfer the order of guilty assent. -/
theorem the_first_external_temptation_does_not_by_itself_supply_a_first_culpable_assent
    {P : Type}
    (hearer : P)
    (hears consents guilty : P → Prop)
    (suggestion : hears hearer)
    (resistance : ¬ consents hearer)
    (responsibility : ∀ p, guilty p → consents p) :
    (¬ guilty hearer) ∧ ¬ (∀ p, hears p → guilty p) := Lombard.an_unconsented_suggestion_does_not_entail_the_sin_of_the_person_tempted hearer hears consents guilty suggestion resistance responsibility

/-- II-II.163.1, arg. 3. The Genesis promise names knowledge. Treating curiosity as the first disorder additionally assumes that knowledge was desired for itself and no higher aim explains the desire. Two different things can be sought under means and end. -/
theorem promising_knowledge_does_not_settle_whether_knowing_or_superiority_was_the_ultimate_end
    {G : Type}
    (offered desired : G → Prop)
    (soughtFor : G → G → Prop)
    (knowledge excellence : G)
    (promise : offered knowledge)
    (motive : desired excellence)
    (order : soughtFor knowledge excellence)
    (distinction : knowledge ≠ excellence) :
    ∃ x y, offered x ∧ desired y ∧ soughtFor x y ∧ x ≠ y := ⟨knowledge,excellence,promise,motive,order,distinction⟩

/-- II-II.163.1, arg. 4. The gloss on First Timothy 2 interprets deception as taking a false account of God’s prohibition for true. Its wording can be found in Lombard’s Magna glossatura on 1 Timothy 2:14 and in Sentences II.22 c.3 §4, which transmits the Augustinian passage. The presence of error leaves open a prior desire favoring the misleading account. -/
theorem a_false_belief_reported_in_the_reading_of_first_timothy_does_not_prove_there_was_no_earlier_desire
    {E : Type}
    (earlier : E → E → Prop)
    (wronglyBelieved disorderedDesire : E → Prop)
    (belief appetite : E)
    (gloss : wronglyBelieved belief)
    (motive : disorderedDesire appetite)
    (antecedent : earlier appetite belief) :
    ∃ b m, wronglyBelieved b ∧ disorderedDesire m ∧ earlier m b := ⟨belief,appetite,gloss,motive,antecedent⟩

/-- II-II.163.1, s. c.. The contrary joins Sirach on the beginning of sin to Romans on its entry through one man. The previous chapter allows formal priority without temporal priority in general. The Genesis argument accordingly requires the additional premise of the first state’s interior order. -/
theorem the_combination_of_sirach_and_romans_needs_a_ground_for_applying_formal_priority_to_this_first_act
    {A : Type}
    (firstByForm firstInTime : A → Prop)
    (pride : A)
    (principle : firstByForm pride)
    (distinction : ¬ firstInTime pride) :
    ¬ (∀ a, firstByForm a → firstInTime a) := Aquinas.PrideAndItsCausality.priority_in_the_order_of_aversion_is_distinct_from_priority_in_time firstByForm firstInTime pride principle distinction

/-- II-II.163.1, ad 1. The reply takes disobedience to have been willed for the sake of an excellence already desired. The earlier choice of end then supplies a prior fault even though the resulting deed is rightly described as disobedience. -/
theorem when_disobedience_is_chosen_for_an_inordinate_end_its_exterior_description_does_not_give_it_priority_over_the_end
    {A : Type}
    (chosenFor earlier : A → A → Prop)
    (disobedience excellence : A)
    (means : chosenFor disobedience excellence)
    (endPriority : ∀ a b, chosenFor a b → earlier b a)
    (asymmetric : ∀ a b, earlier a b → ¬ earlier b a) :
    earlier excellence disobedience ∧ ¬ earlier disobedience excellence := have e := endPriority _ _ means; ⟨e,asymmetric _ _ e⟩

/-- II-II.163.1, ad 2. Aquinas retains the appeal of the food in Genesis 3:6 and assigns precedence to seeking the likeness promised in verse 5. The explanation of how a later attraction moved the person does not entail priority over the preceding aspiration. -/
theorem the_good_appearance_of_food_in_genesis_can_supply_a_later_motive_for_eating
    {E : Type}
    (encourages earlier : E → E → Prop)
    (promise appetite eating : E)
    (fruit : encourages appetite eating)
    (sequence : earlier promise appetite)
    (asymmetric : ∀ a b, earlier a b → ¬ earlier b a) :
    encourages appetite eating ∧ ¬ earlier appetite promise := ⟨fruit,asymmetric _ _ sequence⟩

/-- II-II.163.1, ad 3. In the serpent’s utterance the promise of being like gods is followed by knowledge of good and evil. Aquinas takes the former as the end for which knowledge is sought. The reasoning requires his interpretation of the relation of the clauses in addition to their verbal order. -/
theorem a_promised_knowledge_can_be_desired_as_a_means_to_superiority
    {G : Type}
    (clauseBefore pursuedFor : G → G → Prop)
    (likeness knowledge : G)
    (wording : clauseBefore likeness knowledge)
    (explanation : pursuedFor knowledge likeness)
    (noSelfMeans : ∀ g, ¬ pursuedFor g g) :
    clauseBefore likeness knowledge ∧ knowledge ≠ likeness := ⟨wording,fun e => noSelfMeans _ (e ▸ explanation)⟩

theorem a_proud_choice_can_follow_the_suggestion_and_precede_belief_and_the_outward_deed (suggestion pride belief deed : Nat)
    (occasion : suggestion < pride) (assent : pride < belief) (action : belief < deed) :
    (suggestion < deed ∧ ¬ pride < suggestion) ∧ suggestion < belief ∧ pride < deed := by
  have motive : pride < deed := Nat.lt_trans assent action
  exact ⟨Lombard.pride_can_precede_the_outward_act_without_preceding_the_suggestion suggestion pride deed occasion motive,
    Nat.lt_trans occasion assent, motive⟩

/-- II-II.163.2, arg. 1. The objection appeals to Genesis 1:26. In the Prima Pars Aquinas distinguished the natural capacity for the divine good from the perfected image of glory. A human being who lacks perfect love supplies a witness to the difference. -/
theorem the_natural_image_in_genesis_does_not_confer_every_later_perfection_of_likeness
    {P : Type}
    (human capable image perfectLove gloriousImage : P → Prop)
    (mind : ∀ x, human x → capable x)
    (creation : ∀ x, capable x → image x)
    (consummation : ∀ x, gloriousImage x → perfectLove x)
    (pilgrim : ∃ x, human x ∧ ¬ perfectLove x) :
    (∀ x, human x → image x) ∧ ¬ (∀ x, human x → gloriousImage x) := Aquinas.Prima.the_natural_image_is_universal_while_glory_is_a_further_perfection P human capable image perfectLove gloriousImage mind creation consummation pilgrim

/-- II-II.163.2, arg. 2. Aristotle’s account of the natural desire to know concerns the object. The earlier argument from hunger distinguished the natural object from a disordered measure. Here the object may be knowledge and the excessive claim unaided determination of good and evil. -/
theorem a_natural_desire_to_know_does_not_order_every_manner_of_seeking_knowledge
    {A : Type}
    (naturalObject excess proportionate ordered : A → Prop)
    (desire : A)
    (knowledge : naturalObject desire)
    (excessCase : excess desire)
    (contrary : ∀ a, excess a → ¬ proportionate a)
    (right : ∀ a, ordered a → proportionate a) :
    ¬ (∀ a, naturalObject a → ordered a) := Aquinas.ThePromiseToZionAndTheSpeakerInThePrideObjectionDisputed.natural_hunger_illustrates_how_a_good_object_and_an_excessive_desire_can_coincide naturalObject excess proportionate ordered desire knowledge excessCase contrary right

/-- II-II.163.2, arg. 3. The objection invokes Sirach on wisdom and Exodus on divine incomparability. An impossible full equality cannot be knowingly chosen under its impossible description. The statement does not address a different object such as a participated likeness. -/
theorem wisdom_excludes_deliberate_choice_of_known_impossibility_without_excluding_every_participated_likeness
    {G : Type}
    (knownImpossible chosen : G → Prop)
    (equality likeness : G)
    (exodus : knownImpossible equality)
    (deliberation : ∀ g, chosen g → ¬ knownImpossible g)
    (possibility : ¬ knownImpossible likeness) :
    (¬ chosen equality) ∧ equality ≠ likeness := ⟨fun h => deliberation _ h exodus,fun e => possibility (e ▸ exodus)⟩

/-- II-II.163.2, s. c.. The Psalm about repaying what one did not take is read by Augustine of Adam and Eve’s attempt and Christ’s repayment. The attempted appropriation can fail while a good already possessed is lost. -/
theorem augustines_reading_of_the_psalm_connects_an_attempt_at_divine_likeness_to_a_loss_of_prior_happiness
    {A G : Type}
    (sought attained lost : A → G → Prop)
    (choice : A)
    (divineLikeness felicity : G)
    (attempt : sought choice divineLikeness)
    (failure : ¬ attained choice divineLikeness)
    (consequence : lost choice felicity) :
    ∃ a g h, sought a g ∧ ¬ attained a g ∧ lost a h := ⟨choice,divineLikeness,felicity,attempt,failure,consequence⟩

/-- II-II.163.2, ad 1. The first objection establishes the fittingness of the image of nature. The reply distinguishes another desire, directed at a further likeness and at acquiring it by one’s own power. Treating these as one object would require an additional premise. -/
theorem the_goodness_of_the_created_likeness_leaves_open_the_manner_of_seeking_a_further_likeness
    {G : Type}
    (alreadyGiven soughtUnaided : G → Prop)
    (nature further : G)
    (image : alreadyGiven nature)
    (lack : ¬ alreadyGiven further)
    (claim : soughtUnaided further) :
    ∃ x y, x ≠ y ∧ alreadyGiven x ∧ soughtUnaided y := ⟨nature,further,fun e => lack (e ▸ image),image,claim⟩

/-- II-II.163.2, ad 2. The reply draws on Augustine’s Psalm exposition to distinguish knowledge absolutely from the claim to self-sufficiency. Applying q.162’s account of excessive aspiration locates the disorder in the measure of this desire. -/
theorem seeking_knowledge_above_the_measure_of_reason_can_fail_while_its_object_remains_a_good
    {A : Type}
    (wantsKnowledge exceedsDue proportional right : A → Prop)
    (desire : A)
    (object : wantsKnowledge desire)
    (independence : exceedsDue desire)
    (defect : ∀ a, exceedsDue a → ¬ proportional a)
    (norm : ∀ a, right a → proportional a) :
    wantsKnowledge desire ∧ ¬ right desire := ⟨object,Aquinas.PrideAndItsCausality.aspiration_above_ones_due_measure_conflicts_with_right_reason exceedsDue proportional right desire independence defect norm⟩

/-- II-II.163.2, ad 3. The last reply restricts the objection from impossibility to equality. The body gives a case desiring participated likeness without taking absolute equality as its object. -/
theorem the_impossibility_of_equality_does_not_exclude_the_aspiration_to_imitate_under_a_limited_likeness
    {A : Type}
    (seeksLikeness demandsEquality : A → Prop)
    (aspiration : A)
    (imitation : seeksLikeness aspiration)
    (limited : ¬ demandsEquality aspiration) :
    ¬ (∀ a, seeksLikeness a → demandsEquality a) := Aquinas.FirstFaultAndPride.imitation_of_god_and_equality_with_god_are_different_senses_of_likeness seeksLikeness demandsEquality aspiration imitation limited

end Aquinas.TheOrderOfSuggestionDesireBeliefAndActionInGenesisDisputed
