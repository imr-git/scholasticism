import Scholasticism.Lombard.OathObligationAndGraceArguments
import Scholasticism.Aquinas.FourOrdersForAppropriatingTheCommonPerfections
import Scholasticism.Aquinas.RevealedDirectionTheTwoTestamentsAndTheLawOfTheMembers

namespace Aquinas.TheEternalMeasureTheWrittenHeartAndTheTwoCovenants

/-- I-II.91.1, s. c.. Augustine and Evodius distinguish a public-minded electorate from the same people after votes have become venal. One rule connecting the right to elect with fitness to exercise it permits a temporal grant and a temporal withdrawal. -/
theorem one_unchanging_condition_for_electing_magistrates_can_justify_opposite_dispositions_at_two_times
    {T : Type}
    (earlier later : T)
    (putsPublicFirst venal mayElect : T → Prop)
    (publicSpirit : putsPublicFirst earlier)
    (deterioration : venal later)
    (corruption : ∀ t, venal t → ¬ putsPublicFirst t)
    (rule : ∀ t, mayElect t ↔ putsPublicFirst t) :
    (mayElect earlier ∧ ¬ mayElect later) ∧ earlier ≠ later ∧ ¬ (∀ s t, mayElect s ↔ mayElect t) := by
  have y := (rule _).2 publicSpirit
  have n := fun p => corruption _ deterioration ((rule _).1 p)
  exact ⟨⟨y,n⟩,fun eq => n (eq ▸ y),fun all => n ((all _ _).1 y)⟩

/-- I-II.91.1, ad 2. The Prima understands the book of life through divine knowledge of the elect and rejects a need for an external writer. Aquinas here adds the different time of the creaturely reception. The analogy does not date divine knowledge from the creaturely act of reading. -/
theorem divine_enrollment_can_be_understood_without_a_created_scribe_while_the_enrolled_person_reads_at_a_created_time
    {P T : Type}
    (person : P)
    (encounter : T)
    (chosen selected retained enrolled ink writer : P → Prop)
    (reads : P → T → Prop)
    (hasBeginning : T → Prop)
    (election : chosen person)
    (choice : ∀ p, chosen p → selected p)
    (memory : ∀ p, selected p → retained p)
    (book : ∀ p, retained p → enrolled p)
    (immaterial : ¬ ink person)
    (instrument : ∀ p, writer p → ink p)
    (encounterNow : reads person encounter)
    (creature : ∀ p t, reads p t → hasBeginning t) :
    (enrolled person ∧ ¬ writer person) ∧ (reads person encounter ∧ hasBeginning encounter) ∧ ¬ (∀ p, enrolled p → writer p) := by
  have h := Aquinas.Prima.the_book_of_life_names_knowledge_of_the_elect_without_requiring_an_external_scribe P person chosen selected retained enrolled ink writer election choice memory book immaterial instrument
  exact ⟨h.1,⟨encounterNow,creature _ _ encounterNow⟩,h.2⟩

/-- I-II.91.2, co.. The Psalter used in the Summa speaks of light already marked upon us. Jerome’s Psalter from the Hebrew places an imperative to raise the light after the question about good. The request is compatible with distinct answers about whether a prior mark has been received. -/
theorem a_prayer_to_raise_the_light_of_the_divine_face_does_not_by_its_grammatical_form_assert_the_existing_imprint_marked_by_the_greek_and_gallican_texts
    {R : Type}
    (earlier firstGift : R)
    (requestsLight bearsMark : R → Prop)
    (both : requestsLight earlier ∧ requestsLight firstGift)
    (states : bearsMark earlier ∧ ¬ bearsMark firstGift) :
    (requestsLight earlier ∧ bearsMark earlier) ∧ (requestsLight firstGift ∧ ¬ bearsMark firstGift) ∧ earlier ≠ firstGift ∧ ¬ (∀ r, requestsLight r → bearsMark r) := by
  exact ⟨⟨both.1,states.1⟩,⟨both.2,states.2⟩,fun eq => states.2 (eq ▸ states.1),fun all => states.2 (all _ both.2)⟩

/-- I-II.91.2, s. c.. The Ordinary gloss and Lombard’s Magna explicitly connect understanding with the witness of conscience. The Media has the shorter clause about understanding. In the longer accounts a witness against the wrong deed differs from enactment of a rule or its actual fulfillment. -/
theorem the_witness_of_conscience_in_romans_supplies_a_judgment_even_where_the_written_code_is_absent_and_the_act_opposes_it
    {P A : Type}
    (hearer : P)
    (forbidden : A)
    (hasWritten : P → Prop)
    (judgesWrong chooses bearsWitness fulfillsNorm : P → A → Prop)
    (gentile : ¬ hasWritten hearer)
    (discernment : judgesWrong hearer forbidden)
    (act : chooses hearer forbidden)
    (testimony : ∀ p a, judgesWrong p a → chooses p a → bearsWitness p a)
    (disobedience : ∀ p a, judgesWrong p a → chooses p a → ¬ fulfillsNorm p a) :
    (¬ hasWritten hearer ∧ bearsWitness hearer forbidden ∧ ¬ fulfillsNorm hearer forbidden) ∧ ¬ (∀ p a, bearsWitness p a → hasWritten p) ∧ ¬ (∀ p a, judgesWrong p a → fulfillsNorm p a) := by
  have w := testimony _ _ discernment act
  have n := disobedience _ _ discernment act
  exact ⟨⟨gentile,w,n⟩,fun all => gentile (all _ _ w),fun all => n (all _ _ discernment)⟩

/-- I-II.91.3, co.. Cicero De inventione II.53.160 and the Leonine running text give profectum and profectas, language of originating from nature. The apparatus reports perfectum and perfectas, completed by nature. A practice that draws on a natural starting point but still requires human specification separates the claims. -/
theorem natural_origin_and_natural_completion_are_distinct_claims_in_the_two_readings_of_ciceros_sequence
    {N : Type}
    (principle determination : N)
    (fromNature completeByNature needsSpecification recognized : N → Prop)
    (origin : fromNature principle ∧ fromNature determination)
    (basic : completeByNature principle)
    (particular : needsSpecification determination ∧ recognized determination)
    (requiresWork : ∀ n, needsSpecification n → ¬ completeByNature n) :
    (fromNature principle ∧ completeByNature principle) ∧ (fromNature determination ∧ recognized determination ∧ ¬ completeByNature determination) ∧ principle ≠ determination ∧ ¬ (∀ n, fromNature n → completeByNature n) := by
  have n := requiresWork _ particular.1
  exact ⟨⟨origin.1,basic⟩,⟨origin.2,particular.2,n⟩,fun eq => n (eq ▸ basic),fun all => n (all _ origin.2)⟩

/-- I-II.91.3, co.. The same apparatus records prolatas in place of probatas in the description of custom. A proposal presented to a community might be adopted or rejected. Legislative sanction of an approved practice therefore cannot be inferred simply from the presentation of a proposal. -/
theorem putting_forward_a_practice_and_its_approval_through_usage_are_distinct_tests_before_legislative_sanction
    {R : Type}
    (adopted rejected : R)
    (putForward approved sanctioned : R → Prop)
    (both : putForward adopted ∧ putForward rejected)
    (selection : approved adopted ∧ ¬ approved rejected)
    (assent : sanctioned adopted)
    (exampleRule : ∀ r, sanctioned r → approved r) :
    (putForward adopted ∧ approved adopted ∧ sanctioned adopted) ∧ (putForward rejected ∧ ¬ sanctioned rejected) ∧ adopted ≠ rejected ∧ ¬ (∀ r, putForward r → approved r) := by
  have no := fun h => selection.2 (exampleRule _ h)
  exact ⟨⟨both.1,selection.1,assent⟩,⟨both.2,no⟩,fun eq => selection.2 (eq ▸ selection.1),fun all => selection.2 (all _ both.2)⟩

/-- I-II.91.3, arg. 3. Wisdom 9:14–17 moves from the uncertainty of human plans and effort required for earthly things to divine counsel known through wisdom and the Holy Spirit. The passage allows some difficult earthly judgments to be reached without settling the divine counsel by unaided planning. -/
theorem wisdoms_comparison_of_difficult_earthly_knowledge_and_divine_counsel_does_not_make_all_earthly_judgments_unavailable
    {S : Type}
    (earthly divine : S)
    (plansWithEffort reachedWithoutGift needsDivineDisclosure : S → Prop)
    (labor : plansWithEffort earthly ∧ reachedWithoutGift earthly)
    (higher : needsDivineDisclosure divine)
    (revelation : ∀ s, needsDivineDisclosure s → ¬ reachedWithoutGift s) :
    (plansWithEffort earthly ∧ reachedWithoutGift earthly) ∧ (needsDivineDisclosure divine ∧ ¬ reachedWithoutGift divine) ∧ earthly ≠ divine ∧ ¬ (∀ s, plansWithEffort s → ¬ reachedWithoutGift s) := by
  have n := revelation _ higher
  exact ⟨labor,⟨higher,n⟩,fun eq => n (eq ▸ labor.2),fun all => all _ labor.1 labor.2⟩

/-- I-II.91.4, s. c.. The Summa reads in via where the Gallican Psalter and Augustine give viam. Augustine asks how the law can be sought by someone who already knows the command and distinguishes retention in memory from knowing with understanding and doing through love. -/
theorem the_psalmists_petition_for_the_way_and_his_desire_to_keep_it_distinguish_external_information_from_inward_obedience
    {P : Type}
    (remembers obeys : P)
    (knowsWords seeksHelp followsInLove : P → Prop)
    (shared : knowsWords remembers ∧ knowsWords obeys)
    (attentive : seeksHelp obeys ∧ followsInLove obeys)
    (lapse : ¬ followsInLove remembers) :
    (knowsWords remembers ∧ ¬ followsInLove remembers) ∧ (knowsWords obeys ∧ seeksHelp obeys ∧ followsInLove obeys) ∧ remembers ≠ obeys ∧ ¬ (∀ p, knowsWords p → followsInLove p) := by
  exact ⟨⟨shared.1,lapse⟩,⟨shared.2,attentive⟩,fun eq => lapse (eq.symm ▸ attentive.2),fun all => lapse (all _ shared.1)⟩

/-- I-II.91.5, co.. The Leonine margin points to Lombard III.40 at the distinction of hand and soul. His classification preserves a common moral norm. The prohibition of coveting in Exodus 20 and Romans 7 supplies a case whose object is inward under the older dispensation too. -/
theorem the_inward_command_against_coveting_survives_the_difference_in_promises_motives_and_sacramental_effect_between_the_two_covenants
    {C R G T D : Type}
    (old new : C)
    (coveting : R)
    (giver : D)
    (moral inward : R → Prop)
    (binding : C → R → Prop)
    (promise : C → G)
    (rite : C → T)
    (confers : T → Prop)
    (origin : C → D)
    (precept : moral coveting)
    (common : ∀ r, moral r → binding old r ∧ binding new r)
    (distinct : promise old ≠ promise new)
    (first : ¬ confers (rite old))
    (second : confers (rite new))
    (before : origin old = giver)
    (after : origin new = giver)
    (inner : inward coveting) :
    (inward coveting ∧ binding old coveting ∧ binding new coveting) ∧ (promise old ≠ promise new ∧ rite old ≠ rite new) ∧ origin old = origin new ∧ ¬ (∀ r, binding old r → ¬ inward r) := by
  have h := Lombard.the_same_moral_command_can_bind_under_both_covenants_without_identity_of_their_promises_or_sacramental_effects old new coveting giver moral binding promise rite confers origin precept common distinct first second before after
  exact ⟨⟨inner,h.1⟩,h.2.1,h.2.2.1,fun all => all _ h.1.1 inner⟩

/-- I-II.91.5, co.. Contra Faustum IV.2 quotes Paul’s figures and distinguishes the temporal good directly promised from the eternal thing the ancient saints understood it to prefigure. Either a limited or a further hope can be found among those living under the same historical promise. -/
theorem the_temporal_promise_in_augustines_argument_against_faustus_does_not_fix_the_final_hope_of_every_patriarch_who_received_it
    {P : Type}
    (patriarch adherent : P)
    (receivesTemporal discernsFigure seeksFuture restsInTemporal : P → Prop)
    (recipients : receivesTemporal patriarch ∧ receivesTemporal adherent)
    (interpretation : discernsFigure patriarch)
    (extension : ∀ p, discernsFigure p → seeksFuture p)
    (limit : ∀ p, seeksFuture p → ¬ restsInTemporal p)
    (attachment : restsInTemporal adherent) :
    (receivesTemporal patriarch ∧ seeksFuture patriarch ∧ ¬ restsInTemporal patriarch) ∧ (receivesTemporal adherent ∧ restsInTemporal adherent) ∧ patriarch ≠ adherent ∧ ¬ (∀ p, receivesTemporal p → restsInTemporal p) := by
  have f := extension _ interpretation
  have n := limit _ f
  exact ⟨⟨recipients.1,f,n⟩,⟨recipients.2,attachment⟩,fun eq => n (eq.symm ▸ attachment),fun all => n (all _ recipients.1)⟩

/-- I-II.91.6, co.. Both Greek-based refrains speak of a failure to understand; in the Hebrew the earlier line speaks of not abiding and the final speaks of not understanding. The Leonine margin explicitly points to the final verse. Its comparison to beasts can therefore still be read on the cognitive ground, irrespective of whether those two clauses are equated at the first refrain. -/
theorem the_final_hebrew_refrain_in_psalm_forty_nine_retains_the_failure_to_understand_even_when_the_earlier_refrain_speaks_of_not_abiding
    {W : Type}
    (hebrew greek : W)
    (earlierCognitive finalCognitive earlierNonAbiding : W → Prop)
    (first : earlierNonAbiding hebrew ∧ ¬ earlierCognitive hebrew)
    (second : finalCognitive hebrew)
    (paired : earlierCognitive greek ∧ finalCognitive greek) :
    (earlierNonAbiding hebrew ∧ finalCognitive hebrew ∧ finalCognitive greek) ∧ (earlierCognitive greek ∧ ¬ earlierCognitive hebrew) ∧ ¬ (∀ w, finalCognitive w → earlierCognitive w) := by
  exact ⟨⟨first.1,second,paired.2⟩,⟨paired.1,first.2⟩,fun all => first.2 (all _ second)⟩

/-- I-II.91.6, ad 1. Aquinas compares the new status of a person removed from an office with the loss of original justice. A just rule can explain a consequence of deviation even though the deviation remains contrary to that very rule. -/
theorem a_rule_governing_the_loss_of_an_office_can_explain_the_resulting_condition_without_commanding_the_fault_that_brought_about_the_loss
    {P A : Type}
    (person : P)
    (offense loss : A)
    (performed : P → A → Prop)
    (incurs : P → A → Prop)
    (consequence : A → A → Prop)
    (permitted : A → Prop)
    (fault : performed person offense ∧ ¬ permitted offense)
    (order : consequence offense loss)
    (sanction : ∀ p a b, performed p a → consequence a b → incurs p b) :
    (performed person offense ∧ ¬ permitted offense ∧ incurs person loss) ∧ ¬ (∀ p a b, performed p a → consequence a b → incurs p b → permitted a) := by
  have effect := sanction _ _ _ fault.1 order
  exact ⟨⟨fault.1,fault.2,effect⟩,fun all => fault.2 (all _ _ _ fault.1 order effect)⟩

/-- I-II.91.1, ad 1. Romans 4:17 is followed by Abraham and Sarah’s frailty and confidence in the promise of offspring. Foreknowledge or naming of future persons does not entail their personal presence when the promise is received by Abraham. -/
theorem abrahams_descendants_can_be_named_in_a_promise_before_their_birth_without_being_already_present_to_receive_it
    {P T : Type}
    (abraham descendant : P)
    (promise birth : T)
    (announcedTo existsAt namedByPromise : P → T → Prop)
    (hearer : announcedTo abraham promise)
    (reception : ∀ p t, announcedTo p t → existsAt p t)
    (future : namedByPromise descendant promise ∧ ¬ existsAt descendant promise)
    (later : existsAt descendant birth) :
    (existsAt abraham promise ∧ namedByPromise descendant promise ∧ ¬ announcedTo descendant promise) ∧ promise ≠ birth ∧ ¬ (∀ p t, namedByPromise p t → existsAt p t) := by
  have absent := future.2
  exact ⟨⟨reception _ _ hearer,future.1,fun h => absent (reception _ _ h)⟩,fun eq => absent (eq.symm ▸ later),fun all => absent (all _ _ future.1)⟩

/-- I-II.91.5, s. c.. Hebrews 7:11–14 grounds the change of law in a priest from a different tribe, Judah, concerning which Moses did not prescribe altar service. The subject of that legal change need not be every precept held in common. -/
theorem the_tribe_of_judah_exposes_a_change_in_the_priestly_qualification_without_requiring_every_moral_precept_to_change
    {P R : Type}
    (christ : P)
    (office moralRule : R)
    (fromLevi : P → Prop)
    (canServeBefore servesAfter : P → Prop)
    (bindsBefore bindsAfter : R → Prop)
    (judah : ¬ fromLevi christ)
    (tribeRule : ∀ p, canServeBefore p → fromLevi p)
    (priest : servesAfter christ)
    (previous : bindsBefore office)
    (sameRestriction : bindsAfter office → (∀ p, servesAfter p → fromLevi p))
    (continuity : bindsBefore moralRule ∧ bindsAfter moralRule) :
    (¬ canServeBefore christ ∧ servesAfter christ) ∧ (bindsBefore office ∧ ¬ bindsAfter office ∧ bindsAfter moralRule) ∧ office ≠ moralRule ∧ ¬ (∀ r, bindsBefore r → ¬ bindsAfter r) := by
  have ended := fun h => judah (sameRestriction h _ priest)
  exact ⟨⟨fun c => judah (tribeRule _ c),priest⟩,⟨previous,ended,continuity.2⟩,fun eq => ended (eq.symm ▸ continuity.2),fun all => all _ continuity.1 continuity.2⟩

end Aquinas.TheEternalMeasureTheWrittenHeartAndTheTwoCovenants
