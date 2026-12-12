import Scholasticism.Aquinas.VowsAndPromise
import Scholasticism.Aquinas.TheNameOfReligionTheChoiceOfExercisesAndVoluntaryPovertyDisputed

namespace Aquinas.ContinenceObedienceTheVowAndTheWholeOfferingDisputed

/-- II-II.186.4, arg. 1. The objection treats the apostles as the founding examples and cites the right in First Corinthians 9 to take a woman along. The reply deals with an existing marriage. The case of Peter cannot simply be inferred from what a disciple can do with personal property. -/
theorem an_apostles_existing_marital_bond_imposes_a_condition_absent_from_the_case_of_goods_he_owns
    {A : Type}
    (affectsAnothersRight permissible : A → Prop)
    (leaveProperty leaveSpouse : A)
    (ownGoods : permissible leaveProperty)
    (priorBond : affectsAnothersRight leaveSpouse)
    (justice : ∀ a, affectsAnothersRight a → ¬ permissible a) :
    permissible leaveProperty ∧ ¬ permissible leaveSpouse := ⟨ownGoods,justice _ priorBond⟩

/-- II-II.186.4, ad 1. Peter’s prior bond supplies a claim by another person. On the stated premises leaving personal property and unilaterally abandoning the spouse have different implications for justice. Aquinas also transmits a tradition about John as a contrasting case. -/
theorem peters_prior_marriage_gives_reasons_of_justice_for_a_difference_between_leaving_property_and_leaving_a_spouse
    {A : Type}
    (affectsAnothersRight permissible : A → Prop)
    (leaveProperty leaveSpouse : A)
    (ownGoods : permissible leaveProperty)
    (priorBond : affectsAnothersRight leaveSpouse)
    (justice : ∀ a, affectsAnothersRight a → ¬ permissible a) :
    permissible leaveProperty ∧ ¬ permissible leaveSpouse := an_apostles_existing_marital_bond_imposes_a_condition_absent_from_the_case_of_goods_he_owns affectsAnothersRight permissible leaveProperty leaveSpouse ownGoods priorBond justice

/-- II-II.186.4, arg. 2. Genesis 17 calls Abraham to perfection during marriage. Augustine distinguishes the virtue held in readiness from the conduct appropriate at that time. Aquinas’s exemplary patriarch can exercise one manner of chastity while possessing the disposition for another. -/
theorem abrahams_conjugal_chastity_in_act_is_compatible_with_his_readiness_for_continence
    {P : Type}
    (marriedChastity ready abstains : P → Prop)
    (abraham : P)
    (marriage : marriedChastity abraham)
    (habit : ready abraham)
    (actualLife : ¬ abstains abraham) :
    marriedChastity abraham ∧ ready abraham ∧ ¬ (∀ p, ready p → abstains p) := ⟨marriage,habit,fun all => actualLife (all _ habit)⟩

/-- II-II.186.4, ad 2. Augustine’s contrast between habit and exercise requires two distinct predicates. A person’s ability to live faithfully in either condition provides no general premise about the ability of every beginner. -/
theorem augustines_distinction_between_abrahams_habit_and_his_exercise_blocks_an_inference_to_present_abstinence
    {P : Type}
    (marriedChastity ready abstains : P → Prop)
    (abraham : P)
    (marriage : marriedChastity abraham)
    (habit : ready abraham)
    (actualLife : ¬ abstains abraham) :
    marriedChastity abraham ∧ ready abraham ∧ ¬ (∀ p, ready p → abstains p) := abrahams_conjugal_chastity_in_act_is_compatible_with_his_readiness_for_continence marriedChastity ready abstains abraham marriage habit actualLife

/-- II-II.186.4, arg. 3. The objection describes married communities called religious. Aquinas invokes a restricted use of the term for participation in some elements of the religious state. The scope of the shared observances decides the force of the example. -/
theorem participation_in_some_regular_practices_does_not_entail_undertaking_an_entire_professed_rule
    {C A : Type}
    (shares : C → A → Prop)
    (community : C)
    (prayer profession : A)
    (shared : shares community prayer)
    (unassumed : ¬ shares community profession) :
    (∃ a, shares community a) ∧ ¬ (∀ a, shares community a) := ⟨⟨_,shared⟩,fun all => unassumed (all _)⟩

/-- II-II.186.4, ad 3. The reply allows a qualified denomination where some observances are shared. Giving a community a genuine shared practice and an unassumed one separates partial participation from an undertaking that includes them all. -/
theorem a_qualified_description_of_a_community_can_identify_a_shared_observance_while_leaving_another_unassumed
    {C A : Type}
    (shares : C → A → Prop)
    (community : C)
    (prayer profession : A)
    (shared : shares community prayer)
    (unassumed : ¬ shares community profession) :
    (∃ a, shares community a) ∧ ¬ (∀ a, shares community a) := participation_in_some_regular_practices_does_not_entail_undertaking_an_entire_professed_rule shares community prayer profession shared unassumed

/-- II-II.186.4, s. c.. The counterargument joins Second Corinthians 7 on sanctification with First Corinthians 7 on attending to what belongs to the Lord. Under the Pauline practical premise that release from a particular set of cares makes attention available for service, the earlier argument gives the result for the professed person. -/
theorem pauls_concern_for_undivided_service_supplies_the_end_of_the_professed_continence_in_view
    {P : Type}
    (professed released available : P → Prop)
    (person : P)
    (vow : professed person)
    (cares : ∀ p, professed p → released p)
    (service : ∀ p, released p → available p) :
    available person := Aquinas.ReligiousProfession.continence_can_release_someone_from_the_peculiar_cares_of_married_life professed released available person vow cares service

/-- II-II.186.5, arg. 1. Hebrews 13 enjoins obedience generally. Its application to a necessary work of virtue gives no premise making every voluntary exercise obligatory for every addressee. An ordinary duty and an additional practice show the difference. -/
theorem obedience_to_a_precept_common_to_everyone_can_coexist_with_an_additional_undertaking_of_direction
    {A : Type}
    (common undertaken : A → Prop)
    (ordinary additional : A)
    (ordinaryDuty : common ordinary)
    (profession : undertaken additional)
    (beyond : ¬ common additional) :
    (∃ a, common a) ∧ ¬ (∀ a, undertaken a → common a) := ⟨⟨_,ordinaryDuty⟩,fun all => beyond (all _ profession)⟩

/-- II-II.186.5, ad 1. Aquinas compares the religious undertaking of direction in an entire life with the duties of someone who retains the disposition of some actions. One exercise within the broader scope separates the two obligations. -/
theorem the_additional_undertaking_of_regular_exercises_has_a_wider_scope_than_the_common_duties_of_virtue
    {A : Type}
    (common undertaken : A → Prop)
    (ordinary additional : A)
    (ordinaryDuty : common ordinary)
    (profession : undertaken additional)
    (beyond : ¬ common additional) :
    (∃ a, common a) ∧ ¬ (∀ a, undertaken a → common a) := obedience_to_a_precept_common_to_everyone_can_coexist_with_an_additional_undertaking_of_direction common undertaken ordinary additional ordinaryDuty profession beyond

/-- II-II.186.5, arg. 2. Hebrews 5 attributes trained discernment to the mature. The objection ties obedience exclusively to needing guidance to acquire a habit. The two purposes of an exercise separate that premise from the passage in Hebrews. -/
theorem exercised_discernment_need_not_exclude_continued_obedience_by_the_person_who_has_acquired_it
    {P : Type}
    (mature needsAcquisition preserves obeys : P → Prop)
    (practiced : P)
    (habit : mature practiced ∧ ¬ needsAcquisition practiced)
    (continuing : preserves practiced)
    (exercise : ∀ p, preserves p → obeys p) :
    mature practiced ∧ obeys practiced ∧ ¬ (∀ p, obeys p → needsAcquisition p) := ⟨habit.1,exercise _ continuing,fun all => habit.2 (all _ (exercise _ continuing))⟩

/-- II-II.186.5, ad 2. Aquinas invokes Ethics II on the relation of repeated acts to habits. The mature person’s exercise can preserve an acquired disposition even when its initial acquisition has ended. -/
theorem continuing_the_exercise_can_preserve_the_habit_after_the_learner_has_acquired_it
    {P : Type}
    (mature needsAcquisition preserves obeys : P → Prop)
    (practiced : P)
    (habit : mature practiced ∧ ¬ needsAcquisition practiced)
    (continuing : preserves practiced)
    (exercise : ∀ p, preserves p → obeys p) :
    mature practiced ∧ obeys practiced ∧ ¬ (∀ p, obeys p → needsAcquisition p) := exercised_discernment_need_not_exclude_continued_obedience_by_the_person_who_has_acquired_it mature needsAcquisition preserves obeys practiced habit continuing exercise

/-- II-II.186.5, arg. 3. A hermit lacks the immediate head of a monastery and a superior presides over other religious. To turn either example into complete exemption one must rule out every actual relation of obedience. A second superior supplies a counterexample. -/
theorem exemption_from_a_diocesan_superior_does_not_remove_every_superior_recognized_in_the_reply
    {P : Type}
    (owes : P → P → Prop)
    (hermit diocesan pontiff : P)
    (exempt : ¬ owes hermit diocesan)
    (otherAuthority : owes hermit pontiff) :
    ¬ owes hermit diocesan ∧ (∃ s, owes hermit s) ∧ ¬ (∀ s, ¬ owes hermit s) := ⟨exempt,⟨_,otherAuthority⟩,fun none => none _ otherAuthority⟩

/-- II-II.186.5, ad 3. The relation to a bishop, or in an exempt community to the pope, supplies the further case in Aquinas’s jurisdictional account. The proof distinguishes exemption from this local authority from release from every authority. -/
theorem a_hermit_or_exempt_superior_can_still_have_an_obligation_to_an_authority_outside_the_immediate_community
    {P : Type}
    (owes : P → P → Prop)
    (hermit diocesan pontiff : P)
    (exempt : ¬ owes hermit diocesan)
    (otherAuthority : owes hermit pontiff) :
    ¬ owes hermit diocesan ∧ (∃ s, owes hermit s) ∧ ¬ (∀ s, ¬ owes hermit s) := exemption_from_a_diocesan_superior_does_not_remove_every_superior_recognized_in_the_reply owes hermit diocesan pontiff exempt otherAuthority

/-- II-II.186.5, arg. 4. The objection transfers the scope of continence to every command a superior might give. The reply describes a vow covering the whole ordering of life and nevertheless excludes a particular neutral movement with no relevant direction to charity. -/
theorem an_undertaking_governing_the_whole_course_of_a_life_can_exclude_a_particular_indifferent_act
    {A : Type}
    (pertains bound : A → Prop)
    (prayer incidental : A)
    (service : pertains prayer)
    (scope : ∀ a, bound a ↔ pertains a)
    (neutral : ¬ pertains incidental) :
    bound prayer ∧ ¬ (∀ a, bound a) := ⟨(scope _).2 service,fun all => neutral ((scope _).1 (all _))⟩

/-- II-II.186.5, ad 4. The universal quantifier qualifies those acts that concern the professed end. A particular act outside that description prevents inferring the unqualified universal. Aquinas also excludes instructions contrary to religion. -/
theorem the_rule_governing_acts_relevant_to_the_religious_end_leaves_a_merely_indifferent_movement_outside_its_scope
    {A : Type}
    (pertains bound : A → Prop)
    (prayer incidental : A)
    (service : pertains prayer)
    (scope : ∀ a, bound a ↔ pertains a)
    (neutral : ¬ pertains incidental) :
    bound prayer ∧ ¬ (∀ a, bound a) := an_undertaking_governing_the_whole_course_of_a_life_can_exclude_a_particular_indifferent_act pertains bound prayer incidental service scope neutral

/-- II-II.186.5, arg. 5. The objection reads Second Corinthians 9 against service done of necessity. It takes the additional premise that every obligation removes willing consent. Someone who chose the obligation but dislikes the particular task separates the two senses. -/
theorem a_freely_chosen_obligation_can_move_a_person_to_an_act_which_considered_alone_the_person_dislikes
    {A : Type}
    (chosenBond likesTask voluntary coerced : A → Prop)
    (service : A)
    (vow : chosenBond service)
    (burden : ¬ likesTask service)
    (willing : ∀ a, chosenBond a → voluntary a)
    (force : ∀ a, coerced a → ¬ voluntary a) :
    voluntary service ∧ ¬ likesTask service ∧ ¬ coerced service := ⟨willing _ vow,burden,fun h => force _ h (willing _ vow)⟩

/-- II-II.186.5, ad 5. Aquinas distinguishes coercion from an obligation deriving from a person’s free intention to obey. On those premises dislike of the isolated work does not establish that performance under the undertaking is coerced. -/
theorem the_freedom_with_which_the_undertaking_was_chosen_distinguishes_obedience_from_coercion
    {A : Type}
    (chosenBond likesTask voluntary coerced : A → Prop)
    (service : A)
    (vow : chosenBond service)
    (burden : ¬ likesTask service)
    (willing : ∀ a, chosenBond a → voluntary a)
    (force : ∀ a, coerced a → ¬ voluntary a) :
    voluntary service ∧ ¬ likesTask service ∧ ¬ coerced service := a_freely_chosen_obligation_can_move_a_person_to_an_act_which_considered_alone_the_person_dislikes chosenBond likesTask voluntary coerced service vow burden willing force

/-- II-II.186.5, s. c.. Matthew 19 invites the disciple to follow. Philippians 2 identifies obedience as an exemplary act of Christ. With the premise that integral features of the exemplar enter into the proposed imitation, obedience follows as a fitting practice. -/
theorem the_call_to_follow_christ_and_pauls_account_of_his_obedience_identify_a_feature_for_imitation
    {A : Type}
    (exemplary praised fitting : A → Prop)
    (obedience : A)
    (christ : exemplary obedience)
    (paul : praised obedience)
    (imitation : ∀ a, exemplary a → praised a → fitting a) :
    fitting obedience := imitation _ christ paul

/-- II-II.186.6, arg. 1. Matthew 19 expresses selling, giving and following without specifying a vow. Luke 9 and Peter’s answer in John 6 supply Aquinas’s reading of lasting discipleship. A command and the means by which its fulfillment is stabilized are distinct. -/
theorem the_absence_of_the_word_vow_in_matthew_does_not_settle_the_duration_of_the_following_it_commands
    {A : Type}
    (explicitlyNamed steadies relevant : A → Prop)
    (vow : A)
    (silence : ¬ explicitlyNamed vow)
    (stability : steadies vow)
    (lastingCall : ∀ a, steadies a → relevant a) :
    relevant vow ∧ ¬ (∀ a, relevant a → explicitlyNamed a) := ⟨lastingCall _ stability,fun all => silence (all _ (lastingCall _ stability))⟩

/-- II-II.186.6, ad 1. Aquinas connects the demand for steadfast following to a vow as a means of fixing one’s undertaking. The argument needs that premise alongside the Gospel invitation. The wording of Matthew alone proves no general rule of exclusion. -/
theorem steadfast_following_explains_the_relevance_of_a_means_not_expressly_named_in_matthew_nineteen
    {A : Type}
    (explicitlyNamed steadies relevant : A → Prop)
    (vow : A)
    (silence : ¬ explicitlyNamed vow)
    (stability : steadies vow)
    (lastingCall : ∀ a, steadies a → relevant a) :
    relevant vow ∧ ¬ (∀ a, relevant a → explicitlyNamed a) := the_absence_of_the_word_vow_in_matthew_does_not_settle_the_duration_of_the_following_it_commands explicitlyNamed steadies relevant vow silence stability lastingCall

/-- II-II.186.6, arg. 2. The objection treats the offering as fully delivered and therefore promises nothing further. Aquinas points out that a human life is not simultaneously present. At day zero a future act already within the undertaking is not performed on that day. -/
theorem a_present_performance_cannot_exhibit_a_later_part_of_a_life_that_unfolds_successively
    {A : Type}
    (dueOn : Nat → A → Prop)
    (futureAct : A)
    (later : dueOn 1 futureAct)
    (now : ¬ dueOn 0 futureAct) :
    (∃ t, dueOn t futureAct) ∧ ¬ (∀ t, dueOn t futureAct → dueOn 0 futureAct) := ⟨⟨1,later⟩,fun all => now (all 1 later)⟩

/-- II-II.186.6, ad 2. Aquinas distinguishes a present deed from the future conduct that remains under the promise. In the temporal model a later day gives a concrete witness to the wider scope of the life offered. -/
theorem gregorys_whole_life_offering_can_include_a_future_act_which_cannot_yet_be_given_by_present_performance
    {A : Type}
    (dueOn : Nat → A → Prop)
    (futureAct : A)
    (later : dueOn 1 futureAct)
    (now : ¬ dueOn 0 futureAct) :
    (∃ t, dueOn t futureAct) ∧ ¬ (∀ t, dueOn t futureAct → dueOn 0 futureAct) := a_present_performance_cannot_exhibit_a_later_part_of_a_life_that_unfolds_successively dueOn futureAct later now

/-- II-II.186.6, arg. 3. Augustine’s argument to Pollentius values a service which someone was free to withhold. The earlier account of the deed and future choice shows that a further object of free giving remains when the deed is offered under a vow.. -/
theorem the_unvowed_gift_in_augustines_argument_does_not_exhaust_what_can_be_freely_given
:
    ∃ d, Aquinas.VowsAndPromise.dedicatedUnderVow d ∧ ¬ Aquinas.VowsAndPromise.dedicatedByPerformance d :=
  Aquinas.VowsAndPromise.a_performed_vow_dedicates_a_choice_as_well_as_an_act.2

/-- II-II.186.6, ad 3. Augustine’s letter to Armentarius and Paulina describes the advantage of a self-assumed necessity. The proof uses the earlier distinction to exhibit an object of dedication beyond the performed deed, and identifies the inference that a single deed comprises every gift.. -/
theorem the_gift_of_future_choice_supplies_the_further_object_of_the_free_dedication_described_to_armentarius_and_paulina
:
    ¬ (∀ d, Aquinas.VowsAndPromise.dedicatedUnderVow d → Aquinas.VowsAndPromise.dedicatedByPerformance d) := by
  obtain ⟨d, vowed, outside⟩ := the_unvowed_gift_in_augustines_argument_does_not_exhaust_what_can_be_freely_given
  exact fun all => outside (all d vowed)

/-- II-II.186.6, s. c.. Numbers 6 speaks of consecration under a vow. The additional interpretive premise is Gregory’s typological gloss concerning those tending toward perfection. The proof records both premises and transfers only the specified analogy. -/
theorem the_nazirite_vow_supplies_a_scriptural_type_when_gregorys_gloss_connects_its_consecration_to_later_profession
    {T : Type}
    (underVow signifies analogous : T → Prop)
    (nazirite : T)
    (numbers : underVow nazirite)
    (gloss : signifies nazirite)
    (typology : ∀ t, underVow t → signifies t → analogous t) :
    analogous nazirite := typology _ numbers gloss

/-- II-II.186.7, arg. 1. The objection appeals to the superiority of inward acts to demand a new class of vows. Aquinas assigns patience and kindness to the end toward which the exercises tend, citing First Corinthians 13. Being a goal and being a constitutive exercise differ. -/
theorem an_interior_act_can_be_the_end_of_the_practice_without_itself_being_an_additional_constitutive_vow
    {A : Type}
    (isEnd isExercise : A → Prop)
    (patience : A)
    (charity : isEnd patience)
    (role : ¬ isExercise patience) :
    ¬ (∀ a, isEnd a → isExercise a) := fun all => role (all _ charity)

/-- II-II.186.7, ad 1. Charity’s inward acts supply the term of the training. A comparison of their worth with the exercises cannot by itself change the role of an end into that of one of the vows. -/
theorem pauls_patience_and_kindness_specify_acts_of_the_end_to_which_the_professed_exercises_are_ordered
    {A : Type}
    (isEnd isExercise : A → Prop)
    (patience : A)
    (charity : isEnd patience)
    (role : ¬ isExercise patience) :
    ¬ (∀ a, isEnd a → isExercise a) := an_interior_act_can_be_the_end_of_the_practice_without_itself_being_an_additional_constitutive_vow isEnd isExercise patience charity role

/-- II-II.186.7, arg. 2. The objection counts the number of exercises. Aquinas orders different practices to an existing commitment, including reading, prayer, and visiting the sick under obedience. A common reference for two distinct observances refutes one-to-one correspondence. -/
theorem the_presence_of_many_observances_does_not_require_a_distinct_principal_vow_for_each_observance
    {A V : Type}
    (reference : A → V)
    (reading visiting : A)
    (obedience : V)
    (distinct : reading ≠ visiting)
    (books : reference reading = obedience)
    (sick : reference visiting = obedience) :
    ¬ (∀ a b, reference a = reference b → a = b) := fun unique => distinct (unique _ _ (books.trans sick.symm))

/-- II-II.186.7, ad 2. The reply also distinguishes the habit as a sign of all three commitments from particular practices ordered to one. The checked comparison establishes the many-to-one relation using reading and visiting the sick. -/
theorem reading_and_visiting_the_sick_can_be_distinct_observances_referred_to_the_same_vow_of_obedience
    {A V : Type}
    (reference : A → V)
    (reading visiting : A)
    (obedience : V)
    (distinct : reading ≠ visiting)
    (books : reference reading = obedience)
    (sick : reference visiting = obedience) :
    ¬ (∀ a b, reference a = reference b → a = b) := the_presence_of_many_observances_does_not_require_a_distinct_principal_vow_for_each_observance reference reading visiting obedience distinct books sick

/-- II-II.186.7, arg. 3. The objection takes obedience to extend to every commanded exercise. Aquinas distinguishes the disposition of voluntary acts from the aspects of appetite in which sensitivity has a part. An obligation can concern acts involving the will without directly eliminating every appetitive attachment. -/
theorem direction_of_voluntary_acts_can_leave_a_distinct_matter_for_the_vows_concerning_sensible_appetite
    {D : Type}
    (directWill otherVow : D → Prop)
    (attachment : D)
    (sensitive : ¬ directWill attachment)
    (safeguard : otherVow attachment) :
    (∃ d, otherVow d ∧ ¬ directWill d) ∧ ¬ (∀ d, otherVow d → directWill d) := ⟨⟨_,safeguard,sensitive⟩,fun all => sensitive (all _ safeguard)⟩

/-- II-II.186.7, ad 3. The formal distinction concerns direct objects of the vows. Under Aquinas’s premise that the remaining attachment is addressed by another commitment, a universal claim that obedience directs acts does not show it covers every object in the same immediate way. -/
theorem an_attachment_in_which_sensible_appetite_has_a_part_explains_the_further_direct_matter_of_the_other_vows
    {D : Type}
    (directWill otherVow : D → Prop)
    (attachment : D)
    (sensitive : ¬ directWill attachment)
    (safeguard : otherVow attachment) :
    (∃ d, otherVow d ∧ ¬ directWill d) ∧ ¬ (∀ d, otherVow d → directWill d) := direction_of_voluntary_acts_can_leave_a_distinct_matter_for_the_vows_concerning_sensible_appetite directWill otherVow attachment sensitive safeguard

/-- II-II.186.7, arg. 4. The objection classes honors with exterior goods and seeks another vow of renunciation. Following Ethics IV, the reply assigns honor properly to virtue and describes a secondary honor for external distinction. The Psalm’s esteem of the friends of God supplies the first class. -/
theorem honor_accorded_on_account_of_virtue_and_honor_accorded_for_exterior_excellence_have_different_grounds
    {H : Type}
    (forVirtue forStation renounced : H → Prop)
    (esteem rank : H)
    (friends : forVirtue esteem)
    (publicStanding : forStation rank)
    (vocation : ∀ h, forStation h → renounced h)
    (virtue : ∀ h, forVirtue h → ¬ renounced h) :
    renounced rank ∧ ¬ renounced esteem ∧ ¬ (∀ h, renounced h) := ⟨vocation _ publicStanding,virtue _ friends,fun all => virtue _ friends (all _)⟩

/-- II-II.186.7, ad 4. Leaving secular life renounces the external standing at issue. Aquinas distinguishes the honor virtue receives from God and the just. With one example of each ground one can reject the inference that both kinds of honor are renounced. -/
theorem the_renunciation_of_secular_preeminence_leaves_room_for_honor_due_to_the_virtue_sought_in_religion
    {H : Type}
    (forVirtue forStation renounced : H → Prop)
    (esteem rank : H)
    (friends : forVirtue esteem)
    (publicStanding : forStation rank)
    (vocation : ∀ h, forStation h → renounced h)
    (virtue : ∀ h, forVirtue h → ¬ renounced h) :
    renounced rank ∧ ¬ renounced esteem ∧ ¬ (∀ h, renounced h) := honor_accorded_on_account_of_virtue_and_honor_accorded_for_exterior_excellence_have_different_grounds forVirtue forStation renounced esteem rank friends publicStanding vocation virtue

/-- II-II.186.7, s. c.. The decretal identifies chastity and renunciation of ownership as annexed to the monastic rule. Classification under one rule does not identify the two commitments themselves. The proof exhibits two distinct objects belonging to that rule. -/
theorem the_canonical_rule_names_chastity_and_renunciation_of_property_as_together_annexed_to_monastic_profession
    {V : Type}
    (annexed : V → Prop)
    (chastity poverty : V)
    (chaste : annexed chastity)
    (renunciation : annexed poverty)
    (difference : chastity ≠ poverty) :
    ∃ a b, annexed a ∧ annexed b ∧ a ≠ b := ⟨_,_,chaste,renunciation,difference⟩

end Aquinas.ContinenceObedienceTheVowAndTheWholeOfferingDisputed
