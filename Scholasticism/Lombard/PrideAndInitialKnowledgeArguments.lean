import Scholasticism.Lombard.GrowthAndTemptationArguments
namespace Lombard

/-- II.22.1 §§3–8, 6. SCTA pl-l2d22c1-d1e114, pl-l2d22c1-d1e118, pl-l2d22c1-d1e121, pl-l2d22c1-d1e126, pl-l2d22c1-d1e132, pl-l2d22c6-d1e108. Priority before the deed is different from priority before the temptation. -/
theorem pride_can_precede_the_outward_act_without_preceding_the_suggestion
    (suggestion pride deed : Nat)
    (tempted : suggestion < pride)
    (willing : pride < deed) :
    suggestion < deed ∧ ¬ pride < suggestion := by
  omega

/-- II.22.2–3 and 4 §§1–4. SCTA pl-l2d22c2-d1e108, pl-l2d22c2-d1e111, pl-l2d22c3-d1e111, pl-l2d22c3-d1e120, pl-l2d22c3-d1e148, pl-l2d22c4-d1e114. The object of the error determines in which sense Adam was deceived. -/
theorem belief_in_leniency_and_belief_in_the_serpents_promise_are_distinct_errors {Person Claim : Type}
    (adam eve : Person)
    (equality leniency : Claim)
    (believes : Person → Claim → Prop)
    (eveBelieves : believes eve equality)
    (rejects : ¬ believes adam equality)
    (presumes : believes adam leniency) :
    equality ≠ leniency ∧ ¬ (∀ statement, believes eve statement → believes adam statement) := by
  exact ⟨fun h => rejects (h ▸ presumes), fun transfer => rejects (transfer equality eveBelieves)⟩

/-- II.22.4 §§5–10. SCTA pl-l2d22c4-d1e118, pl-l2d22c4-d1e123, pl-l2d22c4-d1e126, pl-l2d22c4-d1e139, pl-l2d22c4-d1e144. Equal self-excuse and unequal ambitious pride concern different respects. -/
theorem equal_pride_in_excusing_does_not_equate_every_aspect_of_the_fault {Person Regard : Type}
    (adam eve : Person)
    (excuse ambition : Regard)
    (degree : Person → Regard → Nat)
    (equal : degree adam excuse = degree eve excuse)
    (more : degree adam ambition < degree eve ambition) :
    excuse ≠ ambition ∧ ¬ (∀ r, degree adam r = degree eve r) := by
  constructor
  · intro same
    subst ambition
    omega
  · intro all
    have eq := all ambition
    omega

/-- II.22.4 §§11–12 and 5 §§1–2. SCTA pl-l2d22c4-d1e153, pl-l2d22c4-d1e165, pl-l2d22c5-d1e108, pl-l2d22c5-d1e113, pl-l2d22c5-d1e116, pl-l2d22c5-d1e135. Knowledge of the command rules out excuse through ignorance of the command itself. -/
theorem a_known_precept_blocks_an_excuse_for_ignorance_of_that_precept {Person Claim : Type}
    (eve : Person)
    (command promise : Claim)
    (knows misjudges excusedForIgnorance : Person → Claim → Prop)
    (known : knows eve command)
    (error : misjudges eve promise)
    (ground : ∀ p q, excusedForIgnorance p q → ¬ knows p q) :
    misjudges eve promise ∧ ¬ excusedForIgnorance eve command := by
  exact ⟨error, fun h => ground eve command h known⟩

/-- II.23.1 §3. SCTA pl-l2d23c1-d1e126. Comparative excellence does not entail viciousness in the lower nature. -/
theorem a_higher_fixed_good_does_not_make_a_freely_sustainable_good_nature_evil {Nature : Type}
    (free fixed : Nature)
    (better : Nature → Nature → Prop)
    (canStand good : Nature → Prop)
    (ability : canStand free)
    (goodness : ∀ n, canStand n → good n)
    (exceeds : better fixed free) :
    good free ∧ ¬ (∀ x y, better x y → ¬ good y) := by
  have initial := goodness free ability
  exact ⟨initial, fun ranking => ranking fixed free exceeds initial⟩

/-- II.23.3 §§1–5. SCTA pl-l2d23c3-d1e108, pl-l2d23c3-d1e114, pl-l2d23c3-d1e129. Naming and accountability support distinct particular kinds of knowledge. -/
theorem naming_the_animals_and_answering_for_a_command_require_different_knowledge {Person Animal : Type}
    (adam : Person)
    (living : Animal → Prop)
    (names knows : Person → Animal → Prop)
    (liable awareOfDuty : Person → Prop)
    (naming : ∀ x, living x → names adam x)
    (discerns : ∀ p x, names p x → knows p x)
    (fault : liable adam)
    (responsibility : ∀ p, liable p → awareOfDuty p) :
    (∀ x, living x → knows adam x) ∧ awareOfDuty adam := by
  exact ⟨fun x live => discerns adam x (naming x live), responsibility adam fault⟩

/-- II.23.4 explicitly resumes II.4 on the fallen angels. SCTA pl-l2d23c4-d1e108. Apply the same two horns to the first human while retaining knowledge of the command. -/
theorem innocence_excludes_adams_foreknowledge_of_the_fall_even_when_he_knows_the_command
    (foresees frustrated acquiesces miserable guilty knowsCommand : Prop)
    (alternatives : foresees → frustrated ∨ acquiesces)
    (unhappy : frustrated → miserable)
    (fault : acquiesces → guilty)
    (withoutMisery : ¬ miserable)
    (innocent : ¬ guilty)
    (precept : knowsCommand) :
    knowsCommand ∧ ¬ foresees := by
  exact ⟨precept, innocence_excludes_the_fallen_angels_foreseeing_their_fall foresees frustrated acquiesces miserable guilty alternatives unhappy fault withoutMisery innocent⟩

/-- II.22, pl-l2d22c5-d1e141. A good capacity can be exercised in an evil act of consent, so blanket transfer of goodness from faculty to act fails. -/
theorem the_goodness_of_a_faculty_does_not_transfer_to_every_consent_it_produces {Item : Type}
    (faculty consent : Item)
    (good : Item → Prop)
    (produces : Item → Item → Prop)
    (choice : good faculty)
    (exercise : produces faculty consent)
    (moralFault : ¬ good consent) :
    ¬ (∀ x y, good x → produces x y → good y) := by
  exact fun transfer => moralFault (transfer faculty consent choice exercise)

/-- II.23 c.1 §2. Distinguish the nature produced, the fault voluntarily done, and the benefit God draws from the fault. SCTA pl-l2d23c1-d1e114. -/
theorem creating_a_good_nature_can_be_justified_in_the_presence_of_its_foreseen_fault {Creature Act Benefit : Type}
    (person : Creature)
    (fault : Act)
    (fruit : Benefit)
    (madeGood : Creature → Prop)
    (owns : Creature → Act → Prop)
    (occasions : Act → Benefit → Prop)
    (goodFruit : Benefit → Prop)
    (goodInItself : Act → Prop)
    (nature : madeGood person)
    (voluntary : owns person fault)
    (occasion : occasions fault fruit)
    (profit : goodFruit fruit)
    (evil : ¬ goodInItself fault) :
    (∃ p a, madeGood p ∧ owns p a ∧ ¬ goodInItself a) ∧ (∃ b, occasions fault b ∧ goodFruit b) := by
  obtain ⟨goodEffect, stillEvil⟩ := a_benefit_from_an_evil_does_not_make_the_fault_good_in_itself fault fruit occasions goodFruit goodInItself occasion profit evil
  exact ⟨⟨person, fault, nature, voluntary, stillEvil⟩, goodEffect⟩

/-- II.23. Augustine distinguishes the absence of an occasion of evil from the freedom to reject its suggestion with divine aid. The commendation concerns nonconsent amid trial. SCTA pl-l2d23c1-d1e111. -/
theorem faced_with_a_suggestion_the_capacity_to_refuse_with_aid_is_a_different_ground_of_praise_from_being_untemptable {Agent : Type}
    (person : Agent)
    (canBeTempted canResist withHelp freedomForResistance : Agent → Prop)
    (temptable : canBeTempted person)
    (capacity : canResist person)
    (divineAid : withHelp person)
    (praise : ∀ x, canBeTempted x → canResist x → withHelp x → freedomForResistance x) :
    freedomForResistance person ∧ ¬ (∀ x, freedomForResistance x → ¬ canBeTempted x) := by
  have ground := praise person temptable capacity divineAid
  exact ⟨ground, fun require => require person ground temptable⟩

/-- II.23. The challenge from omnipotence is granted, while the occurrence is denied. The efficacy of willing from Book I makes nonoccurrence evidence of nonwilling and leaves the further reason unspecified. SCTA pl-l2d23c1-d1e144. -/
theorem the_granted_power_to_convert_a_particular_will_does_not_imply_that_its_conversion_was_chosen {Work : Type}
    (conversion : Work)
    (possible chosen performed : Work → Prop)
    (power : possible conversion)
    (didNot : ¬ performed conversion)
    (efficacy : ∀ w, chosen w → performed w)
    (actuality : ∀ w, performed w → possible w) :
    (possible conversion ∧ ¬ chosen conversion) ∧ (∀ w, chosen w → possible w) ∧ ¬ (∀ w, possible w → chosen w) := by
  have notChosen : ¬ chosen conversion := fun w => didNot (efficacy conversion w)
  have comparison := the_works_willed_form_a_proper_part_of_the_works_within_power_under_lombards_unperformed_alternative conversion chosen performed possible efficacy actuality power notChosen
  exact ⟨⟨power, notChosen⟩, comparison⟩

/-- II.23. The initial endowment is restricted to the knowledge fitting the first perfection. Its acquisition at creation excludes a first acquisition after an interval of study. SCTA pl-l2d23c2-d1e108. -/
theorem the_knowledge_given_at_the_outset_cannot_have_been_first_acquired_by_a_later_course_of_study {Subject : Type}
    (truth : Subject)
    (givenAtCreation laterFirstAcquiredByStudy : Subject → Prop)
    (firstPossession : Subject → Nat)
    (beginning : Nat)
    (gift : givenAtCreation truth)
    (atOutset : ∀ x, givenAtCreation x → firstPossession x = beginning)
    (delay : ∀ x, laterFirstAcquiredByStudy x → beginning < firstPossession x) :
    firstPossession truth = beginning ∧ ¬ laterFirstAcquiredByStudy truth ∧ ¬ (∀ x, givenAtCreation x → laterFirstAcquiredByStudy x) := by
  have first := atOutset truth gift
  have noStudy : ¬ laterFirstAcquiredByStudy truth := by
    intro studied
    have after := delay truth studied
    omega
  exact ⟨first, noStudy, fun all => noStudy (all truth gift)⟩

/-- II.23. Lombard and Hugh explain why Scripture here educates the soul rather than supplying technical instruction in care of animals and bodily life. The differing losses at the fall determine what restorative teaching must address. SCTA pl-l2d23c3-d1e114. -/
theorem the_difference_between_retained_practical_knowledge_and_lost_knowledge_of_the_soul_explains_the_scope_of_restorative_teaching {Knowledge : Type}
    (husbandry bodilyCare knowledgeOfSoul : Knowledge)
    (retained lost requiresRestorativeTeaching : Knowledge → Prop)
    (practical : retained husbandry ∧ retained bodilyCare)
    (spiritual : lost knowledgeOfSoul)
    (loss : ∀ x, lost x → requiresRestorativeTeaching x)
    (retention : ∀ x, retained x → ¬ requiresRestorativeTeaching x) :
    (requiresRestorativeTeaching knowledgeOfSoul ∧ ¬ requiresRestorativeTeaching husbandry ∧ ¬ requiresRestorativeTeaching bodilyCare) ∧ knowledgeOfSoul ≠ husbandry := by
  have soul := loss knowledgeOfSoul spiritual
  have animals := retention husbandry practical.1
  have body := retention bodilyCare practical.2
  exact ⟨⟨soul, animals, body⟩, fun same => animals (same ▸ soul)⟩

/-- II.23. Lombard and Hugh distinguish three modes of knowing one Creator. Adam apprehends an inward presence, while ordinary faith reaches through hearing and the saints have an excellence he lacked. SCTA pl-l2d23c3-d1e122. -/
theorem adams_inward_apprehension_of_the_creator_has_a_mode_distinct_from_hearing_alone_and_from_the_saints_final_vision {State : Type}
    (present innocence finalState : State)
    (inwardPresent finalExcellence : State → Prop)
    (ordinary : ¬ inwardPresent present)
    (adam : inwardPresent innocence)
    (limited : ¬ finalExcellence innocence)
    (saints : finalExcellence finalState) :
    (innocence ≠ present ∧ innocence ≠ finalState) ∧ ¬ (∀ s, inwardPresent s → finalExcellence s) := by
  exact ⟨⟨(fun same => ordinary (same ▸ adam)), (fun same => limited (same ▸ saints))⟩, fun all => limited (all innocence adam)⟩

/-- II.23. Knowing how one ought to act toward superior, equal and inferior does not amount to predicting whether that duty will be fulfilled. Lombard adduces the earlier dilemma from the angelic case. SCTA pl-l2d23c4-d1e108. -/
theorem original_knowledge_of_duty_can_extend_to_every_assigned_relation_without_revealing_the_future_failure_to_observe_it {Relation : Type}
    (assigned knowsDuty : Relation → Prop)
    (foresees frustrated acquiesces miserable guilty knowsCommand : Prop)
    (office : ∀ r, assigned r → knowsDuty r)
    (alternatives : foresees → frustrated ∨ acquiesces)
    (unhappy : frustrated → miserable)
    (fault : acquiesces → guilty)
    (withoutMisery : ¬ miserable)
    (innocent : ¬ guilty)
    (precept : knowsCommand) :
    ((∀ r, assigned r → knowsDuty r) ∧ knowsCommand) ∧ ¬ foresees ∧ ¬ (((∀ r, assigned r → knowsDuty r) ∧ knowsCommand) → foresees) := by
  have result := innocence_excludes_adams_foreknowledge_of_the_fall_even_when_he_knows_the_command foresees frustrated acquiesces miserable guilty knowsCommand alternatives unhappy fault withoutMisery innocent precept
  have duty := And.intro office result.1
  exact ⟨duty, result.2, fun forecast => result.2 (forecast duty)⟩

/-- II.23. Augustine grants the conditional about God willing human goodness. The different choices of the creatures nevertheless have different effects under the actual disposition. SCTA pl-l2d23c1-d1e135. -/
theorem the_choice_to_leave_the_outcome_to_the_creatures_willing_is_compatible_with_reward_and_just_punishment {Person : Type}
    (upright wicked : Person)
    (choosesGood choosesEvil bearsFruit facesPunishment : Person → Prop)
    (willsEveryPersonGood : Prop)
    (condition : willsEveryPersonGood → (∀ p, choosesGood p))
    (first : choosesGood upright)
    (second : choosesEvil wicked)
    (opposed : ∀ p, choosesEvil p → ¬ choosesGood p)
    (reward : ∀ p, choosesGood p → bearsFruit p)
    (justice : ∀ p, choosesEvil p → facesPunishment p) :
    (bearsFruit upright ∧ facesPunishment wicked) ∧ upright ≠ wicked ∧ ¬ willsEveryPersonGood := by
  have contrary := opposed wicked second
  exact ⟨⟨reward upright first, justice wicked second⟩, (fun eq => contrary (eq ▸ first)), fun universal => contrary (condition universal wicked)⟩

/-- II.22. The Philippians gloss says Christ claims what is his by nature, whereas a creature grasps at what is not its own. What determines usurpation in this reading is the relation of the claim to the claimant’s title. SCTA pl-l2d22c4-d1e135. -/
theorem pauls_denial_of_robbery_tests_whether_the_equality_claimed_belongs_to_the_claimant {Person : Type}
    (christ claimant : Person)
    (claims rightful usurps : Person → Prop)
    (equalByNature : rightful christ)
    (profession : claims christ)
    (usurper : claims claimant ∧ ¬ rightful claimant)
    (criterion : ∀ p, usurps p ↔ claims p ∧ ¬ rightful p) :
    (claims christ ∧ ¬ usurps christ) ∧ usurps claimant ∧ ¬ (∀ p, claims p → usurps p) := by
  have noTheft : ¬ usurps christ := fun theft => ((criterion christ).1 theft).2 equalByNature
  exact ⟨⟨profession,noTheft⟩,(criterion claimant).2 usurper,fun all => noTheft (all christ profession)⟩

/-- II.22. Augustine on Psalm 68 compares Christ who pays without having stolen with those who seek divinity not rightfully theirs. Lombard’s Psalter explicitly names Adam and Eve. Sharing a consequence therefore does not settle its moral ground. SCTA pl-l2d22c4-d1e129. -/
theorem the_innocent_payment_in_the_psalm_blocks_an_inference_from_bearing_the_penalty_to_having_usurped_divinity {Person : Type}
    (christ adam eve : Person)
    (claims rightful usurps bearsPenalty : Person → Prop)
    (nativeTitle : rightful christ)
    (profession : claims christ)
    (adamCase : claims adam ∧ ¬ rightful adam)
    (eveCase : claims eve ∧ ¬ rightful eve)
    (criterion : ∀ p, usurps p ↔ claims p ∧ ¬ rightful p)
    (innocentPayment : bearsPenalty christ)
    (humanLoss : bearsPenalty adam ∧ bearsPenalty eve) :
    (bearsPenalty christ ∧ ¬ usurps christ) ∧ (bearsPenalty adam ∧ usurps adam) ∧ (bearsPenalty eve ∧ usurps eve) ∧ ¬ (∀ p, bearsPenalty p → usurps p) := by
  have first := pauls_denial_of_robbery_tests_whether_the_equality_claimed_belongs_to_the_claimant christ adam claims rightful usurps nativeTitle profession adamCase criterion
  have second := (criterion eve).2 eveCase
  exact ⟨⟨innocentPayment,first.1.2⟩,⟨humanLoss.1,first.2.1⟩,⟨humanLoss.2,second⟩,fun all => first.1.2 (all christ innocentPayment)⟩

/-- II.22. Psalm 70:19 concerns two manners of imitating God. The creature can preserve the likeness given by obeying and loving its enemies, or seek perversely to be under no ruler. The difference lies in the dependence which each mode retains or rejects. SCTA pl-l2d22c4-d1e132. -/
theorem imitation_by_obedience_and_imitation_by_refusing_a_ruler_yield_opposite_judgments_about_likeness {Act : Type}
    (lovingEnemies selfRule : Act)
    (imitates obeys preservesImage rejectsRule : Act → Prop)
    (gospel : imitates lovingEnemies ∧ obeys lovingEnemies)
    (aspiration : imitates selfRule ∧ rejectsRule selfRule)
    (gift : ∀ x, obeys x → preservesImage x)
    (loss : ∀ x, rejectsRule x → ¬ preservesImage x) :
    (imitates lovingEnemies ∧ preservesImage lovingEnemies) ∧ (imitates selfRule ∧ ¬ preservesImage selfRule) ∧ lovingEnemies ≠ selfRule ∧ ¬ (∀ x, imitates x → preservesImage x) := by
  have kept := gift lovingEnemies gospel.2
  have lost := loss selfRule aspiration.2
  exact ⟨⟨gospel.1,kept⟩,⟨aspiration.1,lost⟩,fun same => lost (same ▸ kept),fun all => lost (all selfRule aspiration.1)⟩

/-- II.22. One reported reading takes the attribution to Adam personally. He can desire the promised elevation while judging it impossible. His belief in pardon is a different belief, and the Master attributes a stronger ambition to Eve. SCTA pl-l2d22c4-d1e139. -/
theorem on_the_first_reply_adam_can_desire_the_promised_excellence_without_believing_it_possible {Person Claim : Type}
    (adam eve : Person)
    (equality leniency : Claim)
    (believes wishes : Person → Claim → Prop)
    (intensity : Person → Nat)
    (eveBelieves : believes eve equality)
    (adamRejects : ¬ believes adam equality)
    (presumes : believes adam leniency)
    (firstDesire : wishes adam equality)
    (secondDesire : wishes eve equality)
    (ranking : intensity adam < intensity eve) :
    equality ≠ leniency ∧ (wishes adam equality ∧ ¬ believes adam equality) ∧ (wishes eve equality ∧ believes eve equality) ∧ intensity adam < intensity eve ∧ ¬ (∀ p q, wishes p q → believes p q) := by
  have distinction := belief_in_leniency_and_belief_in_the_serpents_promise_are_distinct_errors adam eve equality leniency believes eveBelieves adamRejects presumes
  exact ⟨distinction.1,⟨firstDesire,adamRejects⟩,⟨secondDesire,eveBelieves⟩,ranking,fun collapse => adamRejects (collapse adam equality firstDesire)⟩

/-- II.22. Another answer takes the desire ascribed to Adam in a derivative sense. A personal desire of Eve can be referred to the origin from which she was formed. That convention of attribution cannot by itself settle what Adam personally wanted. SCTA pl-l2d22c4-d1e144. -/
theorem a_wish_ascribed_by_origin_does_not_by_itself_ascribe_the_wish_as_a_personal_act_to_the_one_named {Person : Type}
    (adam eve : Person)
    (fromOrigin : Person → Person → Prop)
    (wishes attributed : Person → Prop)
    (origin : fromOrigin eve adam)
    (herWill : wishes eve)
    (usage : ∀ x y, fromOrigin x y → wishes x → attributed y)
    (testReading : ¬ wishes adam) :
    (wishes eve ∧ attributed adam) ∧ ¬ (∀ p, attributed p → wishes p) ∧ adam ≠ eve := by
  have ascribed := usage eve adam origin herWill
  exact ⟨⟨herWill,ascribed⟩,fun all => testReading (all adam ascribed),fun same => testReading (same.symm ▸ herWill)⟩

/-- II.22. The alternative concerning Romans 5 gives a different reason for singling out the man. Eve is chronologically first. Under the reported counterfactual the corruption of posterity requires the man’s fault. SCTA pl-l2d22c4-d1e144. -/
theorem the_first_person_to_sin_and_the_necessary_condition_for_the_fall_of_posterity_are_different_roles_in_the_reported_answer {Case : Type}
    (onlyWoman actual : Case)
    (womanSins manSins posterityCorrupt : Case → Prop)
    (womanFirst : Prop)
    (chronology : womanFirst)
    (hypothesis : womanSins onlyWoman ∧ ¬ manSins onlyWoman)
    (transmission : ∀ c, posterityCorrupt c → manSins c)
    (actualFall : posterityCorrupt actual) :
    womanFirst ∧ (womanSins onlyWoman ∧ ¬ posterityCorrupt onlyWoman) ∧ manSins actual ∧ ¬ (∀ c, womanSins c → posterityCorrupt c) := by
  have exempt : ¬ posterityCorrupt onlyWoman := fun loss => hypothesis.2 (transmission onlyWoman loss)
  exact ⟨chronology,⟨hypothesis.1,exempt⟩,transmission actual actualFall,fun all => exempt (all onlyWoman hypothesis.1)⟩

/-- II.23. Augustine locates one good in the saints among the angels and another in the human saints. Praise for the higher alone would leave out a distinct positive reason for praising the creator. SCTA pl-l2d23c1-d1e126. -/
theorem the_higher_good_of_the_holy_angels_does_not_exhaust_the_reasons_for_praising_the_creation_of_free_natures {Nature : Type}
    (free fixed : Nature)
    (better : Nature → Nature → Prop)
    (canStand good groundOfPraise : Nature → Prop)
    (ability : canStand free)
    (goodness : ∀ n, canStand n → good n)
    (ranking : better fixed free)
    (strict : ∀ n, ¬ better n n)
    (angelic : good fixed)
    (acknowledge : ∀ n, good n → groundOfPraise n) :
    (groundOfPraise fixed ∧ groundOfPraise free ∧ free ≠ fixed) ∧ ¬ (∀ n, groundOfPraise n → n = fixed) := by
  have lower := a_higher_fixed_good_does_not_make_a_freely_sustainable_good_nature_evil free fixed better canStand good ability goodness ranking
  have different : free ≠ fixed := fun same => strict fixed (same ▸ ranking)
  have second := acknowledge free lower.1
  exact ⟨⟨acknowledge fixed angelic,second,different⟩,fun only => different (only free second)⟩

/-- II.23. The guardian who owes care to the ox and the creature served by that care have distinct relations to the law. In I.39 universal providence already includes the ox. SCTA pl-l2d23c3-d1e114. -/
theorem delegating_the_care_of_the_ox_to_a_rational_keeper_leaves_the_ox_within_divine_providence {Being : Type}
    (keeper ox : Being)
    (creature governed lawReceiver rational : Being → Prop)
    (assigned receivesBenefit owesProvision : Being → Being → Prop)
    (beast : creature ox)
    (care : ∀ x, creature x → governed x)
    (irrational : ¬ rational ox)
    (precepts : ∀ x, lawReceiver x → rational x)
    (entrusted : assigned keeper ox)
    (service : receivesBenefit keeper ox)
    (duty : ∀ x y, assigned x y → receivesBenefit x y → owesProvision x y)
    (recipient : lawReceiver keeper) :
    (governed ox ∧ owesProvision keeper ox) ∧ (lawReceiver keeper ∧ ¬ lawReceiver ox) ∧ keeper ≠ ox := by
  have positions := universal_care_can_include_oxen_without_giving_them_the_rational_law ox creature governed lawReceiver rational beast care irrational precepts
  exact ⟨⟨positions.1,duty keeper ox entrusted service⟩,⟨recipient,positions.2⟩,fun same => positions.2 (same ▸ recipient)⟩

/-- II.23. Genesis 2 licenses an inference from naming the animals to knowledge relevant for their government. The proposition keeps the range of required knowledge explicit and compares it to the river-stones illustration in Aquinas. SCTA pl-l2d23c3-d1e114. -/
theorem knowledge_of_the_animal_kinds_one_must_govern_does_not_require_knowledge_of_every_singular_fact {Kind Fact : Type}
    (names caresFor : Kind → Prop)
    (natureOf : Kind → Fact)
    (knows : Fact → Prop)
    (countInRiver : Fact)
    (steward : ∀ k, caresFor k → names k)
    (suitable : ∀ k, names k → knows (natureOf k))
    (omitted : ¬ knows countInRiver) :
    (∀ k, caresFor k → knows (natureOf k)) ∧ (∀ k, caresFor k → natureOf k ≠ countInRiver) ∧ ¬ (∀ f, knows f) := by
  have relevant := fun k charged => suitable k (steward k charged)
  exact ⟨relevant,fun k charged same => omitted (same ▸ relevant k charged),fun all => omitted (all countInRiver)⟩

/-- II.23. Hugh first argues from the knowledge bestowed for preserving temporal life to the knowledge due for the higher end. The Master retains the intermediate mode of contemplation and omits the introductory comparison. SCTA pl-l2d23c3-d1e122. -/
theorem the_higher_end_calls_for_knowledge_of_the_creator_without_conferring_the_final_mode_of_vision_at_creation {State End : Type}
    (present innocence finalState : State)
    (temporal eternal : End)
    (greater : End → End → Prop)
    (provided : End → Prop)
    (inwardPresent finalExcellence : State → Prop)
    (lesser : provided temporal)
    (rank : greater eternal temporal)
    (fitting : ∀ x y, greater x y → provided y → provided x)
    (ordinary : ¬ inwardPresent present)
    (adam : inwardPresent innocence)
    (limited : ¬ finalExcellence innocence)
    (saints : finalExcellence finalState) :
    (provided eternal ∧ inwardPresent innocence) ∧ (innocence ≠ present ∧ innocence ≠ finalState) ∧ ¬ (∀ s, inwardPresent s → finalExcellence s) := by
  have modes := adams_inward_apprehension_of_the_creator_has_a_mode_distinct_from_hearing_alone_and_from_the_saints_final_vision present innocence finalState inwardPresent finalExcellence ordinary adam limited saints
  exact ⟨⟨fitting eternal temporal rank lesser,adam⟩,modes⟩

/-- II.23. The scope of the Master’s “neither so in an enigma as in this life” is compared to Aquinas’s distinction between seeing in a created effect and being distracted by sensible things after sin. SCTA pl-l2d23c3-d1e122. -/
theorem exemption_from_the_obscurity_of_sin_does_not_remove_every_created_medium_of_contemplation {State : Type}
    (innocence present : State)
    (throughEffect distracted : State → Prop)
    (createdMedium : throughEffect innocence)
    (unimpeded : ¬ distracted innocence)
    (presentBurden : distracted present) :
    (throughEffect innocence ∧ ¬ distracted innocence) ∧ present ≠ innocence ∧ ¬ (∀ s, throughEffect s → distracted s) ∧ ¬ (∀ s, ¬ distracted s → ¬ throughEffect s) := by
  exact ⟨⟨createdMedium,unimpeded⟩,fun same => unimpeded (same ▸ presentBurden),fun collapse => unimpeded (collapse innocence createdMedium),fun remove => remove innocence unimpeded createdMedium⟩

/-- II.22. Augustine speaks of pride preceding the fall and cites the heart being lifted up before ruin. The Master makes explicit two possible termini of priority, the preceding suggestion and the ensuing outward eating. SCTA pl-l2d22c1-d1e114 and pl-l2d22c1-d1e132. SCTA pl-l2d22c1-d1e108. -/
theorem the_same_word_for_prior_pride_can_precede_the_deed_without_making_pride_prior_to_the_external_occasion {Moment : Type}
    (occasion interior eating : Moment)
    (atTime : Moment → Nat)
    (suggested : atTime occasion < atTime interior)
    (choice : atTime interior < atTime eating) :
    (atTime interior < atTime eating ∧ ¬ atTime interior < atTime occasion) ∧ (occasion ≠ eating ∧ interior ≠ eating) ∧ ¬ (∀ x, atTime x < atTime eating → atTime x < atTime occasion) := by
  have relative := pride_can_precede_the_outward_act_without_preceding_the_suggestion (atTime occasion) (atTime interior) (atTime eating) suggested choice
  have various : occasion ≠ eating := fun eq => Nat.lt_irrefl _ (eq ▸ relative.1)
  have internal : interior ≠ eating := fun eq => Nat.lt_irrefl _ (eq ▸ choice)
  exact ⟨⟨choice,relative.2⟩,⟨various,internal⟩,fun all => relative.2 (all interior choice)⟩

/-- II.22. The Master assigns quae to the woman rather than the pride. The independent Augustine at XI.30.39 gives exposed and humbled, whereas the ordinary gloss and Lombard read exposed or destroyed. SCTA pl-l2d22c1-d1e118. SCTA pl-l2d22c2-d1e111. -/
theorem the_masters_antecedent_for_the_relative_in_augustines_sentence_leaves_the_woman_in_place_before_her_proud_response {Referent : Type}
    (woman disposition : Referent)
    (designates : Referent → Prop)
    (existsBeforeTest : Referent → Prop)
    (suggestion pride eating : Nat)
    (relative : designates woman)
    (single : ∀ x y, designates x → designates y → x = y)
    (personBefore : existsBeforeTest woman)
    (later : ¬ existsBeforeTest disposition)
    (occasion : suggestion < pride)
    (assent : pride < eating) :
    (designates woman ∧ ¬ designates disposition ∧ woman ≠ disposition) ∧ (pride < eating ∧ ¬ pride < suggestion) ∧ ¬ (∀ x y, designates x → existsBeforeTest x → existsBeforeTest y) := by
  have separate : woman ≠ disposition := fun eq => later (eq ▸ personBefore)
  have chosen : ¬ designates disposition := fun h => separate (single woman disposition relative h)
  have prior := pride_can_precede_the_outward_act_without_preceding_the_suggestion suggestion pride eating occasion assent
  exact ⟨⟨relative,chosen,separate⟩,⟨assent,prior.2⟩,fun all => later (all woman disposition relative personBefore)⟩

/-- II.22. Augustine XI.27.34 distinguishes the non-rational animal serving as an instrument for sounds from the rational woman using her own power of speech under persuasion. Both can transmit a suggestion without the same personal authorship. SCTA pl-l2d22c1-d1e121. -/
theorem a_rational_hearer_can_pass_on_a_suggestion_in_her_own_speech_without_becoming_an_instrument_in_the_serpents_sense {Being : Type}
    (enemy serpent woman : Being)
    (speaksThrough persuades : Being → Being → Prop)
    (rational authors speaksHerself : Being → Prop)
    (organ : speaksThrough enemy serpent)
    (animal : ¬ rational serpent)
    (authorship : ∀ x, authors x → rational x)
    (human : rational woman)
    (influence : persuades enemy woman)
    (own : speaksHerself woman)
    (speaker : ∀ x, speaksHerself x → authors x) :
    (speaksThrough enemy serpent ∧ ¬ authors serpent) ∧ (persuades enemy woman ∧ authors woman ∧ woman ≠ serpent) ∧ ¬ (∀ x y, persuades x y → ¬ authors y) := by
  have tool := the_permitted_instrument_of_a_temptation_need_not_be_its_rational_author enemy serpent speaksThrough rational authors organ animal authorship
  have actual := speaker woman own
  exact ⟨tool,⟨influence,actual,fun eq => animal (eq ▸ human)⟩,fun rule => rule enemy woman influence actual⟩

/-- II.22. Lombard assigns the external persuasion to the devil and the human assent to free choice. The capacity is good even in the agent who puts it to evil use. He anticipates the fuller discussion of the origin of evil in II.34. SCTA pl-l2d22c5-d1e138. SCTA pl-l2d22c5-d1e141. -/
theorem the_good_power_of_choice_and_the_evil_consent_have_different_moral_predicates_while_the_external_speaker_supplies_the_occasion {Person : Type}
    (agent resisting : Person)
    (suggested consents guiltyOfAssent hasGoodPower : Person → Prop)
    (external : suggested agent)
    (choice : consents agent)
    (wrong : ∀ p, consents p → guiltyOfAssent p)
    (power : hasGoodPower agent)
    (second : suggested resisting)
    (resists : ¬ consents resisting)
    (requires : ∀ p, guiltyOfAssent p → consents p) :
    (suggested agent ∧ hasGoodPower agent ∧ guiltyOfAssent agent) ∧ (suggested resisting ∧ ¬ guiltyOfAssent resisting ∧ agent ≠ resisting) ∧ ¬ (∀ p, suggested p → guiltyOfAssent p) ∧ ¬ (∀ p, hasGoodPower p → ¬ guiltyOfAssent p) := by
  have limit := an_unconsented_suggestion_does_not_entail_the_sin_of_the_person_tempted resisting suggested consents guiltyOfAssent second resists requires
  have fault := wrong agent choice
  have different : agent ≠ resisting := fun eq => resists (eq ▸ choice)
  exact ⟨⟨external,power,fault⟩,⟨second,limit.1,different⟩,limit.2,fun all => all agent power fault⟩

end Lombard
