import Scholasticism.Aquinas.TheLightOfTheMindAndTheBeginningOfDeliberation
import Scholasticism.Lombard.GrowthAndTemptationArguments
import Scholasticism.Aquinas.EvesReplyTheReversalOfAugustinesQuotationAndTheLimitsOfAssent
import Scholasticism.Aquinas.TheUniversalGoodAndAnInclinationReceivedWithinTheWill
import Scholasticism.Lombard.AngelicInnocenceArguments
import Scholasticism.Aquinas.ACommonOriginAndAParticularSuggestion

namespace Aquinas.WarningsAboutTemptationAndTheJudgmentOfAnAppearance

/-- I-II.80.1, arg. 1. In Trinity IV.12.15 the apparent elevation of false mediation is set against frustrated return. Augustine reads the Magi’s return by another way as the contrasting sign of a path through humility. The two paths differentiate appearance and destination. -/
theorem the_affections_that_appear_to_elevate_a_person_can_be_obstacles_to_the_return_envisaged_by_augustine
    {R : Type}
    (proud humble : R)
    (seemsElevating pride obstructs teachesReturn arrives : R → Prop)
    (falseWay : seemsElevating proud ∧ pride proud)
    (vices : ∀ r, pride r → obstructs r)
    (barrier : ∀ r, obstructs r → ¬ arrives r)
    (magi : teachesReturn humble ∧ arrives humble) :
    (seemsElevating proud ∧ ¬ arrives proud) ∧ (teachesReturn humble ∧ arrives humble) ∧ proud ≠ humble ∧ ¬ (∀ r, seemsElevating r → arrives r) := by
  have n := barrier _ (vices _ falseWay.2)
  exact ⟨⟨falseWay.1,n⟩,magi,fun e => n (e.symm ▸ magi.2),fun all => n (all _ falseWay.1)⟩

/-- I-II.80.1, arg. 2. Jerome argues against immunity from trial after baptism, using the invitation to endure in James 1 and Paul’s provision of an exit. The same paragraph denies necessity and depicts the adversary as bringing existing impulses to fruition. Being tempted cannot substitute for consent. -/
theorem jeromes_reader_can_face_a_trial_after_baptism_without_being_necessitated_to_consent_to_vice
    {P : Type}
    (hearer : P)
    (baptized suggested consents guiltyOfAssent canEndure : P → Prop)
    (initiated : baptized hearer)
    (trial : suggested hearer)
    (resists : ¬ consents hearer)
    (culpable : ∀ p, guiltyOfAssent p → consents p)
    (exhortation : ∀ p, suggested p → ¬ consents p → canEndure p) :
    (baptized hearer ∧ suggested hearer ∧ canEndure hearer) ∧ ¬ guiltyOfAssent hearer ∧ ¬ (∀ p, baptized p → ¬ suggested p) := by
  have h := Lombard.an_unconsented_suggestion_does_not_entail_the_sin_of_the_person_tempted hearer suggested consents guiltyOfAssent trial resists culpable
  exact ⟨⟨initiated,trial,exhortation _ trial resists⟩,h.1,fun all => all _ initiated trial⟩

/-- I-II.80.1, co.. Aquinas distinguishes the object itself, its presenter and the agent persuading by the appearance of good. The Prima’s case of an attractive finite good leaving a need unmet gives the argument a concrete restriction on necessity. -/
theorem offering_or_commending_a_finite_good_cannot_make_it_fill_every_object_of_desire
    {O N Agent : Type}
    (food universal : O)
    (unmet : N)
    (offers recommends : Agent → O → Prop)
    (proposer advocate : Agent)
    (attractive necessarilyMoves : O → Prop)
    (fills : O → N → Prop)
    (appeal : attractive food)
    (limit : ¬ fills food unmet)
    (complete : ∀ n, fills universal n)
    (offered : offers proposer food)
    (urged : recommends advocate food)
    (necessity : ∀ x, necessarilyMoves x → ∀ n, fills x n) :
    (offers proposer food ∧ recommends advocate food ∧ attractive food) ∧ (food ≠ universal ∧ ¬ necessarilyMoves food) ∧ ¬ (∀ x, attractive x → necessarilyMoves x) := by
  have h := Aquinas.Prima.a_particular_good_can_attract_the_will_without_filling_the_whole_range_of_its_appetite O N food universal unmet attractive fills appeal limit complete
  have n := fun hn => h.1.2 (necessity _ hn)
  exact ⟨⟨offered,urged,h.1.1⟩,⟨h.2,n⟩,fun all => n (all _ appeal)⟩

/-- I-II.80.2, co.. Aristotle distinguishes what appears and the power which assesses it. The cases of the apparent size of the sun and a double impression from crossed fingers illustrate correction. The Prima’s example provides a distinct case with images and suspended judgment. -/
theorem an_emotion_colored_appearance_can_be_corrected_while_awake_or_occur_in_sleep_without_an_imputable_judgment
    {E : Type}
    (waking dream : E)
    (hasImages usesReason imputed seemsSmall acceptedSmall corrects : E → Prop)
    (awake : hasImages waking ∧ usesReason waking ∧ seemsSmall waking)
    (check : corrects waking)
    (discrimination : ∀ e, corrects e → ¬ acceptedSmall e)
    (sleep : hasImages dream ∧ ¬ usesReason dream)
    (criterion : ∀ e, imputed e → usesReason e) :
    (seemsSmall waking ∧ ¬ acceptedSmall waking) ∧ (hasImages dream ∧ ¬ imputed dream) ∧ waking ≠ dream ∧ ¬ (∀ e, hasImages e → imputed e) := by
  have h := Aquinas.Prima.a_dream_appearance_during_suspended_rational_use_need_not_be_an_imputable_waking_judgment E dream hasImages usesReason imputed sleep criterion
  exact ⟨⟨awake.2.2,discrimination _ check⟩,h.1,fun eq => sleep.2 (eq ▸ awake.2.1),h.2⟩

/-- I-II.80.3, arg. 1. The Job commentary distinguishes the sea animal’s strength from the spiritual power it signifies. All bodily powers falling short in the comparison is compatible with that spiritual power remaining bounded by divine permission. -/
theorem the_power_attributed_to_leviathan_over_earthly_strength_is_itself_subject_to_providence_and_leaves_the_comparison_about_willing_open
    {A : Type}
    (leviathan divine : A)
    (bodily spiritual : A → Prop)
    (canMatch : A → A → Prop)
    (acts permitted : A → Prop)
    (figure : spiritual leviathan)
    (exceeds : ∀ a, bodily a → ¬ canMatch a leviathan)
    (sign : acts leviathan)
    (providence : ∀ a, acts a → permitted a)
    (divineCase : ¬ bodily divine ∧ canMatch divine leviathan) :
    (spiritual leviathan ∧ (∀ a, bodily a → ¬ canMatch a leviathan)) ∧ permitted leviathan ∧ ¬ (∀ a, ¬ canMatch a leviathan) := by
  exact ⟨⟨figure,exceeds⟩,providence _ sign,fun all => all _ divineCase.2⟩

/-- I-II.80.4, arg. 1. Divine Names IV.18 raises a question about the origin of evil. Section 23 denies a demonic evil nature, distinguishing abiding good existence from the loss of angelic goods. Aquinas’s commentary reads the causal claim within the first question. -/
theorem dionysiuss_question_about_the_source_of_evil_preserves_the_goodness_of_the_nature_from_which_the_angel_fell
    {T : Type}
    (first later : T)
    (upright morallyEvil existsAsGood : T → Prop)
    (origin : upright first)
    (fall : morallyEvil later)
    (contrary : ∀ t, upright t → ¬ morallyEvil t)
    (subsists : existsAsGood later) :
    (first ≠ later ∧ ¬ (∀ t, morallyEvil t)) ∧ (existsAsGood later ∧ morallyEvil later) ∧ ¬ (∀ t, morallyEvil t → ¬ existsAsGood t) := by
  have h := Lombard.an_angel_who_falls_from_goodness_cannot_have_been_evil_throughout first later upright morallyEvil origin fall contrary
  exact ⟨h,⟨subsists,fall⟩,fun all => all _ fall subsists⟩

/-- I-II.80.4, arg. 2. In 2 Peter 2:19 the first clause describes teachers promising a freedom they lack. The second supplies the rule from being overcome to servitude. These premises establish neither that every promise comes from a free teacher nor the converse rule from servitude to a particular act of conquest. -/
theorem peters_teacher_can_promise_liberty_while_bound_to_corruption_and_promising_it_does_not_establish_having_it
    {P : Type}
    (teacher volunteer : P)
    (promisesFreedom free conquered subject : P → Prop)
    (claim : promisesFreedom teacher)
    (bondage : conquered teacher)
    (rule : ∀ p, conquered p → subject p)
    (conflict : ∀ p, subject p → ¬ free p)
    (voluntary : subject volunteer ∧ ¬ conquered volunteer) :
    (promisesFreedom teacher ∧ subject teacher ∧ ¬ free teacher) ∧ ¬ (∀ p, promisesFreedom p → free p) ∧ ¬ (∀ p, subject p → conquered p) := by
  have sub := rule _ bondage
  have n := conflict _ sub
  exact ⟨⟨claim,sub,n⟩,fun all => n (all _ claim),fun all => voluntary.2 (all _ voluntary.1)⟩

/-- I-II.80.4, ad 3. Moralia IV.3.8 reads Job 3:4 with two considerations. Bodily infirmity is recalled through the Psalm. The different source of the original temptation is an additional comparison. A later human act may lack a new suggestion while the common condition persists. -/
theorem gregorys_comparison_about_mercy_distinguishes_infirmity_of_flesh_from_having_been_drawn_by_another
    {P : Type}
    (human angel laterHuman : P)
    (embodied inducedAtFall presentlyPrompted carriesEarlierCondition : P → Prop)
    (creatures : embodied human ∧ ¬ embodied angel)
    (causes : inducedAtFall human ∧ ¬ inducedAtFall angel)
    (laterCase : embodied laterHuman ∧ carriesEarlierCondition laterHuman ∧ ¬ presentlyPrompted laterHuman) :
    (embodied human ∧ inducedAtFall human) ∧ (¬ embodied angel ∧ ¬ inducedAtFall angel) ∧ (carriesEarlierCondition laterHuman ∧ ¬ presentlyPrompted laterHuman) ∧ ¬ (∀ p, ¬ presentlyPrompted p → ¬ carriesEarlierCondition p) := by
  exact ⟨⟨creatures.1,causes.1⟩,⟨creatures.2,causes.2⟩,laterCase.2,fun all => all _ laterCase.2.2 laterCase.2.1⟩

/-- I-II.80.1, co.. At the end of the response the Leonine text has directly and sufficiently, and its apparatus records or. Denying both properties jointly is weaker than denying either one separately. A case with directness alone separates the formulae, while the preceding premises exclude both properties from the three modes actually in question. -/
theorem the_two_connectives_in_the_leonine_apparatus_are_distinguished_by_a_direct_but_insufficient_case_and_reconciled_by_the_two_preceding_denials
    {A : Type}
    (proposer : A)
    (direct sufficient : A → Prop)
    (previousDirect : ¬ direct proposer)
    (previousSufficient : ¬ sufficient proposer) :
    (¬ (direct proposer ∧ sufficient proposer) ∧ ¬ (direct proposer ∨ sufficient proposer)) ∧ ¬ (∀ D S : Prop, ¬ (D ∧ S) → ¬ (D ∨ S)) := by
  refine ⟨⟨fun h => previousDirect h.1,fun h => h.elim previousDirect previousSufficient⟩,?_⟩
  intro all
  exact all True False (fun h => h.2) (Or.inl True.intro)

/-- I-II.80.1, ad 3. Aristotle refuses an endless sequence in which every deliberation had to be initiated by an earlier deliberation. Aquinas applies a universal source of interior motion to all deliberation. On his further premises the determination of a particular bad counsel belongs to the choosing agent. -/
theorem a_finite_regress_to_a_source_of_deliberation_does_not_identify_that_source_with_the_determination_of_the_wrong_counsel
    {D : Type}
    (start : D)
    (rank : D → Nat)
    (inChain movedFromAbove determinedByOwnChoice fixedWrongByAnother : D → Prop)
    (beginning : inChain start)
    (regress : ∀ d, inChain d → ¬ movedFromAbove d → (∃ e, inChain e ∧ rank e < rank d))
    (election : determinedByOwnChoice start)
    (immediate : ∀ d, determinedByOwnChoice d → ¬ fixedWrongByAnother d) :
    (∃ d, inChain d ∧ movedFromAbove d) ∧ (inChain start ∧ ¬ fixedWrongByAnother start) ∧ ¬ (∀ d, inChain d → fixedWrongByAnother d) := by
  have h := Aquinas.TheLightOfTheMindAndTheBeginningOfDeliberation.if_every_deliberation_not_moved_from_above_depends_on_an_earlier_deliberation_in_the_chain_a_finite_descent_reaches_a_moved_act start rank inChain movedFromAbove beginning regress
  have n := immediate _ election
  exact ⟨h,⟨beginning,n⟩,fun all => n (all _ beginning)⟩

end Aquinas.WarningsAboutTemptationAndTheJudgmentOfAnAppearance
