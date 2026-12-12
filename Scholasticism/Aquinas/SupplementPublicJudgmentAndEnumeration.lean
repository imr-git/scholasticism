import Scholasticism.Aquinas.SupplementConscienceAndEvidence

namespace Aquinas.Supplement

/-- ST Suppl. 87.2, arg. 1 Angelic speech and naturally hidden thoughts. -/
theorem angelic_ignorance_of_an_undisclosed_free_thought_sets_a_bound_only_on_the_corresponding_natural_mode
    (Kind : Type)
    (thought : Kind)
    (angelicNatural sign direct humanNatural : Kind → Prop)
    (modes : ∀ t, angelicNatural t → sign t ∨ direct t)
    (free : ∀ t, ¬ direct t)
    (concealed : ¬ sign thought)
    (comparison : ∀ t, humanNatural t → angelicNatural t)
    : ¬ humanNatural thought := fun h => Aquinas.Prima.signs_of_thought_and_unmanifested_free_thought Kind angelicNatural sign direct modes free thought concealed (comparison thought h)

/-- ST Suppl. 87.2, arg. 2 A deed in itself, in its cause or in an effect. -/
theorem excluding_three_modes_for_one_witness_defeats_a_claim_of_universal_knowledge_only_if_the_list_is_exhaustive
    (Person Kind : Type)
    (witness : Person)
    (deed : Kind)
    (direct inCause inEffect knows : Person → Kind → Prop)
    (modes : ∀ p d, knows p d → direct p d ∨ inCause p d ∨ inEffect p d)
    (limits : ¬ direct witness deed ∧ ¬ inCause witness deed ∧ ¬ inEffect witness deed)
    : ¬ (∀ p d, knows p d) := fun h => (modes _ _ (h _ _)).elim limits.1 (fun k => k.elim limits.2.1 limits.2.2)

/-- ST Suppl. 87.2, arg. 3 Chrysostom’s warning about neglect of confession. -/
theorem a_warning_about_public_shame_does_not_exclude_disclosure_of_confessed_deeds_without_an_exclusive_link_to_negligence
    (Kind : Type)
    (deed : Kind)
    (confessed neglected disclosed : Kind → Prop)
    (confession : confessed deed)
    (excludes : ∀ d, confessed d → ¬ neglected d)
    (converse : ∀ d, disclosed d → neglected d)
    : ¬ disclosed deed := fun h => excludes _ confession (converse _ h)

/-- ST Suppl. 87.2, arg. 4 Companions in wrongdoing. -/
theorem the_claim_that_public_knowledge_reduces_shame_relies_on_every_comparison_with_companions_giving_relief
    (publicNews knowsCompanions reducedShame : Prop)
    (publication : publicNews → knowsCompanions)
    (socialComfort : knowsCompanions → reducedShame)
    (unabated : ¬ reducedShame)
    : ¬ publicNews := fun h => unabated (socialComfort (publication h))

/-- ST Suppl. 87.2, s. c. 1 The reach of 1 Corinthians 4.5. -/
theorem the_gloss_on_hidden_things_includes_both_intentions_and_external_deeds_as_objects_of_public_notice
    (Person Kind : Type)
    (act thought disclosed : Kind → Prop)
    (knows : Person → Kind → Prop)
    (gloss : ∀ d, act d ∨ thought d → disclosed d)
    (publicScope : ∀ p d, disclosed d → knows p d)
    : ∀ p d, act d ∨ thought d → knows p d := fun p d h => publicScope p d (gloss d h)

/-- ST Suppl. 87.2, s. c. 2 The named instances. -/
theorem publicly_known_pardoned_deeds_defeat_secrecy_as_an_automatic_effect_of_pardon
    (Kind : Type)
    (david : Kind)
    (forgiven publicKnown : Kind → Prop)
    (exampleHere : forgiven david ∧ publicKnown david)
    (parity : ∀ x y, forgiven x → forgiven y → publicKnown x → publicKnown y)
    : (∀ y, forgiven y → publicKnown y) ∧ ¬ (∀ y, forgiven y → ¬ publicKnown y) := ⟨fun y h => parity david y exampleHere.1 h exampleHere.2,fun h => h _ exampleHere.1 exampleHere.2⟩

/-- ST Suppl. 87.2, co. Making the justice of a sentence public. -/
theorem the_public_manifestation_of_a_sentences_justice_requires_evidence_for_every_relevant_observer_under_the_authors_rule
    (Person Kind : Type)
    (sentenceKnown seesJustice : Person → Person → Prop)
    (basis : Person → Kind → Prop)
    (knows : Person → Kind → Prop)
    (publicSentence : ∀ viewer subject, sentenceKnown viewer subject)
    (manifestation : ∀ v p, sentenceKnown v p → seesJustice v p)
    (transparency : ∀ v p d, seesJustice v p → basis p d → knows v d)
    : ∀ v p d, basis p d → knows v d := fun v p d h => transparency v p d (manifestation v p (publicSentence v p)) h

/-- ST Suppl. 87.2, co. A specifically identified disagreement with Lombard. -/
theorem the_master_allows_concealment_from_others_consistently_with_personal_recollection_after_pardon
    (Person Kind : Type)
    (owner other : Person)
    (deed : Kind)
    (recalls publiclyKnows : Person → Kind → Prop)
    (pardoned : Kind → Prop)
    (remembers : recalls owner deed)
    (forgiven : pardoned deed)
    (possibility : ¬ publiclyKnows other deed)
    : (∃ d, pardoned d ∧ recalls owner d) ∧ ¬ (∀ p d, recalls p d → (∀ q, publiclyKnows q d)) := Lombard.recall_of_ones_own_pardoned_deeds_does_not_by_itself_entail_disclosure_of_each_such_deed_to_every_other_person owner other deed recalls publiclyKnows pardoned remembers forgiven possibility

/-- ST Suppl. 87.2, co. Knowledge of what was repented. -/
theorem hiding_a_pardoned_deed_can_also_hide_the_full_object_of_a_publicly_praised_act_of_penance
    (Kind : Type)
    (deed penance : Kind)
    (objectOf : Kind → Kind → Prop)
    (fullyKnown known : Kind → Prop)
    (connection : objectOf penance deed)
    (completeAccount : ∀ a d, fullyKnown a → objectOf a d → known d)
    (conceal : ¬ known deed)
    : ¬ fullyKnown penance := fun h => conceal (completeAccount _ _ h connection)

/-- ST Suppl. 87.2, ad 1 Reading the outward sign. -/
theorem an_aggregate_mark_of_glory_cannot_of_itself_identify_each_deed_when_two_histories_have_the_same_total
    (Kind : Type)
    (first second : Kind)
    (total : Kind → Nat)
    (distinct : first ≠ second)
    (equalTotal : total first = total second)
    : ¬ (∃ recover : Nat → Kind, recover (total first) = first ∧ recover (total second) = second) := by
  rintro ⟨recover,hf,hs⟩
  exact distinct (hf.symm.trans ((congrArg recover equalTotal).trans hs))

/-- ST Suppl. 87.2, ad 2 Two means of disclosure. -/
theorem natural_inability_to_see_a_deed_in_itself_leaves_its_effects_and_divine_disclosure_available
    (Kind : Type)
    (deed : Kind)
    (effect divine naturalDirect known : Kind → Prop)
    (routes : effect deed ∨ divine deed)
    (byEffect : ∀ d, effect d → known d)
    (byGift : ∀ d, divine d → known d)
    (limitation : ¬ naturalDirect deed)
    : known deed ∧ ¬ naturalDirect deed := ⟨routes.elim (byEffect deed) (byGift deed),limitation⟩

/-- ST Suppl. 87.2, ad 3 Disclosure and the fear of disgrace. -/
theorem public_remembrance_can_honour_penance_without_shaming_a_person_free_of_fear_of_disgrace
    (Person : Type)
    (saint : Person)
    (commemorated fearsDisgrace ashamed penanceHonoured : Person → Prop)
    (exampleHere : commemorated saint ∧ penanceHonoured saint)
    (glory : ¬ fearsDisgrace saint)
    (shame : ∀ p, ashamed p → fearsDisgrace p)
    : commemorated saint ∧ penanceHonoured saint ∧ ¬ ashamed saint := ⟨exampleHere.1,exampleHere.2,fun h => glory (shame _ h)⟩

/-- ST Suppl. 87.2, ad 4 Human custom and the divine estimate. -/
theorem a_judgment_that_tracks_the_deed_remains_fixed_when_the_number_of_similar_offenders_changes
    (few many gravity : Nat)
    (assessment : Nat → Nat)
    (growth : few < many)
    (truth : ∀ n, assessment n = gravity)
    : few ≠ many ∧ assessment few = assessment many := ⟨Nat.ne_of_lt growth,(truth few).trans (truth many).symm⟩

/-- ST Suppl. 87.3, arg. 1 Wisdom’s series of regrets. -/
theorem successive_lamentation_precludes_a_single_instant_only_if_the_acts_of_attention_themselves_are_distinct_in_time
    (first second : Nat)
    (timeOf : Nat → Nat)
    (sequence : timeOf first < timeOf second)
    : ¬ (∃ t, timeOf first = t ∧ timeOf second = t) := fun ⟨_,a,b⟩ => Nat.ne_of_lt sequence (a.trans b.symm)

/-- ST Suppl. 87.3, arg. 2 What exactly is one in attention?. -/
theorem a_limit_of_one_object_per_intellectual_act_prohibits_seeing_distinct_deeds_in_that_act
    (Person Kind : Type)
    (first second : Kind)
    (sees : Person → Kind → Prop)
    (different : first ≠ second)
    (oneObject : ∀ a x y, sees a x → sees a y → x = y)
    : ¬ (∃ a, sees a first ∧ sees a second) := fun ⟨a,h,k⟩ => different (oneObject a _ _ h k)

/-- ST Suppl. 87.3, arg. 3 Native capacity and supernatural aid. -/
theorem a_natural_limit_of_angelic_cognition_transfers_only_under_a_bound_on_the_same_kind_of_human_cognition
    (human angelic : Nat)
    (eachActHas : Nat)
    (comparison : human ≤ angelic)
    (presentBound : angelic < eachActHas)
    : human < eachActHas := Nat.lt_of_le_of_lt comparison presentBound

/-- ST Suppl. 87.3, s. c. 1 The gloss on Job 8.22. -/
theorem a_single_sudden_appearance_can_be_a_common_time_for_all_the_deeds_brought_to_mind_with_it
    (Kind : Type)
    (appearance : Nat)
    (evil : Kind → Prop)
    (beforeMind : Kind → Nat → Prop)
    (gloss : ∀ d, evil d → beforeMind d appearance)
    : ∃ t, ∀ d, evil d → beforeMind d t := ⟨appearance,gloss⟩

/-- ST Suppl. 87.3, s. c. 2 Augustine’s material register. -/
theorem a_positive_uniform_reading_time_would_bound_the_number_of_entries_that_can_be_read_before_a_deadline
    (entries lower deadline totalTime : Nat)
    (budget : totalTime ≤ deadline)
    (timePerEntry : entries * lower ≤ totalTime)
    (insufficient : deadline < entries * lower)
    : False := (Nat.not_le_of_lt insufficient) (Nat.le_trans timePerEntry budget)

/-- ST Suppl. 87.3, co. The first view and the blessed. -/
theorem seeing_several_deeds_in_the_word_can_unite_them_in_one_intellectual_act
    (Kind Person : Type)
    (word : Person)
    (first second : Kind)
    (inWord : Kind → Prop)
    (through : Kind → Person → Prop)
    (actOf : Person → Nat)
    (seenInAct : Kind → Nat → Prop)
    (given : inWord first ∧ inWord second)
    (medium : ∀ d, inWord d → through d word)
    (consideration : ∀ d f, through d f → seenInAct d (actOf f))
    : ∃ a, seenInAct first a ∧ seenInAct second a := Aquinas.Prima.one_form_can_unite_several_objects_in_an_act Kind Person Nat word inWord through actOf seenInAct medium consideration first second given.1 given.2

/-- ST Suppl. 87.3, co. The limit of the second view. -/
theorem merely_knowing_a_general_kind_does_not_enumerate_the_individual_deeds_under_it
    (Kind : Type)
    (first second : Kind)
    (category : Kind → Nat)
    (distinct : first ≠ second)
    (common : category first = category second)
    : ¬ (∃ recover : Nat → Kind, recover (category first) = first ∧ recover (category second) = second) := an_aggregate_mark_of_glory_cannot_of_itself_identify_each_deed_when_two_histories_have_the_same_total Kind first second category distinct common

noncomputable def timeOfConsideration (bound : Real) : Nat → Real
  | 0 => bound / 2
  | n+1 => (timeOfConsideration bound n + bound) / 2

/-- ST Suppl. 87.3, co. The middle account of wonderfully swift enumeration. -/
theorem any_positive_time_window_contains_ordered_distinct_instants_for_an_arbitrary_finite_list_of_deeds
    (bound : Real)
    (positive : 0 < bound)
    : (∀ n, 0 < timeOfConsideration bound n ∧ timeOfConsideration bound n < bound) ∧ (∀ i j, i < j → timeOfConsideration bound i < timeOfConsideration bound j) := by
  have inside : ∀ n, 0 < timeOfConsideration bound n ∧ timeOfConsideration bound n < bound := by
    intro n
    induction n with
    | zero => simp only [timeOfConsideration]; constructor <;> linarith
    | succ n ih => simp only [timeOfConsideration]; constructor <;> linarith [ih.1,ih.2]
  have increasing : StrictMono (timeOfConsideration bound) := strictMono_nat_of_lt_succ (fun n => by
    change timeOfConsideration bound n < (timeOfConsideration bound n + bound) / 2
    linarith [(inside n).2])
  exact ⟨inside,fun _ _ h => increasing h⟩

/-- ST Suppl. 87.3, ad 1 One reply to both sides of the dispute. -/
theorem the_middle_account_allows_individual_attention_in_order_with_no_lower_bound_on_the_length_of_the_encounter
    (bound : Real)
    (i j : Nat)
    (duration : 0 < bound)
    (orderGiven : i < j)
    : 0 < timeOfConsideration bound i ∧ timeOfConsideration bound i < timeOfConsideration bound j ∧ timeOfConsideration bound j < bound := by
  obtain ⟨inside,increasing⟩ := any_positive_time_window_contains_ordered_distinct_instants_for_an_arbitrary_finite_list_of_deeds bound duration
  exact ⟨(inside i).1,increasing i j orderGiven,(inside j).2⟩

end Aquinas.Supplement
