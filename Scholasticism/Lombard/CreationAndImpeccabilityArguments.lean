import Scholasticism.Lombard.AdorationAndNaturalSonshipArguments
namespace Lombard

/-- III.11.1. The self-creation reductio from John 1 and Augustine’s exhaustive division. SCTA pl-l3d11c1-d1e132, pl-l3d11c1-d1e148, pl-l3d11c1-d1e154. -/
theorem the_word_through_whom_every_creature_is_made_is_not_one_of_his_creatures {Being : Type}
    (word : Being)
    (created divine : Being → Prop)
    (makes : Being → Being → Prop)
    (throughWord : ∀ x, created x → makes word x)
    (noSelf : ∀ x, ¬ makes x x)
    (division : ∀ x, created x ∨ divine x) :
    ¬ created word ∧ divine word := by
  have unmade : ¬ created word := fun h => noSelf word (throughWord word h)
  exact ⟨unmade, (division word).resolve_left unmade⟩

/-- III.11.2–3. Personal preexistence is compatible with the human nature’s new beginning. SCTA pl-l3d11c2-d1e126, pl-l3d11c3-d1e117, pl-l3d11c3-d1e120, pl-l3d11c3-d1e132, pl-l3d11c3-d1e139, pl-l3d11c3-d1e148, pl-l3d11c3-d1e157, pl-l3d11c3-d1e160. -/
theorem the_man_who_begins_according_to_humanity_can_preexist_according_to_person {Time : Type}
    (prior incarnation : Time)
    (personExists humanExists : Time → Prop)
    (eternal : ∀ t, personExists t)
    (notYet : ¬ humanExists prior)
    (inTime : humanExists incarnation) :
    (personExists prior ∧ ¬ humanExists prior) ∧ (personExists incarnation ∧ humanExists incarnation) ∧ ¬ (∀ t, personExists t → humanExists t) := by
  exact ⟨⟨eternal prior, notYet⟩, ⟨eternal incarnation, inTime⟩, fun all => notYet (all prior (eternal prior))⟩

/-- III.12.1. A possible alternative and the actual fitting choice in the defeated lineage. SCTA pl-l3d12c1-d1e117, pl-l3d12c1-d1e120, pl-l3d12c1-d1e126, pl-l3d12c1-d1e136. -/
theorem an_alternative_lineage_does_not_undo_the_fittingness_of_restoring_adams_own_line {Nature : Type}
    (chosen other : Nature)
    (inAdam assumable actual :  Nature → Prop)
    (ancestry : inAdam chosen)
    (outside : ¬ inAdam other)
    (possible : assumable other)
    (selection : actual chosen)
    (actualLine : ∀ n, actual n → inAdam n) :
    (actual chosen ∧ inAdam chosen) ∧ (∃ n, assumable n ∧ ¬ actual n) := by
  exact ⟨⟨selection, ancestry⟩, ⟨other, possible, fun h => outside (actualLine other h)⟩⟩

/-- III.12.2 invokes Book II’s confirmed angels. An instance of free willing without capacity to sin defeats the objection. SCTA pl-l3d12c2-d1e123, pl-l3d12c2-d1e127. -/
theorem the_confirmed_angels_refute_the_inference_from_freedom_to_peccability_in_christ {Agent : Type}
    (angel christ : Agent)
    (confirmed willing free canSin : Agent → Prop)
    (grace : confirmed angel)
    (voluntary : willing angel)
    (liberty : ∀ a, willing a → free a)
    (stability : ∀ a, confirmed a → ¬ canSin a)
    (fullness : confirmed christ)
    (humanWill : willing christ) :
    (free christ ∧ ¬ canSin christ) ∧ ¬ (∀ p, free p → canSin p) := by
  have angelCase := confirmed_liberty_outlasts_the_possibility_of_sin angel confirmed willing free canSin grace voluntary liberty stability
  exact ⟨⟨liberty christ humanWill, stability christ fullness⟩, angelCase.2⟩

/-- III.12. The Wisdom text permits distribution of its clauses among the head and members. SCTA pl-l3d12c2-d1e136, pl-l3d12c2-d1e142. -/
theorem a_verse_distributed_between_head_and_members_does_not_ascribe_peccability_to_christ {Person : Type}
    (head member : Person)
    (canTransgress hasTransgressed : Person → Prop)
    (innocence : ¬ hasTransgressed head)
    (gift : ¬ canTransgress head)
    (capacity : canTransgress member) :
    (∃ x, ¬ hasTransgressed x) ∧ (∃ x, canTransgress x) ∧ head ≠ member := by
  exact ⟨⟨head, innocence⟩, ⟨member, capacity⟩, fun h => gift (h ▸ capacity)⟩

/-- III.12. Augustine explains how the liberation of both sexes can be displayed in one Incarnation. SCTA pl-l3d12c3-d1e123. -/
theorem birth_from_a_woman_supplies_a_second_sign_in_augustines_argument_of_fittingness {Sex Sign : Type}
    (male female : Sex)
    (assumption birth : Sign)
    (shows : Sign → Sex)
    (distinct : male ≠ female)
    (assumed : shows assumption = male)
    (mother : shows birth = female) :
    assumption ≠ birth ∧ (∃ x y, shows x = male ∧ shows y = female) := by
  refine ⟨?_, ⟨assumption, birth, assumed, mother⟩⟩
  intro same
  exact distinct (assumed.symm.trans ((congrArg shows same).trans mother))

/-- III.11. Magister III.12 c.1. The temporal human title and the power under which the earlier act was performed answer different questions. SCTA pl-l3d11c3-d1e132, pl-l3d11c3-d1e148, pl-l3d11c3-d1e157, pl-l3d11c3-d1e160. -/
theorem a_person_named_as_the_child_can_create_the_stars_without_the_human_nature_existing_at_the_creation {Person Time : Type}
    (word child : Person)
    (creation incarnation : Time)
    (createsStars : Person → Prop)
    (personExists humanExists : Time → Prop)
    (exercisesHumanPower : Person → Time → Prop)
    (same : child = word)
    (creator : createsStars word)
    (eternal : ∀ t, personExists t)
    (notYet : ¬ humanExists creation)
    (assumed : humanExists incarnation)
    (requiresNature : ∀ p t, exercisesHumanPower p t → humanExists t) :
    createsStars child ∧ (personExists creation ∧ ¬ exercisesHumanPower child creation) ∧ (personExists incarnation ∧ humanExists incarnation) := by
  have times := the_man_who_begins_according_to_humanity_can_preexist_according_to_person creation incarnation personExists humanExists eternal notYet assumed
  exact ⟨same.symm ▸ creator, ⟨times.1.1, fun act => times.1.2 (requiresNature child creation act)⟩, times.2.1⟩

/-- III.12. Lombard poses a modal chain from possible sin through possible condemnation. Essential divinity closes the chain when the question concerns the personal subject. SCTA pl-l3d12c2-d1e117. -/
theorem the_chain_from_possible_sin_through_condemnation_to_possible_nondivinity_excludes_its_first_term_for_the_divine_person {Order : Type}
    (sins condemned divinePerson : Order → Prop)
    (exposure : ∀ w, sins w → (∃ v, condemned v))
    (judgment : ∀ v, condemned v → ¬ divinePerson v)
    (essential : ∀ v, divinePerson v) :
    ((∃ w, sins w) → (∃ v, ¬ divinePerson v)) ∧ ¬ (∃ w, condemned w) ∧ ¬ (∃ w, sins w) := by
  have consequence : (∃ w, sins w) → (∃ v, ¬ divinePerson v) := by
    rintro ⟨w, wrong⟩
    obtain ⟨v, sentence⟩ := exposure w wrong
    exact ⟨v, judgment v sentence⟩
  refine ⟨consequence, ?_, ?_⟩
  · rintro ⟨v, sentence⟩
    exact judgment v sentence (essential v)
  · intro possibleSin
    obtain ⟨v, denial⟩ := consequence possibleSin
    exact denial (essential v)

/-- III.12. A reported school grants a possible female assumption; its preference for the historical arrangement concerns the signs of liberation it supplies. SCTA pl-l3d12c3-d1e120, pl-l3d12c3-d1e123. -/
theorem the_reported_possibility_of_a_female_assumption_is_compatible_with_the_two_signs_in_the_actual_incarnation {Order Sex Sign : Type}
    (actual : Order)
    (male female : Sex)
    (assumption birth : Sign)
    (assumedSex : Order → Sex)
    (shows : Sign → Sex)
    (distinct : male ≠ female)
    (history : assumedSex actual = male)
    (alternative : ∃ w, assumedSex w = female)
    (signOfAssumption : shows assumption = assumedSex actual)
    (mother : shows birth = female) :
    (∃ w, w ≠ actual ∧ assumedSex w = female) ∧ assumption ≠ birth ∧ (∀ s, (s = male ∨ s = female) → (∃ x, shows x = s)) := by
  obtain ⟨w, other⟩ := alternative
  have separate : w ≠ actual := by
    intro same
    exact distinct (history.symm.trans (same ▸ other))
  have sign := signOfAssumption.trans history
  obtain ⟨twoSigns, x, y, first, second⟩ := birth_from_a_woman_supplies_a_second_sign_in_augustines_argument_of_fittingness male female assumption birth shows distinct sign mother
  refine ⟨⟨w, separate, other⟩, twoSigns, ?_⟩
  intro s option
  rcases option with rfl | rfl
  · exact ⟨x, first⟩
  · exact ⟨y, second⟩

/-- III.11. Augustines own example for interpreting what is said and in which respect is the Lord of glory crucified according to flesh and the man judging by divine power. SCTA pl-l3d11c1-d1e120. -/
theorem the_lord_of_glory_can_be_crucified_in_flesh_and_the_man_can_judge_by_divine_authority {Person Nature : Type}
    (son : Person)
    (human divine : Nature)
    (crucifiedBy judgesBy : Person → Nature → Prop)
    (lordOfGlory man : Person → Prop)
    (one : lordOfGlory son ∧ man son)
    (passion : crucifiedBy son human)
    (judicialPower : judgesBy son divine)
    (apart : human ≠ divine)
    (flesh : ∀ n, crucifiedBy son n → n = human)
    (authority : ∀ n, judgesBy son n → n = divine) :
    (∃ p, lordOfGlory p ∧ man p ∧ crucifiedBy p human ∧ judgesBy p divine) ∧ ¬ crucifiedBy son divine ∧ ¬ judgesBy son human := by
  exact ⟨⟨son, one.1, one.2, passion, judicialPower⟩, fun divinePassion => apart (flesh divine divinePassion).symm, fun humanAuthority => apart (authority human humanAuthority)⟩

/-- III.11. Christ described as made for brevity must still be understood with the qualification according to humanity. A context faithful to the explicit form preserves the human reading and excludes the divine reading. SCTA pl-l3d11c1-d1e120, pl-l3d11c2-d1e123, pl-l3d11c2-d1e179. -/
theorem the_human_qualification_can_be_understood_in_a_shorter_utterance_without_expanding_its_intended_scope {Respect : Type}
    (human divine : Respect)
    (explicitlyStated understood : Respect → Prop)
    (qualification : ∀ r, explicitlyStated r ↔ r = human)
    (ellipsis : ∀ r, understood r ↔ explicitlyStated r)
    (distinct : divine ≠ human) :
    understood human ∧ (∀ r, understood r ↔ r = human) ∧ ¬ understood divine := by
  have scope := fun r => (ellipsis r).trans (qualification r)
  exact ⟨(scope human).2 rfl, scope, fun unqualified => distinct ((scope divine).1 unqualified)⟩

/-- III.11. Ambrose first invokes preaching to the whole creation (Mark), then subjection to vanity (Romans). The second major and the distinguishing role of the deliverer are separate from the exclusion of the divine sender from the first audience. SCTA pl-l3d11c1-d1e163. -/
theorem the_gospel_commission_and_the_subjection_to_vanity_give_distinct_tests_in_ambroses_argument_against_a_created_son {Being : Type}
    (son : Being)
    (commissionScope hearer paulineCreation vanity deliverer : Being → Prop)
    (humanityMade : Prop)
    (universal : ∀ p, commissionScope p → hearer p)
    (sender : ¬ hearer son)
    (flesh : humanityMade)
    (subjection : ∀ p, paulineCreation p → vanity p)
    (frees : deliverer son)
    (free : ∀ p, deliverer p → ¬ vanity p) :
    (¬ commissionScope son ∧ humanityMade) ∧ (deliverer son ∧ ¬ vanity son ∧ ¬ paulineCreation son) := by
  have first := commissioned_audience_does_not_include_its_divine_sender son commissionScope hearer humanityMade universal sender flesh
  have notSubject := free son frees
  exact ⟨first, frees, notSubject, fun member => notSubject (subjection son member)⟩

/-- III.11. The assumed humanity is created. Ambrose excludes a created constituent within the divine nature because admitting one there would make the divine nature composite. The two relations must be distinguished. SCTA pl-l3d11c2-d1e123, pl-l3d11c2-d1e179, pl-l3d11c2-d1e183. -/
theorem assuming_a_created_humanity_does_not_place_a_created_component_in_the_simple_divinity {Being : Type}
    (word humanity : Being)
    (takesHumanity inDivineNature : Being → Being → Prop)
    (created composite : Being → Prop)
    (uptake : takesHumanity word humanity)
    (flesh : created humanity)
    (mixture : ∀ p x, inDivineNature p x → created x → composite p)
    (simple : ¬ composite word) :
    (∃ x, takesHumanity word x ∧ created x) ∧ ¬ (∃ x, inDivineNature word x ∧ created x) ∧ ¬ (∀ x, takesHumanity word x → inDivineNature word x) := by
  have noMixture : ¬ (∃ x, inDivineNature word x ∧ created x) := by
    rintro ⟨x, constituent, made⟩
    exact simple (mixture word x constituent made)
  exact ⟨⟨humanity, uptake, flesh⟩, noMixture, fun transfer => noMixture ⟨humanity, transfer humanity uptake, flesh⟩⟩

/-- III.11. The argument from a nondivine created nature to a nondivine personal subject transfers a qualified or tropical predication as if it directly classified the bearer. Lombard denies that step. SCTA pl-l3d11c2-d1e195, pl-l3d11c2-d1e198. -/
theorem a_predicate_true_through_the_assumed_humanity_does_not_class_the_divine_subject_as_a_nondivine_thing {Being : Type}
    (word humanity : Being)
    (takesHumanity : Being → Being → Prop)
    (created divine : Being → Prop)
    (makes : Being → Being → Prop)
    (uptake : takesHumanity word humanity)
    (humanMade : created humanity)
    (throughWord : ∀ x, created x → makes word x)
    (noSelf : ∀ x, ¬ makes x x)
    (division : ∀ x, created x ∨ divine x)
    (distinction : ∀ x, created x → ¬ divine x) :
    (divine word ∧ ¬ created word) ∧ (∃ x, takesHumanity word x ∧ created x ∧ ¬ divine x) ∧ ¬ (∀ p n, takesHumanity p n → ¬ divine n → ¬ divine p) := by
  have person := the_word_through_whom_every_creature_is_made_is_not_one_of_his_creatures word created divine makes throughWord noSelf division
  have nondivine := distinction humanity humanMade
  exact ⟨⟨person.2, person.1⟩, ⟨humanity, uptake, humanMade, nondivine⟩, fun transfer => transfer word humanity uptake nondivine person.2⟩

/-- III.11. Ambrose distributes the predicates of Galatians 4.4. His own Son signifies eternal origin; made of woman the assumption of flesh; made under the law his observance. They still attach to the one whom God sent. SCTA pl-l3d11c2-d1e126. -/
theorem the_sending_of_his_own_son_the_birth_from_a_woman_and_subjection_to_the_law_have_one_bearer_and_different_grounds {Person : Type}
    (sent maternal legal : Person)
    (eternalSon assumedFlesh observesLaw : Person → Prop)
    (samePersonFromFather : Person → Prop)
    (sonship : eternalSon sent ∧ samePersonFromFather sent)
    (woman : assumedFlesh maternal)
    (underLaw : observesLaw legal)
    (oneBirth : maternal = sent)
    (oneCommission : legal = sent) :
    (∃ p, eternalSon p ∧ samePersonFromFather p ∧ assumedFlesh p ∧ observesLaw p) ∧ maternal = legal := by
  exact ⟨⟨sent, sonship.1, sonship.2, oneBirth ▸ woman, oneCommission ▸ underLaw⟩, oneBirth.trans oneCommission.symm⟩

/-- III.11. Ambrose explains firstborn by absence of an earlier one and only-begotten by absence of a later one. The order argument requires exclusion of a distinct coequal birth at the same position. SCTA pl-l3d11c2-d1e126. -/
theorem firstborn_and_only_begotten_use_the_absence_of_a_predecessor_and_a_successor_in_the_same_divine_generation {Person : Type}
    (son : Person)
    (offspring : Person → Prop)
    (precedes : Person → Person → Prop)
    (proper : offspring son)
    (first : ∀ p, offspring p → ¬ precedes p son)
    (last : ∀ p, offspring p → ¬ precedes son p)
    (compared : ∀ p, offspring p → p = son ∨ precedes p son ∨ precedes son p) :
    (∃ p, offspring p) ∧ (∀ p, offspring p → p = son) := by
  refine ⟨⟨son, proper⟩, ?_⟩
  intro p born
  rcases compared p born with same | before | after
  · exact same
  · exact False.elim (first p born before)
  · exact False.elim (last p born after)

/-- III.11. Augustine Trin. I.6.9 reads John 1.14 concerning the temporal birth of the one Word. The scope of things made in John 1.3 and the distinct time of the assumed flesh jointly answer the equivocation. Quaracchi II, 597 prints caro, where SCTA mistakenly transcribes curo. SCTA pl-l3d11c1-d1e132, pl-l3d11c2-d1e123. -/
theorem the_word_who_does_not_enter_the_class_of_created_things_can_begin_to_exist_according_to_his_flesh {Being Time : Type}
    (word : Being)
    (prior birth : Time)
    (created divine : Being → Prop)
    (makes : Being → Being → Prop)
    (personExists fleshExists : Time → Prop)
    (throughWord : ∀ x, created x → makes word x)
    (noSelf : ∀ x, ¬ makes x x)
    (division : ∀ x, created x ∨ divine x)
    (eternal : ∀ t, personExists t)
    (beforeFlesh : ¬ fleshExists prior)
    (incarnation : fleshExists birth) :
    (divine word ∧ ¬ created word) ∧ (personExists prior ∧ ¬ fleshExists prior) ∧ (personExists birth ∧ fleshExists birth) ∧ ¬ (∀ t, personExists t → fleshExists t) := by
  have origin := the_word_through_whom_every_creature_is_made_is_not_one_of_his_creatures word created divine makes throughWord noSelf division
  have times := the_man_who_begins_according_to_humanity_can_preexist_according_to_person prior birth personExists fleshExists eternal beforeFlesh incarnation
  exact ⟨⟨origin.2,origin.1⟩,times⟩

/-- III.11. Augustine Trin. I.6.12 closes a two-horned reading of Romans 11.36 by comparing John 1.3 and 1 Corinthians 8.6. If all effects refer to Father and Son, assigning disjoint portions to each contradicts the two universals. The Master quotes the final test of the Son himself. SCTA pl-l3d11c1-d1e148. -/
theorem universal_agency_for_each_person_excludes_dividing_the_created_effects_between_father_and_son {Being : Type}
    (father son : Being)
    (created : Being → Prop)
    (makes : Being → Being → Prop)
    (paternal : ∀ x, created x → makes father x)
    (filial : ∀ x, created x → makes son x)
    (effects : ∀ p x, makes p x → created x)
    (irreflexive : ∀ p, ¬ makes p p) :
    (∀ x, makes father x ↔ makes son x) ∧ ¬ (∃ x, created x ∧ makes father x ∧ ¬ makes son x) ∧ ¬ makes father son := by
  have common : ∀ x, makes father x ↔ makes son x :=
    fun x => ⟨fun made => filial x (effects father x made),fun made => paternal x (effects son x made)⟩
  exact ⟨common,(fun ⟨x,_,byFather,denied⟩ => denied ((common x).1 byFather)),fun made => irreflexive son ((common son).1 made)⟩

/-- III.11. Ambrose De fide I.19.125 adds a chronological test after the narrative excerpted in c.2. The scriptural agency of the Son and the requirement that an agent exist at the time of acting rule out an occupied moment at which the Son was absent. This is a contextual comparison to the chapter’s argument from causal universality. SCTA pl-l3d11c1-d1e132, pl-l3d11c1-d1e148. -/
theorem the_word_who_sustains_each_existing_temporal_thing_cannot_be_absent_at_a_time_occupied_by_such_a_thing {Time Thing : Type}
    (earlier birth : Time)
    (witness : Thing)
    (presentAt sustainedAt : Thing → Time → Prop)
    (wordExists fleshExists : Time → Prop)
    (earlierThing : presentAt witness earlier)
    (sustaining : ∀ x t, presentAt x t → sustainedAt x t)
    (agency : ∀ x t, sustainedAt x t → wordExists t)
    (beforeFlesh : ¬ fleshExists earlier)
    (birthInTime : fleshExists birth) :
    (wordExists earlier ∧ ¬ fleshExists earlier ∧ fleshExists birth) ∧ ¬ (∃ t, (∃ x, presentAt x t) ∧ ¬ wordExists t) ∧ ¬ (∀ t, wordExists t → fleshExists t) := by
  have presence : ∀ x t, presentAt x t → wordExists t := fun x t occupies => agency x t (sustaining x t occupies)
  have before := presence witness earlier earlierThing
  refine ⟨⟨before,beforeFlesh,birthInTime⟩,?_,fun all => beforeFlesh (all earlier before)⟩
  rintro ⟨t,⟨x,occupies⟩,absent⟩
  exact absent (presence x t occupies)

end Lombard
