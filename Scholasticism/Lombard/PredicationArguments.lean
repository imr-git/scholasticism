import Scholasticism.Lombard.EqualityAndExclusionArguments
namespace Lombard

/-- I.22.2–4. The Son is incarnate; the consubstantial Father is not. -/
theorem incarnation_is_a_temporal_predicate_not_distributed_to_every_divine_person {Person : Type}
    (father son : Person)
    (divine incarnate : Person → Prop)
    (fatherData : divine father ∧ ¬ incarnate father)
    (sonData : divine son ∧ incarnate son) :
    (∃ p, divine p ∧ incarnate p) ∧ ¬ (∀ p, divine p → incarnate p) := by
  exact ⟨⟨son, sonData⟩, fun h => fatherData.2 (h father fatherData.1)⟩

/-- I.23.1, 3–5. The subjects needing a plural answer have one nature. -/
theorem the_three_what_question_cannot_be_answered_by_counting_divine_natures {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (distinct : father ≠ son)
    (unity : nature father = nature son) :
    ¬ (∀ p q, p ≠ q → nature p ≠ nature q) := by
  intro count
  exact count father son distinct unity

/-- I.24, Quo sensu dicitur unus est Pater. The exclusive personal label excludes a second father. -/
theorem one_father_excludes_an_additional_bearer_of_paternity {Person : Type}
    (father : Person)
    (paternity : Person → Prop)
    (property : paternity father)
    (unique : ∀ p, paternity p → p = father) :
    paternity father ∧ ¬ (∃ p, paternity p ∧ p ≠ father) := by
  refine ⟨property, ?_⟩
  rintro ⟨p, hp, other⟩
  exact other (unique p hp)

/-- I.25.3. Distinct possession of the properties suffices to separate their bearers. -/
theorem different_personal_properties_require_distinct_bearers {Person Property : Type}
    (father son : Person)
    (characteristic : Person → Property)
    (origins : characteristic father ≠ characteristic son) :
    father ≠ son := by
  intro same
  exact origins (congrArg characteristic same)

/-- I.26.1. His confession of three hypostases defeats reading his caution as rejecting the term in every sense. -/
theorem jeromes_profession_excludes_a_blanket_rejection_of_hypostasis {Use : Type}
    (profession : Use)
    (affirmsHypostasis permissible : Use → Prop)
    (confesses : affirmsHypostasis profession)
    (endorsed : permissible profession) :
    ¬ (∀ u, affirmsHypostasis u → ¬ permissible u) := by
  intro ban
  exact ban profession confesses endorsed

/-- I.26.2–3. Immutability of the relative property excludes its loss to the enduring subject. -/
theorem everlasting_paternity_excludes_a_loss_of_the_personal_property {Time : Type}
    (paternal : Time → Prop)
    (eternal : ∀ t, paternal t) :
    ¬ (∃ a b, paternal a ∧ ¬ paternal b) := by
  rintro ⟨_, b, _, absent⟩
  exact absent (eternal b)

/-- I.22 c.4. God cannot be great by a distinct measure greater than himself. SCTA pll1d22c4-d1e3524. -/
theorem supreme_divine_greatness_excludes_participation_in_a_greater_external_measure {Being : Type}
    (god : Being)
    (derivesMeasureFrom greater : Being → Being → Prop)
    (participation : ∀ m, derivesMeasureFrom god m → greater m god)
    (supremacy : ∀ m, ¬ greater m god) :
    ¬ (∃ m, derivesMeasureFrom god m) := by
  rintro ⟨m, premise⟩
  exact supremacy m (participation m premise)

/-- I.23 c.3. Both plural formulas lack the same express wording, but only one contradicts the scriptural confession. SCTA pll1d23c3-d1e3528. -/
theorem scriptural_silence_does_not_by_itself_explain_the_different_verdicts_on_two_plural_formulas {Formula : Type}
    (persons gods : Formula)
    (explicit contradicts : Formula → Prop)
    (silencePersons : ¬ explicit persons)
    (silenceGods : ¬ explicit gods)
    (compatible : ¬ contradicts persons)
    (excluded : contradicts gods) :
    (∃ f, ¬ explicit f ∧ ¬ contradicts f) ∧ (∃ f, ¬ explicit f ∧ contradicts f) := by
  exact ⟨⟨persons, silencePersons, compatible⟩, ⟨gods, silenceGods, excluded⟩⟩

/-- I.25 c.2. The Augustinian passage from I.1 identifies the supreme reality enjoyed through personally distinct names. SCTA pll1d25c2-d1e3581. -/
theorem the_one_supreme_object_of_enjoyment_can_be_named_through_distinct_personal_referents {Person Good : Type}
    (father son : Person)
    (supreme : Good)
    (goodNamed : Person → Good)
    (other : father ≠ son)
    (first : goodNamed father = supreme)
    (second : goodNamed son = supreme) :
    ¬ (∀ p q, goodNamed p = goodNamed q → p = q) := by
  intro restriction
  exact other (restriction father son (first.trans second.symm))

/-- I.26 c.2. A relation present at all times provides an instance against making every relation a lossable accident. SCTA pll1d26c3-d1e3504. -/
theorem the_eternal_paternal_relation_refutes_the_claim_that_every_relation_is_an_accident {Property Time : Type}
    (paternity : Property)
    (relative accidental : Property → Prop)
    (present : Property → Time → Prop)
    (relation : relative paternity)
    (eternal : ∀ t, present paternity t)
    (canBeAbsent : ∀ p, accidental p → ∃ t, ¬ present p t) :
    ∃ p, relative p ∧ ¬ accidental p := by
  refine ⟨paternity, relation, ?_⟩
  intro accident
  obtain ⟨t, lost⟩ := canBeAbsent paternity accident
  exact lost (eternal t)

/-- I.24 c.1 §2, SCTA pll1d24c1-d1e3509. One God excludes an additional divine being independently of magnitude. -/
theorem singular_predication_of_deity_excludes_another_god_without_a_measure_of_size {Being : Type}
    (god : Being)
    (divine quantitative : Being → Prop)
    (existsGod : divine god)
    (singular : ∀ x, divine x → x = god)
    (simple : ¬ quantitative god) :
    ¬ (∃ x y, divine x ∧ divine y ∧ x ≠ y) ∧ (∃ x, divine x ∧ ¬ quantitative x) := by
  constructor
  · rintro ⟨x, y, dx, dy, ne⟩
    exact ne ((singular x dx).trans (singular y dy).symm)
  · exact ⟨god, existsGod, simple⟩

/-- I.25 cc.1–2. Augustine’s Greek-Latin contrast blocks the inference that three persons are three essences. SCTA pll1d25c1-d1e3537, pll1d25c2-d1e3527. -/
theorem translating_the_plural_hypostases_preserves_the_distinction_from_ousia {Expression Sense : Type}
    (latinPersons greekHypostases latinSubstance : Expression)
    (subsistent nature : Sense)
    (sense : Expression → Sense)
    (greek : sense greekHypostases = subsistent)
    (translation : sense latinPersons = sense greekHypostases)
    (latin : sense latinSubstance = nature)
    (different : subsistent ≠ nature) :
    sense latinPersons = subsistent ∧ sense latinPersons ≠ sense latinSubstance := by
  have personal := translation.trans greek
  exact ⟨personal, fun same => different (personal.symm.trans (same.trans latin))⟩

/-- Brady I.22 c.5, SCTA c.4. An attribute said essentially of each has one essential subject at the level of nature. SCTA pll1d22c4-d1e3504. -/
theorem essential_predication_reaches_each_person_through_one_and_the_same_nature {Person Nature : Type}
    (deity : Nature)
    (nature : Person → Nature)
    (attributed : Nature → Prop)
    (one : ∀ p, nature p = deity)
    (essential : attributed deity) :
    (∀ p, attributed (nature p)) ∧ ¬ (∃ p q, nature p ≠ nature q) := by
  constructor
  · intro p
    simpa only [one p] using essential
  · rintro ⟨p, q, different⟩
    exact different ((one p).trans (one q).symm)

/-- I.23 c.1. Augustine takes person in this singular use as referring to the Father in respect of what he is. SCTA pll1d23c1-d1e3526. -/
theorem the_essential_reading_of_person_does_not_distinguish_the_father_from_the_son {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (personal : Nature → Prop)
    (paternal : Person → Prop)
    (same : nature father = nature son)
    (fatherPerson : personal (nature father))
    (fatherhood : paternal father)
    (distinction : ¬ paternal son) :
    personal (nature son) ∧ father ≠ son ∧ ¬ (∀ p, personal (nature p) → paternal p) := by
  have common : personal (nature son) := same ▸ fatherPerson
  exact ⟨common, fun eq => distinction (eq ▸ fatherhood), fun all => distinction (all son common)⟩

/-- I.25 c.1. The singular predications God and person are compared in their essential acceptation. SCTA pll1d25c1-d1e3528. -/
theorem two_singular_predicates_can_designate_one_essence_in_each_person {Person Nature : Type}
    (godTerm personTerm nature : Person → Nature)
    (deity : Nature)
    (asGod : ∀ p, godTerm p = nature p)
    (asPerson : ∀ p, personTerm p = nature p)
    (common : ∀ p, nature p = deity) :
    (∀ p, godTerm p = personTerm p) ∧ (∀ p q, personTerm p = personTerm q) := by
  exact ⟨fun p => (asGod p).trans (asPerson p).symm, fun p q => ((asPerson p).trans (common p)).trans ((asPerson q).trans (common q)).symm⟩

/-- I.23 c.4, Vetera Novis and Magister Sententiarum, after the Greek equivalent of one essence. Quaracchi I, p. 151, reads nos; SCTA’s non would reverse the Latin testimony. -/
theorem latin_person_and_greek_hypostasis_can_name_the_same_three_referents_under_one_essence {Name Person Essence : Type}
    (father son spirit : Person)
    (latin greek : Person → Name)
    (refers : Name → Person)
    (nature : Person → Essence)
    (latinUsage : ∀ p, refers (latin p) = p)
    (greekUsage : ∀ p, refers (greek p) = p)
    (distinct : father ≠ son)
    (one : nature father = nature son)
    (third : nature spirit = nature son) :
    (refers (latin father) = refers (greek father) ∧ refers (latin son) = refers (greek son) ∧ refers (latin spirit) = refers (greek spirit)) ∧ (nature father = nature spirit ∧ ¬ (∀ a b, nature a = nature b → a = b)) := by
  have common : ∀ p, refers (latin p) = refers (greek p) := fun p => (latinUsage p).trans (greekUsage p).symm
  have counting := distinct_hypostases_do_not_count_distinct_essences father son nature distinct one
  exact ⟨⟨common father, common son, common spirit⟩, one.trans third.symm, counting⟩

/-- I.23. Augustine considers Father, Son and Holy Spirit in their proper senses and person in its common use. SCTA pll1d23c2-d1e3504. -/
theorem a_personal_name_proper_to_one_cannot_answer_what_all_three_are_but_the_common_name_can {DivinePerson : Type}
    (father son spirit : DivinePerson)
    (calledPerson : DivinePerson → Prop)
    (distinct : father ≠ son)
    (distinctSpirit : father ≠ spirit)
    (common : calledPerson father ∧ calledPerson son ∧ calledPerson spirit) :
    (calledPerson father ∧ calledPerson son ∧ calledPerson spirit) ∧ ¬ (∀ p : DivinePerson, p = father) ∧ ¬ (∀ p : DivinePerson, p = son) ∧ ¬ (∀ p : DivinePerson, p = spirit) := by
  exact ⟨common, fun all => distinct (all son).symm, fun all => distinct (all father), fun all => distinctSpirit (all father)⟩

/-- I.26. Augustine distinguishes the absence of a matching spoken name from the relation itself. SCTA pll1d26c8-d1e3507. -/
theorem a_converse_relation_can_exist_without_a_conventional_converse_name_for_it {Person RelationName : Type}
    (spirit father : Person)
    (ofSource : Person → Person → Prop)
    (conventional : RelationName → Prop)
    (expressesConverse : RelationName → Person → Person → Prop)
    (origin : ofSource spirit father)
    (usage : ¬ (∃ n, conventional n ∧ expressesConverse n father spirit)) :
    (∃ x, ofSource x father) ∧ ¬ (∀ x y, ofSource x y → ∃ n, conventional n ∧ expressesConverse n y x) := by
  exact ⟨⟨spirit, origin⟩, fun all => usage (all spirit father origin)⟩

/-- I.25. The first proposed interpretation takes the plural of persons as three who have in common what person signifies. SCTA pll1d25c1-d1e3573. -/
theorem a_reported_essential_reading_of_the_plural_can_distinguish_the_bearers_while_giving_every_bearer_one_nature {Person Nature : Type}
    (father son : Person)
    (deity : Nature)
    (nature : Person → Nature)
    (calledPerson : Nature → Prop)
    (two : father ≠ son)
    (commonNature : ∀ p, nature p = deity)
    (designation : calledPerson deity) :
    father ≠ son ∧ (calledPerson (nature father) ∧ calledPerson (nature son)) ∧ nature father = nature son := by
  have attributed := essential_predication_reaches_each_person_through_one_and_the_same_nature deity nature calledPerson commonNature designation
  exact ⟨two, ⟨attributed.1 father, attributed.1 son⟩, (commonNature father).trans (commonNature son).symm⟩

/-- I.26. Augustine appeals to the common nature for the generic compound while distinguishing the third person’s proper name. SCTA pll1d26c7-d1e3504. -/
theorem the_shared_essential_predicates_holy_and_spirit_do_not_distribute_the_proper_personal_designation {Person Nature : Type}
    (father spirit : Person)
    (deity : Nature)
    (nature : Person → Nature)
    (holy spiritual : Nature → Prop)
    (properTitle : Person → Prop)
    (one : ∀ p, nature p = deity)
    (sanctity : holy deity)
    (incorporeal : spiritual deity)
    (personal : ∀ p, properTitle p → p = spirit)
    (distinct : father ≠ spirit) :
    (∀ p, holy (nature p) ∧ spiritual (nature p)) ∧ ¬ properTitle father := by
  have qualities := essential_predication_reaches_each_person_through_one_and_the_same_nature deity nature (fun n => holy n ∧ spiritual n) one ⟨sanctity, incorporeal⟩
  exact ⟨qualities.1, fun title => distinct (personal father title)⟩

/-- I.23. Ambrose distinguishes essential separation from the personal distinction which excludes solitude. Compare pll1d23c5-d1e3620 and pll1d23c5-d1e3623. SCTA pll1d23c5-d1e3591. -/
theorem one_undivided_divine_substance_admits_distinct_personal_subjects_without_separation {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (separated : Person → Person → Prop)
    (subjects : father ≠ son)
    (unity : nature father = nature son)
    (division : ∀ p q, separated p q → nature p ≠ nature q) :
    (∃ p q, p ≠ q ∧ ¬ separated p q) ∧ ¬ (∀ p q, p ≠ q → nature p ≠ nature q) := by
  have inseparable : ¬ separated father son := fun apart => division father son apart unity
  exact ⟨⟨father, son, subjects, inseparable⟩, the_three_what_question_cannot_be_answered_by_counting_divine_natures father son nature subjects unity⟩

/-- I.24. The reply to Isidore construes singular as one and enumerable as triune. Compare pll1d24c1-d1e3630. SCTA pll1d24c1-d1e3645. -/
theorem isidores_numerable_trinity_and_singular_unity_admit_one_essence_and_three_named_persons {Person Nature : Type}
    (father son spirit : Person)
    (nature : Person → Nature)
    (named : ∀ p, p = father ∨ p = son ∨ p = spirit)
    (persons : father ≠ son ∧ son ≠ spirit ∧ father ≠ spirit)
    (unity : nature father = nature son ∧ nature son = nature spirit) :
    (∃ e, ∀ p, nature p = e) ∧ ((¬ ∃ p, p = father ∧ p = son) ∧ ¬ (∃ p, p ≠ father ∧ p ≠ son ∧ p ≠ spirit)) ∧ son ≠ spirit ∧ father ≠ spirit := by
  have exclusions := three_names_exclude_solitude_and_a_fourth father son spirit named persons.1
  refine ⟨⟨nature father, ?_⟩, exclusions, persons.2⟩
  intro p
  rcases named p with rfl | rfl | rfl
  · rfl
  · exact unity.1.symm
  · exact (unity.1.trans unity.2).symm

/-- I.22. Trinity designates the persons together. A collective referent containing both Father and Son has a different extension from every personal name designating exactly one of them. SCTA pll1d22c3-d1e3501. -/
theorem a_collective_designation_with_two_distinct_members_cannot_be_the_designation_of_one_member_alone {Person : Type}
    (father son : Person)
    (within : Person → Prop)
    (first : within father)
    (second : within son)
    (distinct : father ≠ son) :
    ∀ p, ¬ (∀ q, within q ↔ q = p) := by
  intro p same
  have f := (same father).1 first
  have s := (same son).1 second
  exact distinct (f.trans s.symm)

/-- I.24. The Trinity denotes the three persons together. Replacing the name of the triad by the name of one person changes its extension. SCTA pll1d24c1-d1e3626. -/
theorem no_single_person_has_the_extension_of_the_name_trinity {Person : Type}
    (father son spirit : Person)
    (inTrinity : Person → Prop)
    (first : inTrinity father)
    (second : inTrinity son)
    (third : inTrinity spirit)
    (distinct : father ≠ son) :
    (∀ p, ¬ (∀ q, inTrinity q ↔ q = p)) ∧ inTrinity spirit := by
  exact ⟨a_collective_designation_with_two_distinct_members_cannot_be_the_designation_of_one_member_alone father son inTrinity first second distinct, third⟩

/-- I.25. Hilary’s principle of construing words by the reason for speaking is applied to the singular and the response to the plural question. Compare pll1d25c2-d1e3521 and pll1d25c2-d1e3527. SCTA pll1d25c2-d1e3501. -/
theorem the_two_uses_of_person_cannot_be_interpreted_by_the_word_alone {Context Word Sense : Type}
    (singular plural : Context)
    (persona : Word)
    (essence hypostasis : Sense)
    (senseIn : Context → Word → Sense)
    (singularUse : senseIn singular persona = essence)
    (pluralUse : senseIn plural persona = hypostasis)
    (different : essence ≠ hypostasis) :
    singular ≠ plural ∧ ¬ (∃ lexicon : Word → Sense, lexicon persona = senseIn singular persona ∧ lexicon persona = senseIn plural persona) := by
  have incompatible : senseIn singular persona ≠ senseIn plural persona := fun same => different (singularUse.symm.trans (same.trans pluralUse))
  constructor
  · intro equal
    exact incompatible (congrArg (fun context => senseIn context persona) equal)
  · rintro ⟨lexicon, first, second⟩
    exact incompatible (first.symm.trans second)

/-- I.23. Hilary, On the Trinity VII.38–39, reads John 14:9 through a united likeness of nature; the distinction of begetter and begotten prohibits identification of the speaker with his Father. SCTA pll1d23c5-d1e3535. -/
theorem hilarys_reading_of_seeing_the_father_in_the_son_requires_revelation_of_one_nature_by_distinct_persons {Person Nature Witness : Type}
    (father son : Person)
    (nature : Person → Nature)
    (bornOf : Person → Person → Prop)
    (seeing : Witness → Person → Prop)
    (discloses : Witness → Nature → Prop)
    (birth : bornOf son father)
    (noSelfBirth : ∀ x, ¬ bornOf x x)
    (one : nature son = nature father)
    (manifestation : ∀ w, seeing w son → discloses w (nature son)) :
    son ≠ father ∧ (∀ w, seeing w son → discloses w (nature father)) ∧ ¬ (∀ p q, nature p = nature q → p = q) := by
  have persons : son ≠ father := fun eq => noSelfBirth father (eq ▸ birth)
  exact ⟨persons, fun w vision => one ▸ manifestation w vision, fun collapse => persons (collapse son father one)⟩

/-- I.23. The Questions on the Old and New Testaments distinguish staged disclosure of the Trinity from an increase in divinity. The Sentences cites the saying under Augustine. SCTA pll1d23c5-d1e3573. -/
theorem the_later_manifestation_of_the_son_does_not_add_a_divine_person_who_previously_did_not_exist {Stage Person : Type}
    (before later : Stage)
    (father son : Person)
    (coexists : Stage → Person → Person → Prop)
    (manifested : Stage → Person → Prop)
    (eternal : ∀ t, coexists t son father)
    (concealed : ¬ manifested before son)
    (revealed : manifested later son)
    (persons : son ≠ father) :
    (coexists before son father ∧ ¬ manifested before son) ∧ (coexists later son father ∧ manifested later son) ∧ before ≠ later ∧ ¬ (∀ t, coexists t son father → manifested t son) ∧ son ≠ father := by
  exact ⟨⟨eternal before, concealed⟩, ⟨eternal later, revealed⟩, fun eq => concealed (eq.symm ▸ revealed), fun display => concealed (display before (eternal before)), persons⟩

/-- I.23. Ambrose, On the Faith I.2.16–17, distinguishes the generating relation while excluding multiplication of the one divinity. The same passage on generation is introduced again in I.24. SCTA pl-l1d23c6-d1e107. -/
theorem ambroses_distinction_of_generation_excludes_confusion_while_shared_divinity_excludes_multiplication_of_nature {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (generates separated : Person → Person → Prop)
    (origin : generates father son)
    (irreflexive : ∀ p, ¬ generates p p)
    (common : nature father = nature son)
    (division : ∀ p q, separated p q → nature p ≠ nature q) :
    (father ≠ son ∧ ¬ separated father son) ∧ ¬ (∀ p q, generates p q → nature p ≠ nature q) ∧ (∃ p q, p ≠ q ∧ ¬ separated p q) := by
  have subjects : father ≠ son := fun eq => irreflexive son (eq ▸ origin)
  have indivisible := one_undivided_divine_substance_admits_distinct_personal_subjects_without_separation father son nature separated subjects common division
  exact ⟨⟨subjects, fun apart => division father son apart common⟩, fun plurality => plurality father son origin common, indivisible.1⟩

/-- I.24. Saying one God excludes additional gods. The uniqueness condition alone leaves assignments of quantitative predicates free, in accordance with the text’s distinction between exclusion and intrinsic quantity. SCTA pll1d24c1-d1e3513. -/
theorem the_unity_excluding_another_god_does_not_specify_an_intrinsic_measure_of_the_one_divinity {Nature : Type}
    (deity : Nature)
    (divine : Nature → Prop)
    (existsOne : divine deity)
    (noOther : ∀ n, divine n → n = deity) :
    (∀ n, divine n ↔ n = deity) ∧ ((∃ measured : Nature → Prop, measured deity) ∧ (∃ measured : Nature → Prop, ¬ measured deity)) := by
  refine ⟨fun n => ⟨noOther n, fun eq => eq ▸ existsOne⟩, ⟨fun _ => True, True.intro⟩, ⟨fun _ => False, fun h => h⟩⟩

/-- I.25. The second argument for an essential reading of the plural supposes that the question what the three are asks after essence and that an adequate reply must signify the kind of object asked about. SCTA pll1d25c1-d1e3567. -/
theorem the_schools_argument_from_what_the_three_are_requires_its_semantic_premise_about_an_adequate_answer {Question Word SubjectMatter : Type}
    (whatThree : Question)
    (persons : Word)
    (essence : SubjectMatter)
    (asks : Question → SubjectMatter)
    (adequate : Word → Question → Prop)
    (signifies : Word → SubjectMatter → Prop)
    (scope : asks whatThree = essence)
    (answer : adequate persons whatThree)
    (semanticRule : ∀ w q, adequate w q → signifies w (asks q)) :
    signifies persons essence ∧ (∀ w, ¬ signifies w essence → ¬ adequate w whatThree) := by
  have fitting : ∀ w, adequate w whatThree → signifies w essence := fun w h => scope ▸ semanticRule w whatThree h
  exact ⟨fitting persons answer, fun w lacks h => lacks (fitting w h)⟩

/-- I.24. Lombard applies the I.23 Ambrosian distinction to the meaning of other and distinct in personal predication. A distinction of the properties can designate another subject while one divinity remains. SCTA pll1d24c1-d1e3607. -/
theorem distinction_by_generation_permits_other_personal_designations_without_either_separation_or_another_divinity {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (generates separated : Person → Person → Prop)
    (namedOther : Person → Person → Prop)
    (origin : generates father son)
    (irreflexive : ∀ p, ¬ generates p p)
    (common : nature father = nature son)
    (division : ∀ p q, separated p q → nature p ≠ nature q)
    (designation : ∀ p q, p ≠ q → namedOther p q) :
    (namedOther father son ∧ ¬ separated father son) ∧ ¬ (∀ p q, namedOther p q → nature p ≠ nature q) := by
  have relation := ambroses_distinction_of_generation_excludes_confusion_while_shared_divinity_excludes_multiplication_of_nature father son nature generates separated origin irreflexive common division
  have named := designation father son relation.1.1
  exact ⟨⟨named, relation.1.2⟩, fun alienation => alienation father son named common⟩

/-- I.22. Lombard cites three groups of names under Ambrose. In the first two examples son names a particular person by origin, while wisdom is common in virtue of the one nature. SCTA pll1d22c1-d1e3528. -/
theorem the_sons_proper_name_and_the_common_wisdom_have_different_conditions_for_transfer {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (proper : Person → Prop)
    (wise : Nature → Prop)
    (common : nature son = nature father)
    (sonship : proper son)
    (unique : ∀ p, proper p → p = son)
    (distinct : father ≠ son)
    (wisdom : wise (nature son)) :
    (proper son ∧ ¬ proper father) ∧ (wise (nature son) ∧ wise (nature father)) ∧ ¬ (∀ p q, nature p = nature q → proper p → proper q) := by
  have limited := personal_name_does_not_transfer_with_essence father son nature proper common sonship unique distinct
  exact ⟨⟨sonship, fun h => distinct (unique father h)⟩, ⟨wisdom, common ▸ wisdom⟩, limited⟩

/-- I.24. The use of numerical terms is chiefly to exclude. Lombard nevertheless expresses the singular with both existence and the denial of several gods. Given the bearer, the denial is equivalent to uniqueness. SCTA pll1d24c1-d1e3506. -/
theorem one_god_preserves_the_bearer_and_excludes_a_second_without_adding_a_quantity {Being : Type}
    (god : Being)
    (divine quantitative : Being → Prop)
    (bearer : divine god)
    (simplicity : ¬ quantitative god) :
    ((∀ x, divine x → x = god) ↔ ¬ (∃ x y, divine x ∧ divine y ∧ x ≠ y)) ∧ (∃ x, divine x ∧ ¬ quantitative x) := by
  refine ⟨⟨?_, ?_⟩, ⟨god, bearer, simplicity⟩⟩
  · intro unique
    exact (singular_predication_of_deity_excludes_another_god_without_a_measure_of_size god divine quantitative bearer unique simplicity).1
  · intro noTwo x dx
    exact Classical.byContradiction (fun other => noTwo ⟨x, god, dx, bearer, other⟩)

/-- I.24. Lombard follows Hilary on the plural invitation and possessive in Genesis 1:26. The Vetera Novis transcription breaks off the account of what the confession denies; Quaracchi I, p. 155, reads solitude and singularity. SCTA pll1d24c1-d1e3580. -/
theorem the_plural_utterance_and_the_shared_image_exclude_both_a_solitary_speaker_and_an_alien_partner {Person Nature : Type}
    (speaker partner : Person)
    (nature : Person → Nature)
    (invites joinsInOurImage : Person → Person → Prop)
    (summons : invites speaker partner)
    (company : ∀ p q, invites p q → p ≠ q)
    (possessive : joinsInOurImage speaker partner)
    (commonImage : ∀ p q, joinsInOurImage p q → nature p = nature q) :
    (speaker ≠ partner ∧ nature speaker = nature partner) ∧ ¬ (∀ p q, invites p q → p = q) ∧ ¬ (∀ p q, invites p q → nature p ≠ nature q) := by
  have distinct := company speaker partner summons
  have shared := commonImage speaker partner possessive
  exact ⟨⟨distinct, shared⟩, (fun solitary => distinct (solitary speaker partner summons)), fun divided => divided speaker partner summons shared⟩

/-- I.24. Lombard specifically interprets the pair Father and Son by nonidentity and both personal subjects, without an inherent dual quantity. A pair of names need not exhaust the Trinity. SCTA pll1d24c1-d1e3596. -/
theorem counting_two_named_persons_does_not_exhaust_the_persons_or_count_two_divine_natures {Person Nature : Type}
    (father son spirit : Person)
    (namedInPair : Person → Prop)
    (nature : Person → Nature)
    (pairScope : ∀ p, namedInPair p ↔ p = father ∨ p = son)
    (apart : father ≠ son ∧ spirit ≠ father ∧ spirit ≠ son)
    (unity : nature father = nature son) :
    (namedInPair father ∧ namedInPair son ∧ ¬ namedInPair spirit) ∧ (∃ p q, namedInPair p ∧ namedInPair q ∧ p ≠ q) ∧ ¬ (∀ p q, namedInPair p → namedInPair q → p ≠ q → nature p ≠ nature q) := by
  have first := (pairScope father).2 (Or.inl rfl)
  have second := (pairScope son).2 (Or.inr rfl)
  have outside : ¬ namedInPair spirit := fun member => ((pairScope spirit).1 member).elim apart.2.1 apart.2.2
  exact ⟨⟨first, second, outside⟩, ⟨father, son, first, second, apart.1⟩, fun kinds => kinds father son first second apart.1 unity⟩

/-- I.24. The opening argues that number language appears to introduce quantitative plurality into God. A concrete interpretation preserves plurality of personal reference while ruling out a plurality of divine beings and a quantitative property in deity. SCTA pll1d24c1-d1e3501. -/
theorem the_opening_difficulty_about_number_fails_if_counting_distinct_persons_need_not_multiply_their_shared_essence {Person Being : Type}
    (father son : Person)
    (god : Being)
    (nature : Person → Being)
    (divine quantitative : Being → Prop)
    (distinct : father ≠ son)
    (first : nature father = god)
    (second : nature son = god)
    (bearer : divine god)
    (unity : ∀ x, divine x → x = god)
    (simplicity : ¬ quantitative god) :
    (∃ p q, p ≠ q ∧ nature p = nature q) ∧ ¬ (∃ x y, divine x ∧ divine y ∧ x ≠ y) ∧ (∃ x, divine x ∧ ¬ quantitative x) := by
  have essential := singular_predication_of_deity_excludes_another_god_without_a_measure_of_size god divine quantitative bearer unity simplicity
  exact ⟨⟨father, son, distinct, first.trans second.symm⟩, essential⟩

/-- I.25. Lombard adduces Augustine on enjoyment to distinguish the three subsistences from the one supreme reality. One named good can be exhibited, and every good named in this enumeration coincides with it. SCTA pll1d25c2-d1e3581. -/
theorem the_three_subsistences_support_exactly_one_supreme_good_in_the_masters_reuse_of_the_first_distinctions_argument {Person Enjoyer Good : Type}
    (father son spirit : Person)
    (first second : Enjoyer)
    (supreme : Good)
    (namedGood : Person → Good)
    (endOf : Enjoyer → Good)
    (enjoys : Enjoyer → Prop)
    (counted : Person → Prop)
    (persons : namedGood father = supreme ∧ namedGood son = supreme ∧ namedGood spirit = supreme)
    (commonEnd : ∀ x, enjoys x → endOf x = supreme)
    (participants : enjoys first ∧ enjoys second)
    (different : first ≠ second)
    (distinction : father ≠ son)
    (enumeration : ∀ p, counted p ↔ p = father ∨ p = son ∨ p = spirit) :
    (∀ g, (∃ p, counted p ∧ namedGood p = g) ↔ g = endOf first) ∧ (endOf first = endOf second) ∧ ¬ (∀ p q, namedGood p = namedGood q → p = q) := by
  have common := the_three_persons_named_as_objects_of_enjoyment_do_not_assign_different_supreme_goods_to_their_enjoyers father son spirit first second supreme namedGood endOf enjoys persons commonEnd participants different
  have personal := the_one_supreme_object_of_enjoyment_can_be_named_through_distinct_personal_referents father son supreme namedGood distinction persons.1 persons.2.1
  refine ⟨?_,common.2.1,personal⟩
  intro g
  constructor
  · rintro ⟨p,listed,ident⟩
    rcases (enumeration p).1 listed with h | h | h
    · exact ident.symm.trans (h ▸ common.1.1.symm)
    · exact ident.symm.trans (h ▸ (common.1.2.1.symm.trans common.2.1.symm))
    · exact ident.symm.trans (h ▸ (common.1.2.2.symm.trans common.2.1.symm))
  · intro h
    exact ⟨father,(enumeration father).2 (Or.inl rfl),common.1.1.symm.trans h.symm⟩

/-- I.25. In Augustine the premise that person is said of the subject in itself is defended by a test involving three friends, neighbors or relatives. The Father is not called a person of the other two in the manner in which he might be called the friend of the other two. SCTA pll1d25c1-d1e3510. -/
theorem to_be_a_person_is_not_to_be_a_person_of_two_others_in_the_way_one_is_a_friend_of_two_others {Person : Type}
    (father son spirit : Person)
    (friendOf personOf : Person → Person → Prop)
    (isPerson : Person → Prop)
    (friends : friendOf father son ∧ friendOf father spirit)
    (substantive : isPerson father)
    (genitives : ¬ personOf father son ∧ ¬ personOf father spirit)
    (distinct : son ≠ spirit) :
    (isPerson father ∧ friendOf father son ∧ friendOf father spirit) ∧ (¬ personOf father son ∧ ¬ personOf father spirit) ∧ ¬ (∀ p q, friendOf p q → personOf p q) ∧ (∃ x y, x ≠ y ∧ friendOf father x ∧ friendOf father y ∧ ¬ personOf father x ∧ ¬ personOf father y) := by
  exact ⟨⟨substantive,friends⟩,genitives,fun transfers => genitives.1 (transfers father son friends.1),
    ⟨son,spirit,distinct,friends.1,friends.2,genitives⟩⟩

/-- I.25. Augustine’s exclusion of three persons from one essence in a material sense is defended by unworked gold and the ability to make a statue without gold. The Master reports this authority for one school’s reading of the plural. SCTA pll1d25c1-d1e3579. -/
theorem augustines_unworked_gold_and_nongolden_statue_exclude_identifying_being_gold_with_being_a_statue {Object : Type}
    (raw statueOfOtherMaterial goldenStatue : Object)
    (gold statue madeIntoStatue : Object → Prop)
    (unworked : gold raw ∧ ¬ madeIntoStatue raw)
    (shaped : ∀ x, statue x → madeIntoStatue x)
    (other : statue statueOfOtherMaterial ∧ ¬ gold statueOfOtherMaterial)
    (both : gold goldenStatue ∧ statue goldenStatue) :
    (gold raw ∧ ¬ statue raw) ∧ (statue statueOfOtherMaterial ∧ ¬ gold statueOfOtherMaterial) ∧ (gold goldenStatue ∧ statue goldenStatue) ∧ ¬ (∀ x, gold x ↔ statue x) ∧ ¬ (∀ x, statue x → gold x) := by
  have noFigure : ¬ statue raw := fun h => unworked.2 (shaped raw h)
  exact ⟨⟨unworked.1,noFigure⟩,other,both,fun identical => noFigure ((identical raw).1 unworked.1),
    fun includes => other.2 (includes statueOfOtherMaterial other.1)⟩

/-- I.25. Fulgentius uses the adverb personally to distinguish the persons while denying diversity of essence. The Master supplies the explanatory expression in person alternatively and asks whether the essential account of the plural can explain these contrasts. SCTA pll1d25c1-d1e3603. -/
theorem the_words_in_person_and_personally_can_mark_distinct_bearers_even_when_the_singular_person_designates_one_shared_essence {Person Nature Mark : Type}
    (father son spirit : Person)
    (deity : Nature)
    (nature godTerm personTerm : Person → Nature)
    (mark : Person → Mark)
    (fatherSon : mark father ≠ mark son)
    (sonSpirit : mark son ≠ mark spirit)
    (fatherSpirit : mark father ≠ mark spirit)
    (asGod : ∀ p, godTerm p = nature p)
    (asPerson : ∀ p, personTerm p = nature p)
    (common : ∀ p, nature p = deity) :
    (father ≠ son ∧ son ≠ spirit ∧ father ≠ spirit) ∧ (personTerm father = personTerm son ∧ personTerm son = personTerm spirit) ∧ (godTerm father = personTerm father ∧ godTerm spirit = personTerm spirit) ∧ ¬ (∃ readMark : Nature → Mark, ∀ p, mark p = readMark (personTerm p)) := by
  have bearers := different_personal_properties_require_distinct_bearers father son mark fatherSon
  have nextPair := different_personal_properties_require_distinct_bearers son spirit mark sonSpirit
  have outsidePair := different_personal_properties_require_distinct_bearers father spirit mark fatherSpirit
  have singular := two_singular_predicates_can_designate_one_essence_in_each_person godTerm personTerm nature deity asGod asPerson common
  refine ⟨⟨bearers,nextPair,outsidePair⟩,⟨singular.2 father son,singular.2 son spirit⟩,
    ⟨singular.1 father,singular.1 spirit⟩,?_⟩
  rintro ⟨readMark,decode⟩
  exact fatherSon ((decode father).trans ((congrArg readMark (singular.2 father son)).trans (decode son).symm))

/-- I.23. Lombard quotes the two conclusions of Augustine VII.6.11 across the argument about three friends, relatives, or neighbors. The person of the Father designates the Father himself. Calling the Father a person does not make him the person of the Son. SCTA pll1d23c1-d1e3506. -/
theorem augustines_comparison_with_three_friends_requires_a_reciprocal_use_which_the_name_person_does_not_have {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (common : Nature → Prop)
    (paternal : Person → Prop)
    (personOf : Person → Person → Prop)
    (one : nature father = nature son)
    (fatherPerson : common (nature father))
    (fatherhood : paternal father)
    (sonship : ¬ paternal son)
    (self : personOf father father)
    (reference : ∀ x y, personOf x y → x = y) :
    (common (nature father) ∧ common (nature son) ∧ father ≠ son) ∧ personOf father father ∧ ¬ personOf father son ∧ ¬ (∀ x y, common (nature x) → common (nature y) → x ≠ y → personOf x y) := by
  have separate := the_essential_reading_of_person_does_not_distinguish_the_father_from_the_son father son nature common paternal one fatherPerson fatherhood sonship
  have notOf : ¬ personOf father son := fun h => separate.2.1 (reference father son h)
  exact ⟨⟨fatherPerson,separate.1,separate.2.1⟩,self,notOf,fun all => notOf (all father son fatherPerson separate.1 separate.2.1)⟩

/-- I.23. Aquinas Scriptum I.23 expositio CT1796 expressly identifies the Master’s paraphrase as his addition. He grants identity of the divine reality while specifying hypostasis as the sense of substantia here. Agreement in referent leaves the sense of a term open. SCTA pll1d23c1-d1e3538. -/
theorem the_masters_paraphrase_of_the_person_of_the_father_can_hold_by_identity_of_the_reality_without_fixing_the_terms_mode_of_signification {Term Sense Reality : Type}
    (personTerm essenceTerm : Term)
    (hypostasis nature : Sense)
    (divine : Reality)
    (means : Term → Sense)
    (denotes : Sense → Reality)
    (personal : means personTerm = hypostasis)
    (essential : means essenceTerm = nature)
    (first : denotes hypostasis = divine)
    (second : denotes nature = divine)
    (difference : hypostasis ≠ nature) :
    (denotes (means personTerm) = denotes (means essenceTerm)) ∧ means personTerm ≠ means essenceTerm ∧ ¬ (∀ x y, denotes (means x) = denotes (means y) → means x = means y) := by
  have same : denotes (means personTerm) = denotes (means essenceTerm) := by rw [personal,essential,first,second]
  have senses : means personTerm ≠ means essenceTerm := fun equal => difference (personal.symm.trans (equal.trans essential))
  exact ⟨same,senses,fun collapse => senses (collapse personTerm essenceTerm same)⟩

/-- I.23. The earlier case of the plural gods used contradiction of Scripture. For three essences the objection grants a comparable lack of express textual denial, so the interpretation of the numerical expression itself must supply the distinction. SCTA pll1d23c4-d1e3501. -/
theorem the_common_silence_about_three_essences_and_three_persons_leaves_the_distinction_of_natures_as_a_further_test {Formula : Type}
    (persons gods essences : Formula)
    (written contradicted indicatesDiverse admissible : Formula → Prop)
    (personsSilent : ¬ written persons)
    (godsSilent : ¬ written gods)
    (personsOpen : ¬ contradicted persons)
    (godsExcluded : contradicted gods)
    (thirdSilent : ¬ written essences)
    (thirdOpen : ¬ contradicted essences)
    (difference : indicatesDiverse essences)
    (unity : ∀ f, indicatesDiverse f → ¬ admissible f)
    (use : admissible persons) :
    (∃ f, ¬ written f ∧ contradicted f) ∧ (¬ written persons ∧ ¬ contradicted persons ∧ admissible persons) ∧ (¬ written essences ∧ ¬ contradicted essences ∧ ¬ admissible essences) ∧ ¬ (∀ f, ¬ written f → ¬ contradicted f → admissible f) := by
  have earlier := scriptural_silence_does_not_by_itself_explain_the_different_verdicts_on_two_plural_formulas persons gods written contradicted personsSilent godsSilent personsOpen godsExcluded
  have excluded := unity essences difference
  exact ⟨earlier.2,⟨personsSilent,personsOpen,use⟩,⟨thirdSilent,thirdOpen,excluded⟩,fun policy => excluded (policy essences thirdSilent thirdOpen)⟩

/-- I.25. Pelagius’s profession to Innocent §§5–6 combines equal deity with a restriction on the transfer of predicates. The exception is realized by paternity itself. The Master transmits the profession as Jerome’s. SCTA pll1d25c3-d1e3535. -/
theorem the_exception_for_personal_names_in_the_profession_of_faith_prevents_transferring_paternity_with_common_divine_predicates {Person Nature Name : Type}
    (father son spirit : Person)
    (nature : Person → Nature)
    (paternal : Name)
    (mark : Person → Name)
    (common : Name → Prop)
    (essential : Nature → Name → Prop)
    (said : Person → Name → Prop)
    (unity : nature father = nature son ∧ nature son = nature spirit)
    (marks : mark father ≠ mark son)
    (usage : ∀ p n, common n → (said p n ↔ essential (nature p) n))
    (proper : ∀ p, said p paternal ↔ mark p = mark father) :
    (father ≠ son ∧ nature father = nature son) ∧ (∀ n, common n → (said father n ↔ said son n) ∧ (said son n ↔ said spirit n)) ∧ (said father paternal ∧ ¬ said son paternal) ∧ ¬ common paternal := by
  have persons := different_personal_properties_require_distinct_bearers father son mark marks
  have share : ∀ n, common n → (said father n ↔ said son n) ∧ (said son n ↔ said spirit n) := by
    intro n h
    constructor
    · simp only [usage father n h, usage son n h, unity.1]
    · simp only [usage son n h, usage spirit n h, unity.2]
  have fatherNamed := (proper father).2 rfl
  have notSon : ¬ said son paternal := fun h => marks ((proper son).1 h).symm
  exact ⟨⟨persons,unity.1⟩,share,⟨fatherNamed,notSon⟩,fun h => notSon ((share paternal h).1.mp fatherNamed)⟩

/-- I.25. The same profession §7 excludes both the replacement of one personal bearer by a later bearer and the exclusion of the others while the Father is Father. SCTA pll1d25c3-d1e3535. -/
theorem the_persistence_of_each_proper_name_excludes_succession_in_a_role_and_leaves_the_other_persons_present {Stage Person Name : Type}
    (early later : Stage)
    (father son spirit : Person)
    (paternal filial proceeding : Name)
    (bearer : Stage → Name → Person)
    (present : Stage → Person → Prop)
    (fixed : ∀ t, bearer t paternal = father ∧ bearer t filial = son ∧ bearer t proceeding = spirit)
    (real : ∀ t n, present t (bearer t n))
    (distinct : father ≠ son ∧ father ≠ spirit) :
    (bearer early paternal = bearer later paternal ∧ bearer early filial = bearer later filial ∧ bearer early proceeding = bearer later proceeding) ∧ (∀ t, present t father ∧ present t son ∧ present t spirit) ∧ ¬ (∃ t, bearer t filial = father ∨ bearer t proceeding = father) := by
  have presentTogether : ∀ t, present t father ∧ present t son ∧ present t spirit := by
    intro t
    obtain ⟨f,s,h⟩ := fixed t
    exact ⟨f ▸ real t paternal,s ▸ real t filial,h ▸ real t proceeding⟩
  obtain ⟨f,s,h⟩ := fixed early
  obtain ⟨f',s',h'⟩ := fixed later
  refine ⟨⟨f.trans f'.symm,s.trans s'.symm,h.trans h'.symm⟩,presentTogether,?_⟩
  rintro ⟨t,swap | swap⟩
  · exact distinct.1 (swap.symm.trans (fixed t).2.1)
  · exact distinct.2 (swap.symm.trans (fixed t).2.2)

/-- I.25. The Master draws two lexical conclusions from the transmitted wording of the profession. Van Egmond’s apparatus to §6 records witnesses which omit the explicit Greek gloss. John of Damascus, quoted immediately afterward, supplies the second identification independently. The scope of the negative is explicitly the wording of that particular witness. SCTA pll1d25c3-d1e3535. -/
theorem the_longer_text_identifies_person_with_subsistence_in_a_clause_absent_from_some_witnesses_while_damascene_supplies_a_second_attestation {Witness : Type}
    (longer shorter john : Witness)
    (namesProperties namesSubsistences greekGloss directlyEquates : Witness → Prop)
    (properties : namesProperties longer ∧ namesProperties shorter)
    (reading : greekGloss longer ∧ ¬ greekGloss shorter)
    (glossRule : ∀ w, greekGloss w → namesSubsistences w)
    (directTest : ∀ w, directlyEquates w ↔ greekGloss w)
    (damascene : namesSubsistences john) :
    (namesProperties longer ∧ namesSubsistences longer ∧ directlyEquates longer) ∧ (namesProperties shorter ∧ ¬ directlyEquates shorter) ∧ (∃ w, namesSubsistences w) ∧ ¬ (∀ w, namesProperties w → directlyEquates w) := by
  have direct := (directTest longer).2 reading.1
  have absent : ¬ directlyEquates shorter := fun h => reading.2 ((directTest shorter).1 h)
  exact ⟨⟨properties.1,glossRule longer reading.1,direct⟩,⟨properties.2,absent⟩,⟨john,damascene⟩,fun every => absent (every shorter properties.2)⟩

/-- I.26. Jerome announces three subsisting persons and one hypostasis if the word is equated with ousia. Lombard preserves both the positive and negative clauses. The number asserted by an occurrence of the shared word depends on its sense. SCTA pll1d26c1-d1e3504. -/
theorem the_count_of_three_can_be_professed_of_subsisting_persons_only_under_a_different_reading_from_the_count_of_divine_substances {Sense : Type}
    (personal essential : Sense)
    (number : Sense → Nat)
    (trueCount : Sense → Nat → Prop)
    (persons : number personal = 3)
    (nature : number essential = 1)
    (truth : ∀ s n, trueCount s n ↔ number s = n) :
    (trueCount personal 3 ∧ trueCount essential 1) ∧ (¬ trueCount personal 1 ∧ ¬ trueCount essential 3) ∧ personal ≠ essential := by
  have positives := And.intro ((truth personal 3).mpr persons) ((truth essential 1).mpr nature)
  have p : ¬ trueCount personal 1 := by
    intro h
    have bad := (truth personal 1).mp h
    omega
  have s : ¬ trueCount essential 3 := by
    intro h
    have bad := (truth essential 3).mp h
    omega
  exact ⟨positives,⟨p,s⟩,fun same => s (same ▸ positives.1)⟩

/-- I.26. The Master’s received words invert the two grammatical roles in Jerome’s Letter 15.4.4–5. A common sense can be expressed in different words, and the same word may be applied to different things. Each comparison separately refutes its converse transfer rule. SCTA pll1d26c1-d1e3504. -/
theorem the_same_word_with_different_meanings_and_different_words_with_the_same_meaning_are_independent_tests_in_the_dispute_with_jerome {Use Word Sense : Type}
    (greekPersonal latinPersonal greekEssential : Use)
    (word : Use → Word)
    (meaning : Use → Sense)
    (vocabulary : word greekPersonal ≠ word latinPersonal)
    (common : meaning greekPersonal = meaning latinPersonal)
    (oneForm : word greekPersonal = word greekEssential)
    (division : meaning greekPersonal ≠ meaning greekEssential) :
    (¬ (∀ x y, meaning x = meaning y → word x = word y)) ∧ (¬ (∀ x y, word x = word y → meaning x = meaning y)) ∧ latinPersonal ≠ greekEssential := by
  constructor
  · intro mandated
    exact vocabulary (mandated greekPersonal latinPersonal common)
  · constructor
    · intro secure
      exact division (secure greekPersonal greekEssential oneForm)
    · intro same
      exact division (common.trans (congrArg meaning same))

/-- I.26. The Master reads Jerome’s anathema as requiring a determinate profession and his caution as directed against an equivocal use. Jerome asks for an explicit Roman decision and for liberty to express the common doctrine in his own words. SCTA pll1d26c1-d1e3504. -/
theorem the_profession_of_three_subsistents_does_not_require_an_unexplained_formula_from_every_speaker {Use : Type}
    (explained bare : Use)
    (affirmsHypostasis permissible acceptsCreed : Use → Prop)
    (profession : affirmsHypostasis explained)
    (endorsed : permissible explained)
    (orthodox : acceptsCreed explained ∧ acceptsCreed bare)
    (unqualified : affirmsHypostasis bare)
    (disputed : ¬ permissible bare) :
    (¬ (∀ x, affirmsHypostasis x → ¬ permissible x)) ∧ ¬ (∀ x, affirmsHypostasis x → permissible x) ∧ ¬ (∀ x, acceptsCreed x → permissible x) ∧ explained ≠ bare := by
  have some := jeromes_profession_excludes_a_blanket_rejection_of_hypostasis explained affirmsHypostasis permissible profession endorsed
  exact ⟨some,(fun license => disputed (license bare unqualified)),(fun formula => disputed (formula bare orthodox.2)),fun same => disputed (same ▸ endorsed)⟩

/-- I.22. The name God in Ambrose’s list of signs. SCTA pll1d22c1-d1e3528. -/
theorem ambroses_use_of_god_among_the_marks_of_the_sons_origin_does_not_make_deity_a_personal_property_of_the_son {Person Name : Type}
    (father son : Person)
    (godName sonName : Name)
    (marksOrigin : Name → Prop)
    (applies : Name → Person → Prop)
    (godInList : marksOrigin godName)
    (sonInList : marksOrigin sonName)
    (deity : applies godName father ∧ applies godName son)
    (filial : applies sonName son ∧ ¬ applies sonName father)
    (persons : father ≠ son) :
    (∃ n, marksOrigin n ∧ applies n son ∧ ¬ applies n father) ∧ (∃ n, marksOrigin n ∧ applies n father ∧ applies n son) ∧ ¬ (∀ n p, marksOrigin n → applies n p → p = son) := by
  exact ⟨⟨sonName,sonInList,filial⟩,⟨godName,godInList,deity⟩,fun all => persons (all godName father godInList deity.1)⟩

/-- I.22. Temporal names with a created term. SCTA pll1d22c2-d1e3501. -/
theorem common_temporal_names_and_a_restricted_temporal_mission_distinguish_two_uses_of_names_relative_to_creatures {Time Creature Person : Type}
    (early late : Time)
    (father son : Person)
    (subjectAt : Time → Creature → Prop)
    (lordAt : Time → Prop)
    (lord sent : Person → Prop)
    (noSubjects : ∀ c, ¬ subjectAt early c)
    (created : ∃ c, subjectAt late c)
    (lordship : ∀ t, lordAt t ↔ ∃ c, subjectAt t c)
    (commonTitle : ∀ p, lord p)
    (mission : sent son ∧ ¬ sent father) :
    (¬ lordAt early ∧ lordAt late) ∧ (∃ p, lord p ∧ sent p) ∧ (∃ p, lord p ∧ ¬ sent p) := by
  have begins := lordship_begins_with_a_subject early late subjectAt lordAt noSubjects created lordship
  exact ⟨begins,⟨son,commonTitle son,mission.1⟩,⟨father,commonTitle father,mission.2⟩⟩

/-- I.22. Why the common name and the collective name behave differently. SCTA pll1d22c3-d1e3501. -/
theorem a_collective_title_and_a_common_essential_name_have_different_distributions_despite_reaching_the_same_three_persons {Person Nature : Type}
    (father son : Person)
    (deity : Nature)
    (nature : Person → Nature)
    (divine : Nature → Prop)
    (member : Person → Prop)
    (one : ∀ p, nature p = deity)
    (essential : divine deity)
    (members : member father ∧ member son)
    (distinct : father ≠ son) :
    (∀ p, divine (nature p)) ∧ ¬ (∃ single, ∀ p, member p → p = single) := by
  have all := essential_predication_reaches_each_person_through_one_and_the_same_nature deity nature divine one essential
  refine ⟨all.1,?_⟩
  rintro ⟨single,unique⟩
  exact distinct ((unique father members.1).trans (unique son members.2).symm)

/-- I.22. Temporal predication in the sixfold classification. SCTA pll1d22c3-d1e3504. -/
theorem the_incarnate_son_supplies_a_counterexample_to_identifying_every_temporal_name_with_a_relation_in_lombards_list {Person Name : Type}
    (father son : Person)
    (incarnateName lordName : Name)
    (divine incarnate : Person → Prop)
    (temporal relativeName : Name → Prop)
    (fatherData : divine father ∧ ¬ incarnate father)
    (sonData : divine son ∧ incarnate son)
    (incarnationClass : temporal incarnateName ∧ ¬ relativeName incarnateName)
    (lordClass : temporal lordName ∧ relativeName lordName) :
    (¬ (∀ n, temporal n → relativeName n)) ∧ (∃ n, temporal n ∧ relativeName n) ∧ ¬ (∀ p, divine p → incarnate p) := by
  have person := incarnation_is_a_temporal_predicate_not_distributed_to_every_divine_person father son divine incarnate fatherData sonData
  exact ⟨fun general => incarnationClass.2 (general incarnateName incarnationClass.1),⟨lordName,lordClass⟩,person.2⟩

/-- I.22. God, great and omnipotent in the singular. SCTA pll1d22c4-d1e3504. -/
theorem one_essential_ground_suffices_for_each_of_the_three_examples_of_singular_divine_predication {Person Nature : Type}
    (deity : Nature)
    (nature : Person → Nature)
    (god great almighty : Nature → Prop)
    (one : ∀ p, nature p = deity)
    (properties : god deity ∧ great deity ∧ almighty deity) :
    (∀ p, god (nature p) ∧ great (nature p) ∧ almighty (nature p)) ∧ ¬ (∃ p q, nature p ≠ nature q) := by
  exact essential_predication_reaches_each_person_through_one_and_the_same_nature deity nature (fun n => god n ∧ great n ∧ almighty n) one properties

/-- I.22. From the excluded measure to the one ground of greatness. SCTA pll1d22c4-d1e3524. -/
theorem excluding_an_external_greatness_leaves_the_identical_ground_and_rules_out_a_plurality_of_measures {Being : Type}
    (god : Being)
    (derives greater : Being → Being → Prop)
    (measures : Being → Prop)
    (participation : ∀ m, derives god m → greater m god)
    (supremacy : ∀ m, ¬ greater m god)
    (casesOfMeasure : ∀ m, measures m → m = god ∨ derives god m)
    (actual : ∃ m, measures m) :
    measures god ∧ (∀ m, measures m → m = god) ∧ (∀ m n, measures m → measures n → m = n) := by
  have noOutside := supreme_divine_greatness_excludes_participation_in_a_greater_external_measure god derives greater participation supremacy
  have unique := fun m hm => (casesOfMeasure m hm).resolve_right (fun h => noOutside ⟨m,h⟩)
  obtain ⟨m,hm⟩ := actual
  exact ⟨unique m hm ▸ hm,unique,fun m n hm hn => (unique m hm).trans (unique n hn).symm⟩

/-- I.22. A relative name can point to another person or to a creature. SCTA pll1d22c4-d1e3537. -/
theorem augustines_two_uses_of_father_distinguish_the_personal_correlate_from_the_relation_of_adopted_children_to_the_trinity {Subject Child : Type}
    (father son trinity : Subject)
    (child : Child)
    (paternal : Subject → Prop)
    (fatherOfAdopted : Subject → Child → Prop)
    (properName : ∀ p, paternal p → p = father)
    (distinct : son ≠ father)
    (collective : trinity ≠ father)
    (adoption : fatherOfAdopted trinity child) :
    ¬ paternal son ∧ ¬ paternal trinity ∧ ¬ (∀ p c, fatherOfAdopted p c → paternal p) := by
  have outside := fun h => collective (properName trinity h)
  exact ⟨fun h => distinct (properName son h),outside,fun common => outside (common trinity child adoption)⟩

/-- I.23. The exception to the usual number of essential names. SCTA pll1d23c1-d1e3503. -/
theorem the_plural_of_person_counts_three_distinct_bearers_while_the_essential_description_is_true_on_one_reality {Person Nature : Type}
    (father son spirit : Person)
    (deity : Nature)
    (nature : Person → Nature)
    (personal : Person → Prop)
    (persons : personal father ∧ personal son ∧ personal spirit)
    (distinct : father ≠ son ∧ father ≠ spirit ∧ son ≠ spirit)
    (one : ∀ p, nature p = deity) :
    (∃ p q r, personal p ∧ personal q ∧ personal r ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r) ∧ (nature father = nature son ∧ nature son = nature spirit) ∧ ¬ (∀ p q, p ≠ q → nature p ≠ nature q) := by
  have natures := fun p q => (one p).trans (one q).symm
  have counter := the_three_what_question_cannot_be_answered_by_counting_divine_natures father son nature distinct.1 (natures father son)
  exact ⟨⟨father,son,spirit,persons.1,persons.2.1,persons.2.2,distinct⟩,⟨natures father son,natures son spirit⟩,counter⟩

/-- I.23. An answer to what three, and the limits of the answer. SCTA pll1d23c1-d1e3546. -/
theorem a_word_can_answer_the_question_about_the_three_without_comprehensively_explaining_the_ineffable_reality {Person Name Truth : Type}
    (expression : Name)
    (unexpressed : Truth)
    (applies : Name → Person → Prop)
    (conveys : Name → Truth → Prop)
    (aboutGod : Truth → Prop)
    (answers : Name → Prop)
    (common : ∀ p, applies expression p)
    (criterion : ∀ n, (∀ p, applies n p) → answers n)
    (reality : aboutGod unexpressed)
    (limited : ¬ conveys expression unexpressed) :
    answers expression ∧ ¬ (∀ claim, aboutGod claim → conveys expression claim) ∧ ¬ (∀ n, answers n → (∀ claim, aboutGod claim → conveys n claim)) := by
  have enough := criterion expression common
  have incomplete : ¬ (∀ claim, aboutGod claim → conveys expression claim) := fun all => limited (all unexpressed reality)
  exact ⟨enough,incomplete,fun general => incomplete (general expression enough)⟩

/-- I.23. What the confession of Israel excludes. SCTA pll1d23c3-d1e3528. -/
theorem the_unexpressed_plural_for_persons_and_the_express_confession_of_one_god_make_two_different_tests {Person Nature : Type}
    (father son : Person)
    (deity : Nature)
    (nature : Person → Nature)
    (divine : Nature → Prop)
    (unique : ∀ n, divine n → n = deity)
    (one : nature father = deity ∧ nature son = deity)
    (truth : divine deity)
    (persons : father ≠ son) :
    ¬ (∃ m n, divine m ∧ divine n ∧ m ≠ n) ∧ (∃ p q, p ≠ q ∧ divine (nature p) ∧ divine (nature q) ∧ nature p = nature q) := by
  constructor
  · rintro ⟨m,n,hm,hn,different⟩
    exact different ((unique m hm).trans (unique n hn).symm)
  · exact ⟨father,son,persons,one.1 ▸ truth,one.2 ▸ truth,one.1.trans one.2.symm⟩

/-- I.23. Which two errors constrain the vocabulary?. SCTA pll1d23c4-d1e3501. -/
theorem rejecting_three_essences_and_refusing_to_deny_the_three_preserve_distinct_constraints_on_an_answer {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (persons : father ≠ son)
    (one : nature father = nature son) :
    ¬ (∀ p q, p ≠ q → nature p ≠ nature q) ∧ ¬ (∀ p q, nature p = nature q → p = q) := by
  exact ⟨the_three_what_question_cannot_be_answered_by_counting_divine_natures father son nature persons one,distinct_hypostases_do_not_count_distinct_essences father son nature persons one⟩

/-- I.23. Greek usage and the availability of prosopa. SCTA pll1d23c4-d1e3530. -/
theorem the_greek_speakers_preference_for_hypostases_does_not_make_an_alternative_personal_term_unintelligible {Name Person : Type}
    (father : Person)
    (latin hypostasis prosopon : Name)
    (refers : Name → Person)
    (preferred : Name → Prop)
    (first : refers latin = father)
    (second : refers hypostasis = father)
    (alternative : refers prosopon = father)
    (custom : preferred hypostasis ∧ ¬ preferred prosopon) :
    (refers latin = refers hypostasis ∧ refers latin = refers prosopon) ∧ (∃ n m, preferred n ∧ ¬ preferred m ∧ refers n = refers m) := by
  exact ⟨⟨first.trans second.symm,first.trans alternative.symm⟩,⟨hypostasis,prosopon,custom.1,custom.2,second.trans alternative.symm⟩⟩

/-- I.23. Diverse as a word for distinct. SCTA pll1d23c5-d1e3662. -/
theorem the_use_of_diverse_for_distinct_persons_gives_no_licence_to_infer_diverse_natures {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (wordApplies : Person → Person → Prop)
    (reading : ∀ p q, wordApplies p q ↔ p ≠ q)
    (persons : father ≠ son)
    (one : nature father = nature son) :
    wordApplies father son ∧ nature father = nature son ∧ ¬ (∀ p q, wordApplies p q → nature p ≠ nature q) := by
  have applies := (reading father son).2 persons
  exact ⟨applies,one,fun reading => reading father son applies one⟩

/-- I.23. Why equality names two in Ambrose’s argument. SCTA pll1d23c5-d1e3623. -/
theorem ambroses_equality_compares_distinct_subjects_without_making_their_divine_power_different {Person Work : Type}
    (father son : Person)
    (someWork : Work)
    (does : Person → Work → Prop)
    (persons : father ≠ son)
    (act : does father someWork)
    (works : ∀ w, does father w → does son w) :
    (∃ p q, p ≠ q ∧ does p someWork ∧ does q someWork) ∧ ¬ (∃ w, does father w ∧ ¬ does son w) := by
  exact ⟨⟨father,son,persons,act,works someWork act⟩,fun ⟨w,done,lacks⟩ => lacks (works w done)⟩

/-- I.23. Hilary’s refusal of a solitary or an alien divinity. SCTA pll1d23c5-d1e3561. -/
theorem an_affirmed_unity_of_nature_and_a_real_generation_jointly_exclude_the_two_contrary_errors_about_the_son {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (begets separated : Person → Person → Prop)
    (generation : begets father son)
    (personal : ∀ p, ¬ begets p p)
    (one : nature father = nature son)
    (division : ∀ p q, separated p q → nature p ≠ nature q) :
    father ≠ son ∧ (¬ separated father son ∧ ¬ (∀ p q, p ≠ q → nature p ≠ nature q)) := by
  have distinct : father ≠ son := fun eq => personal son (eq ▸ generation)
  have excluded := the_three_what_question_cannot_be_answered_by_counting_divine_natures father son nature distinct one
  exact ⟨distinct,fun sep => division father son sep one,excluded⟩

/-- I.23. Trine and simple applied in the final conclusion. SCTA pl-l1d23c6-d1e105. -/
theorem the_three_personal_subjects_agree_in_divinity_without_constituting_a_compound_of_distinct_divine_natures {Person Nature : Type}
    (father son spirit : Person)
    (deity : Nature)
    (nature : Person → Nature)
    (composite : Prop)
    (one : ∀ p, nature p = deity)
    (division : composite → ∃ p q, nature p ≠ nature q)
    (persons : father ≠ son ∧ father ≠ spirit ∧ son ≠ spirit) :
    ¬ composite ∧ (∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ nature p = deity) := by
  constructor
  · intro h
    obtain ⟨p,q,different⟩ := division h
    exact different ((one p).trans (one q).symm)
  · exact ⟨father,son,spirit,persons.1,persons.2.1,persons.2.2,one father⟩

/-- I.24. What one excludes in each personal title. SCTA pll1d24c1-d1e3532. -/
theorem one_father_and_one_son_exclude_a_second_bearer_under_each_title_without_making_the_two_bearers_identical {Person : Type}
    (father son : Person)
    (paternal filial : Person → Prop)
    (first : paternal father)
    (second : filial son)
    (fatherOnly : ∀ p, paternal p → p = father)
    (sonOnly : ∀ p, filial p → p = son)
    (distinct : father ≠ son) :
    (¬ (∃ p, paternal p ∧ p ≠ father)) ∧ (¬ (∃ p, filial p ∧ p ≠ son)) ∧ (¬ paternal son ∧ ¬ filial father) := by
  have fathers := one_father_excludes_an_additional_bearer_of_paternity father paternal first fatherOnly
  have sons := one_father_excludes_an_additional_bearer_of_paternity son filial second sonOnly
  exact ⟨fathers.2,sons.2,fun h => distinct (fatherOnly son h).symm,fun h => distinct (sonOnly father h)⟩

/-- I.24. What several persons leaves open. SCTA pll1d24c1-d1e3535. -/
theorem plural_predication_by_itself_is_compatible_with_two_named_persons_or_with_a_third_and_does_not_decide_between_them {Person : Type}
    (father son spirit : Person)
    (pair triad : Person → Prop)
    (two : pair father ∧ pair son)
    (three : triad father ∧ triad son ∧ triad spirit)
    (distinct : father ≠ son)
    (pairStops : ¬ pair spirit) :
    ((∃ p q, pair p ∧ pair q ∧ p ≠ q) ∧ (∃ p q, triad p ∧ triad q ∧ p ≠ q)) ∧ (∃ p, triad p ∧ ¬ pair p) := by
  exact ⟨⟨⟨father,son,two.1,two.2,distinct⟩,⟨father,son,three.1,three.2.1,distinct⟩⟩,⟨spirit,three.2.2,pairStops⟩⟩

/-- I.24. What the third name adds to the pair. SCTA pll1d24c1-d1e3590. -/
theorem the_named_spirit_excludes_the_father_and_son_as_an_exhaustive_pair_while_the_three_names_exclude_any_fourth {Person : Type}
    (father son spirit : Person)
    (named : ∀ p, p = father ∨ p = son ∨ p = spirit)
    (distinct : father ≠ son ∧ spirit ≠ father ∧ spirit ≠ son) :
    (¬ (∀ p, p = father) ∧ ¬ (∀ p, p = son) ∧ ¬ (∀ p, p = father ∨ p = son)) ∧ ¬ (∃ p, p ≠ father ∧ p ≠ son ∧ p ≠ spirit) := by
  have bounds := three_names_exclude_solitude_and_a_fourth father son spirit named distinct.1
  exact ⟨⟨fun all => distinct.2.1 (all spirit),fun all => distinct.2.2 (all spirit),fun all => (all spirit).elim distinct.2.1 distinct.2.2⟩,bounds.2⟩

/-- I.24. Two terms for distinction and the refusal of division. SCTA pll1d24c1-d1e3602. -/
theorem the_synonymous_readings_of_distinction_and_discretion_preserve_one_nature_and_deny_a_confusion_of_persons {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (distinctName discreteName divided : Person → Person → Prop)
    (first : ∀ p q, distinctName p q ↔ p ≠ q)
    (second : ∀ p q, discreteName p q ↔ p ≠ q)
    (persons : father ≠ son)
    (one : nature father = nature son)
    (separates : ∀ p q, divided p q → nature p ≠ nature q) :
    (∀ p q, distinctName p q ↔ discreteName p q) ∧ distinctName father son ∧ discreteName father son ∧ ¬ divided father son := by
  exact ⟨fun p q => (first p q).trans (second p q).symm,(first father son).2 persons,(second father son).2 persons,fun h => separates father son h one⟩

/-- I.24. Ambrose on one power and a plurality of personal names. SCTA pll1d24c1-d1e3513. -/
theorem ambroses_one_power_with_several_personal_bearers_excludes_counting_a_separate_divine_power_for_each {Person Power : Type}
    (father son : Person)
    (onePower : Power)
    (powerOf : Person → Power)
    (shared : ∀ p, powerOf p = onePower)
    (persons : father ≠ son) :
    (∃ p q, p ≠ q ∧ powerOf p = powerOf q) ∧ ¬ (∀ p q, p ≠ q → powerOf p ≠ powerOf q) ∧ ¬ (∃ x y, x ≠ y ∧ (∃ p, powerOf p = x) ∧ (∃ p, powerOf p = y)) := by
  have one := fun p q => (shared p).trans (shared q).symm
  refine ⟨⟨father,son,persons,one father son⟩,fun count => count father son persons (one father son),?_⟩
  rintro ⟨x,y,different,⟨p,px⟩,⟨q,qy⟩⟩
  exact different (px.symm.trans ((one p q).trans qy))

/-- I.24. The Isidorean parallel to the apparent objection. SCTA pll1d24c1-d1e3630. -/
theorem isidores_personal_series_and_singular_divinity_exclude_a_repetition_of_deity_for_each_personal_name {Person Nature : Type}
    (father son spirit : Person)
    (nature : Person → Nature)
    (named : ∀ p, p = father ∨ p = son ∨ p = spirit)
    (persons : father ≠ son ∧ son ≠ spirit ∧ father ≠ spirit)
    (unity : nature father = nature son ∧ nature son = nature spirit) :
    (∃ e, ∀ p, nature p = e) ∧ ¬ (∃ p q r, nature p ≠ nature q ∧ nature p ≠ nature r ∧ nature q ≠ nature r) ∧ father ≠ spirit := by
  have isidore := isidores_numerable_trinity_and_singular_unity_admit_one_essence_and_three_named_persons father son spirit nature named persons unity
  obtain ⟨e,one⟩ := isidore.1
  refine ⟨⟨e,one⟩,?_,isidore.2.2.2⟩
  rintro ⟨p,q,r,diff,_,_⟩
  exact diff ((one p).trans (one q).symm)

/-- I.24. Why Isidore allows the Psalm’s plural gods. SCTA pll1d24c1-d1e3645. -/
theorem isidores_saints_called_gods_do_not_supply_multiple_instances_of_the_one_divine_nature {Being Nature Merit : Type}
    (angel saint : Being)
    (deity : Nature)
    (nature : Being → Nature)
    (merit : Being → Merit)
    (calledGod : Being → Prop)
    (divine : Nature → Prop)
    (psalm : calledGod angel ∧ calledGod saint)
    (unequal : merit angel ≠ merit saint)
    (created : nature angel ≠ deity ∧ nature saint ≠ deity)
    (unique : ∀ n, divine n → n = deity) :
    (∃ x y, x ≠ y ∧ calledGod x ∧ calledGod y) ∧ ¬ (∀ x, calledGod x → divine (nature x)) := by
  have persons : angel ≠ saint := fun h => unequal (congrArg merit h)
  exact ⟨⟨angel,saint,persons,psalm⟩,fun all => created.1 (unique _ (all angel psalm.1))⟩

/-- I.25. Which multiplicity follows from a plural word?. SCTA pll1d25c1-d1e3506. -/
theorem the_dilemma_about_plural_persons_depends_on_what_is_counted_and_what_the_singular_word_was_used_to_signify {Person Nature : Type}
    (father son : Person)
    (godTerm personTerm nature : Person → Nature)
    (deity : Nature)
    (plural : Prop)
    (asGod : ∀ p, godTerm p = nature p)
    (asPerson : ∀ p, personTerm p = nature p)
    (one : ∀ p, nature p = deity)
    (subjects : father ≠ son)
    (countsNatures : plural → personTerm father ≠ personTerm son) :
    ¬ plural ∧ (∃ p q, p ≠ q ∧ personTerm p = personTerm q) ∧ godTerm father = personTerm father := by
  have singular := two_singular_predicates_can_designate_one_essence_in_each_person godTerm personTerm nature deity asGod asPerson one
  exact ⟨fun h => countsNatures h (singular.2 father son),⟨father,son,subjects,singular.2 father son⟩,singular.1 father⟩

/-- I.25. The school’s first appeal to the common name. SCTA pll1d25c1-d1e3537. -/
theorem the_first_argument_for_an_essential_plural_requires_its_rule_transferring_the_sense_of_the_singular_premises_to_the_conclusion {Sense : Type}
    (singular plural essence subsistence : Sense)
    (grounded : Prop)
    (first : singular = essence)
    (basis : grounded)
    (pluralUse : plural = subsistence)
    (different : essence ≠ subsistence) :
    ((grounded → plural = singular) → plural = essence) ∧ ¬ (grounded → plural = singular) := by
  constructor
  · intro transfer
    exact (transfer basis).trans first
  · intro transfer
    exact different (first.symm.trans ((transfer basis).symm.trans pluralUse))

/-- I.25. The occasion of Moses’s confession in Hilary’s argument. SCTA pll1d25c2-d1e3501. -/
theorem hilarys_reading_of_moses_distinguishes_the_exclusion_of_idols_from_an_exclusion_of_the_sons_deity {Person Nature : Type}
    (father son idol : Person)
    (divine prohibited : Person → Prop)
    (nature : Person → Nature)
    (oneGod : divine father ∧ divine son)
    (other : son ≠ father)
    (oneNature : nature son = nature father)
    (idolRule : prohibited idol ∧ ¬ divine idol) :
    (∃ p, prohibited p ∧ ¬ divine p) ∧ (∃ p, p ≠ father ∧ divine p) ∧ ¬ (∀ p, divine p → p = father) ∧ nature father = nature son := by
  exact ⟨⟨idol,idolRule⟩,⟨son,other,oneGod.2⟩,fun general => other (general son oneGod.2),oneNature.symm⟩

/-- I.25. One question about what is common and another about whom to count. SCTA pll1d25c2-d1e3548. -/
theorem one_common_essence_and_three_actual_subsistents_allow_different_answers_to_the_two_questions_using_what {Person Nature : Type}
    (father son spirit : Person)
    (deity : Nature)
    (nature : Person → Nature)
    (witness : Person → Prop)
    (persons : witness father ∧ witness son ∧ witness spirit)
    (distinct : father ≠ son ∧ father ≠ spirit ∧ son ≠ spirit)
    (one : ∀ p, nature p = deity) :
    (∃ p q r, witness p ∧ witness q ∧ witness r ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r) ∧ (∀ n, (∀ p, nature p = n) ↔ n = deity) := by
  have counted := the_plural_of_person_counts_three_distinct_bearers_while_the_essential_description_is_true_on_one_reality father son spirit deity nature witness persons distinct one
  exact ⟨counted.1,fun n => ⟨fun common => (common father).symm.trans (one father),fun eq p => (one p).trans eq.symm⟩⟩

/-- I.25. One essence, of one essence, and out of an essence. SCTA pll1d25c2-d1e3539. -/
theorem the_greek_translation_and_the_common_reality_do_not_require_divine_persons_to_be_made_out_of_the_divinity {Person Reality : Type}
    (father son : Person)
    (deity : Reality)
    (actual : Person → Reality)
    (madeFrom : Person → Reality → Prop)
    (one : ∀ p, actual p = deity)
    (material : ∀ p n, madeFrom p n → actual p ≠ n)
    (subjects : father ≠ son) :
    (∀ p, ¬ madeFrom p deity) ∧ actual father = actual son ∧ ¬ (∀ p q, actual p = actual q → p = q) := by
  exact ⟨fun p composed => material p deity composed (one p),(one father).trans (one son).symm,fun all => subjects (all father son ((one father).trans (one son).symm))⟩

/-- I.25. The properties distinguishing bearers and the subsistences counted. SCTA pll1d25c3-d1e3519. -/
theorem the_role_of_personal_properties_in_distinguishing_the_three_is_separate_from_the_role_of_hypostases_as_the_objects_counted {Person Property : Type}
    (father son spirit : Person)
    (mark : Person → Property)
    (different : mark father ≠ mark son ∧ mark father ≠ mark spirit ∧ mark son ≠ mark spirit) :
    father ≠ son ∧ father ≠ spirit ∧ son ≠ spirit := by
  exact ⟨different_personal_properties_require_distinct_bearers father son mark different.1,different_personal_properties_require_distinct_bearers father spirit mark different.2.1,different_personal_properties_require_distinct_bearers son spirit mark different.2.2⟩

/-- I.25. Three contexts in the Master’s final enumeration. SCTA pll1d25c3-d1e3522. -/
theorem the_three_constructions_of_person_require_context_to_determine_whether_essence_subsistence_or_personal_property_is_intended {Context Word Sense : Type}
    (singular plural adverbial : Context)
    (persona : Word)
    (essence hypostasis property : Sense)
    (senseIn : Context → Word → Sense)
    (one : senseIn singular persona = essence)
    (many : senseIn plural persona = hypostasis)
    (markedUse : senseIn adverbial persona = property)
    (distinct : essence ≠ hypostasis ∧ essence ≠ property ∧ hypostasis ≠ property) :
    (singular ≠ plural ∧ singular ≠ adverbial ∧ plural ≠ adverbial) ∧ ¬ (∃ lexicon : Word → Sense, lexicon persona = senseIn singular persona ∧ lexicon persona = senseIn plural persona) := by
  have first := the_two_uses_of_person_cannot_be_interpreted_by_the_word_alone singular plural persona essence hypostasis senseIn one many distinct.1
  exact ⟨⟨first.1,fun eq => distinct.2.1 (one.symm.trans ((congrArg (fun ctx => senseIn ctx persona) eq).trans markedUse)),fun eq => distinct.2.2 (many.symm.trans ((congrArg (fun ctx => senseIn ctx persona) eq).trans markedUse))⟩,first.2⟩

/-- I.25. What the Damascene’s three hypostases supply. SCTA pll1d25c3-d1e3562. -/
theorem the_damascenes_count_of_three_actual_hypostases_preserves_distinctive_properties_without_dividing_the_one_divine_nature {Person Nature Property : Type}
    (father son spirit : Person)
    (nature : Person → Nature)
    (mark : Person → Property)
    (one : nature father = nature son ∧ nature son = nature spirit)
    (different : mark father ≠ mark son ∧ mark father ≠ mark spirit ∧ mark son ≠ mark spirit) :
    (father ≠ son ∧ father ≠ spirit ∧ son ≠ spirit) ∧ ¬ (∃ readMark : Nature → Property, ∀ p, mark p = readMark (nature p)) ∧ nature father = nature spirit := by
  have subjects := the_role_of_personal_properties_in_distinguishing_the_three_is_separate_from_the_role_of_hypostases_as_the_objects_counted father son spirit mark different
  have distinction := distinguishing_properties_cannot_be_read_off_essence father son nature mark one.1 different.1
  exact ⟨subjects,distinction,one.1.trans one.2⟩

/-- I.26. What each negative mark can distinguish. SCTA pll1d26c2-d1e3506. -/
theorem the_two_negative_descriptions_of_origin_have_different_extensions_and_together_single_out_the_spirit_among_the_three {Person : Type}
    (father son spirit : Person)
    (born begets proceeds : Person → Prop)
    (allThree : ∀ p, p = father ∨ p = son ∨ p = spirit)
    (fatherMark : begets father ∧ ¬ born father)
    (sonMark : born son ∧ ¬ begets son)
    (spiritMark : ¬ born spirit ∧ ¬ begets spirit ∧ proceeds spirit) :
    (∀ p, (¬ born p ∧ ¬ begets p) ↔ p = spirit) ∧ (∃ p, ¬ born p ∧ p ≠ father) ∧ (∃ p, ¬ begets p ∧ p ≠ son) ∧ proceeds spirit := by
  refine ⟨fun p => ⟨?_,?_⟩,⟨spirit,spiritMark.1,fun eq => spiritMark.2.1 (eq.symm ▸ fatherMark.1)⟩,⟨spirit,spiritMark.2.1,fun eq => spiritMark.1 (eq.symm ▸ sonMark.1)⟩,spiritMark.2.2⟩
  · intro absent
    rcases allThree p with eq | eq | eq
    · exact False.elim (absent.2 (eq.symm ▸ fatherMark.1))
    · exact False.elim (absent.1 (eq.symm ▸ sonMark.1))
    · exact eq
  · rintro rfl
    exact ⟨spiritMark.1,spiritMark.2.1⟩

/-- I.26. Fulgentius’s question about birth from Mary. SCTA pll1d26c2-d1e3506. -/
theorem fulgentiuss_counterfactual_about_the_fathers_birth_from_mary_gives_a_different_argument_from_the_positive_assignment_of_origins {Person : Type}
    (father son : Person)
    (bornOfGod bornOfMary : Person → Prop)
    (testimony : bornOfGod son ∧ bornOfMary son)
    (unborn : ¬ bornOfGod father)
    (supposition : bornOfMary father → father = son) :
    father ≠ son ∧ ¬ bornOfMary father ∧ (∃ p, bornOfGod p ∧ bornOfMary p) := by
  have apart : father ≠ son := fun eq => unborn (eq.symm ▸ testimony.1)
  exact ⟨apart,fun birth => apart (supposition birth),⟨son,testimony⟩⟩

/-- I.26. Why the relative title escapes the created alternatives. SCTA pll1d26c3-d1e3504. -/
theorem an_essential_predicate_common_to_both_and_a_changeable_accident_each_fail_to_explain_the_fathers_unchanging_relative_title {Time : Type}
    (now : Time)
    (fatherTitle sonTitle : Time → Prop)
    (essential accidental : Prop)
    (eternal : ∀ t, fatherTitle t)
    (personal : ¬ sonTitle now)
    (commonRule : essential → (∀ t, fatherTitle t → sonTitle t))
    (loss : accidental → (∃ s t, fatherTitle s ∧ ¬ fatherTitle t)) :
    ¬ essential ∧ ¬ accidental ∧ (∀ t, fatherTitle t) := by
  have noLoss := everlasting_paternity_excludes_a_loss_of_the_personal_property fatherTitle eternal
  exact ⟨fun h => personal (commonRule h now (eternal now)),fun h => noLoss (loss h),eternal⟩

/-- I.26. The parent who has a beginning and the Father who always is. SCTA pll1d26c3-d1e3529. -/
theorem hilarys_correlation_of_begetting_and_being_begotten_distinguishes_the_father_always_begetting_from_a_parent_who_came_to_be_one {Time : Type}
    (first : Time)
    (paternal filial humanParent humanBegets : Time → Prop)
    (alwaysFather : ∀ t, paternal t)
    (correlate : ∀ t, paternal t ↔ filial t)
    (infancy : ¬ humanParent first)
    (parenthood : ∀ t, humanBegets t → humanParent t) :
    (∀ t, filial t) ∧ ¬ (∃ a b, filial a ∧ ¬ filial b) ∧ ¬ (∀ t, humanBegets t) := by
  have sons : ∀ t, filial t := fun t => (correlate t).1 (alwaysFather t)
  exact ⟨sons,everlasting_paternity_excludes_a_loss_of_the_personal_property filial sons,fun all => infancy (parenthood first (all first))⟩

/-- I.26. Filiation acquired after an earlier state. SCTA pll1d26c4-d1e3528. -/
theorem the_acquired_filiation_of_a_former_child_of_wrath_does_not_give_the_only_begotten_a_prior_state_without_filiation {Person Time : Type}
    (child word : Person)
    (before after : Time)
    (adopted natural : Person → Prop)
    (existsAt childOfGod : Person → Time → Prop)
    (earlier : existsAt child before ∧ ¬ childOfGod child before)
    (later : adopted child ∧ childOfGod child after)
    (distinct : child ≠ word)
    (unique : ∀ p, natural p → p = word)
    (birth : ∀ t, existsAt word t → childOfGod word t) :
    (∃ p, adopted p ∧ ¬ natural p) ∧ before ≠ after ∧ ¬ (∃ t, existsAt word t ∧ ¬ childOfGod word t) ∧ (∃ t, existsAt child t ∧ ¬ childOfGod child t) := by
  have human := adopted_child_is_not_the_only_begotten child word adopted natural later.1 distinct unique
  exact ⟨human,fun eq => earlier.2 (eq.symm ▸ later.2),fun ⟨t,ex,no⟩ => no (birth t ex),⟨before,earlier⟩⟩

/-- I.26. The Father of the Son and the Father of those regenerated. SCTA pll1d26c5-d1e3504. -/
theorem the_trinitys_common_regeneration_of_a_child_and_the_fathers_proper_generation_of_the_son_answer_different_relative_questions {Person : Type}
    (father son spirit child : Person)
    (regenerates begets : Person → Person → Prop)
    (joint : regenerates father child ∧ regenerates son child ∧ regenerates spirit child)
    (generation : begets father son)
    (sole : ∀ p, begets p son → p = father)
    (distinct : son ≠ father) :
    (regenerates father child ∧ regenerates son child ∧ regenerates spirit child) ∧ begets father son ∧ ¬ begets son son ∧ ¬ (∀ p, regenerates p child → begets p son) := by
  have cannot : ¬ begets son son := fun h => distinct (sole son h)
  exact ⟨joint,generation,cannot,fun all => cannot (all son joint.2.1)⟩

/-- I.26. The Son confessed by those who are sons through faith. SCTA pll1d26c5-d1e3531. -/
theorem hilarys_confession_of_the_son_in_the_faith_of_adoption_excludes_reducing_his_sonship_to_membership_in_the_company_of_adopted_sons {Person : Type}
    (believer word : Person)
    (adopted natural : Person → Prop)
    (confesses loves : Person → Person → Prop)
    (faith : adopted believer ∧ confesses believer word)
    (love : ∀ p, adopted p → loves p word)
    (distinct : believer ≠ word)
    (unique : ∀ p, natural p → p = word) :
    confesses believer word ∧ loves believer word ∧ ¬ (∀ p, adopted p ↔ natural p) := by
  have limit := adopted_child_is_not_the_only_begotten believer word adopted natural faith.1 distinct unique
  obtain ⟨p,child,notBorn⟩ := limit
  exact ⟨faith.2,love believer faith.1,fun all => notBorn ((all p).1 child)⟩

/-- I.26. Two biblical relations behind the name Gift. SCTA pll1d26c6-d1e3504. -/
theorem augustines_two_scriptural_references_for_the_spirit_of_both_leave_the_master_to_state_procession_from_both_as_his_express_reason {Person : Type}
    (father son spirit : Person)
    (proceedsFrom spiritOf namedByPaul : Person → Person → Prop)
    (gospel : proceedsFrom spirit father)
    (epistle : namedByPaul spirit son)
    (origin : ∀ p q, proceedsFrom p q → spiritOf p q)
    (pauline : ∀ p q, namedByPaul p q → spiritOf p q) :
    (spiritOf spirit father ∧ spiritOf spirit son) ∧ (proceedsFrom spirit son → (∃ p, proceedsFrom p son ∧ spiritOf p son)) := by
  exact ⟨⟨origin _ _ gospel,pauline _ _ epistle⟩,fun fromSon => ⟨spirit,fromSon,origin _ _ fromSon⟩⟩

/-- I.26. Two essential predicates and a personal designation. SCTA pll1d26c7-d1e3504. -/
theorem the_words_holy_and_spirit_in_an_essential_predication_can_hold_together_without_assigning_the_third_persons_relative_title_to_the_trinity {Person Nature : Type}
    (father spirit : Person)
    (deity : Nature)
    (nature : Person → Nature)
    (holy spiritual : Nature → Prop)
    (personalTitle : Person → Prop)
    (one : ∀ p, nature p = deity)
    (sanctity : holy deity)
    (spirituality : spiritual deity)
    (personal : ∀ p, personalTitle p → p = spirit)
    (distinct : father ≠ spirit) :
    (∀ p, holy (nature p) ∧ spiritual (nature p)) ∧ (∃ p, holy (nature p) ∧ spiritual (nature p) ∧ ¬ personalTitle p) ∧ ¬ (∀ p, holy (nature p) ∧ spiritual (nature p) → personalTitle p) := by
  have both := the_shared_essential_predicates_holy_and_spirit_do_not_distribute_the_proper_personal_designation father spirit deity nature holy spiritual personalTitle one sanctity spirituality personal distinct
  exact ⟨both.1,⟨father,(both.1 father).1,(both.1 father).2,both.2⟩,fun all => both.2 (all father (both.1 father))⟩

/-- I.26. The eternal Gift and the temporal designation donor. SCTA pll1d26c8-d1e3507. -/
theorem the_eternal_gift_and_an_actually_giving_donor_are_related_to_different_terms_before_and_after_a_creatures_reception {Time Recipient : Type}
    (early later : Time)
    (child : Recipient)
    (proceeds gift donor : Time → Prop)
    (given existsAt : Time → Recipient → Prop)
    (origin : ∀ t, proceeds t)
    (nameByOrigin : ∀ t, proceeds t → gift t)
    (empty : ∀ p, ¬ existsAt early p)
    (receives : ∀ t p, given t p → existsAt t p)
    (grant : given later child)
    (actual : ∀ t, donor t ↔ (∃ p, given t p)) :
    (∀ t, gift t) ∧ donor later ∧ ¬ (∀ t, gift t → donor t) := by
  have before := eternal_procession_grounds_the_name_gift_before_any_temporal_act_of_giving_to_a_creature early proceeds gift given existsAt origin nameByOrigin empty receives
  obtain ⟨t,named,none⟩ := before.2
  refine ⟨before.1,(actual later).2 ⟨child,grant⟩,?_⟩
  intro all
  obtain ⟨p,reception⟩ := (actual t).1 (all t named)
  exact none p reception

end Lombard
