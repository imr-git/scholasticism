import Scholasticism.Aquinas.TertiaNativity
import Scholasticism.Aquinas.DegreesOfMeritItsSeveralGroundsAndTheFirstVision

namespace Aquinas.TheBearerAndTerminusOfBirthAndItsTwoMeasures

/-- III.35.1, arg. 1. The objector reads the words of De fide ad Petrum as assigning conception to the divine nature itself, then reasons all the more to human nature. The first step takes the noun naming nature as a literal designation of the bearer. -/
theorem an_unqualified_reading_of_the_divine_nature_being_born_would_make_nature_a_direct_bearer_of_birth
    {N : Type}
    (divine human : N)
    (saidBorn directBearer : N → Prop)
    (textual : saidBorn divine)
    (literal : ∀ n, saidBorn n → directBearer n)
    (stronger : directBearer divine → directBearer human) :
    directBearer divine ∧ directBearer human := ⟨literal _ textual,stronger (literal _ textual)⟩

/-- III.35.1, ad 1. Aquinas construes the divine nature in the disputed text as standing for the person of the Son. Lombard III.7 distinguishes a newly true human predicate from divinity predicated throughout. A beginning in one respect is compatible with continuity in the other. -/
theorem what_is_said_of_the_son_under_a_divine_name_does_not_date_the_beginning_of_divinity
    {T : Type}
    (before birth : T)
    (divine human : T → Prop)
    (eternal : ∀ t, divine t)
    (antecedent : ¬ human before)
    (born : human birth) :
    (divine before ∧ ¬ human before) ∧ (divine birth ∧ human birth) ∧ ¬ (∀ t, divine t → human t) := by
  have state := Lombard.a_new_predicate_of_the_humanity_can_coexist_with_continuous_divinity before birth divine human eternal antecedent born
  exact ⟨state.1,state.2.1,fun all => antecedent (all _ state.1.1)⟩

/-- III.35.1, arg. 2. Aristotle’s etymology of nature from birth furnishes the relation between the names. Treating the relation as evidence of the proper subject requires an account of what a change takes its name from. -/
theorem the_etymological_kinship_of_nature_and_birth_points_to_nature_as_subject_only_with_a_rule_identifying_named_features_and_bearers
    {N : Type}
    (nature : N)
    (nameRelated suppliesSubject : N → Prop)
    (etymology : nameRelated nature)
    (transfer : ∀ n, nameRelated n → suppliesSubject n) :
    suppliesSubject nature := transfer _ etymology

/-- III.35.1, ad 2. Aquinas’s semantic answer turns on the rule that change takes its specification from the terminus. If a single event has distinct bearer and terminus and receives its name from the latter, denomination selects the terminus while failing to select the bearer. -/
theorem when_a_change_takes_its_name_from_its_terminus_naming_does_not_select_its_subject
    {E K : Type}
    (birth : E)
    (bearer terminus namedFrom : E → K)
    (different : bearer birth ≠ terminus birth)
    (denomination : ∀ e, namedFrom e = terminus e) :
    namedFrom birth = terminus birth ∧ namedFrom birth ≠ bearer birth := ⟨denomination _,fun eq => different (eq.symm.trans (denomination _))⟩

/-- III.35.1, arg. 3. The objection assigns the first existence at the Nativity to the humanity and denies it of the preexistent person. The proposed criterion identifies beginning absolutely with being the proper bearer of birth. -/
theorem using_absolute_beginning_as_the_sole_test_for_the_born_subject_would_select_the_human_nature_and_exclude_the_preexistent_person
    {S : Type}
    (nature person : S)
    (begins born : S → Prop)
    (origin : begins nature)
    (preexists : ¬ begins person)
    (test : ∀ s, born s ↔ begins s) :
    born nature ∧ ¬ born person := ⟨(test _).mpr origin,fun result => preexists ((test _).mp result)⟩

/-- III.35.1, ad 3. Consider a person existing at two times, who subsists in the designated nature only at the later time. This realizes the distinction between beginning to be in a nature and absolutely beginning to exist. -/
theorem the_start_of_subsistence_in_a_nature_can_be_new_for_a_person_who_already_exists
    {P N T : Type}
    (person : P)
    (humanity : N)
    (before birth : T)
    (existsAt : P → T → Prop)
    (subsistsIn : P → N → T → Prop)
    (earlier : existsAt person before)
    (absent : ¬ subsistsIn person humanity before)
    (acquired : subsistsIn person humanity birth)
    (subject : ∀ p n t, subsistsIn p n t → existsAt p t) :
    (existsAt person before ∧ existsAt person birth) ∧ (¬ subsistsIn person humanity before ∧ subsistsIn person humanity birth) := ⟨⟨earlier,subject _ _ _ acquired⟩,absent,acquired⟩

/-- III.35.1, s. c.. The Damascene distinction is applied to the two descriptions in the article. A subsisting subject can be born; what is present only as the form in which another subsists cannot satisfy the condition for that role. -/
theorem damascenes_identification_of_the_born_subject_as_hypostasis_excludes_assigning_that_role_to_a_nonsubsisting_form
    {S : Type}
    (son form : S)
    (subsists bornOfMother : S → Prop)
    (birth : bornOfMother son)
    (hypostasis : ∀ s, bornOfMother s → subsists s)
    (formOnly : ¬ subsists form) :
    subsists son ∧ ¬ bornOfMother form := ⟨hypostasis _ birth,fun same => formOnly (hypostasis _ same)⟩

/-- III.35.2, arg. 1. The objection takes ordinary generation as an absolute beginning and that condition as necessary to any temporal birth. Eternal existence excludes that absolute beginning. -/
theorem birth_as_the_absolute_beginning_of_its_subject_would_be_inconsistent_with_the_eternal_existence_of_the_son
    {P : Type}
    (son : P)
    (bornTemporally existsBefore : P → Prop)
    (eternity : existsBefore son)
    (absoluteStart : ∀ p, bornTemporally p → ¬ existsBefore p) :
    ¬ bornTemporally son := fun birth => absoluteStart _ birth eternity

/-- III.35.2, ad 1. The dialogue Contra Felicianum considers the hypothesis of a preexisting vital soul to explain how it can be described as born with the body. Aquinas uses this explicitly hypothetical analogy for distinct substances and a common subject. The inference does not assert a world-soul. -/
theorem a_bodily_beginning_can_be_predicated_of_a_composite_without_dating_every_constituent_from_that_beginning
    {P T : Type}
    (body animatingPrinciple : P)
    (before now : T)
    (existsAt : P → T → Prop)
    (bornTogether : P → P → Prop)
    (priorLife : existsAt animatingPrinciple before)
    (noBody : ¬ existsAt body before)
    (present : existsAt body now)
    (commonBirth : bornTogether animatingPrinciple body) :
    (bornTogether animatingPrinciple body ∧ animatingPrinciple ≠ body) ∧ ¬ (∀ a b, bornTogether a b → (existsAt a before ↔ existsAt b before)) ∧ existsAt body now := by
  have different : animatingPrinciple ≠ body := fun eq => noBody (eq ▸ priorLife)
  exact ⟨⟨commonBirth,different⟩,fun all => noBody ((all _ _ commonBirth).mp priorLife),present⟩

/-- III.35.2, arg. 2. The objection passes from the Son’s eternal perfection to no need for birth and from no need to no birth. The latter requires that every birth be required for the subject’s own perfection. -/
theorem perfection_would_exclude_a_temporal_birth_if_such_a_birth_were_always_needed_to_supply_a_lack_in_its_subject
    {P : Type}
    (son : P)
    (perfect bornTemporally needsForSelf : P → Prop)
    (eternal : perfect son)
    (full : ∀ p, perfect p → ¬ needsForSelf p)
    (necessary : ∀ p, bornTemporally p → needsForSelf p) :
    ¬ bornTemporally son := fun birth => full _ eternal (necessary _ birth)

/-- III.35.2, ad 2. Cyril’s second letter to Nestorius gives a purpose for the temporal Nativity, the salvation of others. The assumption of what is human for that end is consistent with the Son already possessing his divine perfection. -/
theorem an_act_freely_undertaken_for_others_has_a_final_cause_without_presupposing_a_deficiency_in_the_agent
    {P : Type}
    (son : P)
    (actsForOthers humanBirth lacksPerfection : P → Prop)
    (salvation : actsForOthers son)
    (assumption : ∀ p, actsForOthers p → humanBirth p)
    (eternal : ¬ lacksPerfection son) :
    (humanBirth son ∧ ¬ lacksPerfection son) ∧ ¬ (∀ p, humanBirth p → lacksPerfection p) := ⟨⟨assumption _ salvation,eternal⟩,fun all => eternal (all _ (assumption _ salvation))⟩

/-- III.35.2, arg. 3. The objector infers a single birth from the single personal subject. The additional condition needed is that the map assigning births their subject is injective. -/
theorem one_person_entails_only_one_birth_if_every_two_births_of_that_person_are_identical
    {B P : Type}
    (eternal temporal : B)
    (subject : B → P)
    (same : subject eternal = subject temporal)
    (injective : ∀ a b, subject a = subject b → a = b) :
    eternal = temporal := injective _ _ same

/-- III.35.2, ad 3. Aquinas distinguishes the subject from the terminus again. Different termini force different births even when one subject bears both. The argument uses the analogy of the specification of change without asserting real movement in the eternal generation. -/
theorem a_single_bearer_and_distinct_termini_give_two_nativities_without_two_born_persons
    {B P N : Type}
    (eternal temporal : B)
    (bearer : B → P)
    (terminus : B → N)
    (subject : bearer eternal = bearer temporal)
    (ends : terminus eternal ≠ terminus temporal) :
    (eternal ≠ temporal ∧ bearer eternal = bearer temporal) ∧ ¬ (∀ a b, bearer a = bearer b → a = b) := by
  have distinct : eternal ≠ temporal := fun eq => ends (congrArg terminus eq)
  exact ⟨⟨distinct,subject⟩,fun all => distinct (all _ _ subject)⟩

/-- III.35.2, arg. 4. The objection models twice on going for two runs separated by an interruption. If both occurrences must belong to time, an uninterrupted eternal birth cannot be included under that use of twice. -/
theorem a_twice_reserved_for_temporal_repetitions_would_exclude_a_pair_containing_an_eternal_birth
    {B : Type}
    (eternal temporal : B)
    (inTime : B → Prop)
    (repeated : B → B → Prop)
    (uninterrupted : ¬ inTime eternal)
    (temporalTwice : ∀ a b, repeated a b → inTime a ∧ inTime b) :
    ¬ repeated eternal temporal := fun twice => uninterrupted ((temporalTwice _ _ twice).1)

/-- III.35.2, ad 4. The reply counts according to distinct nativities respectively in eternity and in time. Lombard’s two births theorem retains identity of bearer under that distinction; the counted pair itself is a counterexample to requiring two temporal births. -/
theorem distinguishing_a_temporal_measure_from_an_eternal_measure_suffices_to_count_two_births_without_two_temporal_intervals
    {B P : Type}
    (eternal temporal : B)
    (son : P)
    (subject : B → P)
    (inTime : B → Prop)
    (father : subject eternal = son)
    (mother : subject temporal = son)
    (beforeTime : ¬ inTime eternal)
    (history : inTime temporal) :
    (eternal ≠ temporal ∧ subject eternal = subject temporal) ∧ ¬ (inTime eternal ∧ inTime temporal) := ⟨Lombard.eternal_and_temporal_nativities_of_one_subject_are_two_births eternal temporal son subject inTime father mother beforeTime history,fun both => beforeTime both.1⟩

/-- III.35.2, s. c.. Damascene’s distinction between birth from the Father before the ages and the birth for our sake identifies each referent as Christ. A birth with its own temporal history cannot be the same birth as one outside that history. -/
theorem the_two_origins_named_by_damascene_admit_distinct_origins_and_a_unique_personal_referent
    {B P : Type}
    (paternal maternal : B)
    (christ : P)
    (refersTo : B → P)
    (historical : B → Prop)
    (father : refersTo paternal = christ)
    (mother : refersTo maternal = christ)
    (beyond : ¬ historical paternal)
    (history : historical maternal) :
    refersTo paternal = refersTo maternal ∧ paternal ≠ maternal := by
  have separate : paternal ≠ maternal := fun eq => beyond (eq ▸ history)
  exact Aquinas.Tertia.two_origins_can_have_one_and_the_same_personal_subject B P paternal maternal christ refersTo father mother separate

end Aquinas.TheBearerAndTerminusOfBirthAndItsTwoMeasures
