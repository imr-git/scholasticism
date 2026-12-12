import Scholasticism.Lombard.SimplicityArguments
namespace Lombard

/-- I.9.2, Oppositio Augustini. Paul’s identification of Christ as the wisdom of God supplies the interpretive bridge. -/
theorem the_fathers_ever_present_wisdom_excludes_a_time_without_the_son {Time : Type}
    (wise sonPresent : Time → Prop)
    (alwaysWise : ∀ t, wise t)
    (withoutSon : ∀ t, ¬ sonPresent t → ¬ wise t) :
    ¬ (∃ t, ¬ sonPresent t) := by
  rintro ⟨t, absence⟩
  exact withoutSon t absence (alwaysWise t)

/-- I.9.2, Invectio Ambrosii. Later acquisition would separate two times in the relevant respect. -/
theorem acquiring_fatherhood_would_violate_the_proposed_immutability {Time : Type}
    (prior later : Time)
    (fatherAt : Time → Prop)
    (abiding : ∀ t u, fatherAt t ↔ fatherAt u)
    (nowFather : fatherAt later) :
    ¬ (¬ fatherAt prior ∧ fatherAt later) := by
  intro acquisition
  exact acquisition.1 ((abiding later prior).mp nowFather)

/-- I.9.3. Lombard preserves some intelligibility while limiting full comprehension. -/
theorem knowing_that_the_son_is_begotten_need_not_comprehend_how {Person : Type}
    (believer : Person)
    (knowsBirth comprehendsMode : Person → Prop)
    (faith : knowsBirth believer)
    (mystery : ¬ comprehendsMode believer) :
    ¬ (∀ p, knowsBirth p → comprehendsMode p) := by
  intro entailment
  exact mystery (entailment believer faith)

/-- I.9.4, Quaestio de ipsis verbis Gregorii. A preference in expression is compatible with truth in both readings. -/
theorem better_expression_does_not_entail_falsity_of_the_other_formula {Formula : Type}
    (alwaysBorn beforeTime : Formula)
    (trueReading : Formula → Prop)
    (clearer : Formula → Formula → Prop)
    (trueOne : trueReading alwaysBorn)
    (trueTwo : trueReading beforeTime)
    (preference : clearer alwaysBorn beforeTime) :
    (∃ a b, trueReading a ∧ trueReading b ∧ clearer a b) ∧ ¬ (∀ a b, clearer a b → ¬ trueReading b) := by
  exact ⟨⟨alwaysBorn, beforeTime, trueOne, trueTwo, preference⟩, fun h => h alwaysBorn beforeTime preference trueTwo⟩

/-- I.9.5. Hilary rejects both directions of an interval between esse and nasci. -/
theorem coincident_being_and_birth_exclude_either_temporal_gap {Time : Type}
    (sonExists born : Time → Prop)
    (together : ∀ t, sonExists t ↔ born t) :
    ¬ (∃ t, sonExists t ∧ ¬ born t) ∧ ¬ (∃ t, born t ∧ ¬ sonExists t) := by
  constructor
  · rintro ⟨t, is, noBirth⟩
    exact noBirth ((together t).mp is)
  · rintro ⟨t, birth, absent⟩
    exact absent ((together t).mpr birth)

/-- I.9 c.4, SCTA pll1d9c4-d1e3785. Hilary distinguishes the unbegotten eternal Father and the Son coeternal with his source. -/
theorem eternity_of_a_begotten_son_excludes_identifying_eternity_with_being_unbegotten {Person : Type}
    (son : Person)
    (everlasting born unbegotten : Person → Prop)
    (coeternity : everlasting son)
    (birth : born son)
    (opposition : ∀ p, unbegotten p → ¬ born p) :
    ¬ (∀ p, everlasting p → unbegotten p) := by
  intro convertibility
  exact opposition son (convertibility son coeternity) birth

/-- I.9. The appeal to Philippians is an argument from the lesser mystery to the greater. SCTA pll1d9c3-d1e3477. -/
theorem ambroses_argument_from_the_peace_beyond_understanding_leaves_room_for_faith_in_the_generation {Believer : Type}
    (believer : Believer)
    (knowsBirth graspsPeace graspsGeneration : Believer → Prop)
    (testimony : knowsBirth believer)
    (peace : ¬ graspsPeace believer)
    (order : ∀ p, graspsGeneration p → graspsPeace p) :
    (knowsBirth believer ∧ ¬ graspsGeneration believer) ∧ ¬ (∀ p, knowsBirth p → graspsGeneration p) := by
  have limitation : ¬ graspsGeneration believer := fun h => peace (order believer h)
  have distinction := knowing_that_the_son_is_begotten_need_not_comprehend_how believer knowsBirth graspsGeneration testimony limitation
  exact ⟨⟨testimony, limitation⟩, distinction⟩

/-- I.9. Hilary VII.27–28 interprets the Son’s reception of life in himself as birth from the living Father. Birth supplies neither a newly different nature nor origin from nothing. Compare pll1d9c4-d1e3702 and pll1d9c4-d1e3751. SCTA pll1d9c4-d1e3730. -/
theorem life_received_from_the_living_father_preserves_the_nature_of_life_and_excludes_origin_from_nothing {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (livesFrom birthFrom : Person → Person → Prop)
    (fromNothing hasLifeInHimself : Person → Prop)
    (gift : livesFrom son father)
    (filial : ∀ p q, livesFrom p q → birthFrom p q)
    (perfectBirth : ∀ p q, birthFrom p q → nature p = nature q ∧ hasLifeInHimself p)
    (createdMode : ∀ p, fromNothing p → (∀ q, ¬ birthFrom p q)) :
    (birthFrom son father ∧ hasLifeInHimself son ∧ nature son = nature father) ∧ ¬ fromNothing son ∧ ¬ (∀ p q, livesFrom p q → nature p ≠ nature q) := by
  have birth := filial son father gift
  have perfection := perfectBirth son father birth
  exact ⟨⟨birth, perfection.2, perfection.1⟩, fun created => createdMode son created father birth, fun novel => novel son father gift perfection.1⟩

/-- I.9. The Father gives the Son the fullness of divine being by birth. Being the image of the unbegotten brings natural equality without conferring the Father’s personal lack of origin. SCTA pll1d9c4-d1e3763. -/
theorem the_sons_being_the_image_of_the_unbegotten_does_not_make_the_son_unbegotten_or_inferior_in_nature {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (birthFrom imageOf lesserByNature : Person → Person → Prop)
    (unbegotten : Person → Prop)
    (birth : birthFrom son father)
    (unbegottenFather : unbegotten father)
    (gift : ∀ x y, birthFrom x y → imageOf x y ∧ nature x = nature y)
    (withoutOrigin : ∀ x, unbegotten x → (∀ y, ¬ birthFrom x y))
    (inferiority : ∀ x y, lesserByNature x y → nature x ≠ nature y) :
    (imageOf son father ∧ nature son = nature father ∧ ¬ lesserByNature son father) ∧ (unbegotten father ∧ ¬ unbegotten son) ∧ ¬ (∀ x y, imageOf x y → unbegotten y → unbegotten x) := by
  have full := gift son father birth
  have born : ¬ unbegotten son := fun source => withoutOrigin son source father birth
  exact ⟨⟨full.1, full.2, fun lesser => inferiority son father lesser full.2⟩, ⟨unbegottenFather, born⟩, fun all => born (all son father full.1 unbegottenFather)⟩

/-- I.9. The common nature in the cited Fulgentius text is compatible with three identifiable personal subjects. Generation and procession supply distinct origin tests. SCTA pll1d9c1-d1e3480. -/
theorem the_three_personal_names_in_fulgentiuss_profession_designate_distinct_persons_of_the_one_nature {Person Nature : Type}
    (father son spirit : Person)
    (begets proceedsFrom : Person → Person → Prop)
    (nature : Person → Nature)
    (generation : begets father son)
    (irreflexive : ∀ p, ¬ begets p p)
    (naturalBirth : ∀ p q, begets p q → nature p = nature q)
    (procession : proceedsFrom spirit father)
    (noSelfOrigin : ∀ p, ¬ proceedsFrom p p)
    (notBegotten : ¬ begets father spirit)
    (naturalUnity : nature spirit = nature father) :
    (father ≠ son ∧ father ≠ spirit ∧ son ≠ spirit) ∧ (nature father = nature son ∧ nature son = nature spirit) ∧ ¬ (∀ x y, nature x = nature y → x = y) := by
  have births := begotten_is_another_person_of_the_same_nature father son begets nature generation irreflexive naturalBirth
  have fs := naturalBirth father son generation
  have fromFather : father ≠ spirit := fun eq => noSelfOrigin father (eq ▸ procession)
  have other : son ≠ spirit := fun eq => notBegotten (eq ▸ generation)
  exact ⟨⟨births.1,fromFather,other⟩,⟨fs,fs.symm.trans naturalUnity.symm⟩,fun sole => births.1 (sole father son fs)⟩

/-- I.9. Fulgentius supplies two counterfactual tests before his profession. Exhausting the personal subjects with a singleton removes the confession of three, while diversifying the natures removes the confession of one God. SCTA pll1d9c1-d1e3480. -/
theorem opposite_failures_follow_from_reducing_the_trinity_to_one_person_or_dividing_the_one_god_into_natures {Theory : Type}
    (singlePerson manyNatures catholic : Theory)
    (confessesThree confessesOne collapsesPersons dividesNature : Theory → Prop)
    (singleton : collapsesPersons singlePerson)
    (pluralNature : dividesNature manyNatures)
    (personal : ∀ x, collapsesPersons x → ¬ confessesThree x)
    (natural : ∀ x, dividesNature x → ¬ confessesOne x)
    (faith : confessesThree catholic ∧ confessesOne catholic) :
    (¬ confessesThree singlePerson ∧ ¬ confessesOne manyNatures) ∧ (catholic ≠ singlePerson ∧ catholic ≠ manyNatures) := by
  have noThree := personal singlePerson singleton
  have noOne := natural manyNatures pluralNature
  exact ⟨⟨noThree,noOne⟩,⟨fun eq => noThree (eq ▸ faith.1),fun eq => noOne (eq ▸ faith.2)⟩⟩

/-- I.9. In the reported reading of Isaiah 43:10 the Father excludes a later God and the Son excludes an earlier God. Either speaker excludes the proposed temporal separation when Father and Son are both divine. SCTA pll1d9c2-d1e3559. -/
theorem the_two_speakers_considered_by_ambrose_each_exclude_a_temporally_prior_father_of_a_later_divine_son {Person : Type}
    (father son speaker : Person)
    (divine : Person → Prop)
    (earlier : Person → Person → Prop)
    (possible : speaker = father ∨ speaker = son)
    (deity : divine father ∧ divine son)
    (firstVoice : speaker = father → (∀ p, divine p → ¬ earlier father p))
    (secondVoice : speaker = son → (∀ p, divine p → ¬ earlier p son)) :
    ¬ earlier father son := by
  rcases possible with fatherSpeaks | sonSpeaks
  · exact firstVoice fatherSpeaks son deity.2
  · exact secondVoice sonSpeaks father deity.1

/-- I.9. Augustine distinguishes the coeternity result obtained against the first Arians from the subsequent question whether the Father derives being wise from a wisdom he begets. SCTA pll1d9c2-d1e3529. -/
theorem an_ever_present_son_need_not_be_the_source_from_which_the_father_acquires_the_power_to_be_wise {Time : Type}
    (wise sonPresent suppliesFatherWisdom : Time → Prop)
    (occasion : Time)
    (alwaysWise : ∀ t, wise t)
    (withoutSon : ∀ t, ¬ sonPresent t → ¬ wise t)
    (intrinsic : ¬ suppliesFatherWisdom occasion) :
    (¬ (∃ t, ¬ sonPresent t) ∧ wise occasion) ∧ ¬ ((¬ (∃ t, ¬ sonPresent t)) → suppliesFatherWisdom occasion) := by
  have coeternal := the_fathers_ever_present_wisdom_excludes_a_time_without_the_son wise sonPresent alwaysWise withoutSon
  exact ⟨⟨coeternal,alwaysWise occasion⟩,fun more => intrinsic (more coeternal)⟩

/-- I.9. In Augustine’s next question a plurality of names for the begotten does not multiply coeternal sons. Power and Wisdom in the Pauline text are predicated of the same Christ. SCTA pll1d9c2-d1e3529. -/
theorem augustines_single_son_can_be_both_divine_power_and_divine_wisdom_without_a_second_everlasting_offspring {Name Person : Type}
    (power wisdom : Name)
    (christ : Person)
    (refersTo : Name → Person)
    (denotesSon : Name → Prop)
    (titles : power ≠ wisdom)
    (first : refersTo power = christ)
    (second : refersTo wisdom = christ)
    (paul : denotesSon power ∧ denotesSon wisdom) :
    (∃ x y, x ≠ y ∧ denotesSon x ∧ denotesSon y ∧ refersTo x = refersTo y) ∧ ¬ (∀ x y, denotesSon x → denotesSon y → refersTo x = refersTo y → x = y) := by
  have single := first.trans second.symm
  exact ⟨⟨power,wisdom,titles,paul.1,paul.2,single⟩,fun count => titles (count power wisdom paul.1 paul.2 single)⟩

/-- I.9. Augustine accepts that radiance is generated from fire while denying an interval during the fire’s existence without radiance. The transfer to an eternal fire is expressly conditional. SCTA pll1d9c2-d1e3480. -/
theorem augustines_fire_and_its_radiance_distinguish_origin_from_a_period_without_the_derived_thing {Time Being : Type}
    (fire brightness : Being)
    (sourceOf : Being → Being → Prop)
    (present : Being → Time → Prop)
    (origine : sourceOf fire brightness)
    (coeval : ∀ t, present fire t ↔ present brightness t) :
    (sourceOf fire brightness ∧ ¬ (∃ t, present fire t ∧ ¬ present brightness t)) ∧ ¬ (∀ x y, sourceOf x y → ∃ t, present x t ∧ ¬ present y t) ∧ ((∀ t, present fire t) → (∀ t, present brightness t)) := by
  have noGap : ¬ (∃ t, present fire t ∧ ¬ present brightness t) := fun ⟨t,light,absent⟩ => absent ((coeval t).1 light)
  exact ⟨⟨origine,noGap⟩,fun all => noGap (all fire brightness origine),fun eternal t => (coeval t).1 (eternal t)⟩

/-- I.9. The unabridged Ambrose challenges a temporal priority by putting the supposed preceding time among the Son’s own works. Lombard retains the connected argument from immutability. SCTA pll1d9c2-d1e3596. -/
theorem ambroses_opponent_cannot_both_put_a_time_before_the_son_and_take_the_son_as_maker_of_that_time {Time Agent : Type}
    (son : Agent)
    (isTime : Time → Prop)
    (makes : Agent → Time → Prop)
    (presentBy : Agent → Time → Prop)
    (allTimes : ∀ t, isTime t → makes son t)
    (makerPriority : ∀ p t, makes p t → presentBy p t) :
    (∀ t, isTime t → presentBy son t) ∧ ¬ (∃ t, isTime t ∧ ¬ presentBy son t) := by
  have beforeEvery : ∀ t, isTime t → presentBy son t := fun t temporal => makerPriority son t (allTimes t temporal)
  exact ⟨beforeEvery,fun ⟨t,temporal,absent⟩ => absent (beforeEvery t temporal)⟩

/-- I.9 c.2, Ambrose De fide I.8.55. Quaracchi p. 67, Vetera Novis and Magister give both relative-name arguments. SCTA retains their two conclusions but runs together the grounds. -/
theorem the_father_and_son_designations_each_require_the_other_named_person_at_the_same_time {Time Person : Type}
    (witness : Time)
    (father son : Person)
    (isFather isSon : Time → Prop)
    (begets : Time → Person → Person → Prop)
    (fatherMeans : ∀ t, isFather t ↔ ∃ p, begets t father p)
    (sonMeans : ∀ t, isSon t ↔ ∃ p, begets t p son)
    (onlySon : ∀ t p, begets t father p → p = son)
    (onlyFather : ∀ t p, begets t p son → p = father)
    (notSelf : ∀ t p, ¬ begets t p p)
    (alwaysFather : ∀ t, isFather t) :
    (∀ t, isFather t ↔ isSon t) ∧ (∀ t, begets t father son) ∧ father ≠ son := by
  have relation := eternal_father_requires_a_coeternal_son son isFather (fun t p => begets t father p) alwaysFather (fun t name => (fatherMeans t).1 name) onlySon
  constructor
  · intro t
    constructor
    · intro paternal
      obtain ⟨p,h⟩ := (fatherMeans t).1 paternal
      have named := onlySon t p h
      exact (sonMeans t).2 ⟨father,named ▸ h⟩
    · intro filial
      obtain ⟨p,h⟩ := (sonMeans t).1 filial
      have named := onlyFather t p h
      exact (fatherMeans t).2 ⟨son,named ▸ h⟩
  · exact ⟨relation,fun same => notSelf witness son (same ▸ relation witness)⟩

/-- I.9. The interpretation of the question who can tell is consistent with some knowledge and statement but does not warrant complete explanation by any mortal. SCTA pll1d9c3-d1e3528. -/
theorem jeromes_difficult_question_in_isaiah_admits_partial_statement_without_entailing_a_complete_account_of_generation {Person Claim : Type}
    (reader : Person)
    (fact mode : Claim)
    (knows canTell : Person → Claim → Prop)
    (someFact : knows reader fact ∧ canTell reader fact)
    (limit : ¬ knows reader mode)
    (expression : ∀ p c, canTell p c → knows p c) :
    (∃ c, canTell reader c) ∧ ¬ (∀ c, canTell reader c) ∧ ¬ (∀ p, knows p fact → knows p mode) := by
  have partialResult := knowing_that_the_son_is_begotten_need_not_comprehend_how reader (fun p => knows p fact) (fun p => knows p mode) someFact.1 limit
  exact ⟨⟨fact,someFact.2⟩,fun h => limit (expression reader mode (h mode)),partialResult⟩

/-- I.9. Gregory retains perfection in the accommodated scriptural sense while excluding a made completion from one who was never made. SCTA pll1d9c4-d1e3480. -/
theorem gregorys_qualification_on_perfect_excludes_a_completion_by_making_while_retaining_the_scriptural_predicate {Being : Type}
    (son : Being)
    (complete calledPerfect produced finishedByMaking : Being → Prop)
    (positive : complete son ∧ calledPerfect son)
    (unmade : ¬ produced son)
    (meaning : ∀ x, finishedByMaking x → produced x) :
    (complete son ∧ calledPerfect son ∧ ¬ finishedByMaking son) ∧ ¬ (∀ x, calledPerfect x → finishedByMaking x) := by
  have excludes := fun h => unmade (meaning son h)
  exact ⟨⟨positive.1,positive.2,excludes⟩,fun h => excludes (h son positive.2)⟩

/-- I.9. Augustine’s interpretation of today permits the day of human birth but gives eternal present a higher sense. Lombard separately assigns the two words different corrective functions. SCTA pll1d9c4-d1e3520. -/
theorem the_two_words_in_the_psalms_birth_oracle_exclude_a_new_beginning_and_a_generation_left_in_the_past {Time : Type}
    (earlier now later : Time)
    (born : Time → Prop)
    (abiding : ∀ t, born t) :
    (born earlier ∧ born now ∧ born later) ∧ ¬ (born now ∧ ¬ born earlier) ∧ ¬ (born earlier ∧ ¬ born now) := by
  have actual := (eternal_existence_excludes_an_earlier_or_later_absence earlier now later born abiding).1
  exact ⟨actual,fun novelty => novelty.2 actual.1,fun pastOnly => pastOnly.2 actual.2.1⟩

/-- I.9. The relative origin affirmed by the Son title can survive more than one construal of the psalm’s adverb. The Greek homily and the two Lombard works give distinct evidence. SCTA pll1d9c4-d1e3563. -/
theorem the_fleshly_and_eternal_readings_of_today_do_not_cancel_the_personal_origin_affirmed_by_my_son {Reading : Type}
    (eternal human : Reading)
    (fromFather todayOfFlesh : Reading → Prop)
    (first : fromFather eternal ∧ ¬ todayOfFlesh eternal)
    (second : fromFather human ∧ todayOfFlesh human) :
    (∀ r, (r = eternal ∨ r = human) → fromFather r) ∧ ¬ (∀ r, fromFather r → ¬ todayOfFlesh r) ∧ eternal ≠ human := by
  refine ⟨?_,fun h => h human second.1 second.2,fun eq => first.2 (eq ▸ second.2)⟩
  intro reading alternatives
  rcases alternatives with rfl | rfl
  · exact first.1
  · exact second.1

/-- I.9. The light and radiance comparison underwrites continuous derivation. Attaching distinct daily origins to it would require an additional premise. SCTA pll1d9c4-d1e3578. -/
theorem the_return_of_radiance_whenever_light_shines_gives_a_continuing_present_without_repeated_numerically_distinct_origins {Time Being Origin : Type}
    (light ray : Being)
    (root : Origin)
    (sourceOf : Being → Being → Prop)
    (present : Being → Time → Prop)
    (originAt : Time → Origin)
    (derived : sourceOf light ray)
    (coeval : ∀ t, present light t ↔ present ray t)
    (lightAlways : ∀ t, present light t)
    (oneOrigin : ∀ t, present ray t → originAt t = root) :
    (∀ t, present ray t) ∧ (∀ s t, originAt s = originAt t) ∧ ¬ (∃ t, present light t ∧ ¬ present ray t) := by
  have comparison := augustines_fire_and_its_radiance_distinguish_origin_from_a_period_without_the_derived_thing light ray sourceOf present derived coeval
  have shines := fun t => (coeval t).mp (lightAlways t)
  exact ⟨shines,fun s t => (oneOrigin s (shines s)).trans (oneOrigin t (shines t)).symm,comparison.1.2⟩

/-- I.9. Augustine’s rejected present is an ongoing process that always postpones being born. Lombard can accept an abiding present of one already and always born. SCTA pll1d9c4-d1e3636. -/
theorem affirming_eternal_sonship_excludes_the_ever_unfinished_process_but_allows_the_present_of_an_abiding_birth {Time : Type}
    (now : Time)
    (isSon born progressing abiding : Time → Prop)
    (eternal : ∀ t, isSon t)
    (sonship : ∀ t, isSon t → born t)
    (unfinished : ∀ t, progressing t → ¬ born t)
    (lasting : ∀ t, born t → abiding t) :
    (∀ t, born t ∧ abiding t ∧ ¬ progressing t) ∧ ¬ (∀ t, progressing t) ∧ ¬ (∀ t, abiding t → progressing t) := by
  have finished := (eternal_generation_excludes_an_unfinished_birth isSon born eternal sonship).1
  have noProcess := fun t h => unfinished t h (finished t)
  exact ⟨fun t => ⟨finished t,lasting t (finished t),noProcess t⟩,fun h => noProcess now (h now),fun h => noProcess now (h now (lasting now (finished now)))⟩

/-- I.9. Origen applies the comparison to many acts of an adopted person. The Master explicitly refuses to multiply natural births according to the days. SCTA pll1d9c4-d1e3672. -/
theorem a_believers_many_acts_of_adoption_do_not_require_as_many_distinct_generations_of_the_natural_son {Time Origin Deed : Type}
    (first second : Time)
    (generation : Time → Origin)
    (act : Time → Deed)
    (abides : ∀ s t, generation s = generation t)
    (many : act first ≠ act second) :
    (∃ s t, act s ≠ act t ∧ generation s = generation t) ∧ ¬ (∀ s t, act s ≠ act t → generation s ≠ generation t) := by
  exact ⟨⟨first,second,many,abides first second⟩,fun h => h first second many (abides first second)⟩

/-- I.9. The two correlates of one origin must be present together. The missing conditional in SCTA can be recovered from Magister and Hilary. SCTA pll1d9c4-d1e3785. -/
theorem a_lack_in_the_time_of_the_sons_birth_would_be_the_same_lack_in_the_fathers_generation {Time : Type}
    (generates born : Time → Prop)
    (correlation : ∀ t, generates t ↔ born t)
    (ever : ∀ t, generates t) :
    (∀ t, ¬ born t → ¬ generates t) ∧ (∀ t, born t) ∧ ¬ (∃ t, generates t ∧ ¬ born t) ∧ ¬ (∃ t, born t ∧ ¬ generates t) := by
  have aligned := coincident_being_and_birth_exclude_either_temporal_gap generates born correlation
  exact ⟨fun t hn hg => hn ((correlation t).mp hg),fun t => (correlation t).mp (ever t),aligned.1,aligned.2⟩

/-- I.9. The inference from a human child’s beginning relies on a source that was not always a father. The perpetual paternal relation supplies a counterexample to its universalization. SCTA pll1d9c5-d1e3477. -/
theorem the_human_birth_counterexample_depends_on_an_intermittent_paternity_that_fails_in_the_divine_case {Time : Type}
    (early later : Time)
    (earthlyFather earthlyChild godFather divineChild : Time → Prop)
    (finite : ¬ earthlyFather early ∧ earthlyFather later)
    (human : ∀ t, earthlyFather t ↔ earthlyChild t)
    (ever : ∀ t, godFather t)
    (heaven : ∀ t, godFather t ↔ divineChild t) :
    (¬ earthlyChild early ∧ earthlyChild later) ∧ (∀ t, divineChild t) ∧ ¬ (∀ child : Time → Prop, child later → ∃ t, ¬ child t) := by
  have continuous := fun t => (heaven t).mp (ever t)
  refine ⟨⟨fun h => finite.1 ((human early).mpr h),(human later).mp finite.2⟩,continuous,?_⟩
  intro rule
  obtain ⟨t,missing⟩ := rule divineChild (continuous later)
  exact missing (continuous t)

/-- I.9. Hilary distinguishes coming to be as Son from a later mutation of an already subsisting subject. SCTA pll1d9c5-d1e3477. -/
theorem if_one_already_existing_underwent_a_later_birth_the_result_would_be_a_change_in_the_existing_subject {Time : Type}
    (first second : Time)
    (existsAsSon born : Time → Prop)
    (acquires : Time → Time → Prop)
    (together : ∀ t, existsAsSon t ↔ born t)
    (change : ∀ s t, acquires s t → ¬ born s ∧ born t)
    (already : existsAsSon first) :
    ¬ acquires first second ∧ ¬ (∃ t, existsAsSon t ∧ ¬ born t) ∧ ¬ (∃ t, born t ∧ ¬ existsAsSon t) := by
  have aligned := coincident_being_and_birth_exclude_either_temporal_gap existsAsSon born together
  exact ⟨fun h => (change first second h).1 ((together first).mp already),aligned.1,aligned.2⟩

/-- I.9. Hilary distinguishes birth from power from a physical derivation or the mutation of what is born. SCTA pll1d9c4-d1e3751. -/
theorem one_can_be_begotten_from_the_living_father_without_the_transfer_of_a_part_or_the_conversion_of_the_son {Person : Type}
    (father son : Person)
    (living altered : Person → Prop)
    (birth apportions : Person → Person → Prop)
    (origin : birth father son ∧ living father)
    (life : ∀ x y, birth x y → living x → living y)
    (power : ∀ x y, birth x y → ¬ apportions x y ∧ ¬ altered y) :
    (birth father son ∧ living son) ∧ ¬ apportions father son ∧ ¬ (∀ x y, birth x y → altered y) := by
  have limits := power father son origin.1
  exact ⟨⟨origin.1,life father son origin.1 origin.2⟩,limits.1,fun h => limits.2 (h father son origin.1)⟩

end Lombard
