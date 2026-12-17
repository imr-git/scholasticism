import Scholasticism.Lombard.DivineCharityArguments
namespace Lombard

/-- I.11.1, Responsio. The absence of solo leaves a distinct source logically open. -/
theorem affirming_one_source_does_not_encode_its_exclusivity {Person : Type}
    (father son : Person)
    (source : Person → Prop)
    (ofFather : source father)
    (ofSon : source son)
    (distinct : son ≠ father) :
    source father ∧ ¬ (∀ p, source p → p = father) := by
  exact ⟨ofFather, fun h => distinct (h son ofSon)⟩

/-- I.11.1, Responsio. Lombard reads aliud in this prohibition as contrary. -/
theorem addition_alone_is_insufficient_on_the_contrary_teaching_rule {Formula : Type}
    (addition : Formula)
    (further contrary censuredByRule : Formula → Prop)
    (added : further addition)
    (compatible : ¬ contrary addition)
    (meaning : ∀ f, censuredByRule f → contrary f) :
    ∃ f, further f ∧ ¬ censuredByRule f := by
  exact ⟨addition, added, fun h => compatible (meaning addition h)⟩

/-- I.12.2. The Son receives the power in eternal generation; its possession lacks a preceding absence. -/
theorem reception_of_spirative_power_does_not_require_a_temporal_acquisition {Time : Type}
    (sonHasPower : Time → Prop)
    (fromFather : Prop)
    (derivation : fromFather)
    (always : ∀ t, sonHasPower t) :
    fromFather ∧ ¬ (∃ t, ¬ sonHasPower t) := by
  refine ⟨derivation, ?_⟩
  rintro ⟨t, missing⟩
  exact missing (always t)

/-- I.13.1. A reductio of the particular inference from a twofold origin to birth. -/
theorem calling_the_spirit_a_son_of_both_would_require_the_excluded_parental_pair
    (bornOfBoth sonOfBoth paternalMaternalPair : Prop)
    (sonship : bornOfBoth → sonOfBoth)
    (parents : sonOfBoth → paternalMaternalPair)
    (exclusion : ¬ paternalMaternalPair) :
    ¬ bornOfBoth := by
  exact fun h => exclusion (parents (sonship h))

/-- I.13.2–3. Augustinian asymmetric inclusion, illustrated by the Spirit. -/
theorem divine_birth_is_a_proper_subclass_of_broad_procession {Person : Type}
    (spirit : Person)
    (born proceeds : Person → Prop)
    (generation : ∀ p, born p → proceeds p)
    (origin : proceeds spirit)
    (distinctMode : ¬ born spirit) :
    (∀ p, born p → proceeds p) ∧ ¬ (∀ p, proceeds p → born p) := by
  exact ⟨generation, fun h => distinctMode (h spirit origin)⟩

/-- I.13.4, Ex verbis Hieronymi. The Spirit originates, is unbegotten, and is uncreated. -/
theorem the_narrow_underived_reading_would_leave_the_spirit_out_of_jeromes_division {Person : Type}
    (spirit : Person)
    (underived born made : Person → Prop)
    (fromAnother : ¬ underived spirit)
    (notSon : ¬ born spirit)
    (uncreated : ¬ made spirit) :
    ¬ (∀ p, underived p ∨ born p ∨ made p) := by
  intro exhaustive
  rcases exhaustive spirit with h | h | h
  · exact fromAnother h
  · exact notSon h
  · exact uncreated h

/-- I.14.1, Et ut ostenderet. Christ’s post-resurrection and Pentecost gifts have one personal referent. -/
theorem two_givings_of_the_spirit_need_not_be_two_personal_gifts {Occasion Gift : Type}
    (earth heaven : Occasion)
    (spirit : Gift)
    (givenAt : Occasion → Gift)
    (distinct : earth ≠ heaven)
    (first : givenAt earth = spirit)
    (second : givenAt heaven = spirit) :
    ∃ a b, a ≠ b ∧ givenAt a = givenAt b := by
  exact ⟨earth, heaven, distinct, first.trans second.symm⟩

/-- I.14.2. The Spirit named in baptism is the person given, and he is divine. -/
theorem the_personal_gift_excludes_a_created_effects_only_account {Gift : Type}
    (spirit : Gift)
    (given createdEffect : Gift → Prop)
    (gift : given spirit)
    (divine : ¬ createdEffect spirit) :
    ¬ (∀ g, given g → createdEffect g) := by
  intro onlyEffects
  exact divine (onlyEffects spirit gift)

/-- I.11 c.2, SCTA pll1d11c2-d1e3555. Didymus reads hearing of the Spirit of Truth without a prior ignorance of the truth uttered by the Son. -/
theorem hearing_from_the_son_does_not_require_a_passage_from_ignorance_to_knowledge {Truth : Type}
    (spoken : Truth)
    (utteredBySon knownToSpirit learnsAsPreviouslyUnknown : Truth → Prop)
    (utterance : utteredBySon spoken)
    (unityOfTruth : ∀ t, utteredBySon t → knownToSpirit t)
    (newKnowledge : ∀ t, learnsAsPreviouslyUnknown t → ¬ knownToSpirit t) :
    ¬ learnsAsPreviouslyUnknown spoken := by
  intro change
  exact newKnowledge spoken change (unityOfTruth spoken utterance)

/-- I.14 c.1, SCTA pll1d14c1-d1e3498 and pll1d14c1-d1e3514. Bede’s temporal mission designates the giving of grace. -/
theorem the_temporal_giving_of_grace_does_not_make_the_spirits_eternal_origin_a_temporal_event {Event : Type}
    (sending origin : Event)
    (gift temporal : Event → Prop)
    (reception : gift sending)
    (giving : ∀ e, gift e → temporal e)
    (eternal : ¬ temporal origin) :
    sending ≠ origin := by
  intro identified
  have actual := giving sending reception
  exact eternal (identified ▸ actual)

/-- I.14 c.2, SCTA pll1d14c2-d1e3513, pll1d14c2-d1e3553. Ambrose joins the common gift to separated apostles with the immutability of the Spirit. -/
theorem the_same_immutable_gift_received_by_several_is_outside_the_class_of_created_gifts {Gift Recipient : Type}
    (spirit : Gift)
    (first second : Recipient)
    (giftTo : Recipient → Gift)
    (given created mutable : Gift → Prop)
    (separated : first ≠ second)
    (one : giftTo first = spirit)
    (other : giftTo second = spirit)
    (reception : given spirit)
    (creatures : ∀ g, created g → mutable g)
    (unchanged : ¬ mutable spirit) :
    (∃ x y, x ≠ y ∧ giftTo x = giftTo y ∧ ¬ created (giftTo x)) ∧ ¬ (∀ g, given g → created g) := by
  have uncreated : ¬ created spirit := fun h => unchanged (creatures spirit h)
  refine ⟨⟨first, second, separated, one.trans other.symm, ?_⟩, ?_⟩
  · simpa only [one] using uncreated
  · exact the_personal_gift_excludes_a_created_effects_only_account spirit given created reception uncreated

/-- I.11 c.1. Augustine puts Paul’s planned completion of what was lacking beside the condemnation of a different gospel. SCTA pll1d11c1-d1e3624. -/
theorem pauls_intended_supplement_to_faith_rejects_a_prohibition_of_every_addition {Teaching : Type}
    (visit : Teaching)
    (supplements adds condemned : Teaching → Prop)
    (thessalonians : supplements visit)
    (completion : ∀ t, supplements t → adds t)
    (legitimate : ¬ condemned visit) :
    adds visit ∧ ¬ (∀ t, adds t → condemned t) := by
  have more := completion visit thessalonians
  exact ⟨more, fun prohibition => legitimate (prohibition visit more)⟩

/-- I.12. Augustine uses the saying about the Son’s doctrine as the parallel for the phrase from the Father. SCTA pll1d12c2-d1e3624. -/
theorem attributing_christ_s_teaching_to_his_source_rules_out_a_general_exclusive_reading_of_such_attributions {Thing : Type}
    (teaching procession : Thing)
    (ascribedToFather belongsToSon : Thing → Prop)
    (attribution : ascribedToFather teaching)
    (ownTeaching : belongsToSon teaching)
    (sourceText : ascribedToFather procession) :
    ascribedToFather procession ∧ ¬ (∀ x, ascribedToFather x → ¬ belongsToSon x) := by
  exact ⟨sourceText, fun exclusive => exclusive teaching attribution ownTeaching⟩

/-- I.12. Augustine applies the general rule about what the Son has and the analogy of coeternal life. SCTA pll1d12c2-d1e3624. -/
theorem the_sons_possession_of_spirative_power_and_the_source_of_all_he_has_explain_the_fathers_principality {Gift Time : Type}
    (life spiration : Gift)
    (has fromFather : Gift → Prop)
    (hasPowerAt : Time → Prop)
    (living : has life)
    (power : has spiration)
    (allFrom : ∀ g, has g → fromFather g)
    (coeternal : ∀ t, hasPowerAt t) :
    fromFather life ∧ fromFather spiration ∧ ¬ (∃ t, ¬ hasPowerAt t) := by
  have descent := allFrom spiration power
  have eternal := reception_of_spirative_power_does_not_require_a_temporal_acquisition hasPowerAt (fromFather spiration) descent coeternal
  exact ⟨allFrom life living, eternal⟩

/-- I.13. Augustine adduces the breathing and the words Receive the Holy Spirit as visible sign and their interpretation. SCTA pll1d13c3-d1e3480. -/
theorem the_sons_breathing_as_a_sign_of_procession_adds_a_premise_to_the_wording_about_the_father {Person Sign : Type}
    (father son : Person)
    (breath : Sign)
    (fromSource : Person → Prop)
    (makes signifies : Person → Sign → Prop)
    (ofFather : fromSource father)
    (visible : makes son breath)
    (interpretive : signifies son breath)
    (meaning : ∀ p s, makes p s → signifies p s → fromSource p)
    (distinct : son ≠ father) :
    (fromSource father ∧ fromSource son) ∧ ¬ (∀ p, fromSource p → p = father) := by
  have ofSon := meaning son breath visible interpretive
  have scope := affirming_one_source_does_not_encode_its_exclusivity father son fromSource ofFather ofSon distinct
  exact ⟨⟨scope.1, ofSon⟩, scope.2⟩

/-- I.11. Lombard takes the same Pauline titles already cited in I.2 as indicating origin from both. SCTA pll1d11c1-d1e3489 and pll1d11c1-d1e3514. SCTA pll1d11c1-d1e3565. -/
theorem the_pauline_titles_yield_lombards_procession_conclusion_under_the_origin_reading {Person : Type}
    (father son spirit raiser : Person)
    (begets spiritOf raises proceedsFrom : Person → Person → Prop)
    (generation : begets father son)
    (personalOrigin : ∀ p, ¬ begets p p)
    (galatians : spiritOf spirit son)
    (romans : raises raiser son ∧ spiritOf spirit raiser)
    (identification : raiser = father)
    (originReading : ∀ p q, spiritOf p q → proceedsFrom p q) :
    (proceedsFrom spirit father ∧ proceedsFrom spirit son) ∧ (∃ x y, x ≠ y ∧ proceedsFrom spirit x ∧ proceedsFrom spirit y) := by
  have titles := the_two_pauline_titles_name_one_spirit_in_relation_to_distinct_persons father son spirit raiser begets spiritOf raises generation personalOrigin galatians romans identification
  have both := spirit_of_two_distinct_persons father son spirit spiritOf proceedsFrom titles.2.1.1 titles.2.1.2 originReading titles.2.2.1
  exact ⟨⟨originReading spirit father titles.2.1.1, originReading spirit son titles.2.1.2⟩, both⟩

/-- I.11. The reported restriction to the Father separates possession of the titles from an unrestricted reading of a title as procession. SCTA pll1d11c1-d1e3568. -/
theorem the_pauline_titles_can_hold_in_a_model_restricting_procession_to_the_father {Person : Type}
    (father son spirit : Person)
    (spiritOf : Person → Person → Prop)
    (fatherTitle : spiritOf spirit father)
    (sonTitle : spiritOf spirit son)
    (distinct : father ≠ son) :
    ∃ source : Person → Prop, source father ∧ ¬ source son ∧ spiritOf spirit father ∧ spiritOf spirit son ∧ ¬ (∀ p, spiritOf spirit p → source p) := by
  refine ⟨fun p => p = father, rfl, Ne.symm distinct, fatherTitle, sonTitle, ?_⟩
  intro transfer
  exact distinct (transfer son sonTitle).symm

/-- I.13. The extended anonymous division fits Father and Spirit under the same two negations, then distinguishes the Father from no one and the Spirit proceeding. It confirms the broad reading required by the earlier reductio. SCTA pll1d13c4-d1e3568. -/
theorem the_father_and_spirit_share_neither_born_nor_made_while_the_relation_of_origin_distinguishes_them {Person : Type}
    (father spirit : Person)
    (born made : Person → Prop)
    (fromPerson : Person → Person → Prop)
    (paternal : ¬ born father ∧ ¬ made father)
    (spiritual : ¬ born spirit ∧ ¬ made spirit)
    (source : ∀ p, ¬ fromPerson father p)
    (procession : fromPerson spirit father) :
    ((¬ born father ∧ ¬ made father) ∧ (¬ born spirit ∧ ¬ made spirit)) ∧ father ≠ spirit ∧ ¬ (∀ x, (∀ p, ¬ fromPerson x p) ∨ born x ∨ made x) := by
  have derived : ¬ (∀ p, ¬ fromPerson spirit p) := fun h => h father procession
  have gap := the_narrow_underived_reading_would_leave_the_spirit_out_of_jeromes_division spirit (fun x => ∀ p, ¬ fromPerson x p) born made derived spiritual.1 spiritual.2
  have distinct : father ≠ spirit := fun same => source father (same ▸ procession)
  exact ⟨⟨paternal, spiritual⟩, distinct, gap⟩

/-- I.13. The extended classification permits a creature to be both born and made. It separates a human who is also reborn from the animal without rebirth, and the divine Son from both as born but unmade. SCTA pll1d13c4-d1e3568. -/
theorem the_reborn_human_case_shows_that_begotten_and_made_in_the_extended_division_are_not_disjoint {Being : Type}
    (son human animal : Being)
    (born made reborn : Being → Prop)
    (divine : born son ∧ ¬ made son)
    (humanCase : made human ∧ born human ∧ reborn human)
    (animalCase : made animal ∧ born animal ∧ ¬ reborn animal) :
    (son ≠ human ∧ human ≠ animal) ∧ (∃ x, made x ∧ born x ∧ reborn x) ∧ ¬ (∀ x, born x → ¬ made x) ∧ ¬ (∀ x, made x → born x → reborn x) := by
  have first : son ≠ human := fun same => divine.2 (same ▸ humanCase.1)
  have second : human ≠ animal := fun same => animalCase.2.2 (same ▸ humanCase.2.2)
  exact ⟨⟨first, second⟩, ⟨human, humanCase⟩, fun disjoint => disjoint human humanCase.2.1 humanCase.1, fun universal => animalCase.2.2 (universal animal animalCase.1 animalCase.2.1)⟩

/-- I.13. Augustine compares the grammatical negation of a relative term with the reserved personal title in different works. A difference of generative relation can hold with a common essence, and generation is not the only manner of origin. SCTA pll1d13c4-d1e3552. -/
theorem denying_generation_of_the_spirit_need_not_deny_his_origin_or_distinguish_his_essence_from_the_sons {Person Nature : Type}
    (father son spirit : Person)
    (essence : Person → Nature)
    (begotten : Person → Prop)
    (fromPerson : Person → Person → Prop)
    (onlySon : ∀ p, begotten p → p = son)
    (distinct : spirit ≠ son)
    (procession : fromPerson spirit father)
    (generation : begotten son)
    (commonNature : essence son = essence spirit) :
    (begotten son ∧ ¬ begotten spirit ∧ fromPerson spirit father) ∧ ¬ (∀ x y, begotten x → ¬ begotten y → essence x ≠ essence y) ∧ ¬ (∀ p, ¬ fromPerson spirit p) := by
  have twoReadings := unbegotten_has_two_readings father son spirit begotten fromPerson onlySon distinct procession
  exact ⟨⟨generation, twoReadings.1, procession⟩, fun transfer => transfer son spirit generation twoReadings.1 commonNature, twoReadings.2⟩

/-- I.13. The ascription to Augustine of the dialogue Ad Orosium is rejected by the Quaracchi editors. Its two-fathers/two-sons argument is about two exclusive titles, not a negation of every kind of origin. SCTA pll1d13c4-d1e3486. -/
theorem the_two_fathers_or_two_sons_difficulty_attaches_to_exclusive_personal_titles_and_not_to_simple_negation {Person : Type}
    (father son spirit : Person)
    (underived begotten : Person → Prop)
    (fromPerson : Person → Person → Prop)
    (paternal : underived father)
    (filial : begotten son)
    (distinctFather : spirit ≠ father)
    (distinctSon : spirit ≠ son)
    (onlyFather : ∀ p, underived p → p = father)
    (onlySon : ∀ p, begotten p → p = son)
    (procession : fromPerson spirit father) :
    (underived father ∧ begotten son ∧ ¬ underived spirit ∧ ¬ begotten spirit) ∧ fromPerson spirit father ∧ ¬ (∀ p, ¬ begotten p → underived p) := by
  have readings := unbegotten_has_two_readings father son spirit begotten fromPerson onlySon distinctSon procession
  have notFather : ¬ underived spirit := fun h => distinctFather (onlyFather spirit h)
  exact ⟨⟨paternal, filial, notFather, readings.1⟩, procession, fun broad => notFather (broad spirit readings.1)⟩

/-- I.11. Cyril calls the Spirit the Spirit of Truth, identifies Christ as Truth, and argues that Christ’s works show his divinity through his own Spirit. The Spirit remains personally distinct. A foreign source of miraculous power is excluded in the ninth anathema. SCTA pll1d11c2-d1e3567. -/
theorem the_spirit_of_truth_can_be_personally_distinct_from_christ_while_christ_works_signs_through_his_own_spirit {Person Work : Type}
    (christ spirit truth : Person)
    (sign : Work)
    (spiritOf foreignTo : Person → Person → Prop)
    (worksThrough : Person → Person → Work → Prop)
    (manifestsDivinity : Work → Person → Prop)
    (distinction : spirit ≠ christ)
    (title : spiritOf spirit truth)
    (identity : truth = christ)
    (own : ∀ p q, spiritOf p q → ¬ foreignTo p q)
    (deed : worksThrough christ spirit sign)
    (showing : ∀ w p q, worksThrough p q w → spiritOf q p → manifestsDivinity w p) :
    (spirit ≠ christ ∧ spiritOf spirit christ ∧ ¬ foreignTo spirit christ) ∧ (manifestsDivinity sign christ ∧ ¬ (∀ p q w, worksThrough p q w → q ≠ p → foreignTo q p)) := by
  have his : spiritOf spirit christ := identity ▸ title
  have familiar := own spirit christ his
  exact ⟨⟨distinction,his,familiar⟩,showing sign christ spirit deed his,fun external => familiar (external christ spirit sign deed distinction)⟩

/-- I.11. The first homily joins the Spirit’s two sources to the voluntary distribution of his own gifts, in language echoing 1 Corinthians 12:11. The grammatical roles place the Spirit as giver in the second clause and as the person proceeding in the first. SCTA pll1d11c2-d1e3585. -/
theorem the_spirits_distribution_of_his_own_gifts_names_him_as_giver_while_the_two_sources_are_named_in_a_separate_clause {Person Gift : Type}
    (father son spirit : Person)
    (grace : Gift)
    (source : Person → Prop)
    (owns willsToGive gives : Person → Gift → Prop)
    (fatherClause : source father)
    (sonClause : source son)
    (distinct : son ≠ father)
    (proper : owns spirit grace)
    (free : willsToGive spirit grace)
    (distribution : ∀ p g, owns p g → willsToGive p g → gives p g) :
    (source father ∧ source son ∧ ¬ (∀ p, source p → p = father)) ∧ (owns spirit grace ∧ gives spirit grace) ∧ (∃ who, owns who grace ∧ willsToGive who grace ∧ gives who grace) := by
  have scope := affirming_one_source_does_not_encode_its_exclusivity father son source fatherClause sonClause distinct
  have dispensed := distribution spirit grace proper free
  exact ⟨⟨scope.1,sonClause,scope.2⟩,⟨proper,dispensed⟩,⟨spirit,proper,free,dispensed⟩⟩

/-- I.11. The next homily joins possession and coequality with procession from both. Its first two predicates alone leave open the extension of a proposed source relation. The explicit clause about procession supplies the further premise and excludes a general rule of strict inferiority to a source. SCTA pll1d11c2-d1e3612. -/
theorem proceeding_from_both_persons_in_the_second_homily_is_compatible_with_the_equality_it_ascribes_to_the_spirit {Person : Type}
    (father son spirit : Person)
    (spiritOf : Person → Person → Prop)
    (source : Person → Prop)
    (rank : Person → Nat)
    (fromFather : source father)
    (fromSon : source son)
    (distinct : father ≠ son)
    (firstTitle : spiritOf spirit father)
    (secondTitle : spiritOf spirit son)
    (firstEquality : rank spirit = rank father)
    (secondEquality : rank spirit = rank son) :
    (source father ∧ source son ∧ rank father = rank son) ∧ (¬ (∀ p, source p → rank spirit < rank p)) ∧ (∃ alternative : Person → Prop, alternative father ∧ ¬ alternative son ∧ spiritOf spirit father ∧ spiritOf spirit son) := by
  obtain ⟨alt,asFather,asSon,first,second,_⟩ := the_pauline_titles_can_hold_in_a_model_restricting_procession_to_the_father father son spirit spiritOf firstTitle secondTitle distinct
  refine ⟨⟨fromFather,fromSon,firstEquality.symm.trans secondEquality⟩,?_,⟨alt,asFather,asSon,first,second⟩⟩
  intro subordinate
  have lower := subordinate son fromSon
  omega

/-- I.11. Lombard adduces selected authorities, then calls on every tongue to make the confession. The request can extend to a dissenter. Universal obligation and particular attestation differ from universal historical agreement. SCTA pll1d11c2-d1e3633. -/
theorem the_closing_call_for_every_tongue_to_confess_the_formula_does_not_turn_selected_testimonies_into_unanimous_assent {Speaker : Type}
    (witness dissenter : Speaker)
    (cited professes calledToConfess : Speaker → Prop)
    (selection : cited witness)
    (testimony : ∀ p, cited p → professes p)
    (objection : ¬ professes dissenter)
    (charge : ∀ p, calledToConfess p) :
    (∃ p, cited p ∧ professes p ∧ calledToConfess p) ∧ (∃ p, calledToConfess p ∧ ¬ professes p ∧ ¬ cited p) ∧ (¬ (∀ p, professes p)) ∧ witness ≠ dissenter := by
  have affirm := testimony witness selection
  refine ⟨⟨witness,selection,affirm,charge witness⟩,⟨dissenter,charge dissenter,objection,fun h => objection (testimony dissenter h)⟩,fun all => objection (all dissenter),?_⟩
  intro same
  exact objection (same ▸ affirm)

/-- I.12. In the fuller text of the passage on the Spirit’s origin and mission, Hilary refuses the classification as creature on the basis of the Spirit’s search of the divine depths (1 Corinthians 2:10). His argument requires the metaphysical exclusion of an alien power from penetrating them. SCTA pll1d12c2-d1e3559. -/
theorem in_hilarys_argument_searching_the_divine_depths_excludes_the_spirit_from_the_class_of_created_and_foreign_powers {Agent : Type}
    (spirit creature : Agent)
    (searches alien created : Agent → Prop)
    (paul : searches spirit)
    (intimacy : ∀ x, searches x → ¬ alien x)
    (division : ∀ x, created x → alien x)
    (createdCase : created creature) :
    (searches spirit ∧ ¬ alien spirit ∧ ¬ created spirit) ∧ (alien creature ∧ ¬ searches creature) ∧ spirit ≠ creature := by
  have intimate := intimacy spirit paul
  have uncreated : ¬ created spirit := fun h => intimate (division spirit h)
  have foreign := division creature createdCase
  exact ⟨⟨paul,intimate,uncreated⟩,⟨foreign,fun h => intimacy creature h foreign⟩,fun same => uncreated (same.symm ▸ createdCase)⟩

/-- I.12. Hilary XII.56 compares his profession of the Spirit’s origin with his own regeneration and cites John 3:7–8. The occurrence of the effect can be held while the manner escapes apprehension. The analogy excludes a general demand for knowledge of the mode, without independently determining the Spirit’s origin. SCTA pll1d12c2-d1e3580. -/
theorem hilarys_experience_of_rebirth_supplies_a_case_of_affirming_a_reality_while_its_manner_is_unknown {Fact : Type}
    (rebirth origin : Fact)
    (affirms understandsMode : Fact → Prop)
    (testimony : Fact → Prop)
    (professed : testimony rebirth)
    (confession : testimony origin)
    (accept : ∀ x, testimony x → affirms x)
    (hiddenRebirth : ¬ understandsMode rebirth)
    (hiddenOrigin : ¬ understandsMode origin) :
    (affirms rebirth ∧ ¬ understandsMode rebirth) ∧ (affirms origin ∧ ¬ understandsMode origin) ∧ ¬ (∀ x, affirms x → understandsMode x) := by
  have converted := accept rebirth professed
  have confessed := accept origin confession
  exact ⟨⟨converted,hiddenRebirth⟩,⟨confessed,hiddenOrigin⟩,fun law => hiddenRebirth (law rebirth converted)⟩

/-- I.12. Hilary XII.57 and Lombard’s prayer name the Father as source and the Only-begotten as the one through whom the Spirit is. The shortened Summa contrary authority retains the latter description. Hilary asks to receive this Spirit. The contextual exclusion of a creature remains distinct from the abbreviated wording. SCTA pll1d12c2-d1e3592. -/
theorem the_shorter_citation_of_hilarys_prayer_retains_the_son_as_mediator_while_the_full_text_also_names_the_father_as_source {Agent : Type}
    (spirit creature : Agent)
    (fromFather throughSon requested searches alien created : Agent → Prop)
    (longText shortText : Agent → Prop)
    (prayer : requested spirit)
    (full : longText spirit)
    (longSense : ∀ x, longText x ↔ (fromFather x ∧ throughSon x))
    (shortSense : ∀ x, shortText x ↔ throughSon x)
    (paul : searches spirit)
    (intimate : ∀ x, searches x → ¬ alien x)
    (division : ∀ x, created x → alien x)
    (createdCase : created creature) :
    (requested spirit ∧ fromFather spirit ∧ throughSon spirit ∧ shortText spirit ∧ ¬ created spirit) ∧ (∀ x, longText x → shortText x) ∧ (∃ reading : Agent → Prop, shortText spirit ∧ ¬ reading spirit ∧ (∀ x, (reading x ∧ throughSon x) → shortText x)) := by
  have fullSense := (longSense spirit).1 full
  have original := in_hilarys_argument_searching_the_divine_depths_excludes_the_spirit_from_the_class_of_created_and_foreign_powers spirit creature searches alien created paul intimate division createdCase
  have shorter := (shortSense spirit).2 fullSense.2
  refine ⟨⟨prayer,fullSense.1,fullSense.2,shorter,original.1.2.2⟩,?_,?_⟩
  · intro x hx
    exact (shortSense x).2 ((longSense x).1 hx).2
  · exact ⟨fun _ => False,shorter,id,fun x pair => (shortSense x).2 pair.2⟩

/-- I.13. Augustine V.14.15 distinguishes the Only-begotten from those born to adoption through grace. Being created is a condition for that latter rebirth. Lombard applies both exclusions to the Spirit and preserves his origin as gift. SCTA pll1d13c2-d1e3500. -/
theorem the_spirit_proceeds_as_gift_while_lacking_both_the_only_begottens_nativity_and_the_created_recipients_adoptive_sonship {Being : Type}
    (son spirit recipient : Being)
    (natural adopted made sonTitle byGift : Being → Prop)
    (nativity : natural son)
    (grace : adopted recipient)
    (creature : ∀ x, adopted x → made x)
    (twoUses : ∀ x, sonTitle x ↔ (natural x ∨ adopted x))
    (notBorn : ¬ natural spirit)
    (uncreated : ¬ made spirit)
    (given : byGift spirit) :
    (sonTitle son ∧ sonTitle recipient ∧ made recipient) ∧ (byGift spirit ∧ ¬ natural spirit ∧ ¬ adopted spirit ∧ ¬ sonTitle spirit) ∧ spirit ≠ son ∧ spirit ≠ recipient := by
  have notAdopted : ¬ adopted spirit := fun h => uncreated (creature spirit h)
  have noTitle : ¬ sonTitle spirit := fun h => ((twoUses spirit).1 h).elim notBorn notAdopted
  exact ⟨⟨(twoUses son).2 (Or.inl nativity),(twoUses recipient).2 (Or.inr grace),creature recipient grace⟩,⟨given,notBorn,notAdopted,noTitle⟩,(fun same => notBorn (same.symm ▸ nativity)),(fun same => notAdopted (same.symm ▸ grace))⟩

/-- I.13. Maximinus asks why only one of two who are from the paternal substance is called Son. Augustine uses the asymmetry of generation and procession together with the same paternal substance. A predicate of that substance alone could not classify which of the two is generated. SCTA pll1d13c3-d1e3480. -/
theorem the_one_paternal_substance_does_not_supply_a_classifier_for_generation_among_those_who_proceed {Person Nature : Type}
    (son spirit : Person)
    (paternalSubstance : Person → Nature)
    (born proceeds : Person → Prop)
    (common : paternalSubstance son = paternalSubstance spirit)
    (nativity : born son)
    (gift : proceeds spirit)
    (notBorn : ¬ born spirit)
    (inclusion : ∀ x, born x → proceeds x) :
    (proceeds son ∧ proceeds spirit ∧ son ≠ spirit) ∧ ¬ (∀ x, proceeds x → born x) ∧ ¬ (∃ classify : Nature → Prop, ∀ x, proceeds x → (born x ↔ classify (paternalSubstance x))) := by
  have modes := divine_birth_is_a_proper_subclass_of_broad_procession spirit born proceeds inclusion gift notBorn
  have sonProceeds := modes.1 son nativity
  refine ⟨⟨sonProceeds,gift,fun same => notBorn (same ▸ nativity)⟩,modes.2,?_⟩
  rintro ⟨classify, correct⟩
  have sonCase := (correct son sonProceeds).1 nativity
  have spiritCase : classify (paternalSubstance spirit) := common ▸ sonCase
  exact notBorn ((correct spirit gift).2 spiritCase)

/-- I.13. Aquinas reads Lombard’s opening limit at the level of complete knowledge of how these origins differ. In the following argument Augustine quotes Isaiah 53:8 about the Son and himself extends the question to the Spirit. SCTA pll1d13c3-d1e3517 preserves the question and the biped comparison. SCTA pll1d13c3-d1e3477. -/
theorem isaiahs_question_about_the_sons_generation_can_be_extended_to_the_spirits_procession_while_the_distribution_of_the_titles_is_known {Person Mode : Type}
    (son spirit : Person)
    (generation procession : Mode)
    (born proceeds : Person → Prop)
    (verseAsks undisclosable analogyAsks : Mode → Prop)
    (nativity : born son)
    (gift : proceeds spirit)
    (notBorn : ¬ born spirit)
    (inclusion : ∀ x, born x → proceeds x)
    (different : generation ≠ procession)
    (prophet : verseAsks generation)
    (verseScope : ∀ m, verseAsks m → m = generation)
    (hiddenGeneration : undisclosable generation)
    (hiddenProcession : undisclosable procession)
    (extend : ∀ m, verseAsks generation → undisclosable generation → undisclosable m → analogyAsks m) :
    (born son ∧ proceeds son ∧ proceeds spirit ∧ ¬ born spirit ∧ ¬ (∀ x, proceeds x → born x)) ∧ (verseAsks generation ∧ ¬ verseAsks procession ∧ analogyAsks procession) ∧ undisclosable generation ∧ undisclosable procession := by
  have modes := divine_birth_is_a_proper_subclass_of_broad_procession spirit born proceeds inclusion gift notBorn
  exact ⟨⟨nativity,modes.1 son nativity,gift,notBorn,modes.2⟩,⟨prophet,fun h => different (verseScope procession h).symm,extend procession prophet hiddenGeneration hiddenProcession⟩,hiddenGeneration,hiddenProcession⟩

/-- I.11. The two separately lettered shields at the basilica of Peter in the contemporary inventory must be distinguished from the further shield at Paul’s. Abelard supplies a transcript of the latter. SCTA pll1d11c1-d1e3592. -/
theorem the_two_inscribed_shields_at_peters_basilica_and_the_third_at_pauls_cannot_be_one_and_the_same_witness {Shield Basilica Language : Type}
    (leftShield rightShield paulShield : Shield)
    (peter paul : Basilica)
    (greek latin : Language)
    (site : Shield → Basilica)
    (lettering : Shield → Language)
    (location : site leftShield = peter ∧ site rightShield = peter ∧ site paulShield = paul)
    (languages : lettering leftShield = greek ∧ lettering rightShield = latin)
    (differentSite : peter ≠ paul)
    (differentLanguage : greek ≠ latin) :
    (leftShield ≠ rightShield ∧ leftShield ≠ paulShield ∧ rightShield ≠ paulShield) ∧ ¬ (∀ s, site s = peter) ∧ ¬ (∀ s, site s = peter → lettering s = greek) := by
  have letteringDiff : leftShield ≠ rightShield := fun same => differentLanguage (languages.1.symm.trans ((congrArg lettering same).trans languages.2))
  have siteDiff : ∀ s, site s = peter → s ≠ paulShield := fun s atPeter same => differentSite (atPeter.symm.trans ((congrArg site same).trans location.2.2))
  exact ⟨⟨letteringDiff,siteDiff leftShield location.1,siteDiff rightShield location.2.1⟩,(fun all => differentSite ((all paulShield).symm.trans location.2.2)),fun all => differentLanguage ((all rightShield location.2.1).symm.trans languages.2)⟩

/-- I.11. The evidence of a wording absent from a particular inscription and the prohibition of teaching another faith are different premises. The Master reads another as contrary. Ephesus separately specifies penalties by the status of the offender. SCTA pll1d11c1-d1e3624. -/
theorem the_roman_inscription_and_a_conciliar_prohibition_bear_on_two_different_steps_in_the_argument_from_the_creed {Formula : Type}
    (addedFormula incompatibleTeaching : Formula)
    (additional contrary censured : Formula → Prop)
    (additionalText : additional addedFormula)
    (hypothesis : ¬ contrary addedFormula)
    (rule : ∀ f, censured f → contrary f)
    (other : contrary incompatibleTeaching ∧ censured incompatibleTeaching) :
    (∃ f, additional f ∧ ¬ censured f) ∧ ¬ (∀ f, additional f → censured f) ∧ (∃ f, contrary f ∧ censured f) := by
  have supplement := addition_alone_is_insufficient_on_the_contrary_teaching_rule addedFormula additional contrary censured additionalText hypothesis rule
  exact ⟨supplement,(fun every => by obtain ⟨v,more,free⟩ := supplement; exact free (every v more)),⟨incompatibleTeaching,other⟩⟩

/-- I.11. Lombard gives the equation of being the Son’s and proceeding from him as the premise under which he interprets some witnesses. John of Damascus distinguishes this title, not professing from the Son, and giving through the Son. SCTA pll1d11c2-d1e3503. -/
theorem the_two_genitives_and_the_confession_of_manifestation_through_the_son_leave_the_step_to_origin_from_the_son_explicit {Person : Type}
    (father son spirit : Person)
    (spiritOf : Person → Person → Prop)
    (manifestedThrough givenThrough : Person → Prop)
    (fatherTitle : spiritOf spirit father)
    (sonTitle : spiritOf spirit son)
    (persons : father ≠ son)
    (communication : manifestedThrough son ∧ givenThrough son) :
    (∃ origin : Person → Prop, origin father ∧ ¬ origin son ∧ manifestedThrough son ∧ givenThrough son) ∧ (∀ reading : Person → Prop, (∀ p, spiritOf spirit p → reading p) → reading father ∧ reading son) := by
  obtain ⟨origin,paternal,limited,_⟩ := the_pauline_titles_can_hold_in_a_model_restricting_procession_to_the_father father son spirit spiritOf fatherTitle sonTitle persons
  exact ⟨⟨origin,paternal,limited,communication⟩,fun reading interprets => ⟨interprets father fatherTitle,interprets son sonTitle⟩⟩

/-- I.11. The positive predicate proceeds and the exclusions made, created, begotten distinguish the Spirit from the Son, of whom this creed states begotten, neither made nor created. SCTA pll1d11c2-d1e3507. -/
theorem the_creeds_three_negations_concerning_the_spirit_leave_procession_as_a_relation_distinct_from_generation {Person : Type}
    (father son spirit : Person)
    (made created begotten : Person → Prop)
    (fromPerson : Person → Person → Prop)
    (sonClause : begotten son ∧ ¬ made son ∧ ¬ created son)
    (spiritClause : ¬ begotten spirit ∧ ¬ made spirit ∧ ¬ created spirit)
    (procession : fromPerson spirit father ∧ fromPerson spirit son) :
    (son ≠ spirit ∧ ¬ made son ∧ ¬ created spirit) ∧ (fromPerson spirit father ∧ fromPerson spirit son) ∧ ¬ (∀ p q, fromPerson p q → begotten p ∨ made p ∨ created p) := by
  have different : son ≠ spirit := fun same => spiritClause.1 (same ▸ sonClause.1)
  refine ⟨⟨different,sonClause.2.1,spiritClause.2.2⟩,procession,?_⟩
  intro all
  rcases all spirit son procession.2 with birth | manufacture | creation
  · exact spiritClause.1 birth
  · exact spiritClause.2.1 manufacture
  · exact spiritClause.2.2 creation

/-- I.11. Romans 8:9 makes possession of the Spirit of Christ necessary to belonging to him. This implication about the hearer does not by itself determine a doctrine of procession. SCTA pll1d11c1-d1e3489. -/
theorem belonging_to_christ_requires_his_spirit_in_romans_without_yet_settling_the_origin_sense_of_the_genitive {Person : Type}
    (believer son : Person)
    (belongs hasSpirit sourceA sourceB : Person → Prop)
    (paul : ∀ p, ¬ hasSpirit p → ¬ belongs p)
    (christian : belongs believer)
    (first : sourceA son)
    (second : ¬ sourceB son) :
    hasSpirit believer ∧ sourceA son ∧ ¬ sourceB son ∧ (∀ p, belongs p → hasSpirit p) := by
  have necessary : ∀ p, belongs p → hasSpirit p := fun p hp => Classical.byContradiction (fun missing => paul p missing hp)
  exact ⟨necessary believer christian,first,second,necessary⟩

/-- I.11. John reports sending from the Father by the Son and sending by the Father in the Son’s name. Mention of both as senders is distinguishable from explicitly mentioning both in a procession clause. SCTA pll1d11c1-d1e3514. -/
theorem the_two_senders_and_the_one_express_procession_clause_leave_the_sons_origin_role_to_a_further_premise {Person : Type}
    (father son : Person)
    (sends namedInOrigin : Person → Prop)
    (words : sends father ∧ sends son)
    (clause : namedInOrigin father ∧ ¬ namedInOrigin son) :
    (∃ p, sends p ∧ ¬ namedInOrigin p) ∧ (∃ p, sends p ∧ namedInOrigin p) ∧ ¬ (∀ p, sends p → namedInOrigin p) := by
  exact ⟨⟨son,words.2,clause.2⟩,⟨father,words.1,clause.1⟩,fun h => clause.2 (h son words.2)⟩

/-- I.11. The procession and co-worship wording cited under the Nicene title comes from the longer profession of the 150. Different scopes within and between the creeds are material to the objection. SCTA pll1d11c1-d1e3592. -/
theorem the_professions_of_the_318_and_the_150_distinguish_naming_the_spirit_worshipping_with_him_and_naming_a_source {Creed Person : Type}
    (shorter fuller : Creed)
    (father son spirit : Person)
    (confesses worshipsWith namesSource : Creed → Person → Prop)
    (faith : confesses shorter spirit ∧ confesses fuller spirit)
    (short : ¬ namesSource shorter father)
    (long : namesSource fuller father ∧ ¬ namesSource fuller son)
    (worship : worshipsWith fuller father ∧ worshipsWith fuller son) :
    shorter ≠ fuller ∧ (∃ p, worshipsWith fuller p ∧ ¬ namesSource fuller p) ∧ ¬ (∀ creed, confesses creed spirit → namesSource creed father) := by
  exact ⟨fun eq => short (eq ▸ long.1),⟨son,worship.2,long.2⟩,fun all => short (all shorter faith.1)⟩

/-- I.11. Augustine contrasts adding what was lacking with removing the faith already present. These are distinct operations, and Paul’s project is an example of the former. SCTA pll1d11c1-d1e3624. -/
theorem a_supplement_that_preserves_what_was_held_and_a_replacement_that_destroys_it_are_distinct_changes_of_teaching {Teaching Claim : Type}
    (visit reversal : Teaching)
    (held lacking : Claim)
    (before : Claim → Prop)
    (after : Teaching → Claim → Prop)
    (supplements adds condemned : Teaching → Prop)
    (paul : supplements visit)
    (more : ∀ t, supplements t → adds t)
    (lawful : ¬ condemned visit)
    (old : before held)
    (newClaim : ¬ before lacking)
    (kept : after visit held ∧ after visit lacking)
    (lost : ¬ after reversal held) :
    (adds visit ∧ ¬ (∀ t, adds t → condemned t)) ∧ (∃ p, ¬ before p ∧ after visit p) ∧ (∃ p, before p ∧ after visit p ∧ ¬ after reversal p) ∧ visit ≠ reversal := by
  have first := pauls_intended_supplement_to_faith_rejects_a_prohibition_of_every_addition visit supplements adds condemned paul more lawful
  exact ⟨first,⟨lacking,newClaim,kept.2⟩,⟨held,old,kept.1,lost⟩,fun eq => lost (eq ▸ kept.1)⟩

/-- I.11. The Master gives a positive reason for the Son’s referring to the Father what he has received from him. This is a further premise beyond omission of the word alone. SCTA pll1d11c1-d1e3675. -/
theorem naming_the_father_as_the_source_of_what_the_son_has_is_compatible_with_the_son_having_the_received_power {Person : Type}
    (father son : Person)
    (source named : Person → Prop)
    (receivesFrom : Person → Person → Prop)
    (paternal : source father)
    (gift : receivesFrom son father)
    (theology : ∀ p, receivesFrom p father → source p)
    (wording : named father ∧ ¬ named son)
    (apart : son ≠ father) :
    (source father ∧ source son ∧ ¬ named son) ∧ ¬ (∀ p, source p → p = father) ∧ (∃ p, source p ∧ ¬ named p) := by
  have filial := theology son gift
  have notAlone := (affirming_one_source_does_not_encode_its_exclusivity father son source paternal filial apart).2
  exact ⟨⟨paternal,filial,wording.2⟩,notAlone,⟨son,filial,wording.2⟩⟩

/-- I.11. Maximus’s separate account of Latin and Greek usages distinguishes coming through the Son from naming him cause. Agreement on the former alone cannot establish agreement on the latter. SCTA pll1d11c2-d1e3503. -/
theorem two_interpretations_can_agree_on_the_spirits_coming_through_the_son_while_differing_on_what_counts_as_cause {Person : Type}
    (father son : Person)
    (through causeA causeB : Person → Prop)
    (shared : through son)
    (paternal : causeA father ∧ causeB father)
    (single : ∀ p, causeA p → p = father)
    (different : son ≠ father)
    (wider : causeB son) :
    (through son ∧ causeA father ∧ ¬ causeA son) ∧ (through son ∧ causeB father ∧ causeB son) ∧ ¬ (∀ p, causeA p ↔ causeB p) := by
  have limit := fun h => different (single son h)
  exact ⟨⟨shared,paternal.1,limit⟩,⟨shared,paternal.2,wider⟩,fun all => limit ((all son).mpr wider)⟩

/-- I.11. Didymus explains speaking not from himself as inseparability of the deliberation of Father and Son, while also deriving the Spirit’s subsistence and speech from them. The next passage excludes acquiring a previously unknown truth. SCTA pll1d11c2-d1e3527. -/
theorem didymuss_denial_of_independent_speech_appeals_to_one_divine_will_and_does_not_make_the_spirit_an_ignorant_hearer {Person Truth : Type}
    (father son spirit : Person)
    (claim : Truth)
    (originOfSpeech : Person → Person → Prop)
    (wills : Person → Truth → Prop)
    (spoken known newlyLearns : Truth → Prop)
    (origins : originOfSpeech spirit father ∧ originOfSpeech spirit son)
    (shared : ∀ c, wills spirit c ↔ wills son c ∧ wills father c)
    (uttered : spoken claim)
    (truth : ∀ c, spoken c → known c)
    (learns : ∀ c, newlyLearns c → ¬ known c) :
    (originOfSpeech spirit father ∧ originOfSpeech spirit son) ∧ ¬ (∃ c, wills spirit c ∧ (¬ wills son c ∨ ¬ wills father c)) ∧ ¬ newlyLearns claim := by
  have existing := hearing_from_the_son_does_not_require_a_passage_from_ignorance_to_knowledge claim spoken known newlyLearns uttered truth learns
  refine ⟨origins,?_,existing⟩
  rintro ⟨c,h,absent | absent⟩
  · exact absent (((shared c).mp h).1)
  · exact absent (((shared c).mp h).2)

/-- I.11. The Pauline caution appended to the second homily supplies a reason to avoid corrupting discourse. The homily’s separate explicit creed supplies the assertion of procession. SCTA pll1d11c2-d1e3612. -/
theorem the_second_homilys_warning_about_corrupting_conversation_concerns_the_hearer_without_proving_a_reference_to_both_sources {Reading Speech : Type}
    (first second : Reading)
    (discourse : Speech)
    (harmful threatens : Speech → Prop)
    (confessesSonAsSource : Reading → Prop)
    (company : harmful discourse)
    (warning : ∀ s, harmful s → threatens s)
    (affirmed : confessesSonAsSource first)
    (openReading : ¬ confessesSonAsSource second) :
    (confessesSonAsSource first ∧ threatens discourse) ∧ (∃ r, threatens discourse ∧ ¬ confessesSonAsSource r) ∧ ¬ (∀ r, threatens discourse → confessesSonAsSource r) := by
  have danger := warning discourse company
  exact ⟨⟨affirmed,danger⟩,⟨second,danger,openReading⟩,fun h => openReading (h second danger)⟩

/-- I.12. The opponent treats already born and not yet born as two ways of assigning a temporal priority. An abiding birth admits no prior interval without procession. SCTA pll1d12c1-d1e3477. -/
theorem being_born_when_the_spirit_proceeds_does_not_require_either_a_prior_generation_or_an_earlier_procession_without_the_son {Time : Type}
    (now : Time)
    (born paternal filial : Time → Prop)
    (birth : ∀ t, born t)
    (procession : ∀ t, paternal t)
    (communication : ∀ t, born t → paternal t → filial t) :
    (born now ∧ paternal now) ∧ ¬ (∃ t, born t ∧ ¬ paternal t) ∧ ¬ (∃ t, paternal t ∧ ¬ born t) ∧ ¬ (∃ t, paternal t ∧ ¬ filial t) := by
  have together := no_interval_between_spirations born paternal filial birth communication
  exact ⟨⟨birth now,procession now⟩,fun ⟨t,_,missing⟩ => missing (procession t),fun ⟨t,_,missing⟩ => missing (birth t),together⟩

/-- I.12. The particular titles Word, Gift and paternal source distinguish the persons by origin without dividing the one whole Spirit into a fuller and a lesser term. SCTA pll1d12c2-d1e3480. -/
theorem the_three_distinct_relative_titles_do_not_rank_the_whole_spirit_received_from_father_and_son {Person Perfection : Type}
    (father son spirit : Person)
    (first second : Person)
    (word gift principal : Person → Prop)
    (possesses : Person → Perfection → Prop)
    (roles : word son ∧ gift spirit ∧ principal father)
    (onlyGift : ∀ p, gift p → p = spirit)
    (apart : son ≠ spirit)
    (origin : first = spirit ∧ second = spirit) :
    (word son ∧ ¬ gift son ∧ gift spirit ∧ principal father) ∧ ¬ (∃ p, possesses first p ∧ ¬ possesses second p) := by
  have equal := one_entire_terminus_of_procession first second spirit possesses origin.1 origin.2
  exact ⟨⟨roles.1,fun h => apart (onlyGift son h),roles.2⟩,fun ⟨p,h,m⟩ => m ((equal p).mp h)⟩

/-- I.12. The three scholastic excerpts stress the paternal origin. The printed work under Jerome’s name explicitly supplies the filial coordinate in the third excerpt. SCTA pll1d12c2-d1e3517. -/
theorem lombards_shorter_third_excerpt_and_the_explanation_to_cyril_differ_on_whether_the_son_is_named_in_its_procession_clause {Witness Person : Type}
    (shorter fuller : Witness)
    (father son : Person)
    (mentions : Witness → Person → Prop)
    (short : mentions shorter father ∧ ¬ mentions shorter son)
    (long : mentions fuller father ∧ mentions fuller son) :
    (mentions shorter father ∧ mentions fuller father) ∧ (mentions fuller son ∧ ¬ mentions shorter son) ∧ shorter ≠ fuller ∧ ¬ (∀ w, mentions w father → ¬ mentions w son) := by
  exact ⟨⟨short.1,long.1⟩,⟨long.2,short.2⟩,fun eq => short.2 (eq ▸ long.2),fun h => h fuller long.1 long.2⟩

/-- I.12. The Father has the spirative capacity from no other, while the Son has it from the Father. Both possess it fully. SCTA pll1d12c2-d1e3553. -/
theorem proper_paternal_origin_can_distinguish_the_unreceived_power_without_excluding_an_equally_full_received_one {Person : Type}
    (father son : Person)
    (power underived : Person → Prop)
    (fromPerson : Person → Person → Prop)
    (paternal : power father ∧ underived father)
    (gift : fromPerson son father)
    (has : ∀ p q, fromPerson p q → power p)
    (receivedCase : ∀ p q, fromPerson p q → ¬ underived p) :
    (power father ∧ power son) ∧ (underived father ∧ ¬ underived son) ∧ ¬ (∀ p, power p → underived p) := by
  have filial := has son father gift
  have dependent := receivedCase son father gift
  exact ⟨⟨paternal.1,filial⟩,⟨paternal.2,dependent⟩,fun universal => dependent (universal son filial)⟩

/-- I.12. The through phrase serves two different predicates in the Hilary quotations. The Master refuses to infer that the Son is a lesser mediator from either. SCTA pll1d12c2-d1e3604. -/
theorem hilarys_distinct_uses_of_through_for_sending_and_being_do_not_entail_inferiority_in_the_mediator {Person : Type}
    (father son : Person)
    (throughSending throughBeing : Person → Prop)
    (receivesFrom : Person → Person → Prop)
    (degree : Person → Nat)
    (words : throughSending son ∧ throughBeing son)
    (source : receivesFrom son father)
    (equality : degree son = degree father) :
    (throughSending son ∧ throughBeing son ∧ receivesFrom son father) ∧ ¬ (∀ p, throughSending p → degree p < degree father) ∧ ¬ (∀ p, throughBeing p → degree p < degree father) := by
  have same : ¬ degree son < degree father := fun less => (Nat.ne_of_lt less) equality
  exact ⟨⟨words.1,words.2,source⟩,fun h => same (h son words.1),fun h => same (h son words.2)⟩

/-- I.12. Augustine applies the gift of life in begetting to the gift of spirative power. Neither requires a living or already begotten Son who previously lacked its gift. SCTA pll1d12c2-d1e3624. -/
theorem the_life_given_in_begetting_and_the_received_spirative_power_both_exclude_a_preexisting_son_without_the_gift {Time : Type}
    (existsSon lives hasPower : Time → Prop)
    (lifeFromFather powerFromFather : Prop)
    (existence : ∀ t, existsSon t)
    (life : ∀ t, existsSon t → lives t)
    (power : ∀ t, existsSon t → hasPower t)
    (source : lifeFromFather ∧ powerFromFather) :
    (lifeFromFather ∧ powerFromFather) ∧ ¬ (∃ t, existsSon t ∧ ¬ lives t) ∧ ¬ (∃ t, ¬ hasPower t) := by
  have permanent := reception_of_spirative_power_does_not_require_a_temporal_acquisition hasPower powerFromFather source.2 (fun t => power t (existence t))
  exact ⟨⟨source.1,permanent.1⟩,fun ⟨t,begotten,noLife⟩ => noLife (life t begotten),permanent.2⟩

/-- I.12. Lombard describes the Father as author of the very procession from the Son in interpreting John 15:26. The filial source is therefore not independent under the given reception. SCTA pll1d12c2-d1e3612. -/
theorem the_father_can_be_the_author_of_the_sons_spirative_power_without_the_son_becoming_an_unreceived_second_author {Person : Type}
    (father son : Person)
    (source named independent : Person → Prop)
    (receivesFrom : Person → Person → Prop)
    (paternal : source father)
    (gift : receivesFrom son father)
    (communicates : ∀ p, receivesFrom p father → source p)
    (wording : named father ∧ ¬ named son)
    (apart : son ≠ father)
    (underived : ∀ p q, independent p → ¬ receivesFrom p q) :
    (source father ∧ source son ∧ ¬ named son) ∧ ¬ independent son ∧ ¬ (∀ p, source p → independent p) := by
  have distinction := naming_the_father_as_the_source_of_what_the_son_has_is_compatible_with_the_son_having_the_received_power father son source named receivesFrom paternal gift communicates wording apart
  have dependent := fun h => underived son father h gift
  exact ⟨distinction.1,dependent,fun h => dependent (h son distinction.1.2.1)⟩

/-- I.13. The narrower conclusion of Augustine’s parental-pair reductio excludes birth from both. His additional premise that any birth in this case would have to be from both is what excludes birth as such. SCTA pll1d13c1-d1e3480. -/
theorem the_excluded_parental_pair_rules_out_the_spirits_birth_given_the_argument_that_it_would_be_from_both
    (bornAtAll bornOfBoth sonOfBoth parentalPair proceeds : Prop)
    (extent : bornAtAll → bornOfBoth)
    (sonship : bornOfBoth → sonOfBoth)
    (parents : sonOfBoth → parentalPair)
    (exclusion : ¬ parentalPair)
    (origin : proceeds) :
    ¬ bornAtAll ∧ ¬ sonOfBoth ∧ proceeds ∧ ¬ (proceeds → bornAtAll) := by
  have neither := calling_the_spirit_a_son_of_both_would_require_the_excluded_parental_pair bornOfBoth sonOfBoth parentalPair sonship parents exclusion
  have unbegotten := fun h => neither (extent h)
  exact ⟨unbegotten,fun h => exclusion (parents h),origin,fun h => unbegotten (h origin)⟩

/-- I.13. John’s coming-forth language is applied to the Son as distinct from the Spirit. Broad procession reaches both even though birth occurs only on the filial side. SCTA pll1d13c2-d1e3477. -/
theorem the_sons_two_johannine_verbs_support_broad_procession_without_making_its_only_instance_the_spirit {Person : Type}
    (son spirit : Person)
    (born proceeds entersWorld : Person → Prop)
    (john : proceeds son ∧ entersWorld son)
    (filial : born son)
    (spiritual : proceeds spirit ∧ ¬ born spirit)
    (generation : ∀ p, born p → proceeds p) :
    (∃ p, proceeds p ∧ entersWorld p ∧ born p) ∧ son ≠ spirit ∧ ¬ (∀ p, proceeds p → p = spirit) ∧ ¬ (∀ p, proceeds p → born p) := by
  have extension := divine_birth_is_a_proper_subclass_of_broad_procession spirit born proceeds generation spiritual.1 spiritual.2
  have apart : son ≠ spirit := fun eq => spiritual.2 (eq ▸ filial)
  exact ⟨⟨son,john.1,john.2,filial⟩,apart,fun only => apart (only son john.1),extension.2⟩

/-- I.13. Augustine’s causal clause matches the Master’s account of paternal authorship in I.12. Its omission in SCTA leaves the isolated noun author where the complete witnesses explain the filial role. SCTA pll1d13c3-d1e3480. -/
theorem the_paternal_authority_clause_in_the_full_reply_explains_the_sons_received_part_in_the_procession {Person : Type}
    (father son : Person)
    (source named independent : Person → Prop)
    (receivesFrom : Person → Person → Prop)
    (complete abbreviated : Person → Prop)
    (paternal : source father)
    (gift : receivesFrom son father)
    (communicates : ∀ p, receivesFrom p father → source p)
    (wording : named father ∧ ¬ named son)
    (apart : son ≠ father)
    (underived : ∀ p q, independent p → ¬ receivesFrom p q)
    (witness : complete father ∧ ¬ abbreviated father) :
    (source father ∧ source son ∧ ¬ independent son) ∧ (∃ p, complete p ∧ ¬ abbreviated p) ∧ ¬ (∀ p, source p → independent p) := by
  have claim := the_father_can_be_the_author_of_the_sons_spirative_power_without_the_son_becoming_an_unreceived_second_author father son source named independent receivesFrom paternal gift communicates wording apart underived
  exact ⟨⟨claim.1.1,claim.1.2.1,claim.2.1⟩,⟨father,witness⟩,claim.2.2⟩

/-- I.13. Human implies biped, but biped does not imply human. The formal asymmetry has a second instance in generation and procession; the comparison does not posit bodily parts in God. SCTA pll1d13c3-d1e3517. -/
theorem the_nonhuman_biped_and_the_spirit_exhibit_the_same_failure_of_conversion_in_two_different_domains {Person Animal : Type}
    (spirit : Person)
    (other : Animal)
    (born proceeds : Person → Prop)
    (human biped : Animal → Prop)
    (generation : ∀ p, born p → proceeds p)
    (spiritual : proceeds spirit ∧ ¬ born spirit)
    (humanForm : ∀ x, human x → biped x)
    (otherCase : biped other ∧ ¬ human other) :
    ((∀ p, born p → proceeds p) ∧ ¬ (∀ p, proceeds p → born p)) ∧ ((∀ x, human x → biped x) ∧ ¬ (∀ x, biped x → human x)) := by
  exact ⟨divine_birth_is_a_proper_subclass_of_broad_procession spirit born proceeds generation spiritual.1 spiritual.2,humanForm,fun h => otherCase.2 (h other otherCase.1)⟩

/-- I.13. The first excerpt under Jerome gives two reasons to distinguish the Spirit: his being from the Father excludes identity with the underived Father, and his not being begotten excludes identity with the begotten Son. SCTA pll1d13c4-d1e3526. -/
theorem the_rules_on_origin_and_birth_distinguish_the_spirit_from_each_of_the_other_two_under_different_tests {Person : Type}
    (father son spirit : Person)
    (begotten : Person → Prop)
    (fromPerson inPerson : Person → Person → Prop)
    (origin : fromPerson spirit father)
    (indwelling : inPerson spirit father)
    (paternal : ∀ q, ¬ fromPerson father q)
    (filial : begotten son)
    (unborn : ¬ begotten spirit) :
    (spirit ≠ father ∧ spirit ≠ son) ∧ inPerson spirit father ∧ ¬ (∀ p, inPerson p father → p = father) ∧ ¬ (∀ p, fromPerson p father → begotten p) := by
  have first : spirit ≠ father := fun eq => paternal father (eq ▸ origin)
  have second : spirit ≠ son := fun eq => unborn (eq ▸ filial)
  exact ⟨⟨first,second⟩,indwelling,fun h => first (h spirit indwelling),fun h => unborn (h spirit origin)⟩

/-- I.13. Insensible created things are made without birth, while animals and reborn humans are both made and born. Rebirth adds another distinction within their common class. SCTA pll1d13c4-d1e3568. -/
theorem the_heavens_and_the_earth_defeat_the_converse_from_being_made_to_being_born_even_when_some_creatures_are_both {Being : Type}
    (earth human animal : Being)
    (made born reborn : Being → Prop)
    (earthCase : made earth ∧ ¬ born earth)
    (humanCase : made human ∧ born human ∧ reborn human)
    (animalCase : made animal ∧ born animal ∧ ¬ reborn animal) :
    (∃ x, made x ∧ ¬ born x) ∧ (∃ x, made x ∧ born x ∧ reborn x) ∧ (∃ x, made x ∧ born x ∧ ¬ reborn x) ∧ ¬ (∀ x, made x → born x) ∧ ¬ (∀ x, made x → born x → reborn x) := by
  exact ⟨⟨earth,earthCase⟩,⟨human,humanCase⟩,⟨animal,animalCase⟩,fun all => earthCase.2 (all earth earthCase.1),fun all => animalCase.2.2 (all animal animalCase.1 animalCase.2.1)⟩

/-- I.13. Augustine reserves the customary technical title to the Father. Neither the Spirit’s lack of birth nor the absence of that technical title from the wording of Scripture decides the title’s legitimate disputational use. SCTA pll1d13c4-d1e3506. -/
theorem lack_of_a_biblical_technical_title_does_not_exclude_its_customary_use_for_the_person_from_no_one {Person : Type}
    (father spirit : Person)
    (written customary underived born : Person → Prop)
    (fromPerson : Person → Person → Prop)
    (usage : ∀ p, customary p ↔ underived p)
    (paternal : underived father)
    (biblical : ¬ written father)
    (other : ¬ born spirit ∧ fromPerson spirit father)
    (receivedOrigin : ∀ p q, fromPerson p q → ¬ underived p) :
    (customary father ∧ ¬ written father) ∧ (¬ born spirit ∧ ¬ customary spirit) ∧ ¬ (∀ p, customary p → written p) ∧ ¬ (∀ p, ¬ born p → customary p) := by
  have custom := (usage father).2 paternal
  have excluded := fun h => receivedOrigin spirit father other.2 ((usage spirit).1 h)
  exact ⟨⟨custom,biblical⟩,⟨other.1,excluded⟩,fun h => biblical (h father custom),fun h => excluded (h spirit other.1)⟩

/-- I.13. Maximinus’s question is conditional. Distinction of persons is common ground in Augustine’s preface; the unity of substance is disputed. Two accounts agreeing on personal distinction can disagree on the substantial predicate. SCTA pll1d13c3-d1e3480. -/
theorem agreement_on_distinct_persons_does_not_amount_to_a_concession_of_common_substance_in_the_exchange_with_maximinus {Person Nature : Type}
    (son spirit : Person)
    (augustinian opposed : Person → Nature)
    (persons : son ≠ spirit)
    (same : augustinian son = augustinian spirit)
    (different : opposed son ≠ opposed spirit) :
    son ≠ spirit ∧ (∃ interpretation : Person → Nature, interpretation son = interpretation spirit) ∧ (∃ interpretation : Person → Nature, interpretation son ≠ interpretation spirit) ∧ augustinian ≠ opposed := by
  exact ⟨persons,⟨augustinian,same⟩,⟨opposed,different⟩,fun eq => different (eq ▸ same)⟩

/-- I.14. The Father gives the Son a role in the common procession. This personal order of receiving a power cannot establish that only the Son sends to the creature or that only the Father is source of the Spirit. SCTA pll1d14c1-d1e3480. -/
theorem joint_origin_and_joint_sending_exclude_the_supposed_stage_in_which_only_the_son_reaches_the_creature {Person : Type}
    (father son : Person)
    (source sendsToCreature : Person → Prop)
    (receives : Person → Person → Prop)
    (sources : source father ∧ source son)
    (mission : sendsToCreature father ∧ sendsToCreature son)
    (order : receives son father)
    (apart : father ≠ son) :
    receives son father ∧ ¬ (∀ p, sendsToCreature p → p = son) ∧ ¬ (∀ p, source p → p = father) ∧ (∃ p, source p ∧ sendsToCreature p) := by
  exact ⟨order,fun h => apart (h father mission.1),fun h => apart (h son sources.2).symm,⟨father,sources.1,mission.1⟩⟩

/-- I.14. Augustine explicitly allows another explanation for the two occasions even while insisting on the same personal gift. The relative constancy of these two components is obscured in the shorter Sentences excerpt. SCTA pll1d14c1-d1e3554. -/
theorem the_identical_spirit_at_breath_and_pentecost_does_not_depend_on_settling_the_reason_for_the_two_occasions {Occasion Gift Account : Type}
    (earth heaven : Occasion)
    (spirit : Gift)
    (favored alternative : Account)
    (givenAt : Occasion → Gift)
    (linksTwoLoves : Account → Prop)
    (distinct : earth ≠ heaven)
    (first : givenAt earth = spirit)
    (second : givenAt heaven = spirit)
    (oneReading : linksTwoLoves favored)
    (otherReading : ¬ linksTwoLoves alternative) :
    (∃ x y, x ≠ y ∧ givenAt x = givenAt y) ∧ favored ≠ alternative ∧ ¬ (∀ interpretation, givenAt earth = givenAt heaven → linksTwoLoves interpretation) := by
  have constant := two_givings_of_the_spirit_need_not_be_two_personal_gifts earth heaven spirit givenAt distinct first second
  exact ⟨constant,fun same => otherReading (same ▸ oneReading),fun all => otherReading (all alternative (first.trans second.symm))⟩

/-- I.14. Bede reads the two agents as jointly willing the mission and the Spirit as willing his own coming. Being sent by the others cannot entail an opposed or absent will in this case. SCTA pll1d14c1-d1e3498. -/
theorem bedes_account_of_temporal_sending_combines_two_senders_with_the_spirits_own_willing_coming {Person Will : Type}
    (father son spirit : Person)
    (will : Person → Will)
    (sends : Person → Person → Prop)
    (comesWillingly : Person → Prop)
    (mission : sends father spirit ∧ sends son spirit)
    (common : will father = will son ∧ will son = will spirit)
    (self : comesWillingly spirit) :
    (sends father spirit ∧ sends son spirit ∧ comesWillingly spirit) ∧ will father = will spirit ∧ ¬ (∀ p q, sends p q → ¬ comesWillingly q) := by
  exact ⟨⟨mission.1,mission.2,self⟩,common.1.trans common.2,fun all => all father spirit mission.1 self⟩

/-- I.14. The identity of the Spirit named in baptism with what was given at the breath and Pentecost supplies the divine gift needed to refute the effects-only interpretation. SCTA pll1d14c2-d1e3483. -/
theorem the_gift_named_in_baptism_is_identified_on_earth_and_at_pentecost_even_when_signs_and_recipients_differ {Gift Occasion : Type}
    (spirit : Gift)
    (earth pentecost : Occasion)
    (giftAt : Occasion → Gift)
    (baptismallyNamed createdEffect given : Gift → Prop)
    (identity : giftAt earth = spirit ∧ giftAt pentecost = spirit)
    (profession : baptismallyNamed spirit)
    (divinity : ∀ g, baptismallyNamed g → ¬ createdEffect g)
    (earthly : given (giftAt earth))
    (apart : earth ≠ pentecost) :
    (∃ x y, x ≠ y ∧ giftAt x = giftAt y) ∧ given spirit ∧ ¬ (∀ g, given g → createdEffect g) := by
  have personal : given spirit := identity.1 ▸ earthly
  have stable := two_givings_of_the_spirit_need_not_be_two_personal_gifts earth pentecost spirit giftAt apart identity.1 identity.2
  exact ⟨stable,personal,the_personal_gift_excludes_a_created_effects_only_account spirit given createdEffect personal (divinity spirit profession)⟩

/-- I.14. The gift fills all by power yet is participated in only by the just. Its divine simplicity and undivided presence are compatible with this distinction of recipients. SCTA pll1d14c2-d1e3553. -/
theorem ambroses_universal_presence_and_restricted_participation_do_not_assign_the_same_extension_to_power_and_sanctifying_communion {Recipient : Type}
    (justPerson other : Recipient)
    (present just participates : Recipient → Prop)
    (power : ∀ p, present p)
    (restriction : ∀ p, participates p → just p)
    (reception : participates justPerson)
    (otherCase : ¬ just other) :
    (present justPerson ∧ participates justPerson ∧ just justPerson) ∧ (present other ∧ ¬ participates other) ∧ justPerson ≠ other ∧ ¬ (∀ p, present p → participates p) := by
  have injustice := fun part => otherCase (restriction other part)
  exact ⟨⟨power _,reception,restriction _ reception⟩,⟨power _,injustice⟩,fun same => otherCase (same ▸ restriction _ reception),fun all => injustice (all _ (power _))⟩

/-- I.14. Psalm 103 calls the angels spirits while apostles and prophets receive the same unique Spirit of God. These two quantifiers over spirits must not be conflated. SCTA pll1d14c2-d1e3513. -/
theorem different_created_spirits_and_an_undivided_spirit_of_god_are_compatible_with_the_apostles_and_prophets_receiving_one_gift {Spirit Recipient : Type}
    (angel otherAngel divineSpirit : Spirit)
    (apostle prophet : Recipient)
    (spirit titled : Spirit → Prop)
    (received : Recipient → Spirit)
    (angels : spirit angel ∧ spirit otherAngel ∧ angel ≠ otherAngel)
    (unique : ∀ x, titled x ↔ x = divineSpirit)
    (one : titled (received apostle) ∧ titled (received prophet)) :
    received apostle = received prophet ∧ ¬ (∀ x y, spirit x → spirit y → x = y) ∧ (∀ x y, titled x → titled y → x = y) := by
  have uniqueness : ∀ x y, titled x → titled y → x = y := fun x y hx hy => ((unique x).1 hx).trans ((unique y).1 hy).symm
  exact ⟨uniqueness _ _ one.1 one.2,fun all => angels.2.2 (all _ _ angels.1 angels.2.1),uniqueness⟩

/-- I.14. Augustine’s gift equal to the giver defeats inferring inferiority from being sent or bestowed. The divine comparison is indexed to the sender, not the many recipients. SCTA pll1d14c2-d1e3649. -/
theorem a_gift_equal_to_its_divine_giver_falsifies_inferiority_from_being_given_or_sent {Person : Type}
    (father son spirit : Person)
    (degree : Person → Nat)
    (sends gives : Person → Person → Prop)
    (mission : sends father spirit ∧ sends son spirit)
    (donation : gives son spirit)
    (equality : degree father = degree son ∧ degree son = degree spirit) :
    (degree spirit = degree father ∧ degree spirit = degree son) ∧ ¬ (∀ p q, sends p q → degree q < degree p) ∧ ¬ (∀ p q, gives p q → degree q < degree p) := by
  have same := equality.1.trans equality.2
  exact ⟨⟨same.symm,equality.2.symm⟩,fun h => (Nat.lt_irrefl _) (same ▸ h father spirit mission.1),fun h => (Nat.lt_irrefl _) (equality.2 ▸ h son spirit donation)⟩

/-- I.14. Simon’s request and the Acts narrative distinguish reception upon imposition of hands from authority to confer the divine gift. The apostles pray for a recipient. SCTA pll1d14c3-d1e3480. -/
theorem simons_request_for_reception_at_his_hands_does_not_grant_the_minister_authority_to_give_the_spirit {Agent : Type}
    (minister recipient : Agent)
    (receivesSpirit divine : Agent → Prop)
    (petitions bestows laysHands : Agent → Agent → Prop)
    (prayer : petitions minister recipient)
    (gift : receivesSpirit recipient)
    (authority : ∀ p q, bestows p q → divine p)
    (human : ¬ divine minister)
    (sign : laysHands minister recipient) :
    (∃ p, petitions minister p ∧ receivesSpirit p ∧ ¬ bestows minister p) ∧ (∃ p q, laysHands p q ∧ receivesSpirit q ∧ ¬ bestows p q) := by
  have request := minister_petitions_for_the_personal_gift minister recipient receivesSpirit divine petitions bestows prayer gift authority human
  exact ⟨request,⟨minister,recipient,sign,gift,fun h => human (authority _ _ h)⟩⟩

/-- I.14. Acts 2:33 is used to distinguish receiving as human and outpouring as divine in one Christ. Created recipients can invoke the giver but their own reception is not enough to confer that authority. SCTA pll1d14c3-d1e3533. -/
theorem christs_reception_and_outpouring_have_different_grounds_while_the_human_recipient_can_invoke_the_divine_giver {Agent Nature : Type}
    (christ minister : Agent)
    (human divine : Nature)
    (receivesAs poursAs : Agent → Nature → Prop)
    (invokes : Agent → Prop)
    (christology : receivesAs christ human ∧ poursAs christ divine)
    (humanCase : receivesAs minister human ∧ invokes minister)
    (restriction : ¬ poursAs minister divine) :
    (receivesAs christ human ∧ poursAs christ divine) ∧ (∃ p, receivesAs p human ∧ invokes p ∧ ¬ poursAs p divine) ∧ ¬ (∀ p, receivesAs p human → poursAs p divine) ∧ christ ≠ minister := by
  exact ⟨christology,⟨minister,humanCase.1,humanCase.2,restriction⟩,fun all => restriction (all minister humanCase.1),fun same => restriction (same ▸ christology.2)⟩

/-- I.14. The Master reads Paul as the minister in Galatians 3:5. The distinct divine agency explains visible signs among his hearers without making him the authoritative giver. SCTA pll1d14c3-d1e3557. -/
theorem the_galatians_receiving_the_spirit_upon_pauls_preaching_can_be_attributed_to_ministry_without_the_apostle_sending_him {Agent Hearer : Type}
    (paul god : Agent)
    (galatian : Hearer)
    (preaches gives sends : Agent → Hearer → Prop)
    (accepts sign : Hearer → Prop)
    (preaching : preaches paul galatian)
    (believer : accepts galatian)
    (manifest : ∀ h, preaches paul h → accepts h → sign h)
    (divineGift : gives god galatian)
    (authority : ∀ p h, sends p h → p = god)
    (distinct : paul ≠ god) :
    (preaches paul galatian ∧ sign galatian ∧ gives god galatian) ∧ ¬ sends paul galatian ∧ ¬ (∀ p h, preaches p h → sign h → sends p h) := by
  have seen := manifest _ preaching believer
  have denied : ¬ sends paul galatian := fun strong => distinct (authority paul galatian strong)
  exact ⟨⟨preaching,seen,divineGift⟩,denied,fun h => denied (h _ _ preaching seen)⟩

/-- I.14. The risen Christ’s breathing is read as a sign of the Spirit from the Son, while Luke’s healing is an effect attributed to the power going out from him. Witnessing a healing does not make the healed person the source of the gift. SCTA pll1d14c1-d1e3517. -/
theorem the_risen_sons_breath_and_the_healing_power_in_luke_are_two_witnesses_whose_signs_and_effects_remain_distinct {Person Sign : Type}
    (father son patient : Person)
    (breath : Sign)
    (fromSource healed : Person → Prop)
    (makes signifies : Person → Sign → Prop)
    (ofFather : fromSource father)
    (visible : makes son breath)
    (interpretive : signifies son breath)
    (meaning : ∀ p s, makes p s → signifies p s → fromSource p)
    (distinct : son ≠ father)
    (effect : healed patient)
    (recipient : ¬ fromSource patient) :
    (fromSource father ∧ fromSource son) ∧ ¬ (∀ p, fromSource p → p = father) ∧ (∃ p, healed p ∧ ¬ fromSource p) := by
  have signification := the_sons_breathing_as_a_sign_of_procession_adds_a_premise_to_the_wording_about_the_father father son breath fromSource makes signifies ofFather visible interpretive meaning distinct
  exact ⟨signification.1,signification.2,⟨patient,effect,recipient⟩⟩

end Lombard
