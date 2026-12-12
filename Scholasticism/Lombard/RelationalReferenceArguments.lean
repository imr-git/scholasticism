import Scholasticism.Lombard.PredicationArguments
namespace Lombard

/-- I.27.3–4. The Son is Word and the consubstantial Father is not personally Word. -/
theorem the_personal_term_word_is_not_distributed_with_the_essence {Person Nature : Type}
    (father son : Person)
    (word : Person → Prop)
    (nature : Person → Nature)
    (sonWord : word son)
    (notFather : ¬ word father)
    (shared : nature son = nature father) :
    ¬ (∀ p q, nature p = nature q → word p → word q) := by
  intro transfer
  exact notFather (transfer son father shared sonWord)

/-- I.27.2. The supposition removes the personal designation which the names supply. -/
theorem a_name_designating_a_bearer_cannot_be_a_property_only_sign {Name : Type}
    (fatherName : Name)
    (propertyOnly designatesBearer : Name → Prop)
    (reference : designatesBearer fatherName)
    (onlyProperty : ∀ n, propertyOnly n → ¬ designatesBearer n) :
    ¬ propertyOnly fatherName := by
  exact fun h => onlyProperty fatherName h reference

/-- I.28.1. The human begetter can himself have been begotten. -/
theorem a_begotten_human_begetter_separates_paternity_from_innascibility {Person : Type}
    (humanFather : Person)
    (begets wasBegotten : Person → Prop)
    (parent : begets humanFather)
    (birth : wasBegotten humanFather) :
    ¬ (∀ p, begets p → ¬ wasBegotten p) := by
  intro entails
  exact entails humanFather parent birth

/-- I.28.4–5. Arian inference from unbegotten and begotten confuses personal opposition with substance. -/
theorem opposite_relational_birth_predicates_do_not_force_distinct_substances {Person Nature : Type}
    (father son : Person)
    (born : Person → Prop)
    (nature : Person → Nature)
    (fatherUnborn : ¬ born father)
    (sonBorn : born son)
    (shared : nature father = nature son) :
    ¬ (∀ a b, ¬ born a → born b → nature a ≠ nature b) := by
  intro separates
  exact separates father son fatherUnborn sonBorn shared

/-- I.29.2–3. The Spirit shares creative agency without giving origin to a divine person. -/
theorem principle_of_a_creature_need_not_be_principle_of_a_divine_person {Being : Type}
    (spirit creature : Being)
    (divine : Being → Prop)
    (originates : Being → Being → Prop)
    (creation : originates spirit creature)
    (noDivineOrigin : ∀ x, divine x → ¬ originates spirit x) :
    (∃ x, originates spirit x) ∧ ¬ (∃ x, divine x ∧ originates spirit x) := by
  refine ⟨⟨creature, creation⟩, ?_⟩
  rintro ⟨x, personal, source⟩
  exact noDivineOrigin x personal source

/-- I.30.1, Quod Deus dicitur refugium. Distinguish the new application of a relative title from change in the refuge. -/
theorem a_new_title_of_refuge_can_arise_from_the_dependents_change {State : Type}
    (before after : State)
    (refugeOfThisPerson : State → Prop)
    (intrinsicAlteration : Prop)
    (former : ¬ refugeOfThisPerson before)
    (later : refugeOfThisPerson after)
    (unchanged : ¬ intrinsicAlteration) :
    ¬ (((¬ refugeOfThisPerson before) ∧ refugeOfThisPerson after) → intrinsicAlteration) := by
  intro everyNewTitle
  exact unchanged (everyNewTitle ⟨former, later⟩)

/-- I.30 c.2. Lombard resumes I.18 c.6 and distinguishes the title given from an intrinsic self-relation. SCTA pll1d30c2-d1e3504. -/
theorem the_deferred_self_relation_rule_fails_for_an_intrinsic_relation_even_when_the_gift_title_is_relative {Person : Type}
    (spirit recipient : Person)
    (gives intrinsic : Person → Person → Prop)
    (giftTitle : Person → Person → Prop)
    (selfGiving : gives spirit spirit)
    (noIntrinsic : ¬ intrinsic spirit spirit)
    (received : giftTitle spirit recipient) :
    giftTitle spirit recipient ∧ ¬ (∀ giver gift, gives giver gift → intrinsic gift giver) := by
  refine ⟨received, ?_⟩
  intro transfer
  exact noIntrinsic (the_deferred_argument_from_self_giving_yields_a_self_relation spirit gives intrinsic selfGiving transfer)

/-- I.28 c.6. Distinguish the personal referent of the compound expression and the essential sense of its substantive. SCTA pll1d28c6-d1e3532. -/
theorem born_wisdom_can_denominate_the_begotten_person_while_wisdom_itself_is_essential {Person Nature Expression : Type}
    (father son : Person)
    (bornWisdom word : Expression)
    (refers : Expression → Person)
    (nature : Person → Nature)
    (wise : Nature → Prop)
    (begotten : Person → Prop)
    (first : refers bornWisdom = son)
    (second : refers word = son)
    (birth : begotten son)
    (common : nature son = nature father)
    (wisdom : wise (nature son))
    (ungenerated : ¬ begotten father) :
    refers bornWisdom = refers word ∧ begotten (refers bornWisdom) ∧ wise (nature father) ∧ ¬ (∀ x, wise (nature x) → begotten x) := by
  have shared : wise (nature father) := common ▸ wisdom
  have born : begotten (refers bornWisdom) := first.symm ▸ birth
  exact ⟨first.trans second.symm, born, shared, fun rule => ungenerated (rule father shared)⟩

/-- I.29 c.3. The same generation grounds the two relative descriptions of the Father toward this Son. SCTA pll1d29c3-d1e3528. -/
theorem paternity_and_principle_have_the_same_ground_in_the_generation_of_the_son {Person : Type}
    (father son : Person)
    (begets isFatherOf principleOf : Person → Person → Prop)
    (generation : begets father son)
    (fatherhood : ∀ x y, begets x y → isFatherOf x y)
    (origin : ∀ x y, begets x y → principleOf x y) :
    ∃ x y, begets x y ∧ isFatherOf x y ∧ principleOf x y := by
  exact ⟨father, son, generation, fatherhood father son generation, origin father son generation⟩

/-- I.27 c.1. The proposal that every bearer of the predicate Father begets is tested against a supposition about divine nature. SCTA pll1d27c1-d1e3507. -/
theorem the_objectors_essential_subject_blocks_unrestricted_substitution_of_father_for_begets {Subject : Type}
    (essence : Subject)
    (calledFather begets : Subject → Prop)
    (firstPremise : calledFather essence)
    (secondPremise : ¬ begets essence) :
    ¬ (∀ x, calledFather x → begets x) ∧ ¬ (∀ x, calledFather x ↔ begets x) := by
  have oneWay : ¬ (∀ x, calledFather x → begets x) := fun rule => secondPremise (rule essence firstPremise)
  exact ⟨oneWay, fun equivalence => oneWay (fun x h => (equivalence x).1 h)⟩

/-- I.28. Augustine argues through the negative particle, prior to the distinct question about the Spirit in c.2. SCTA pll1d28c1-d1e3537. -/
theorem negating_the_relative_terms_begotten_and_son_preserves_their_equivalence_and_the_reference_to_a_begetter {Person : Type}
    (born son unbegotten : Person → Prop)
    (fromBegetter : Person → Person → Prop)
    (personalSense : ∀ p, born p ↔ son p)
    (origin : ∀ p, born p ↔ ∃ q, fromBegetter p q)
    (negativeSense : ∀ p, unbegotten p ↔ ¬ born p) :
    ∀ p, (unbegotten p ↔ ¬ son p) ∧ (unbegotten p ↔ ¬ (∃ q, fromBegetter p q)) := by
  intro p
  constructor
  · exact (negativeSense p).trans (not_congr (personalSense p))
  · exact (negativeSense p).trans (not_congr (origin p))

/-- I.30. Augustine answers the objection from the lack of a time preceding the creation of time with a human being beginning within time. SCTA pll1d30c1-d1e3544. -/
theorem a_later_created_subject_suffices_for_a_temporally_new_lordship_even_if_time_itself_did_not_begin_in_time {Time Person : Type}
    (earlier later : Time)
    (human : Person)
    (existsAt lordOf : Person → Time → Prop)
    (absent : ¬ existsAt human earlier)
    (created : existsAt human later)
    (subject : ∀ p t, lordOf p t → existsAt p t)
    (rule : ∀ p t, existsAt p t → lordOf p t) :
    (¬ lordOf human earlier ∧ lordOf human later) ∧ earlier ≠ later := by
  have formerly : ¬ lordOf human earlier := fun relation => absent (subject human earlier relation)
  exact ⟨⟨formerly, rule human later created⟩, fun same => absent (same ▸ created)⟩

/-- I.30. Augustine compares the role of a coin as price or pledge with the willingness to love in the case of friendship. SCTA pll1d30c1-d1e3544. -/
theorem the_coin_and_the_friend_distinguish_a_new_external_role_from_a_new_intrinsic_disposition {Time Form Will : Type}
    (before after : Time)
    (coinForm : Time → Form)
    (isPrice friend : Time → Prop)
    (disposition : Time → Will)
    (sameCoin : coinForm before = coinForm after)
    (formerPrice : ¬ isPrice before)
    (price : isPrice after)
    (formerFriendship : ¬ friend before)
    (friendship : friend after)
    (newLove : ∀ a b, ¬ friend a → friend b → disposition a ≠ disposition b) :
    (isPrice after ∧ ¬ isPrice before ∧ coinForm before = coinForm after) ∧ (disposition before ≠ disposition after) ∧ ¬ (∀ a b, ¬ isPrice a → isPrice b → coinForm a ≠ coinForm b) := by
  exact ⟨⟨price, formerPrice, sameCoin⟩, newLove before after formerFriendship friendship, fun all => all before after formerPrice price sameCoin⟩

/-- I.29. Lombard construes Hilary’s language of beginning as personal origin, safeguarding coeternity. SCTA pll1d29c3-d1e3558. -/
theorem a_principle_from_a_principle_can_be_coeternal_with_the_unbegotten_source {Person : Type}
    (father son : Person)
    (everlasting born unbegotten : Person → Prop)
    (fromPerson : Person → Person → Prop)
    (origin : fromPerson son father)
    (coeternal : everlasting son)
    (generation : born son)
    (unbegottenFather : unbegotten father)
    (opposition : ∀ p, unbegotten p → ¬ born p) :
    (fromPerson son father ∧ father ≠ son) ∧ ¬ (∀ p, everlasting p → unbegotten p) := by
  have distinction := eternity_of_a_begotten_son_excludes_identifying_eternity_with_being_unbegotten son everlasting born unbegotten coeternal generation opposition
  exact ⟨⟨origin, fun equal => opposition son (equal ▸ unbegottenFather) generation⟩, distinction⟩

/-- I.28. Lombard draws a limited rule about when a contested optional term may be used from Ambrose’s refusal to offer it to his objectors. SCTA pll1d28c4-d1e3530. -/
theorem prudent_silence_about_an_optional_title_is_compatible_with_its_licit_use {Occasion : Type}
    (dispute instruction : Occasion)
    (obliged permitted : Occasion → Prop)
    (misused fitting : Occasion → Prop)
    (disputation : misused dispute)
    (audience : fitting instruction)
    (discretion : ∀ occasion, misused occasion → ¬ obliged occasion)
    (liberty : ∀ occasion, fitting occasion → permitted occasion) :
    ¬ (∀ occasion, obliged occasion) ∧ ¬ (∀ occasion, ¬ permitted occasion) ∧ (∃ occasion, misused occasion ∧ ¬ obliged occasion) ∧ (∃ occasion, fitting occasion ∧ permitted occasion) := by
  have silence := discretion dispute disputation
  have useAllowed := liberty instruction audience
  exact ⟨fun universal => silence (universal dispute), fun forbidden => forbidden instruction useAllowed, ⟨dispute, disputation, silence⟩, ⟨instruction, audience, useAllowed⟩⟩

/-- I.29. Augustine relates the Father’s being principle to his generation of the Son and the Father and Son’s being one principle to the procession of the Spirit. Compare pll1d29c3-d1e3504 and pll1d29c3-d1e3528. SCTA pll1d29c3-d1e3501. -/
theorem generation_and_common_spiration_distinguish_two_relative_grounds_of_being_a_principle {Person Notion : Type}
    (father son spirit : Person)
    (paternity filiation spiration : Notion)
    (bears : Person → Notion → Prop)
    (ground : Person → Person → Notion)
    (personal : ¬ bears son paternity ∧ ¬ bears father filiation)
    (common : bears father spiration ∧ bears son spiration)
    (generation : ground father son = paternity)
    (procession : ground father spirit = spiration ∧ ground son spirit = spiration) :
    ground father son ≠ ground father spirit ∧ ground father spirit = ground son spirit ∧ ground son spirit ≠ filiation := by
  have separation := common_spiration_excludes_two_private_notions father son spiration paternity filiation bears common.1 common.2 personal.1 personal.2
  exact ⟨fun same => separation.1 (procession.1.symm.trans (same.symm.trans generation)), procession.1.trans procession.2.symm, fun same => separation.2 (procession.2.symm.trans same)⟩

/-- I.27. The Damascene identifies the three distinctive modes of subsistence in one undivided nature. A distinction between two of them already rules out determining a mode solely from the common nature. SCTA pll1d27c3-d1e3532. -/
theorem the_three_distinct_modes_of_subsistence_do_not_factor_through_the_one_common_nature {Person Nature Mode : Type}
    (father son spirit : Person)
    (nature : Person → Nature)
    (mode : Person → Mode)
    (modes : mode father ≠ mode son ∧ mode son ≠ mode spirit ∧ mode father ≠ mode spirit)
    (common : nature father = nature son ∧ nature son = nature spirit) :
    (father ≠ son ∧ son ≠ spirit ∧ father ≠ spirit) ∧ (nature father = nature spirit) ∧ ¬ (∃ determine : Nature → Mode, ∀ p, determine (nature p) = mode p) := by
  have first := different_personal_properties_require_distinct_bearers father son mode modes.1
  have second := different_personal_properties_require_distinct_bearers son spirit mode modes.2.1
  have third := different_personal_properties_require_distinct_bearers father spirit mode modes.2.2
  refine ⟨⟨first, second, third⟩, common.1.trans common.2, ?_⟩
  rintro ⟨determine, computes⟩
  exact modes.1 ((computes father).symm.trans ((congrArg determine common.1).trans (computes son)))

/-- I.27. The eternal Word has what the Father has naturally in virtue of consubstantiality, while the Word is distinguished in personal relation and by the mode of birth. SCTA pll1d27c3-d1e3519. -/
theorem consubstantiality_transfers_every_natural_attribute_without_transferring_the_mode_of_being_born {Person Nature Attribute : Type}
    (father son : Person)
    (nature : Person → Nature)
    (fits : Attribute → Nature → Prop)
    (possesses : Person → Attribute → Prop)
    (word timeless : Person → Prop)
    (oneNature : nature son = nature father)
    (natural : ∀ p a, possesses p a ↔ fits a (nature p))
    (birth : word son)
    (fatherhood : ¬ word father)
    (eternal : timeless son) :
    (timeless son ∧ (∀ a, possesses son a ↔ possesses father a)) ∧ ¬ (∀ p q, nature p = nature q → word p → word q) := by
  have retained := the_personal_term_word_is_not_distributed_with_the_essence father son word nature birth fatherhood oneNature
  refine ⟨⟨eternal, ?_⟩, retained⟩
  intro a
  exact (natural son a).trans ((show fits a (nature son) ↔ fits a (nature father) from oneNature ▸ Iff.rfl).trans (natural father a).symm)

/-- I.27. In the Damascenes Christological setting, the three hypostases retain their proper modes in the one nature and the two natures preserve their natural characteristics in one hypostasis. A common bearer cannot by itself erase the characteristic difference. SCTA pll1d27c3-d1e3504. -/
theorem the_common_bearer_of_the_two_natures_of_christ_does_not_erode_their_distinctive_natural_properties {Nature Person Trait : Type}
    (divinity humanity : Nature)
    (word : Person)
    (inPerson : Nature → Person)
    (mark : Nature → Trait)
    (union : inPerson divinity = word ∧ inPerson humanity = word)
    (properties : mark divinity ≠ mark humanity) :
    (divinity ≠ humanity ∧ inPerson divinity = inPerson humanity) ∧ ¬ (∀ n m, inPerson n = inPerson m → mark n = mark m) := by
  have same := union.1.trans union.2.symm
  have distinct : divinity ≠ humanity := fun collapsed => properties (congrArg mark collapsed)
  exact ⟨⟨distinct, same⟩, fun transfer => properties (transfer divinity humanity same)⟩

/-- I.28. Augustine contrasts the birth marked by the adjective with wisdom said essentially. His inference to one wisdom is from one essence, while the personally related bearers remain distinguishable. SCTA pll1d28c6-d1e3504. -/
theorem one_essential_wisdom_can_be_predicated_of_the_distinct_relatives_named_by_begotten_wisdom {Person Nature : Type}
    (father son : Person)
    (nature wisdom : Person → Nature)
    (fromPerson : Person → Person → Prop)
    (oneEssence : nature son = nature father)
    (simplicity : ∀ p, wisdom p = nature p)
    (origin : fromPerson son father)
    (noSelf : ∀ p, ¬ fromPerson p p) :
    (wisdom son = wisdom father ∧ fromPerson son father) ∧ (∃ p q, fromPerson p q ∧ wisdom p = wisdom q ∧ p ≠ q) ∧ ¬ (∀ p q, wisdom p = wisdom q → ¬ fromPerson p q) := by
  have oneWisdom := (simplicity son).trans (oneEssence.trans (simplicity father).symm)
  have personal := two_personal_bearers_can_be_named_wisdom_from_wisdom_under_one_essential_predication father son wisdom fromPerson origin noSelf oneWisdom
  exact ⟨⟨oneWisdom, origin⟩, personal⟩

/-- I.28. The objector reads the born predicate as concerning the one essential wisdom itself. Lombard invokes his earlier exclusion of generation of the divine essence. The resulting relation would be self-generation. SCTA pll1d28c6-d1e3526. -/
theorem an_essential_wisdom_begotten_by_the_same_essential_wisdom_would_require_self_generation {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (personalOrigin : Person → Person → Prop)
    (producesNature : Nature → Nature → Prop)
    (generation : personalOrigin father son)
    (one : nature father = nature son)
    (noSelf : ∀ n, ¬ producesNature n n) :
    (personalOrigin father son ∧ ¬ producesNature (nature father) (nature son)) ∧ ¬ (∀ p q, personalOrigin p q → producesNature (nature p) (nature q)) := by
  have excluded := substituting_the_same_reality_for_its_begetter_would_give_self_generation (nature father) (nature son) producesNature one noSelf
  exact ⟨⟨generation, excluded⟩, fun transfer => excluded (transfer father son generation)⟩

/-- I.28. Lombard returns from the compound expression to the I.27 contrast between a personal name and an abstract property. The bearer referred to is the born person who is wise by the common nature. SCTA pll1d28c6-d1e3532. -/
theorem the_begotten_wisdom_expression_preserves_both_the_subsisting_bearer_and_the_property {Person Nature Expression : Type}
    (father son : Person)
    (bornWisdom word : Expression)
    (refers : Expression → Person)
    (nature : Person → Nature)
    (wise : Nature → Prop)
    (begotten : Person → Prop)
    (namesBearer abstractsPropertyOnly : Expression → Prop)
    (first : refers bornWisdom = son)
    (second : refers word = son)
    (birth : begotten son)
    (common : nature son = nature father)
    (wisdom : wise (nature son))
    (unbegotten : ¬ begotten father)
    (designation : ∀ e, refers e = son → namesBearer e)
    (abstraction : ∀ e, abstractsPropertyOnly e → ¬ namesBearer e) :
    (refers bornWisdom = refers word ∧ begotten (refers bornWisdom)) ∧ (wise (nature father) ∧ ¬ abstractsPropertyOnly bornWisdom) := by
  have reading := born_wisdom_can_denominate_the_begotten_person_while_wisdom_itself_is_essential father son bornWisdom word refers nature wise begotten first second birth common wisdom unbegotten
  have bearer := a_name_designating_a_bearer_cannot_be_a_property_only_sign bornWisdom abstractsPropertyOnly namesBearer (designation bornWisdom first) abstraction
  exact ⟨⟨reading.1, reading.2.1⟩, reading.2.2.1, bearer⟩

/-- I.27. Augustine names the Son alone the Image of the Father. The Father stands as the term of the relation. The relation is not reciprocal and the title cannot be distributed by their common nature. SCTA pll1d27c3-d1e3581. -/
theorem the_fathers_being_the_original_of_the_image_does_not_make_him_a_second_image {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (imageOf : Person → Person → Prop)
    (witness : imageOf son father)
    (roles : ∀ i p, imageOf i p → i = son ∧ p = father)
    (distinct : father ≠ son)
    (shared : nature son = nature father) :
    (imageOf son father ∧ ¬ (∃ p, imageOf father p)) ∧ ¬ (∃ p, imageOf p p) ∧ ¬ (∀ p q, nature p = nature q → (∃ original, imageOf p original) → (∃ original, imageOf q original)) := by
  have noFather : ¬ (∃ p, imageOf father p) := by
    rintro ⟨p, im⟩
    exact distinct (roles father p im).1
  have noSelf : ¬ (∃ p, imageOf p p) := by
    rintro ⟨p, im⟩
    have who := roles p p im
    exact distinct (who.2.symm.trans who.1)
  have transfer := the_personal_term_word_is_not_distributed_with_the_essence father son (fun p => ∃ original, imageOf p original) nature ⟨father, witness⟩ noFather shared
  exact ⟨⟨witness, noFather⟩, noSelf, transfer⟩

/-- I.27. Augustine compares being begotten with being Son, and the reference of begetter to begotten with that of father to son. The two active terms and their two correlatives signify one directed origin. SCTA pll1d27c3-d1e3552. -/
theorem the_terms_father_and_begetter_reverse_the_reference_of_son_and_begotten_without_changing_the_two_persons {Person : Type}
    (father son : Person)
    (begets fatherOf sonOf begottenOf : Person → Person → Prop)
    (generation : begets father son)
    (origin : ∀ p c, fatherOf p c ↔ begets p c)
    (sonship : ∀ c p, sonOf c p ↔ fatherOf p c)
    (passiveTitle : ∀ c p, begottenOf c p ↔ begets p c)
    (asymmetry : ∀ p c, begets p c → ¬ begets c p) :
    (fatherOf father son ∧ sonOf son father ∧ begottenOf son father) ∧ (∀ c p, sonOf c p ↔ begottenOf c p) ∧ ¬ sonOf father son := by
  have named := fun c p => (sonship c p).trans ((origin p c).trans (passiveTitle c p).symm)
  have paternal := (origin father son).2 generation
  exact ⟨⟨paternal, (sonship son father).2 paternal, (passiveTitle son father).2 generation⟩, named, fun reverse => asymmetry father son generation ((origin son father).1 ((sonship father son).1 reverse))⟩

/-- I.27. Lombard explains that Image, Word, and Son designate the bearer by one notion, while wisdom belongs to what he is. The positive predication of wisdom for both persons does not turn the personal name Image into an essential predicate. SCTA pll1d27c3-d1e3663. -/
theorem wisdom_can_be_common_to_the_original_and_his_image_although_the_relative_title_cannot_be_an_essential_name {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (imageOf : Person → Person → Prop)
    (wiseIn : Nature → Prop)
    (witness : imageOf son father)
    (roles : ∀ i p, imageOf i p → i = son ∧ p = father)
    (distinct : father ≠ son)
    (shared : nature son = nature father)
    (wisdom : wiseIn (nature son)) :
    (wiseIn (nature son) ∧ wiseIn (nature father)) ∧ ¬ (∃ naturalTitle : Nature → Prop, ∀ p, (∃ original, imageOf p original) ↔ naturalTitle (nature p)) := by
  have image := the_fathers_being_the_original_of_the_image_does_not_make_him_a_second_image father son nature imageOf witness roles distinct shared
  refine ⟨⟨wisdom, shared ▸ wisdom⟩, ?_⟩
  rintro ⟨title, onNature⟩
  have sonImage : ∃ original, imageOf son original := ⟨father, image.1.1⟩
  have atFather : title (nature father) := shared ▸ (onNature son).1 sonImage
  exact image.1.2 ((onNature father).2 atFather)

/-- I.28. The personal use of Image has an original, while the image of Genesis refers to the one divine model of human creation. Father and Son share the latter without becoming two personal images. SCTA pll1d28c7-d1e3501. -/
theorem the_common_model_of_human_creation_can_belong_to_the_father_and_the_son_while_only_the_son_is_the_personal_image {Person Nature : Type}
    (father son : Person)
    (model : Nature)
    (nature : Person → Nature)
    (imageOf : Person → Person → Prop)
    (sonImage : imageOf son father)
    (roles : ∀ i p, imageOf i p → i = son ∧ p = father)
    (distinct : father ≠ son)
    (fatherModel : nature father = model)
    (sonModel : nature son = model) :
    (nature father = model ∧ nature son = model) ∧ (imageOf son father ∧ ¬ (∃ p, imageOf father p)) ∧ ¬ (∀ p, nature p = model → ∃ original, imageOf p original) := by
  have name := the_fathers_being_the_original_of_the_image_does_not_make_him_a_second_image father son nature imageOf sonImage roles distinct (sonModel.trans fatherModel.symm)
  exact ⟨⟨fatherModel, sonModel⟩, name.1, fun all => name.1.2 (all father fatherModel)⟩

/-- I.28. The confession called Augustinian considers the singular image and plural our in Genesis. Fulgentius explicitly rules out one image of three unequal natures. The condition about unequal natures is required to get the negative conclusion from the common image. SCTA pll1d28c7-d1e3504. -/
theorem fulgentiuss_singular_image_excludes_unequal_divine_natures_with_the_added_premise_about_their_exemplars {Person Nature Model : Type}
    (father son spirit : Person)
    (common : Model)
    (nature : Person → Nature)
    (exemplar : Person → Model)
    (unequal : Nature → Nature → Prop)
    (three : father ≠ son ∧ father ≠ spirit ∧ son ≠ spirit)
    (one : exemplar father = common ∧ exemplar son = common ∧ exemplar spirit = common)
    (pluralImages : ∀ p q, unequal (nature p) (nature q) → exemplar p ≠ exemplar q) :
    (father ≠ son ∧ father ≠ spirit ∧ son ≠ spirit) ∧ (¬ unequal (nature father) (nature son) ∧ ¬ unequal (nature father) (nature spirit) ∧ ¬ unequal (nature son) (nature spirit)) := by
  have exclude : ∀ p q, exemplar p = common → exemplar q = common → ¬ unequal (nature p) (nature q) := by
    intro p q a b apart
    exact pluralImages p q apart (a.trans b.symm)
  exact ⟨three, exclude father son one.1 one.2.1, exclude father spirit one.1 one.2.2, exclude son spirit one.2.1 one.2.2⟩

/-- I.28. Hilary argues against an interlocutor who would distinguish a true God from a false or merely named god in Genesis 1:26. One common exemplar and the incompatibility of true and false divinity sharing it exclude that proposed division. SCTA pll1d28c7-d1e3517. -/
theorem hilarys_common_exemplar_excludes_reading_the_one_addressed_in_genesis_as_god_in_name_only {Person Model : Type}
    (speaker addressed : Person)
    (model : Person → Model)
    (trueGod nominalGod : Person → Prop)
    (first : trueGod speaker)
    (common : model speaker = model addressed)
    (incompatible : ∀ x y, trueGod x → nominalGod y → model x ≠ model y)
    (alternatives : trueGod addressed ∨ nominalGod addressed) :
    (trueGod speaker ∧ trueGod addressed) ∧ ¬ nominalGod addressed := by
  have excluded : ¬ nominalGod addressed := fun h => incompatible speaker addressed first h common
  have second := alternatives.elim id (fun h => (excluded h).elim)
  exact ⟨⟨first, second⟩, excluded⟩

/-- I.28. Before solving the question about the three titles of the Son, compare the earlier pair of titles restricted to the Father. The example of a human father who was born separates the two descriptions. The proper divine title Unbegotten is kept distinct from the bare negation used to test their grounds in I.28 cc.1–2, SCTA pll1d28c1-d1e3507. SCTA pll1d28c6-d1e3501. -/
theorem having_one_bearer_in_the_trinity_does_not_by_itself_make_the_grounds_of_two_titles_interchangeable {Person Title : Type}
    (father human : Person)
    (fatherName unbegottenName : Title)
    (denotes : Title → Person)
    (isParent wasBorn : Person → Prop)
    (grounds : Title → Person → Prop)
    (first : denotes fatherName = father)
    (second : denotes unbegottenName = father)
    (paternal : ∀ p, isParent p → grounds fatherName p)
    (negative : ∀ p, grounds unbegottenName p → ¬ wasBorn p)
    (parent : isParent human)
    (birth : wasBorn human) :
    (denotes fatherName = denotes unbegottenName ∧ ¬ (∀ p, grounds fatherName p → grounds unbegottenName p)) ∧ ¬ (∀ s t, denotes s = denotes t → ∀ p, grounds s p ↔ grounds t p) := by
  have witness := a_begotten_human_begetter_separates_paternity_from_innascibility human isParent wasBorn parent birth
  have shared := first.trans second.symm
  have separate : ¬ (∀ p, grounds fatherName p → grounds unbegottenName p) := by
    intro transfer
    apply witness
    intro p h
    exact negative p (transfer p (paternal p h))
  exact ⟨⟨shared,separate⟩,fun all => separate (fun p h => (all fatherName unbegottenName shared p).1 h)⟩

/-- I.28. Augustine on the compound nata sapientia assigns the common relation of Son, Image, and Word to the participle. Wisdom is said of what each person is. Explicitly recover the two-place relations and the different condition for essential predication from the premises of I.27 c.3. SCTA pll1d28c6-d1e3504. -/
theorem the_birth_specified_in_begotten_wisdom_explains_why_word_and_image_have_the_same_personal_reference_although_wisdom_is_common {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (wise : Nature → Prop)
    (imageOf wordOf bornOf : Person → Person → Prop)
    (likeness : imageOf son father)
    (roles : ∀ p q, imageOf p q → p = son ∧ q = father)
    (distinct : father ≠ son)
    (same : nature son = nature father)
    (wisdom : wise (nature son))
    (wordBirth : ∀ p q, wordOf p q ↔ bornOf p q)
    (imageBirth : ∀ p q, imageOf p q ↔ bornOf p q) :
    (∀ p q, (wise (nature p) ∧ bornOf p q) ↔ (wordOf p q ∧ imageOf p q)) ∧ (wise (nature father) ∧ ¬ (∃ q, bornOf father q)) ∧ ¬ (∃ naturalTitle : Nature → Prop, ∀ p, (∃ q, bornOf p q) ↔ naturalTitle (nature p)) := by
  have original := wisdom_can_be_common_to_the_original_and_his_image_although_the_relative_title_cannot_be_an_essential_name father son nature imageOf wise likeness roles distinct same wisdom
  have wiseWhenBorn : ∀ p q, bornOf p q → wise (nature p) := by
    intro p q origin
    have subject := (roles p q ((imageBirth p q).2 origin)).1
    exact subject ▸ wisdom
  refine ⟨?_, ⟨original.1.2, ?_⟩, ?_⟩
  · intro p q
    exact ⟨fun h => ⟨(wordBirth p q).2 h.2, (imageBirth p q).2 h.2⟩,
      fun h => ⟨wiseWhenBorn p q ((wordBirth p q).1 h.1), (wordBirth p q).1 h.1⟩⟩
  · rintro ⟨q, h⟩
    exact distinct (roles father q ((imageBirth father q).2 h)).1
  · rintro ⟨title, adequacy⟩
    apply original.2
    refine ⟨title, ?_⟩
    intro p
    constructor
    · rintro ⟨q, h⟩
      exact (adequacy p).1 ⟨q, (imageBirth p q).1 h⟩
    · intro h
      obtain ⟨q, birth⟩ := (adequacy p).2 h
      exact ⟨q, (imageBirth p q).2 birth⟩

/-- I.28. Augustine’s description with generation removed is a test of what each notion means. Receiving generation and giving generation are directed oppositely. A born human father supplies the positive counterexample in the other direction. No possibility of a divinity without the Son is presupposed. SCTA pll1d28c1-d1e3507. -/
theorem removing_the_outgoing_generation_from_a_description_does_not_change_whether_its_subject_is_described_as_having_a_begetter {Description Person : Type}
    (withChild withoutChild : Description)
    (humanFather : Person)
    (receives gives : Description → Prop)
    (begets born : Person → Prop)
    (unchanged : receives withoutChild ↔ receives withChild)
    (withoutOrigin : ¬ receives withChild)
    (variation : gives withChild ∧ ¬ gives withoutChild)
    (parent : begets humanFather)
    (birth : born humanFather) :
    (¬ receives withChild ∧ ¬ receives withoutChild ∧ withChild ≠ withoutChild) ∧ ¬ (∀ x, ¬ receives x → gives x) ∧ ¬ (∀ x, begets x → ¬ born x) := by
  have noOrigin : ¬ receives withoutChild := fun h => withoutOrigin (unchanged.mp h)
  have distinct : withChild ≠ withoutChild := fun eq => variation.2 (eq ▸ variation.1)
  have reverse := a_begotten_human_begetter_separates_paternity_from_innascibility humanFather begets born parent birth
  exact ⟨⟨withoutOrigin,noOrigin,distinct⟩,fun infer => variation.2 (infer withoutChild noOrigin),reverse⟩

/-- I.28. The contrast between the accepted Latin compound ingenitus and the unavailable infilius concerns word formation. Augustine’s uncontracted non filius remains available and can express the same negative relation. The source gives inimicus and the unavailable invicinus as a further lexical comparison. SCTA pll1d28c1-d1e3537. -/
theorem the_absence_of_a_latin_compound_for_nonson_leaves_its_relative_negation_expressible {Person Form : Type}
    (analytic synthetic unavailable : Form)
    (accepted : Form → Prop)
    (means : Form → Person → Prop)
    (born son unbegotten : Person → Prop)
    (fromBegetter : Person → Person → Prop)
    (custom : accepted analytic ∧ accepted synthetic ∧ ¬ accepted unavailable)
    (birth : ∀ p, born p ↔ son p)
    (origin : ∀ p, born p ↔ ∃ q, fromBegetter p q)
    (negative : ∀ p, unbegotten p ↔ ¬ born p)
    (freeWords : ∀ p, means analytic p ↔ ¬ son p)
    (compound : ∀ p, means synthetic p ↔ unbegotten p) :
    (∀ p, (means analytic p ↔ means synthetic p) ∧ (means analytic p ↔ ¬ (∃ q, fromBegetter p q))) ∧ (accepted synthetic ∧ ¬ accepted unavailable) ∧ (∃ f, accepted f ∧ (∀ p, means f p ↔ ¬ son p)) := by
  have meaning := negating_the_relative_terms_begotten_and_son_preserves_their_equivalence_and_the_reference_to_a_begetter born son unbegotten fromBegetter birth origin negative
  refine ⟨?_,custom.2,⟨analytic,custom.1,freeWords⟩⟩
  intro x
  have viaTitle := (freeWords x).trans (meaning x).1.symm
  exact ⟨viaTitle.trans (compound x).symm,viaTitle.trans (meaning x).2⟩

/-- I.28. The two reported conventions agree that the Spirit is not born and reserve the established title ingenitus for the Father. The first withholds the predicate non-genitus from the Spirit, the second permits it by etymology. Their different rule of predication need not change what either school believes about birth. SCTA pll1d28c2-d1e3506, pll1d28c2-d1e3510. -/
theorem the_two_reported_uses_of_nonbegotten_agree_on_the_spirits_absence_of_birth_and_differ_on_the_scope_of_the_negative_title {Person Usage : Type}
    (father son spirit : Person)
    (narrow broad : Usage)
    (born title : Person → Prop)
    (admits : Usage → Person → Prop)
    (spiritOther : spirit ≠ father)
    (nonbirth : ¬ born spirit)
    (filiation : born son)
    (fatherTitle : title father)
    (reserved : ∀ p, title p → p = father)
    (first : ∀ p, admits narrow p ↔ title p)
    (second : ∀ p, admits broad p ↔ ¬ born p) :
    (¬ born spirit ∧ ¬ title spirit ∧ ¬ admits narrow spirit ∧ admits broad spirit) ∧ (admits narrow father ∧ ¬ admits broad son) ∧ narrow ≠ broad := by
  have noTitle : ¬ title spirit := fun h => spiritOther (reserved spirit h)
  have excluded : ¬ admits narrow spirit := fun h => noTitle ((first spirit).1 h)
  have allowed := (second spirit).2 nonbirth
  have distinct : narrow ≠ broad := fun eq => excluded (eq.symm ▸ allowed)
  exact ⟨⟨nonbirth,noTitle,excluded,allowed⟩,⟨(first father).2 fatherTitle,fun h => (second son).1 h filiation⟩,distinct⟩

/-- I.28. Hilary IV.33 restricts the exclusivity to the property: no other unbegotten person, no other only-begotten person. He adds one divine nature. The two unique subjects defeat the purported inference from either uniqueness to personal solitude. SCTA pll1d28c3-d1e3501. -/
theorem each_unique_property_of_origin_can_belong_to_one_person_while_its_bearer_shares_the_divine_nature_with_another {Person Nature : Type}
    (father son : Person)
    (unborn onlyBegotten born : Person → Prop)
    (nature : Person → Nature)
    (first : unborn father)
    (second : onlyBegotten son)
    (uniqueFirst : ∀ p, unborn p → p = father)
    (uniqueSecond : ∀ p, onlyBegotten p → p = son)
    (origin : ¬ born father ∧ born son)
    (one : nature father = nature son) :
    (father ≠ son ∧ ¬ unborn son ∧ ¬ onlyBegotten father) ∧ (∃ p, p ≠ father ∧ nature p = nature father) ∧ ¬ (∀ p r, ¬ born p → born r → nature p ≠ nature r) ∧ (∃ p, unborn p) ∧ (∃ p, onlyBegotten p) := by
  have distinct : father ≠ son := fun same => origin.1 (same ▸ origin.2)
  have noSplit := opposite_relational_birth_predicates_do_not_force_distinct_substances father son born nature origin.1 origin.2 one
  exact ⟨⟨distinct,(fun h => distinct (uniqueFirst son h).symm),(fun h => distinct (uniqueSecond father h))⟩,⟨son,Ne.symm distinct,one.symm⟩,noSplit,⟨father,first⟩,⟨son,second⟩⟩

/-- I.28. The final sentence of the Master’s Hilary excerpt generalizes the wording in IV.35, where te and tuus designate the anointed one and the one from whom he is. Hilary joins divine titles for both with a further claim about the nature signified. SCTA pll1d28c3-d1e3501. -/
theorem hilarys_reading_of_the_psalms_anointing_distinguishes_the_grammatical_participants_without_supplying_a_second_divinity {Person Nature : Type}
    (anointer anointed : Person)
    (divine : Nature)
    (originates : Person → Person → Prop)
    (nature : Person → Nature)
    (calledGod : Person → Prop)
    (origin : originates anointed anointer)
    (irreflexive : ∀ p, ¬ originates p p)
    (vocative : calledGod anointed)
    (possessive : calledGod anointer)
    (confession : ∀ p, calledGod p → nature p = divine) :
    (anointed ≠ anointer ∧ nature anointed = nature anointer) ∧ ¬ (∀ p q, originates p q → nature p ≠ nature q) ∧ ¬ (∀ p q, calledGod p → calledGod q → p = q) := by
  have distinct : anointed ≠ anointer := by
    intro same
    subst anointer
    exact irreflexive anointed origin
  have one := (confession anointed vocative).trans (confession anointer possessive).symm
  exact ⟨⟨distinct,one⟩,(fun split => split anointed anointer origin one),fun same => distinct (same anointed anointer vocative possessive)⟩

/-- I.28. Ambrose VIII.79–81 answers both a change of terminology and his opponents’ evidential rule. The party that rules out every unwritten expression uses one itself, whereas Hebrews 1:3 supplies Ambrose a witness for substance. This targets a rule about words rather than proving the doctrine from silence. SCTA pll1d28c4-d1e3504. -/
theorem an_objection_prohibiting_all_unwritten_names_applies_its_own_rule_to_the_objections_term_unbegotten {Term : Type}
    (ungenerated substance : Term)
    (usedByObjector usedByRespondent written : Term → Prop)
    (objection : usedByObjector ungenerated)
    (absence : ¬ written ungenerated)
    (reply : usedByRespondent substance)
    (hebrews : written substance) :
    (ungenerated ≠ substance ∧ usedByObjector ungenerated ∧ usedByRespondent substance) ∧ ¬ (∀ w, usedByObjector w → written w) ∧ ¬ (∀ w, usedByRespondent w → ¬ written w) := by
  exact ⟨⟨(fun same => absence (same ▸ hebrews)),objection,reply⟩,(fun rule => absence (rule ungenerated objection)),fun all => all substance reply hebrews⟩

/-- I.28. Lombard explicitly transposes the infinitive and personal term. On his first reading, to be Father and to be Son differ in their personal grounds. In the second, the Father’s being and the Son’s being have the same essential ground, by way of what makes each God. SCTA pll1d28c5-d1e3504. -/
theorem the_same_essential_ground_of_the_fathers_and_the_sons_being_does_not_identify_their_personal_grounds {Person Nature Ground : Type}
    (father son : Person)
    (nature : Person → Nature)
    (necessaryGround : Nature → Ground)
    (groundOfBeing : Person → Ground)
    (personalGround : Person → Ground)
    (one : nature father = nature son)
    (essential : ∀ p, groundOfBeing p = necessaryGround (nature p))
    (difference : personalGround father ≠ personalGround son) :
    (groundOfBeing father = groundOfBeing son ∧ personalGround father ≠ personalGround son ∧ father ≠ son) ∧ ¬ (∀ p r, groundOfBeing p = groundOfBeing r → personalGround p = personalGround r) := by
  have shared := (essential father).trans ((congrArg necessaryGround one).trans (essential son).symm)
  exact ⟨⟨shared,difference,(fun same => difference (congrArg personalGround same))⟩,fun exchange => difference (exchange father son shared)⟩

/-- I.27. Agreement about the property and equivocation about the subject. SCTA pll1d27c1-d1e3520. -/
theorem agreement_on_the_three_properties_under_two_descriptions_is_compatible_with_the_failure_of_unrestricted_predicate_substitution {Person Property Subject : Type}
    (father son spirit : Person)
    (standing origin : Person → Property)
    (essence : Subject)
    (calledFather begets : Subject → Prop)
    (grounds : ∀ p, standing p = origin p)
    (essentialUse : calledFather essence)
    (noGeneration : ¬ begets essence) :
    (standing father = origin father ∧ standing son = origin son ∧ standing spirit = origin spirit) ∧ ¬ (∀ x, calledFather x ↔ begets x) := by
  have limit := the_objectors_essential_subject_blocks_unrestricted_substitution_of_father_for_begets essence calledFather begets essentialUse noGeneration
  exact ⟨⟨grounds father,grounds son,grounds spirit⟩,limit.2⟩

/-- I.27. How the predicate determines the use of its subject. SCTA pll1d27c2-d1e3504. -/
theorem the_personal_name_and_the_bare_relation_can_mark_the_same_origin_without_designating_the_same_kind_of_subject {Name Property : Type}
    (fatherName generation : Name)
    (mark : Name → Property)
    (designates propertyOnly : Name → Prop)
    (same : mark fatherName = mark generation)
    (personal : designates fatherName)
    (bare : ¬ designates generation)
    (exclusive : ∀ n, propertyOnly n → ¬ designates n) :
    fatherName ≠ generation ∧ mark fatherName = mark generation ∧ ¬ propertyOnly fatherName := by
  exact ⟨fun eq => bare (eq ▸ personal),same,a_name_designating_a_bearer_cannot_be_a_property_only_sign fatherName propertyOnly designates personal exclusive⟩

/-- I.27. Distinction without any separation in nature. SCTA pll1d27c3-d1e3532. -/
theorem the_persistence_of_personal_distinction_does_not_make_the_damascenes_three_hypostases_separable {Person Nature Mode : Type}
    (father son spirit : Person)
    (nature : Person → Nature)
    (mode : Person → Mode)
    (separate : Person → Person → Prop)
    (modes : mode father ≠ mode son ∧ mode son ≠ mode spirit ∧ mode father ≠ mode spirit)
    (common : nature father = nature son ∧ nature son = nature spirit)
    (separation : ∀ p q, separate p q → nature p ≠ nature q) :
    (father ≠ son ∧ son ≠ spirit ∧ father ≠ spirit) ∧ (¬ separate father son ∧ ¬ separate son spirit ∧ ¬ separate father spirit) ∧ ¬ (∀ p q, mode p ≠ mode q → separate p q) := by
  have states := the_three_distinct_modes_of_subsistence_do_not_factor_through_the_one_common_nature father son spirit nature mode modes common
  have near : ¬ separate father son := fun h => separation _ _ h common.1
  exact ⟨states.1,⟨near,fun h => separation _ _ h common.2,fun h => separation _ _ h states.2.1⟩,fun all => near (all father son modes.1)⟩

/-- I.27. The common essential predicate within Augustine’s inquiry. SCTA pll1d27c4-d1e3504. -/
theorem one_common_wisdom_and_one_relative_word_do_not_make_the_father_wise_by_a_perfection_received_from_his_son {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (wise : Nature → Prop)
    (word : Person → Prop)
    (getsWisdom beingFrom : Person → Person → Prop)
    (shared : nature son = nature father)
    (wisdom : wise (nature son))
    (sonWord : word son)
    (fatherTitle : ¬ word father)
    (simplicity : getsWisdom father son → beingFrom father son)
    (origin : ¬ beingFrom father son) :
    (wise (nature son) ∧ wise (nature father)) ∧ ¬ (∀ p q, nature p = nature q → word p → word q) ∧ ¬ getsWisdom father son := by
  have different := the_personal_term_word_is_not_distributed_with_the_essence father son word nature sonWord fatherTitle shared
  exact ⟨⟨wisdom,shared ▸ wisdom⟩,different,fun receives => origin (simplicity receives)⟩

/-- I.27. God from God and the direction of origin. SCTA pll1d27c5-d1e3509. -/
theorem a_common_essential_name_can_fill_both_places_in_a_statement_of_origin_even_though_the_whole_statement_does_not_apply_to_both_subjects {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (divine : Nature → Prop)
    (fromPerson : Person → Person → Prop)
    (shared : nature son = nature father)
    (deity : divine (nature son))
    (born : fromPerson son father)
    (noOrigin : ∀ p, ¬ fromPerson father p) :
    (divine (nature father) ∧ divine (nature son)) ∧ fromPerson son father ∧ ¬ (∀ p q, nature p = nature q → fromPerson p father → fromPerson q father) := by
  have directed := god_from_god_has_directed_personal_reference father son nature fromPerson shared born noOrigin
  exact ⟨⟨directed.1 ▸ deity,deity⟩,directed.2.1,fun all => noOrigin father (all son father shared directed.2.1)⟩

/-- I.27. Who is named when God is said to have suffered?. SCTA pll1d27c5-d1e3504. -/
theorem the_name_god_in_statements_of_birth_passion_and_death_identifies_the_incarnate_bearer_without_attributing_his_suffering_to_each_person {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (deity : Nature)
    (born suffered died : Person → Prop)
    (one : nature father = deity ∧ nature son = deity)
    (history : born son ∧ suffered son ∧ died son)
    (fatherHistory : ¬ suffered father) :
    (∃ p, nature p = deity ∧ born p ∧ suffered p ∧ died p) ∧ ¬ (∀ p, nature p = deity → suffered p) ∧ father ≠ son := by
  exact ⟨⟨son,one.2,history⟩,fun all => fatherHistory (all father one.1),fun eq => fatherHistory (eq.symm ▸ history.2.1)⟩

/-- I.27. Why a personal name cannot be repeated on both sides. SCTA pll1d27c5-d1e3531. -/
theorem repeating_one_exclusive_personal_name_at_both_ends_of_origin_fails_where_the_common_essential_name_can_be_repeated {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (light : Nature → Prop)
    (title : Person → Prop)
    (fromPerson : Person → Person → Prop)
    (shared : nature son = nature father)
    (bright : light (nature son))
    (birth : fromPerson son father)
    (unique : ∀ p, title p → p = son)
    (irreflexive : ∀ p, ¬ fromPerson p p) :
    (∃ p q, light (nature p) ∧ light (nature q) ∧ fromPerson p q) ∧ ¬ (∃ p q, title p ∧ title q ∧ fromPerson p q) := by
  refine ⟨⟨son,father,bright,shared ▸ bright,birth⟩,?_⟩
  rintro ⟨p,q,left,right,relation⟩
  have same := (unique p left).trans (unique q right).symm
  exact irreflexive q (same ▸ relation)

/-- I.27. The one good God in Christ’s reply. SCTA pll1d27c5-d1e3560. -/
theorem the_reply_about_the_one_good_god_includes_the_son_and_spirit_even_though_the_fathers_proper_name_identifies_one_subject {Person Nature : Type}
    (father son spirit : Person)
    (deity : Nature)
    (nature : Person → Nature)
    (good : Nature → Prop)
    (paternal : Person → Prop)
    (one : ∀ p, nature p = deity)
    (goodness : good deity)
    (different : father ≠ son ∧ father ≠ spirit)
    (proper : ∀ p, paternal p → p = father) :
    (good (nature father) ∧ good (nature son) ∧ good (nature spirit)) ∧ (¬ paternal son ∧ ¬ paternal spirit) ∧ ¬ (∀ p, good (nature p) → paternal p) := by
  have sharedGood : ∀ p, good (nature p) := fun p => (one p).symm ▸ goodness
  have other : ¬ paternal son := fun h => different.1 (proper son h).symm
  exact ⟨⟨sharedGood _,sharedGood _,sharedGood _⟩,⟨other,fun h => different.2 (proper spirit h).symm⟩,fun all => other (all son (sharedGood son))⟩

/-- I.27. Why Augustine also tests a temporal reading of the creed. SCTA pll1d27c5-d1e3509. -/
theorem a_begetter_who_could_precede_his_son_in_existence_would_not_always_have_the_very_son_through_whom_he_is_father {Time : Type}
    (existsFather existsSon hasSon : Time → Prop)
    (eternal : ∀ t, existsFather t)
    (correlation : ∀ t, existsFather t → hasSon t)
    (actual : ∀ t, hasSon t → existsSon t) :
    (∀ t, existsSon t) ∧ ¬ (∃ t, existsFather t ∧ ¬ existsSon t) := by
  have always : ∀ t, existsSon t := fun t => actual t (correlation t (eternal t))
  exact ⟨always,fun ⟨t,_,absent⟩ => absent (always t)⟩

/-- I.27. What identifies the two accounts of each personal property. SCTA pll1d27c1-d1e3516. -/
theorem the_unique_constitutive_ground_of_each_personal_role_identifies_the_two_accounts_without_making_coextensive_predicates_identical {Person Property Subject : Type}
    (father son spirit : Person)
    (standing origin : Person → Property)
    (groundsRole : Person → Property → Prop)
    (essence : Subject)
    (calledFather begets : Subject → Prop)
    (standingGround : ∀ p, groundsRole p (standing p))
    (originGround : ∀ p, groundsRole p (origin p))
    (unique : ∀ p g h, groundsRole p g → groundsRole p h → g = h)
    (essentialUse : calledFather essence)
    (noGeneration : ¬ begets essence) :
    (∀ p, standing p = origin p) ∧ (standing father = origin father ∧ standing son = origin son ∧ standing spirit = origin spirit) ∧ ¬ (∀ x, calledFather x ↔ begets x) := by
  have same : ∀ p, standing p = origin p := fun p => unique p _ _ (standingGround p) (originGround p)
  have usingGrounds := agreement_on_the_three_properties_under_two_descriptions_is_compatible_with_the_failure_of_unrestricted_predicate_substitution father son spirit standing origin essence calledFather begets same essentialUse noGeneration
  exact ⟨same,usingGrounds⟩

/-- I.28. What a negative relation denies. SCTA pll1d28c1-d1e3537. -/
theorem denial_of_birth_denies_every_begetter_of_the_subject_without_supplying_another_subject_from_whom_he_is_begotten {Person : Type}
    (p : Person)
    (born son unbegotten : Person → Prop)
    (fromBegetter : Person → Person → Prop)
    (personalSense : ∀ x, born x ↔ son x)
    (origin : ∀ x, born x ↔ (∃ y, fromBegetter x y))
    (negativeSense : ∀ x, unbegotten x ↔ ¬ born x)
    (designation : unbegotten p) :
    ¬ son p ∧ (∀ q, ¬ fromBegetter p q) ∧ ¬ (∃ q, ¬ son q ∧ fromBegetter p q) := by
  have meanings := negating_the_relative_terms_begotten_and_son_preserves_their_equivalence_and_the_reference_to_a_begetter born son unbegotten fromBegetter personalSense origin negativeSense p
  have absent := meanings.2.1 designation
  exact ⟨meanings.1.1 designation,fun q h => absent ⟨q,h⟩,fun ⟨q,_,h⟩ => absent ⟨q,h⟩⟩

/-- I.28. The Spirit as a test of the scope of non-begotten. SCTA pll1d28c2-d1e3510. -/
theorem the_procession_of_the_spirit_shows_why_the_denial_of_birth_need_not_confer_the_fathers_title_of_being_from_no_one {Person : Type}
    (father son spirit : Person)
    (born reserved : Person → Prop)
    (fromPerson : Person → Person → Prop)
    (unique : ∀ p, born p → p = son)
    (distinct : spirit ≠ son)
    (procession : fromPerson spirit father)
    (unoriginate : ∀ p, ¬ fromPerson father p)
    (strictUse : ∀ p, reserved p ↔ (∀ q, ¬ fromPerson p q)) :
    reserved father ∧ ¬ reserved spirit ∧ (∃ p, ¬ born p ∧ ¬ reserved p) ∧ ¬ (∀ p, ¬ born p → reserved p) := by
  have prior := nonbirth_is_weaker_than_absence_of_origin father son spirit born fromPerson unique distinct procession unoriginate
  obtain ⟨p,notBorn,q,origin⟩ := prior.1
  have exempt : ¬ reserved p := fun h => (strictUse p).1 h q origin
  exact ⟨(strictUse father).2 unoriginate,fun h => (strictUse spirit).1 h father procession,⟨p,notBorn,exempt⟩,fun all => exempt (all p notBorn)⟩

/-- I.28. Who receives and who gives the worship in Hilary’s reading?. SCTA pll1d28c3-d1e3501. -/
theorem hilarys_identification_of_the_one_worshipped_in_the_song_of_moses_with_the_one_at_the_bush_distinguishes_him_from_a_worshipping_angel {Person : Type}
    (speaker appeared recipient son : Person)
    (divine worshipper : Person → Prop)
    (worships : Person → Person → Prop)
    (bush : speaker = appeared ∧ divine speaker)
    (joseph : appeared = son)
    (song : recipient = son)
    (command : ∀ p, worshipper p → worships p recipient)
    (distinctRoles : ∀ p, worshipper p → ¬ worships p p) :
    divine recipient ∧ speaker = son ∧ (∀ p, worshipper p → p ≠ son) := by
  have speaks : speaker = son := bush.1.trans joseph
  have same : speaker = recipient := speaks.trans song.symm
  exact ⟨same ▸ bush.2,speaks,fun p angel eq => distinctRoles p angel ((eq.trans song.symm).symm ▸ command p angel)⟩

/-- I.28. A reformulated question about the equality of the one born. SCTA pll1d28c4-d1e3504. -/
theorem ambroses_argument_from_natural_generation_to_equality_of_power_survives_rewording_the_question_as_begotten_and_unbegotten {Person Nature Power : Type}
    (father son : Person)
    (born : Person → Prop)
    (begets : Person → Person → Prop)
    (nature : Person → Nature)
    (measure : Nature → Power)
    (generation : begets father son)
    (naturalBirth : ∀ p q, begets p q → nature p = nature q)
    (opposed : ¬ born father ∧ born son) :
    (nature father = nature son ∧ measure (nature father) = measure (nature son)) ∧ ¬ (∀ p q, ¬ born p → born q → nature p ≠ nature q) := by
  have shared := naturalBirth father son generation
  exact ⟨⟨shared,congrArg measure shared⟩,opposite_relational_birth_predicates_do_not_force_distinct_substances father son born nature opposed.1 opposed.2 shared⟩

/-- I.28. Silence in one audience and permission in another. SCTA pll1d28c4-d1e3530. -/
theorem permitted_use_in_teaching_and_a_reason_for_silence_in_dispute_do_not_make_the_optional_title_a_permanent_imperative_or_prohibition {Occasion : Type}
    (dispute instruction : Occasion)
    (obliged permitted misused fitting requiredProfession : Occasion → Prop)
    (misuse : misused dispute)
    (readers : fitting instruction)
    (discretion : ∀ t, misused t → ¬ obliged t)
    (liberty : ∀ t, fitting t → permitted t)
    (binding : ∀ t, requiredProfession t) :
    ¬ (∀ t, obliged t) ∧ ¬ (∀ t, ¬ permitted t) ∧ (∃ t, requiredProfession t ∧ ¬ obliged t) := by
  have prior := prudent_silence_about_an_optional_title_is_compatible_with_its_licit_use dispute instruction obliged permitted misused fitting misuse readers discretion liberty
  exact ⟨prior.1,prior.2.1,⟨dispute,binding dispute,discretion dispute misuse⟩⟩

/-- I.28. A true judgment about the person and a false inference about essence. SCTA pll1d28c6-d1e3532. -/
theorem the_personal_origin_in_begotten_wisdom_does_not_pass_to_the_essential_ground_of_wisdom_common_to_both_persons {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (wise : Nature → Prop)
    (originates : Person → Person → Prop)
    (generatesNature : Nature → Nature → Prop)
    (generation : originates father son)
    (one : nature father = nature son)
    (wisdom : wise (nature son))
    (noSelf : ∀ n, ¬ generatesNature n n) :
    (∃ p, originates father p ∧ wise (nature p)) ∧ (wise (nature father) ∧ wise (nature son)) ∧ ¬ generatesNature (nature father) (nature son) := by
  have prior := an_essential_wisdom_begotten_by_the_same_essential_wisdom_would_require_self_generation father son nature originates generatesNature generation one noSelf
  exact ⟨⟨son,generation,wisdom⟩,⟨one.symm ▸ wisdom,wisdom⟩,prior.1.2⟩

/-- I.29. Which subjects have the Father as principle?. SCTA pll1d29c1-d1e3504. -/
theorem the_principle_of_the_whole_deity_is_read_through_the_persons_from_the_father_without_making_him_prior_to_himself {Being : Type}
    (father son spirit essence : Being)
    (whollyDivine principle : Being → Prop)
    (fromSource before : Being → Being → Prop)
    (generation : fromSource son father)
    (procession : fromSource spirit father)
    (whole : whollyDivine son ∧ whollyDivine spirit)
    (underived : ∀ p, ¬ fromSource father p)
    (commonNature : ¬ fromSource essence father)
    (title : principle father)
    (strict : ∀ p, ¬ before p p) :
    (fromSource son father ∧ whollyDivine son) ∧ (fromSource spirit father ∧ whollyDivine spirit) ∧ (¬ fromSource father father ∧ ¬ fromSource essence father) ∧ ¬ (∀ q, principle q → before father q) := by
  exact ⟨⟨generation,whole.1⟩,⟨procession,whole.2⟩,⟨underived father,commonNature⟩,fun priority => strict father (priority father title)⟩

/-- I.29. The new term of a relative title. SCTA pll1d29c2-d1e3501. -/
theorem the_beginning_of_created_terms_changes_the_spirits_relative_title_while_the_sons_personal_origin_remains {Time Being : Type}
    (early later : Time)
    (father son spirit creature : Being)
    (existsAt : Time → Being → Prop)
    (created : Being → Prop)
    (active : Time → Being → Being → Prop)
    (noCreature : ∀ x, created x → ¬ existsAt early x)
    (scope : ∀ t x, active t spirit x → created x ∧ existsAt t x)
    (work : active later spirit creature)
    (eternalBirth : ∀ t, active t father son) :
    (¬ (∃ x, active early spirit x) ∧ (∃ x, active later spirit x)) ∧ (active early father son ∧ active later father son) ∧ ¬ (∀ p q, active later p q → active early p q) := by
  have none : ¬ (∃ x, active early spirit x) := by
    rintro ⟨x,h⟩
    exact noCreature x (scope early x h).1 (scope early x h).2
  exact ⟨⟨none,⟨creature,work⟩⟩,⟨eternalBirth early,eternalBirth later⟩,fun all => none ⟨creature,all spirit creature work⟩⟩

/-- I.29. What belongs to the scope of all in Romans 11. SCTA pll1d29c2-d1e3506. -/
theorem pauls_universal_about_natures_covers_the_willing_subject_without_assigning_its_fault_to_the_creator {Item : Type}
    (will fault : Item)
    (createdNature fromCreator voluntaryDisorder : Item → Prop)
    (damages : Item → Item → Prop)
    (nature : createdNature will)
    (creation : ∀ x, createdNature x → fromCreator x)
    (corruption : damages fault will)
    (attribution : ∀ x y, damages x y → voluntaryDisorder x)
    (distinction : ∀ x, voluntaryDisorder x → ¬ fromCreator x) :
    (fromCreator will ∧ voluntaryDisorder fault) ∧ (¬ fromCreator fault ∧ ¬ createdNature fault) ∧ ¬ (∀ x, fromCreator x) := by
  have disorder := attribution fault will corruption
  have exclusion := distinction fault disorder
  exact ⟨⟨creation will nature,disorder⟩,⟨exclusion,fun n => exclusion (creation fault n)⟩,fun all => exclusion (all fault)⟩

/-- I.29. The self-designation in John and the abiding work of the Spirit. SCTA pll1d29c2-d1e3542. -/
theorem the_sons_designation_as_beginning_and_the_spirits_abiding_operation_apply_to_a_created_term_without_reversing_personal_origin {Being : Type}
    (father son spirit creature : Being)
    (divine abides : Being → Prop)
    (works originates : Being → Being → Prop)
    (personal : divine father)
    (agents : abides son ∧ abides spirit)
    (work : works son creature ∧ works spirit creature)
    (principle : ∀ p x, abides p → works p x → originates p x)
    (underived : ∀ p, ¬ originates p father)
    (scope : ∀ p, divine p → ¬ originates spirit p) :
    (originates son creature ∧ ¬ originates son father) ∧ ((∃ p, originates spirit p) ∧ ¬ (∃ p, divine p ∧ originates spirit p)) ∧ (∃ p, divine p ∧ ¬ originates spirit p) := by
  have first := principle son creature agents.1 work.1
  have second := principle spirit creature agents.2 work.2
  have prior := principle_of_a_creature_need_not_be_principle_of_a_divine_person spirit creature divine originates second scope
  exact ⟨⟨first,underived son⟩,prior,⟨father,personal,scope father personal⟩⟩

/-- I.29. Counting the work of the three persons. SCTA pll1d29c2-d1e3573. -/
theorem the_three_personal_creators_working_together_do_not_supply_three_distinct_creative_operations {Person Effect Work : Type}
    (father son spirit : Person)
    (creature : Effect)
    (created : Effect → Prop)
    (personalWork : Person → Effect → Work)
    (commonWork : Effect → Work)
    (distinct : father ≠ son)
    (effect : created creature)
    (joint : ∀ x, created x → personalWork father x = commonWork x ∧ personalWork son x = commonWork x ∧ personalWork spirit x = commonWork x) :
    (∃ p q, p ≠ q ∧ personalWork p creature = personalWork q creature) ∧ ¬ (∃ x, created x ∧ (personalWork father x ≠ personalWork son x ∨ personalWork son x ≠ personalWork spirit x)) := by
  have here := joint creature effect
  refine ⟨⟨father,son,distinct,here.1.trans here.2.1.symm⟩,?_⟩
  rintro ⟨x,h,bad | bad⟩
  · exact bad ((joint x h).1.trans (joint x h).2.1.symm)
  · exact bad ((joint x h).2.1.trans (joint x h).2.2.symm)

/-- I.29. Two formulations of the Son’s origin in Hilary. SCTA pll1d29c3-d1e3531. -/
theorem hilarys_eternal_birth_and_the_masters_personal_gloss_on_beginning_exclude_a_first_instant_of_the_sons_life {Person Time : Type}
    (father son : Person)
    (everlasting born unbegotten : Person → Prop)
    (fromPerson : Person → Person → Prop)
    (lives : Person → Time → Prop)
    (before : Time → Time → Prop)
    (origin : fromPerson son father)
    (coeternal : everlasting son)
    (birth : born son)
    (underived : unbegotten father)
    (opposition : ∀ p, unbegotten p → ¬ born p)
    (life : ∀ p t, everlasting p → lives p t)
    (earlier : ∀ t, ∃ s, before s t) :
    (fromPerson son father ∧ father ≠ son) ∧ ¬ (∃ t, lives son t ∧ (∀ s, before s t → ¬ lives son s)) := by
  have prior := a_principle_from_a_principle_can_be_coeternal_with_the_unbegotten_source father son everlasting born unbegotten fromPerson origin coeternal birth underived opposition
  refine ⟨prior.1,?_⟩
  rintro ⟨t,_,first⟩
  obtain ⟨s,h⟩ := earlier t
  exact first s h (life son s coeternal)

/-- I.29. An unnamed eternal relation and the actual recipient of a gift. SCTA pll1d29c4-d1e3510. -/
theorem one_common_unnamed_notion_of_origin_is_distinct_from_the_two_private_notions_and_from_the_temporal_description_of_an_actual_giver {Person Notion Time Recipient : Type}
    (father son : Person)
    (common paternity filiation : Notion)
    (bears : Person → Notion → Prop)
    (early later : Time)
    (child : Recipient)
    (proceeds gift donor : Time → Prop)
    (given existsAt : Time → Recipient → Prop)
    (shared : bears father common ∧ bears son common)
    (privateRoles : ¬ bears son paternity ∧ ¬ bears father filiation)
    (origin : ∀ t, proceeds t)
    (nameByOrigin : ∀ t, proceeds t → gift t)
    (empty : ∀ p, ¬ existsAt early p)
    (receives : ∀ t p, given t p → existsAt t p)
    (grant : given later child)
    (actual : ∀ t, donor t ↔ (∃ p, given t p)) :
    (common ≠ paternity ∧ common ≠ filiation) ∧ (proceeds early ∧ ¬ donor early) ∧ (gift later ∧ donor later) := by
  have notions := common_spiration_excludes_two_private_notions father son common paternity filiation bears shared.1 shared.2 privateRoles.1 privateRoles.2
  have times := the_eternal_gift_and_an_actually_giving_donor_are_related_to_different_terms_before_and_after_a_creatures_reception early later child proceeds gift donor given existsAt origin nameByOrigin empty receives grant actual
  have noDonor : ¬ donor early := by
    intro earlyGift
    obtain ⟨p,h⟩ := (actual early).1 earlyGift
    exact empty p (receives early p h)
  exact ⟨notions,⟨origin early,noDonor⟩,⟨times.1 later,times.2.1⟩⟩

/-- I.30. The subject required by a title of dominion. SCTA pll1d30c1-d1e3523. -/
theorem the_necessary_correlate_of_lordship_excludes_everlasting_dominion_over_the_same_created_servant {Time Being : Type}
    (early late : Time)
    (god creature : Being)
    (lordOf serves : Time → Being → Being → Prop)
    (existsAt : Time → Being → Prop)
    (correlates : ∀ t p q, lordOf t p q ↔ serves t q p)
    (support : ∀ t p q, serves t p q → existsAt t p)
    (absent : ¬ existsAt early creature)
    (subject : serves late creature god) :
    (lordOf late god creature ∧ serves late creature god) ∧ ¬ (∀ t, lordOf t god creature) ∧ ¬ (∀ t, serves t creature god) := by
  have denied : ¬ serves early creature god := fun h => absent (support early creature god h)
  exact ⟨⟨(correlates late god creature).2 subject,subject⟩,fun all => denied ((correlates early god creature).1 (all early)),fun all => denied (all early)⟩

/-- I.30. The first instant and a subject who exists later. SCTA pll1d30c1-d1e3541. -/
theorem dominion_over_time_from_its_first_instant_and_later_dominion_over_a_person_have_different_terms {Time Being : Type}
    (first later : Time)
    (clock human : Being)
    (before : Time → Time → Prop)
    (existsAt lordOf : Being → Time → Prop)
    (beginning : ∀ t, ¬ before t first)
    (timeItself : existsAt clock first)
    (absent : ¬ existsAt human first)
    (created : existsAt human later)
    (subject : ∀ x t, lordOf x t → existsAt x t)
    (rule : ∀ x t, existsAt x t → lordOf x t) :
    (lordOf clock first ∧ ¬ (∃ t, before t first ∧ ¬ lordOf clock t)) ∧ (¬ lordOf human first ∧ lordOf human later) ∧ clock ≠ human := by
  have prior := a_later_created_subject_suffices_for_a_temporally_new_lordship_even_if_time_itself_did_not_begin_in_time first later human existsAt lordOf absent created subject rule
  exact ⟨⟨rule clock first timeItself,fun ⟨t,h,_⟩ => beginning t h⟩,prior.1,fun eq => absent (eq ▸ timeItself)⟩

/-- I.30. The timber and the chest in Augustine’s full argument. SCTA pll1d30c1-d1e3544. -/
theorem augustines_distinction_between_dominion_over_timber_and_over_a_finished_chest_survives_the_supposition_that_the_matter_already_existed {Time Thing : Type}
    (early late : Time)
    (timber chest : Thing)
    (existsAt belongs : Thing → Time → Prop)
    (matterOf : Thing → Thing → Prop)
    (material : matterOf timber chest)
    (owned : belongs timber early ∧ belongs timber late)
    (absent : ¬ existsAt chest early)
    (finished : existsAt chest late)
    (subject : ∀ x t, belongs x t → existsAt x t)
    (rule : ∀ x t, existsAt x t → belongs x t) :
    (belongs timber early ∧ ¬ belongs chest early) ∧ (belongs timber late ∧ belongs chest late) ∧ ¬ (∀ x y t, matterOf x y → belongs x t → belongs y t) := by
  have prior := a_later_created_subject_suffices_for_a_temporally_new_lordship_even_if_time_itself_did_not_begin_in_time early late chest existsAt belongs absent finished subject rule
  exact ⟨⟨owned.1,prior.1.1⟩,⟨owned.2,prior.1.2⟩,fun transfer => prior.1.1 (transfer timber chest early material owned.1)⟩

/-- I.30. The refuge before the mountains were made. SCTA pll1d30c1-d1e3544. -/
theorem the_refuge_to_whom_one_turns_can_exist_before_the_mountains_and_before_becoming_this_persons_refuge {Time : Type}
    (early late : Time)
    (existsAt turns refuge : Time → Prop)
    (intrinsicAlteration : Prop)
    (already : existsAt early)
    (before : ¬ turns early)
    (after : turns late)
    (relativeTitle : ∀ t, refuge t ↔ turns t)
    (unchanged : ¬ intrinsicAlteration) :
    (existsAt early ∧ ¬ refuge early ∧ refuge late) ∧ ¬ ((¬ refuge early ∧ refuge late) → intrinsicAlteration) ∧ ¬ (∀ t, existsAt t → refuge t) := by
  have former : ¬ refuge early := fun h => before ((relativeTitle early).1 h)
  have current := (relativeTitle late).2 after
  have witness := a_new_title_of_refuge_can_arise_from_the_dependents_change early late refuge intrinsicAlteration former current unchanged
  exact ⟨⟨already,former,current⟩,witness,fun all => former (all early already)⟩

/-- I.30. Regeneration and the two directions of personal predication. SCTA pll1d30c1-d1e3585. -/
theorem adoptive_fatherhood_and_the_improvement_of_the_regenerated_person_can_begin_together_with_divine_nature_remaining_the_same {Time CreatureState DivineState : Type}
    (early late : Time)
    (child fatherOf : Time → Prop)
    (humanState : Time → CreatureState)
    (divineState : Time → DivineState)
    (former : ¬ child early)
    (regenerated : child late)
    (correlates : ∀ t, fatherOf t ↔ child t)
    (improved : ∀ t u, ¬ child t → child u → humanState t ≠ humanState u)
    (immutable : ∀ t u, divineState t = divineState u) :
    (¬ fatherOf early ∧ fatherOf late) ∧ (humanState early ≠ humanState late ∧ divineState early = divineState late) ∧ ¬ (∀ t u, ¬ fatherOf t → fatherOf u → divineState t ≠ divineState u) := by
  have gift := self_gift_changes_the_relation_to_a_recipient early late divineState child fatherOf former regenerated correlates immutable
  exact ⟨⟨gift.1,gift.2.1⟩,⟨improved early late former regenerated,gift.2.2⟩,fun all => all early late gift.1 gift.2.1 gift.2.2⟩

/-- I.30. The giver, the gift, and its recipient. SCTA pll1d30c2-d1e3504. -/
theorem the_two_complements_of_a_giving_allow_the_spirit_to_give_himself_to_another_without_acquiring_an_intrinsic_relation_to_himself {Person : Type}
    (spirit recipient : Person)
    (gives : Person → Person → Person → Prop)
    (intrinsic fromGiver toRecipient : Person → Person → Prop)
    (event : gives spirit spirit recipient)
    (other : spirit ≠ recipient)
    (source : ∀ g x r, gives g x r → fromGiver x g)
    (target : ∀ g x r, gives g x r → toRecipient x r)
    (withoutSelf : ¬ intrinsic spirit spirit) :
    (fromGiver spirit spirit ∧ toRecipient spirit recipient ∧ spirit ≠ recipient) ∧ ¬ (∀ g x, fromGiver x g → intrinsic x g) := by
  have given := source spirit spirit recipient event
  have received := target spirit spirit recipient event
  have prior := the_deferred_self_relation_rule_fails_for_an_intrinsic_relation_even_when_the_gift_title_is_relative spirit recipient (fun g x => fromGiver x g) intrinsic toRecipient given withoutSelf received
  exact ⟨⟨given,prior.1,other⟩,prior.2⟩

end Lombard
