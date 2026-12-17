import Scholasticism.Lombard.GenerationDilemmaArguments
namespace Lombard

/-- I.5.1 §2. Lombard uses Augustine’s distinction of relative and substantial signification. -/
theorem a_relative_offspring_term_cannot_name_nature_as_such {Use : Type}
    (occurrence : Use)
    (namesOffspring relative signifiesEssence : Use → Prop)
    (offspring : ∀ u, namesOffspring u → relative u)
    (augustine : ∀ u, relative u → ¬ signifiesEssence u)
    (essential : signifiesEssence occurrence) :
    ¬ namesOffspring occurrence := by
  exact fun h => augustine occurrence (offspring occurrence h) essential

/-- I.5.1 §§3, 6. The proposed essential predication yields a forbidden reflexive relation. -/
theorem substituting_the_same_reality_for_its_begetter_would_give_self_generation {Reality : Type}
    (subject object : Reality)
    (generates : Reality → Reality → Prop)
    (same : subject = object)
    (noSelf : ∀ r, ¬ generates r r) :
    ¬ generates subject object := by
  intro generation
  exact noSelf object (same ▸ generation)

/-- I.5.1 §4. A generated cause of the Father’s wisdom would also cause his being. -/
theorem the_fathers_being_cannot_depend_on_the_wisdom_he_generates {Source : Type}
    (offspring : Source)
    (causeOfWisdom causeOfBeing fromFather : Source → Prop)
    (begotten : fromFather offspring)
    (simplicity : ∀ s, causeOfWisdom s → causeOfBeing s)
    (underived : ∀ s, fromFather s → ¬ causeOfBeing s) :
    ¬ causeOfWisdom offspring := by
  intro wisdom
  exact underived offspring begotten (simplicity offspring wisdom)

/-- I.5.1 §§9–11. On the personal reading an object received in birth need not be the subject of a birth. -/
theorem received_in_birth_does_not_mean_itself_born {Possession : Type}
    (godhead : Possession)
    (receivedInBirth born : Possession → Prop)
    (received : receivedInBirth godhead)
    (commonEssence : ¬ born godhead) :
    ¬ (∀ x, receivedInBirth x → born x) := by
  intro distributes
  exact commonEssence (distributes godhead received)

/-- I.5.1 §12. Substitution in a predicate on natures does not change the person who generates. -/
theorem substitution_of_a_common_nature_preserves_the_nature_level_claim {Person Nature : Type}
    (father son spirit : Person)
    (nature : Person → Nature)
    (ofThatNature : Nature → Prop)
    (fromFatherNature : ofThatNature (nature father))
    (fs : nature father = nature son)
    (fh : nature father = nature spirit) :
    ofThatNature (nature son) ∧ ofThatNature (nature spirit) := by
  exact ⟨fs ▸ fromFatherNature, fh ▸ fromFatherNature⟩

/-- I.5.1 §§14–17. Elimination reconstructs Augustine’s challenge to Maximinus. -/
theorem excluding_nothing_and_an_alien_source_leaves_the_paternal_source
    (fromNothing alienSource paternalSource : Prop)
    (division : fromNothing ∨ alienSource ∨ paternalSource)
    (concession : ¬ fromNothing)
    (noAlien : ¬ alienSource) :
    paternalSource := by
  rcases division with nothing | alien | father
  · exact (concession nothing).elim
  · exact (noAlien alien).elim
  · exact father

/-- I.5.1 §17 continuation and I.5.2 §§1–2. Apply the source condition separately to begetting and procession. -/
theorem a_subsisting_source_excludes_nothing_in_procession_as_in_birth {Person : Type}
    (father son spirit : Person)
    (originatesFrom : Person → Person → Prop)
    (fromNothing : Person → Prop)
    (birth : originatesFrom son father)
    (procession : originatesFrom spirit father)
    (noSource : ∀ p, fromNothing p → (∀ q, ¬ originatesFrom p q)) :
    ¬ fromNothing son ∧ ¬ fromNothing spirit := by
  exact ⟨fun h => noSource son h father birth, fun h => noSource spirit h father procession⟩

/-- I.5 c.1 §5. Lombard answers Augustine’s phrase what he himself is by distinguishing identity of nature from identity of person. SCTA pll1d5c1-d1e3550, pll1d5c1-d1e3573, pll1d5c1-d1e3586, pll1d5c1-d1e3589, pll1d5c1-d1e3806, pll1d5c1-d1e3827. -/
theorem to_be_what_the_father_is_and_to_be_who_the_father_is_have_different_truth_conditions_for_the_son {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (begets : Person → Person → Prop)
    (generation : begets father son)
    (irreflexive : ∀ p, ¬ begets p p)
    (common : nature son = nature father) :
    nature son = nature father ∧ son ≠ father ∧ ¬ (∀ p q, nature p = nature q → p = q) := by
  have distinct : son ≠ father := fun same => irreflexive father (same ▸ generation)
  exact ⟨common, distinct, fun collapse => distinct (collapse son father common)⟩

/-- I.5 c.1 §§7–8. The formula wisdom from wisdom changes personal referent across its two uses without multiplying the perfection. SCTA pll1d5c1-d1e3595, pll1d5c1-d1e3619, pll1d5c1-d1e3637, pll1d5c1-d1e3657, pll1d5c1-d1e3672, pll1d5c1-d1e3694, pll1d5c1-d1e3709, pll1d5c2-d1e3542, pll1d5c2-d1e3569. -/
theorem two_personal_bearers_can_be_named_wisdom_from_wisdom_under_one_essential_predication {Person Perfection : Type}
    (father son : Person)
    (wisdom : Person → Perfection)
    (fromPerson : Person → Person → Prop)
    (origin : fromPerson son father)
    (noSelf : ∀ p, ¬ fromPerson p p)
    (oneWisdom : wisdom son = wisdom father) :
    (∃ p q, fromPerson p q ∧ wisdom p = wisdom q ∧ p ≠ q) ∧ ¬ (∀ p q, wisdom p = wisdom q → ¬ fromPerson p q) := by
  have distinction : son ≠ father := fun eq => noSelf father (eq ▸ origin)
  exact ⟨⟨son, father, origin, oneWisdom, distinction⟩, fun exclusive => exclusive son father oneWisdom origin⟩

/-- I.5 c.1 §13. Augustine connects the two essential descriptions in his reading of Son of his love. SCTA pll1d5c1-d1e3854. -/
theorem simplicity_allows_the_fathers_charity_and_substance_to_supply_the_same_essential_description_in_colossians {Person Reality : Type}
    (father son : Person)
    (love nature : Person → Reality)
    (fromReality : Person → Reality → Prop)
    (simplicity : love father = nature father)
    (scripturalReading : fromReality son (love father)) :
    fromReality son (nature father) ∧ (fromReality son (love father) ↔ fromReality son (nature father)) := by
  rw [simplicity] at scripturalReading ⊢
  exact ⟨scripturalReading, Iff.rfl⟩

/-- I.5 c.1 §§9–10. Hilary distinguishes assumption of the servant’s form from loss or transformation of deity. SCTA pll1d5c1-d1e3755, pll1d5c1-d1e3791. -/
theorem the_assumed_form_of_a_servant_can_be_present_while_the_fathers_nature_remains_in_the_son {Subject : Type}
    (son : Subject)
    (bearsServantForm retainsDeity : Subject → Prop)
    (assumption : bearsServantForm son)
    (persistence : retainsDeity son) :
    (∃ p, bearsServantForm p ∧ retainsDeity p) ∧ ¬ (∀ p, bearsServantForm p → ¬ retainsDeity p) := by
  exact ⟨⟨son, assumption, persistence⟩, fun conversion => conversion son assumption persistence⟩

/-- I.5 c.2 §4. Augustine excludes reading the common essence as additional material out of which the three persons are made. SCTA pll1d5c1-d1e3966, pll1d5c2-d1e3569, pll1d5c2-d1e3590, pll1d5c2-d1e3610. -/
theorem from_the_fathers_essence_can_be_expounded_personally_without_introducing_an_additional_source_beside_the_father {Person Source : Type}
    (father son : Person)
    (personalSource : Person → Source)
    (origin : Person → Source → Prop)
    (candidate : Source)
    (fromFather : origin son (personalSource father))
    (oneOrigin : ∀ a b, origin son a → origin son b → a = b)
    (additional : candidate ≠ personalSource father) :
    ¬ origin son candidate ∧ (∃ s, origin son s ∧ s = personalSource father) := by
  exact ⟨fun h => additional (oneOrigin candidate (personalSource father) h fromFather), ⟨personalSource father, fromFather, rfl⟩⟩

/-- I.5. Augustine applies what has been proved about wisdom to the essence by which the Father is. SCTA pll1d5c1-d1e3514. -/
theorem the_underived_ground_of_the_fathers_wisdom_also_excludes_a_begotten_ground_of_his_essence {Source : Type}
    (offspring : Source)
    (causeOfWisdom causeOfBeing fromFather : Source → Prop)
    (birth : fromFather offspring)
    (simplicity : ∀ x, causeOfWisdom x ↔ causeOfBeing x)
    (underived : ∀ x, fromFather x → ¬ causeOfBeing x) :
    (¬ causeOfWisdom offspring ∧ ¬ causeOfBeing offspring) ∧ (∀ x, causeOfBeing x → ¬ fromFather x) := by
  have noWisdom := the_fathers_being_cannot_depend_on_the_wisdom_he_generates offspring causeOfWisdom causeOfBeing fromFather birth (fun x => (simplicity x).1) underived
  exact ⟨⟨noWisdom, fun being => noWisdom ((simplicity offspring).2 being)⟩, fun x being born => underived x born being⟩

/-- I.5. The question following the anti-Maximinus quotations identifies the divine essence with what the Father is. The SCTA transcription has an ablative at the second occurrence. Treating either description of the common ground as sufficient for the personal agency of generation has a reflexive consequence. SCTA pll1d5c1-d1e3961. -/
theorem the_essence_identified_as_what_the_father_is_cannot_determine_the_personal_agency_of_begetting_the_son {Person Nature : Type}
    (father son : Person)
    (essence : Nature)
    (whatIs byWhichOneIs : Person → Nature)
    (begets : Person → Person → Prop)
    (birth : begets father son)
    (noSelf : ∀ p, ¬ begets p p)
    (common : whatIs son = whatIs father)
    (identification : whatIs father = essence)
    (grounds : ∀ p, byWhichOneIs p = whatIs p) :
    (whatIs son = essence ∧ byWhichOneIs father = essence ∧ byWhichOneIs son = essence) ∧ son ≠ father ∧ ¬ (∃ actOfNature : Nature → Prop, ∀ p, begets p son ↔ actOfNature (whatIs p)) ∧ ¬ (∃ actOfGround : Nature → Prop, ∀ p, begets p son ↔ actOfGround (byWhichOneIs p)) := by
  have who := to_be_what_the_father_is_and_to_be_who_the_father_is_have_different_truth_conditions_for_the_son father son whatIs begets birth noSelf common
  have ground := (grounds son).trans (common.trans (grounds father).symm)
  have distinguish : ∀ label : Person → Nature, label son = label father → ¬ (∃ act : Nature → Prop, ∀ p, begets p son ↔ act (label p)) := by
    intro label shared ⟨act,law⟩
    have paternal := (law father).1 birth
    exact noSelf son ((law son).2 (shared.symm ▸ paternal))
  exact ⟨⟨who.1.trans identification,(grounds father).trans identification,(grounds son).trans (common.trans identification)⟩,who.2.1,distinguish whatIs common,distinguish byWhichOneIs ground⟩

/-- I.5. Augustine excludes a prior human who became Son by grace and the wider hypothesis of some preexisting creature changed into the Son. The condition distinguishing these histories is being someone else before becoming Son. SCTA pll1d5c1-d1e3891. -/
theorem a_son_who_is_coeternal_as_natural_son_cannot_be_a_previously_other_creature_later_changed_into_the_son {Time : Type}
    (now : Time)
    (earlier : Time → Time → Prop)
    (isNaturalSon existsAsCreature isHuman : Time → Prop)
    (adoptedHuman transformedCreature : Prop)
    (coeternal : ∀ t, isNaturalSon t)
    (adoption : adoptedHuman → ∃ t, earlier t now ∧ isHuman t ∧ ¬ isNaturalSon t)
    (mutation : transformedCreature → ∃ t, earlier t now ∧ existsAsCreature t ∧ ¬ isNaturalSon t) :
    isNaturalSon now ∧ ¬ adoptedHuman ∧ ¬ transformedCreature ∧ ¬ (∃ t, earlier t now ∧ ¬ isNaturalSon t) := by
  have neverBefore : ¬ (∃ t, earlier t now ∧ ¬ isNaturalSon t) := fun ⟨t,_,absence⟩ => absence (coeternal t)
  constructor
  · exact coeternal now
  · exact ⟨fun h => by
      obtain ⟨t,prior,_,absence⟩ := adoption h
      exact neverBefore ⟨t,prior,absence⟩,fun h => by
        obtain ⟨t,prior,_,absence⟩ := mutation h
        exact neverBefore ⟨t,prior,absence⟩,neverBefore⟩

/-- I.5. The Master concludes with a shared exclusion of material and of nothing combined with distinct personal origins. His language about the substance of the Father and Son in the Spirit case requires both procession and common nature. SCTA pll1d5c1-d1e4011. -/
theorem denying_another_material_source_preserves_the_two_personal_origins_without_turning_the_common_nature_into_a_begetter {Person Nature : Type}
    (father son spirit : Person)
    (nature : Person → Nature)
    (fromPerson : Person → Person → Prop)
    (fromNothing fromMaterial : Person → Prop)
    (birth : fromPerson son father)
    (first : fromPerson spirit father)
    (second : fromPerson spirit son)
    (grounds : nature son = nature father ∧ nature spirit = nature father)
    (noSource : ∀ p, fromNothing p → ∀ q, ¬ fromPerson p q)
    (materialExcluded : ∀ p q, fromPerson p q → nature p = nature q → ¬ fromMaterial p) :
    (fromPerson son father ∧ ¬ fromNothing son ∧ ¬ fromMaterial son) ∧ (fromPerson spirit father ∧ fromPerson spirit son ∧ ¬ fromNothing spirit ∧ ¬ fromMaterial spirit) ∧ nature spirit = nature son := by
  have substantial := a_subsisting_source_excludes_nothing_in_procession_as_in_birth father son spirit fromPerson fromNothing birth first noSource
  exact ⟨⟨birth,substantial.1,materialExcluded son father birth grounds.1⟩,⟨first,second,substantial.2,materialExcluded spirit son second (grounds.2.trans grounds.1.symm)⟩,grounds.2.trans grounds.1.symm⟩

/-- I.5. The argument is applied in three directions, Father begetting divine essence, essence begetting the Son and essence begetting essence. Its personal conclusion still concerns the Father and the Son. SCTA pll1d5c1-d1e3592. -/
theorem the_same_prohibition_of_self_generation_rules_out_three_literal_assignments_of_begetting_to_the_essence {Reality Person : Type}
    (father son : Person)
    (essence asFather asSon : Reality)
    (begets : Person → Person → Prop)
    (produces : Reality → Reality → Prop)
    (identity : asFather = essence ∧ asSon = essence)
    (noSelf : ∀ x, ¬ produces x x)
    (birth : begets father son) :
    (¬ produces asFather essence ∧ ¬ produces essence asSon ∧ ¬ produces essence essence) ∧ begets father son := by
  exact ⟨⟨substituting_the_same_reality_for_its_begetter_would_give_self_generation asFather essence produces identity.1 noSelf,substituting_the_same_reality_for_its_begetter_would_give_self_generation essence asSon produces identity.2.symm noSelf,substituting_the_same_reality_for_its_begetter_would_give_self_generation essence essence produces rfl noSelf⟩,birth⟩

/-- I.5. If the Father begot what made him God, the cause of the begetter’s divinity would lie with his offspring. This reverses the dependence attributed to natural generation. SCTA pll1d5c1-d1e3511. -/
theorem the_begetter_cannot_receive_from_the_begotten_the_ground_of_being_god_if_generation_presupposes_that_ground {Person Ground : Type}
    (father son : Person)
    (divinity : Ground)
    (begets : Person → Person → Prop)
    (derives : Ground → Person → Prop)
    (presupposes : Person → Ground → Prop)
    (birth : begets father son)
    (priority : ∀ p q, begets p q → presupposes p divinity)
    (noCircle : ∀ p q g, begets p q → presupposes p g → ¬ derives g q) :
    presupposes father divinity ∧ ¬ derives divinity son ∧ ¬ (∀ g, presupposes father g → derives g son) := by
  have prior := priority father son birth
  have excluded := noCircle father son divinity birth prior
  exact ⟨prior,excluded,fun converse => excluded (converse divinity prior)⟩

/-- I.5. The first pair of quotations is from Augustine’s On Faith and the Creed. His positive ground is the Father willing and having power to disclose himself truly by the Word. A creature’s outward signs do not carry the same guarantee. SCTA pll1d5c1-d1e3573. -/
theorem the_perfect_self_disclosure_through_the_word_exceeds_the_disclosure_of_a_speakers_mind_by_a_fallible_sign {Speaker Sign Content : Type}
    (father speaker : Speaker)
    (word utterance : Sign)
    (intended misleading : Content)
    (expresses : Sign → Content → Prop)
    (reveals : Sign → Speaker → Prop)
    (intends : Speaker → Content → Prop)
    (human : reveals utterance speaker ∧ intends speaker intended ∧ expresses utterance misleading)
    (diff : misleading ≠ intended)
    (trueWord : reveals word father ∧ (∀ a b, expresses word a → intends father b → a = b)) :
    (∃ s p x y, reveals s p ∧ expresses s x ∧ intends p y ∧ x ≠ y) ∧ reveals word father ∧ (∀ a b, expresses word a → intends father b → a = b) := by
  exact ⟨⟨utterance,speaker,misleading,intended,human.1,human.2.2,human.2.1,diff⟩,trueWord⟩

/-- I.5. Augustine calls the Son counsel from counsel and will from will. Common naming of a perfection and personal origin can both hold without making an act of willing produce the shared divine will. SCTA pll1d5c1-d1e3637. -/
theorem counsel_from_counsel_and_will_from_will_can_have_two_personal_referents_under_one_perfection {Person Perfection : Type}
    (father son : Person)
    (will counsel : Person → Perfection)
    (fromPerson : Person → Person → Prop)
    (birth : fromPerson son father)
    (irreflexive : ∀ p, ¬ fromPerson p p)
    (one : will son = will father ∧ counsel son = counsel father) :
    (∃ p q, fromPerson p q ∧ will p = will q ∧ p ≠ q) ∧ (∃ p q, fromPerson p q ∧ counsel p = counsel q ∧ p ≠ q) := by
  exact ⟨(two_personal_bearers_can_be_named_wisdom_from_wisdom_under_one_essential_predication father son will fromPerson birth irreflexive one.1).1,(two_personal_bearers_can_be_named_wisdom_from_wisdom_under_one_essential_predication father son counsel fromPerson birth irreflexive one.2).1⟩

/-- I.5. In Hilary’s statement about what the Son has by birth he also says why admiration of the Son honours the begetter. Receiving a common nature in birth does not imply the birth of the nature as such. SCTA pll1d5c1-d1e3715. -/
theorem the_honor_of_the_begotten_can_honor_his_source_while_the_shared_essence_is_received_in_birth {Person Possession : Type}
    (father son : Person)
    (godhead : Possession)
    (receives born : Possession → Prop)
    (fromPerson honor : Person → Person → Prop)
    (adorer : Person)
    (gift : receives godhead)
    (common : ¬ born godhead)
    (birth : fromPerson son father)
    (praise : honor adorer son)
    (honorsSource : ∀ p q r, honor p q → fromPerson q r → honor p r) :
    (honor adorer son ∧ honor adorer father) ∧ ¬ (∀ p, receives p → born p) := by
  exact ⟨⟨praise,honorsSource adorer son father praise birth⟩,received_in_birth_does_not_mean_itself_born godhead receives born gift common⟩

/-- I.5. The assumed servant form does not merge with the divine form, and the Father’s being in the Son does not signify bodily enclosure. The two exclusions answer different readings of Hilary. SCTA pll1d5c1-d1e3755. -/
theorem the_two_forms_in_hilarys_christological_example_exclude_bodily_enclosure_and_a_change_of_divinity_into_flesh {Person Form : Type}
    (father son : Person)
    (divine servant : Form)
    (has : Person → Form → Prop)
    (indwells encloses : Person → Person → Prop)
    (bodily : Person → Prop)
    (forms : has son divine ∧ has son servant)
    (distinct : divine ≠ servant)
    (presence : indwells father son)
    (immaterial : ¬ bodily father)
    (localRule : ∀ p q, encloses q p → bodily p) :
    (has son divine ∧ has son servant ∧ divine ≠ servant) ∧ (indwells father son ∧ ¬ encloses son father) := by
  exact ⟨⟨forms.1,forms.2,distinct⟩,presence,fun enclosure => immaterial (localRule father son enclosure)⟩

/-- I.5. Hilary speaks of only-begotten nature. Interpreting the adjective as univocally borne by everything sharing the nature would imply that the unbegotten Father is begotten. SCTA pll1d5c1-d1e3776. -/
theorem calling_the_begotten_nature_only_begotten_does_not_make_what_is_common_the_subject_of_the_personal_title {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (begotten : Person → Prop)
    (origin : begotten son ∧ ¬ begotten father)
    (one : nature father = nature son) :
    (∃ p q, nature p = nature q ∧ begotten q ∧ ¬ begotten p) ∧ ¬ (∃ common : Nature → Prop, ∀ p, begotten p ↔ common (nature p)) := by
  refine ⟨⟨father,son,one,origin.1,origin.2⟩,?_⟩
  rintro ⟨common,law⟩
  have inSon := (law son).1 origin.1
  exact origin.2 ((law father).2 (one.symm ▸ inSon))

/-- I.5. The Son subsists in the same undiminished nature as the Father. The Father and Son are not different gods, although their origin makes them different persons. SCTA pll1d5c1-d1e3806. -/
theorem the_unchangeable_birth_and_the_sons_subsistence_in_the_fathers_nature_exclude_a_second_god_of_another_nature {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (fromPerson : Person → Person → Prop)
    (unchanged : Nature → Prop)
    (birth : fromPerson son father)
    (irrefl : ∀ p, ¬ fromPerson p p)
    (common : nature son = nature father)
    (stable : unchanged (nature father)) :
    ((nature son = nature father ∧ son ≠ father) ∧ unchanged (nature son)) ∧ ¬ (nature son ≠ nature father) := by
  have distinct : son ≠ father := fun eq => irrefl father (eq ▸ birth)
  exact ⟨⟨⟨common,distinct⟩,common.symm ▸ stable⟩,fun alien => alien common⟩

/-- I.5. Replacing the Father’s nature by the common nature does not license replacing the personal source of generation by the Spirit. SCTA pll1d5c1-d1e3833. -/
theorem substituting_the_spirits_name_in_the_name_of_the_common_nature_does_not_make_the_spirit_a_begetter {Person Nature : Type}
    (father son spirit : Person)
    (nature : Person → Nature)
    (ofNature : Nature → Prop)
    (begets : Person → Person → Prop)
    (share : ofNature (nature father))
    (same : nature father = nature son ∧ nature father = nature spirit)
    (birth : begets father son)
    (unique : ∀ p, begets p son → p = father)
    (other : spirit ≠ father) :
    (ofNature (nature son) ∧ ofNature (nature spirit)) ∧ (begets father son ∧ ¬ begets spirit son) := by
  have n := substitution_of_a_common_nature_preserves_the_nature_level_claim father son spirit nature ofNature share same.1 same.2
  exact ⟨n,birth,fun claim => other (unique spirit claim)⟩

/-- I.5. A natural generation need not suffer a change of the kind bodily substance undergoes. Augustine denies the inference from corporeal instances to the divine case. SCTA pll1d5c1-d1e3891. -/
theorem granting_a_father_as_the_source_does_not_require_corporeal_loss_in_the_generation_of_a_true_son {Agent : Type}
    (father bodilyParent : Agent)
    (begets suffers corporeal : Agent → Prop)
    (contrast : begets father ∧ ¬ suffers father)
    (bodily : begets bodilyParent ∧ suffers bodilyParent ∧ corporeal bodilyParent)
    (condition : ∀ x, corporeal x → begets x → suffers x) :
    (∃ x, corporeal x ∧ begets x ∧ suffers x) ∧ ¬ corporeal father ∧ ¬ (∀ x, begets x → suffers x) := by
  exact ⟨⟨bodilyParent,bodily.2.2,bodily.1,bodily.2.1⟩,fun c => contrast.2 (condition father c contrast.1),fun all => contrast.2 (all father contrast.1)⟩

/-- I.5. The concessions not from nothing and not from an alien thing eliminate the alternatives. Positive consubstantiality requires the claim that genuine natural birth preserves the nature of its source. SCTA pll1d5c1-d1e3949. -/
theorem denying_every_alternative_to_the_fathers_substance_requires_a_positive_rule_for_genuine_sonship {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (fromNothing alien paternal : Prop)
    (alternatives : fromNothing ∨ alien ∨ paternal)
    (concessions : ¬ fromNothing ∧ ¬ alien)
    (filial : paternal → nature son = nature father) :
    paternal ∧ nature son = nature father := by
  have source := excluding_nothing_and_an_alien_source_leaves_the_paternal_source fromNothing alien paternal alternatives concessions.1 concessions.2
  exact ⟨source,filial source⟩

/-- I.5. Hilary gives distinct consequences of birth, its subsisting author and its occurrence before time. The third rules out a temporal interval of nonbeing before this birth. SCTA pll1d5c2-d1e3479. -/
theorem the_three_clauses_in_hilary_distinguish_personal_authorship_a_remaining_source_and_birth_before_time {Person Time : Type}
    (father son : Person)
    (fromPerson : Person → Person → Prop)
    (fromNothing : Person → Prop)
    (withinTime : Time → Prop)
    (wouldBeBeforeBirth : Time → Prop)
    (birth : fromPerson son father)
    (source : ∀ p q, fromPerson p q → ¬ fromNothing p)
    (beforeTime : ∀ t, withinTime t → ¬ wouldBeBeforeBirth t) :
    (fromPerson son father ∧ ¬ fromNothing son) ∧ ¬ (∃ t, withinTime t ∧ wouldBeBeforeBirth t) := by
  exact ⟨⟨birth,source son father birth⟩,fun ⟨t,time,before⟩ => beforeTime t time before⟩

/-- I.5. The sentence against the Spirit being from nothing juxtaposes a statement of the Son’s birth. The earlier account of the Spirit’s own origin supplies the missing bridge. SCTA pll1d5c2-d1e3500. -/
theorem the_sons_birth_from_someone_cannot_by_itself_supply_the_source_of_the_spirits_procession {Person : Type}
    (father son spirit : Person)
    (fromPerson : Person → Person → Prop)
    (fromNothing : Person → Prop)
    (birth : fromPerson son father)
    (procession : fromPerson spirit father)
    (incompatible : ∀ p, fromNothing p → ∀ q, ¬ fromPerson p q) :
    (¬ fromNothing son ∧ ¬ fromNothing spirit) ∧ (∀ p, fromNothing p → ¬ fromPerson p father) := by
  exact ⟨a_subsisting_source_excludes_nothing_in_procession_as_in_birth father son spirit fromPerson fromNothing birth procession incompatible,fun p lack => incompatible p lack father⟩

/-- I.5. Human word and divine Word have different modes of origin. The personal ablative makes clear that it is the Father, himself knowledge and wisdom, from whom the divine Word is born. SCTA pll1d5c2-d1e3610. -/
theorem human_words_arising_from_knowledge_and_the_divine_words_birth_from_the_father_do_not_require_identifying_the_two_modes {Subject Word Knowledge : Type}
    (human father : Subject)
    (inner divineWord : Word)
    (sourceOf : Word → Subject)
    (knowsBy : Subject → Knowledge)
    (fallible : Knowledge → Prop)
    (origin : sourceOf inner = human ∧ sourceOf divineWord = father)
    (different : fallible (knowsBy human) ∧ ¬ fallible (knowsBy father)) :
    (∃ w, sourceOf w = human ∧ fallible (knowsBy (sourceOf w))) ∧ (sourceOf divineWord = father ∧ ¬ fallible (knowsBy (sourceOf divineWord))) ∧ inner ≠ divineWord := by
  have humanFall : fallible (knowsBy (sourceOf inner)) := origin.1.symm ▸ different.1
  have divineFixed : ¬ fallible (knowsBy (sourceOf divineWord)) := origin.2.symm ▸ different.2
  exact ⟨⟨inner,origin.1,humanFall⟩,⟨origin.2,divineFixed⟩,fun eq => divineFixed (eq ▸ humanFall)⟩

/-- I.5. The shared title son does not license the same natural origin in those who are adopted. The uniquely natural Son shares the divine nature of the one who begot him. SCTA pll1d5c3-d1e3476. -/
theorem the_unique_natural_son_and_adopted_sons_can_share_a_title_without_sharing_the_criterial_origin {Person Nature : Type}
    (father son adopted : Person)
    (nature : Person → Nature)
    (sonTitle byGrace byBirth : Person → Prop)
    (trueSon : byBirth son ∧ nature son = nature father)
    (gracious : byGrace adopted ∧ ¬ byBirth adopted)
    (title : ∀ p, byBirth p ∨ byGrace p → sonTitle p)
    (onlySon : ∀ p, byBirth p → p = son) :
    (sonTitle son ∧ sonTitle adopted ∧ adopted ≠ son) ∧ (∀ p, byBirth p → nature p = nature father) := by
  refine ⟨⟨title son (Or.inl trueSon.1),title adopted (Or.inr gracious.1),fun eq => gracious.2 (eq ▸ trueSon.1)⟩,?_⟩
  intro p birth
  exact (onlySon p birth).symm ▸ trueSon.2

/-- I.5. Augustine recommends willing from willing over making the Son the Father’s only ground for willing. Otherwise the Son would make the Father capable of willing, as in the rejected argument about wisdom. SCTA pll1d5c1-d1e3637. -/
theorem the_will_by_which_the_father_wills_cannot_depend_on_the_begotten_as_its_only_source {Person : Type}
    (father son : Person)
    (fromPerson : Person → Person → Prop)
    (hasWill : Person → Prop)
    (groundsWilling : Person → Person → Prop)
    (birth : fromPerson son father)
    (paternal : hasWill father)
    (independent : ∀ x y, fromPerson x y → ¬ groundsWilling x y) :
    (fromPerson son father ∧ hasWill father) ∧ ¬ (∀ p, hasWill p → groundsWilling son p) := by
  exact ⟨⟨birth,paternal⟩,fun claims => independent son father birth (claims father paternal)⟩

/-- I.5. Calling the Son beloved does not make every other beloved recipient the Son born of the common nature. Augustine combines the language of the beloved with an additional essential reading. SCTA pll1d5c1-d1e3854. -/
theorem the_beloved_son_in_colossians_and_other_beloved_recipients_do_not_share_one_source_by_nature {Person Reality : Type}
    (father son believer : Person)
    (love nature : Person → Reality)
    (fromReality : Person → Reality → Prop)
    (beloved : Person → Prop)
    (belovedBoth : beloved son ∧ beloved believer)
    (simplicity : love father = nature father)
    (source : fromReality son (love father))
    (creature : ¬ fromReality believer (nature father)) :
    (beloved son ∧ fromReality son (nature father)) ∧ (∃ p, beloved p ∧ ¬ fromReality p (nature father)) := by
  have substance := simplicity_allows_the_fathers_charity_and_substance_to_supply_the_same_essential_description_in_colossians father son love nature fromReality simplicity source
  exact ⟨⟨belovedBoth.1,substance.1⟩,⟨believer,belovedBoth.2,creature⟩⟩

/-- I.5. Lombard reads an author in the context of the reason for his statement. The universal that possessions are received in birth is thereby distinguished from a universal treating the possessions as begotten subjects. SCTA pll1d5c1-d1e3791. -/
theorem a_reader_must_keep_hilarys_question_about_honor_distinct_from_the_unrestricted_rule_that_every_possession_is_begotten {Possession : Type}
    (godhead : Possession)
    (belongs received born : Possession → Prop)
    (possession : belongs godhead)
    (reading : ∀ x, belongs x → received x)
    (shared : ¬ born godhead) :
    (∀ x, belongs x → received x) ∧ (received godhead ∧ ¬ (∀ x, belongs x → born x)) := by
  exact ⟨reading,reading godhead possession,fun statement => shared (statement godhead possession)⟩

end Lombard
