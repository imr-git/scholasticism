import Scholasticism.Lombard.HypostasisAndNatureArguments
namespace Lombard

/-- III.6.2. Temporal conditions of antecedent human merit on the first account. SCTA pl-l3d6c2-d1e151, pl-l3d6c2-d1e169, pl-l3d6c2-d1e178, pl-l3d6c2-d1e184, pl-l3d6c2-d1e206. -/
theorem assumption_at_the_beginning_of_human_existence_excludes_antecedent_human_merit {Time : Type}
    (humanExists inUnion meritsUnion : Time → Prop)
    (immediate : ∀ t, humanExists t → inUnion t)
    (antecedent : ∀ t, meritsUnion t → humanExists t ∧ ¬ inUnion t) :
    ¬ (∃ t, meritsUnion t) := by
  exact the_presence_of_union_throughout_the_assumed_human_life_excludes_antecedent_merit_for_the_union humanExists inUnion meritsUnion immediate antecedent

/-- III.6.3. The new composite description need not imply a newly existing person. SCTA pl-l3d6c3-d1e117, pl-l3d6c3-d1e132, pl-l3d6c3-d1e145, pl-l3d6c3-d1e163, pl-l3d6c3-d1e172. -/
theorem the_same_person_can_be_simple_before_and_composite_after_on_the_second_account {Time Person : Type}
    (prior after : Time)
    (word : Person)
    (subject : Time → Person)
    (composite : Time → Person → Prop)
    (beforeSubject : subject prior = word)
    (afterSubject : subject after = word)
    (simple : ¬ composite prior word)
    (assumed : composite after word) :
    subject prior = subject after ∧ ¬ composite prior (subject prior) ∧ composite after (subject after) := by
  exact ⟨beforeSubject.trans afterSubject.symm, beforeSubject ▸ simple, afterSubject ▸ assumed⟩

/-- III.6.5–6. Identify the matching case in the fourfold taxonomy of habit. SCTA pl-l3d6c5-d1e129, pl-l3d6c6-d1e114, pl-l3d6c6-d1e120, pl-l3d6c6-d1e126, pl-l3d6c6-d1e132, pl-l3d6c6-d1e154, pl-l3d6c6-d1e163. -/
theorem the_habit_analogy_selects_change_in_the_assumed_without_change_in_the_assumer {Example : Type}
    (wisdom food ring garment : Example)
    (addedChanged recipientChanged : Example → Prop)
    (wisdomCase : ¬ addedChanged wisdom ∧ recipientChanged wisdom)
    (foodCase : addedChanged food ∧ recipientChanged food)
    (ringCase : ¬ addedChanged ring ∧ ¬ recipientChanged ring)
    (garmentCase : addedChanged garment ∧ ¬ recipientChanged garment) :
    (addedChanged garment ∧ ¬ recipientChanged garment) ∧ ¬ (addedChanged wisdom ∧ ¬ recipientChanged wisdom) ∧ ¬ (addedChanged food ∧ ¬ recipientChanged food) ∧ ¬ (addedChanged ring ∧ ¬ recipientChanged ring) := by
  exact ⟨garmentCase, fun h => wisdomCase.1 h.1, fun h => h.2 foodCase.2, fun h => ringCase.1 h.1⟩

/-- III.6.3–6. Two accounts share a common confession and are distinct positions about composition. SCTA pl-l3d6c4-d1e117, pl-l3d6c5-d1e117, pl-l3d6c6-d1e248. -/
theorem agreement_on_personal_unity_leaves_the_reported_accounts_of_composition_distinct {Account : Type}
    (second third : Account)
    (one composite : Account → Prop)
    (unity : one second ∧ one third)
    (composition : composite second)
    (clothing : ¬ composite third) :
    second ≠ third ∧ ¬ (∀ a, one a → composite a) ∧ ¬ (∀ a, one a → ¬ composite a) := by
  have openQuestion := one_person_does_not_adjudicate_the_three_accounts second third one composite unity.1 unity.2 composition clothing
  exact ⟨fun same => clothing (same ▸ composition), openQuestion⟩

/-- III.6. The first party quotes equality by divinity and inferiority by humanity. SCTA pl-l3d6c2-d1e160. -/
theorem the_sons_equality_and_inferiority_are_indexed_to_distinct_natures {Nature Person : Type}
    (divine human : Nature)
    (son father : Person)
    (equalAs lessAs : Person → Person → Nature → Prop)
    (equality : equalAs son father divine)
    (lowly : lessAs son father human)
    (strict : ∀ n, lessAs son father n → ¬ equalAs son father n) :
    divine ≠ human ∧ (∃ p, equalAs p father divine ∧ lessAs p father human) := by
  exact ⟨fun h => strict human lowly (h ▸ equality), ⟨son, equality, lowly⟩⟩

/-- III.6. The authorities adduced for the third account place bodily appearance in the humanity of the one eternally invisible Son. SCTA pl-l3d6c6-d1e199, pl-l3d6c6-d1e209. -/
theorem the_eternal_words_appearance_in_a_humanity_need_not_make_the_divine_nature_visible {Person Nature : Type}
    (word : Person)
    (human divine : Nature)
    (appearsIn : Person → Nature → Prop)
    (manifest : appearsIn word human)
    (invisible : ¬ appearsIn word divine) :
    human ≠ divine ∧ ¬ (∀ x y, appearsIn word x → appearsIn word y) := by
  exact ⟨fun h => invisible (h ▸ manifest), fun spread => invisible (spread human divine manifest)⟩

/-- III.6. The first account treats soul and flesh as the human constituents while referring man and Word to the same person. SCTA pl-l3d6c2-d1e117. -/
theorem on_the_first_account_predication_of_divinity_of_the_man_does_not_make_the_divine_nature_a_constituent_part {Person Part : Type}
    (word human : Person)
    (soul flesh godhead : Part)
    (partOf : Part → Person → Prop)
    (subject : human = word)
    (constituents : ∀ x, partOf x human ↔ x = soul ∨ x = flesh)
    (notSoul : godhead ≠ soul)
    (notFlesh : godhead ≠ flesh) :
    partOf soul word ∧ partOf flesh word ∧ ¬ partOf godhead word := by
  subst word
  refine ⟨(constituents soul).2 (Or.inl rfl), (constituents flesh).2 (Or.inr rfl), ?_⟩
  exact fun h => ((constituents godhead).1 h).elim notSoul notFlesh

/-- III.6. Augustine and Hilary affirm the assumption of real humanity and the abiding identity of the Son. SCTA pl-l3d6c6-d1e169, pl-l3d6c6-d1e218. -/
theorem being_clothed_with_humanity_in_the_two_testimonies_does_not_make_the_word_cease_to_be_divine {Stage : Type}
    (before after : Stage)
    (divine hasHumanFlesh hasRationalSoul : Stage → Prop)
    (prior : divine before)
    (remaining : divine after)
    (flesh : hasHumanFlesh after)
    (soul : hasRationalSoul after) :
    (divine before ∧ divine after) ∧ (hasHumanFlesh after ∧ hasRationalSoul after) ∧ ¬ (∀ t, hasHumanFlesh t → ¬ divine t) := by
  exact ⟨⟨prior, remaining⟩, ⟨flesh, soul⟩, fun replaces => replaces after flesh remaining⟩

/-- III.6. The Christological titles refer to one person whose divine and human predicates have different histories. Augustine, De Trinitate XIII.19.24 and Enchiridion §§38 and 35. SCTA pl-l3d6c2-d1e123, pl-l3d6c2-d1e139. -/
theorem the_human_and_divine_titles_name_one_son_despite_their_different_temporal_conditions {Person Title Stage : Type}
    (word flesh : Title)
    (son : Person)
    (early late : Stage)
    (names : Title → Person)
    (divineAs humanAs : Person → Stage → Prop)
    (wordNames : names word = son)
    (fleshNames : names flesh = son)
    (divinity : ∀ t, divineAs son t)
    (prior : ¬ humanAs son early)
    (incarnation : humanAs son late) :
    names word = names flesh ∧ (divineAs (names flesh) early ∧ ¬ humanAs (names flesh) early) ∧ (divineAs (names word) late ∧ humanAs (names word) late) ∧ early ≠ late := by
  rw [wordNames, fleshNames]
  exact ⟨rfl, ⟨divinity early, prior⟩, ⟨divinity late, incarnation⟩, fun eq => prior (eq ▸ incarnation)⟩

/-- III.6. The shared maxim in the testimony under Augustine and Prosper is that the nature and reality of a constituent belong to what is constituted from it. On the second account John of Damascus supplies the contrasting properties of the natures. SCTA pl-l3d6c3-d1e120, pl-l3d6c3-d1e132, pl-l3d6c3-d1e145. -/
theorem the_reality_of_two_distinguishable_constituents_can_be_affirmed_of_one_subject {Subject Aspect : Type}
    (subject : Subject)
    (first second : Aspect)
    (constitutes realIn : Aspect → Subject → Prop)
    (mark : Aspect → Prop)
    (components : constitutes first subject ∧ constitutes second subject)
    (maxim : ∀ x s, constitutes x s → realIn x s)
    (opposed : mark first ∧ ¬ mark second) :
    (realIn first subject ∧ realIn second subject) ∧ first ≠ second ∧ ¬ (∀ x y, realIn x subject → realIn y subject → x = y) := by
  have firstReal := maxim first subject components.1
  have secondReal := maxim second subject components.2
  have distinct : first ≠ second := fun eq => opposed.2 (eq ▸ opposed.1)
  exact ⟨⟨firstReal, secondReal⟩, distinct, fun collapse => distinct (collapse first second firstReal secondReal)⟩

/-- III.6. A true human nature explains true humanity, flesh and a rational soul together its completeness, and reception of the servant form the emptying of the continuing divine subject. Fulgentius, De fide ad Petrum §§10, 20–21. SCTA pl-l3d6c6-d1e169, pl-l3d6c6-d1e184, pl-l3d6c6-d1e193. -/
theorem the_completeness_of_the_humanity_assumed_requires_both_flesh_and_a_rational_soul {Person : Type}
    (word : Person)
    (realHuman hasFlesh hasRationalSoul completeHuman divine empties : Person → Prop)
    (humanity : realHuman word)
    (flesh : hasFlesh word)
    (soul : hasRationalSoul word)
    (full : ∀ p, completeHuman p ↔ hasFlesh p ∧ hasRationalSoul p)
    (godhead : divine word)
    (servant : empties word) :
    (realHuman word ∧ completeHuman word ∧ divine word) ∧ (∀ p, ¬ hasRationalSoul p → ¬ completeHuman p) ∧ ¬ (∀ p, empties p → ¬ divine p) := by
  refine ⟨⟨humanity, (full word).2 ⟨flesh, soul⟩, godhead⟩, ?_, fun lost => lost word servant godhead⟩
  exact fun p absent whole => absent ((full p).1 whole).2

/-- III.6. Pseudo-Augustine, appendix sermon 238 §3, continues the same argument about maternal descent cited in III.4. The second school gives the one Son the paternal and maternal natures in their respective senses. SCTA pl-l3d6c3-d1e151. -/
theorem descent_through_the_mother_and_equality_of_nature_with_the_father_belong_to_one_son_under_different_respects {Person Nature : Type}
    (father mary son : Person)
    (paternal maternal : Nature)
    (davidic fromMaleSeed : Person → Prop)
    (takesFlesh : Person → Person → Prop)
    (shares : Person → Nature → Prop)
    (created : Nature → Prop)
    (ancestry : davidic mary)
    (birth : takesFlesh son mary)
    (transmission : ∀ x y, takesFlesh x y → davidic y → davidic x)
    (virginal : ¬ fromMaleSeed son)
    (maryHuman : shares mary maternal)
    (fromMother : ∀ x y, takesFlesh x y → shares y maternal → shares x maternal)
    (fromFather : shares father paternal ∧ shares son paternal)
    (different : created maternal ∧ ¬ created paternal) :
    (davidic son ∧ ¬ (∀ p, davidic p → fromMaleSeed p)) ∧ (shares mary maternal ∧ shares son maternal) ∧ (shares father paternal ∧ shares son paternal) ∧ maternal ≠ paternal := by
  have david := davidic_material_descent_is_compatible_with_absence_of_a_human_father_at_conception mary son davidic fromMaleSeed takesFlesh ancestry birth transmission virginal
  exact ⟨david, ⟨maryHuman, fromMother son mary birth maryHuman⟩, fromFather, fun same => different.2 (same ▸ different.1)⟩

/-- III.6. Hilary distinguishes the divine Word from the soul which belongs to Christ’s human constitution. The first school invokes his paired affirmations. The reductio spells out the disputed substitution tested in his surrounding text. SCTA pl-l3d6c2-d1e194. -/
theorem the_flesh_and_soul_named_by_hilary_do_not_make_the_word_a_substitute_for_the_human_soul {Part Person : Type}
    (soul flesh : Part)
    (son : Person)
    (humanConstituent : Part → Person → Prop)
    (givesBodilyLife : Part → Prop)
    (wordInPlaceOfSoul : Prop)
    (humanParts : humanConstituent flesh son ∧ humanConstituent soul son)
    (animates : givesBodilyLife soul)
    (replacement : wordInPlaceOfSoul → ¬ (∃ x, humanConstituent x son ∧ givesBodilyLife x)) :
    (humanConstituent flesh son ∧ (∃ x, humanConstituent x son ∧ givesBodilyLife x)) ∧ ¬ wordInPlaceOfSoul := by
  have witness : ∃ x, humanConstituent x son ∧ givesBodilyLife x := ⟨soul, humanParts.2, animates⟩
  exact ⟨⟨humanParts.1, witness⟩, fun replaces => replacement replaces witness⟩

/-- III.6. The first school allows converse expressions of becoming. Personal coreference and the lasting divinity of the Son distinguish the new truth of a combined description from the beginning of divinity in the person. SCTA pl-l3d6c1-d1e117, pl-l3d6c2-d1e117. -/
theorem converse_present_predications_about_the_one_son_do_not_convert_a_new_human_predicate_into_a_new_divine_one {Title Person Stage : Type}
    (word man : Title)
    (son : Person)
    (before incarnate : Stage)
    (names : Title → Person)
    (divine human : Person → Stage → Prop)
    (divineTitle : names word = son)
    (humanTitle : names man = son)
    (eternal : ∀ t, divine son t)
    (prior : ¬ human son before)
    (assumed : human son incarnate) :
    (names word = names man ∧ names man = names word) ∧ (¬ human (names word) before ∧ human (names word) incarnate) ∧ ¬ (¬ divine (names man) before ∧ divine (names man) incarnate) := by
  have one := the_human_and_divine_titles_name_one_son_despite_their_different_temporal_conditions word man son before incarnate names divine human divineTitle humanTitle eternal prior assumed
  have earlier : ¬ human (names word) before := divineTitle ▸ prior
  exact ⟨⟨one.1, one.1.symm⟩, ⟨earlier, one.2.2.1.2⟩, fun begins => begins.1 one.2.1.1⟩

/-- III.6. The third school requires an additional exclusion for its reductio. Aquinas expressly rejects the claim that the hypothetical consequent is absurd in his exposition of this passage. SCTA pl-l3d6c4-d1e117. -/
theorem the_third_schools_argument_from_a_hypothetical_female_assumption_requires_its_claim_of_absurdity {Reading : Type}
    (school commentator : Reading)
    (allowsEssential allowsFemaleAssumption acceptsConsequent : Reading → Prop)
    (possibility : allowsFemaleAssumption school ∧ allowsFemaleAssumption commentator)
    (conditional : ∀ r, allowsEssential r → allowsFemaleAssumption r → acceptsConsequent r)
    (rejected : ¬ acceptsConsequent school)
    (alternative : allowsEssential commentator) :
    ¬ allowsEssential school ∧ acceptsConsequent commentator ∧ ¬ (∀ r, allowsFemaleAssumption r → ¬ allowsEssential r) := by
  have failure : ¬ allowsEssential school := fun e => rejected (conditional school e possibility.1)
  have accepted := conditional commentator alternative possibility.2
  exact ⟨failure, accepted, fun all => all commentator possibility.2 alternative⟩

/-- III.6. The hypothetical concerns the humanity assumed. A predicate of that humanity and a true personal predication about the assumed subject do not make it a predicate of the divine nature. SCTA pl-l3d6c4-d1e117. -/
theorem a_possible_female_assumption_does_not_make_the_divine_nature_sexually_differentiated {Person Nature : Type}
    (word : Person)
    (humanity divinity : Nature)
    (belongsTo : Nature → Person → Prop)
    (female :  Nature → Prop)
    (human : belongsTo humanity word)
    (divine : belongsTo divinity word)
    (hypothesis : female humanity)
    (immaterial : ¬ female divinity) :
    (∃ n, belongsTo n word ∧ female n) ∧ (∃ n, belongsTo n word ∧ ¬ female n) ∧ humanity ≠ divinity ∧ ¬ (∀ n m, belongsTo n word → belongsTo m word → female n → female m) := by
  exact ⟨⟨humanity, human, hypothesis⟩, ⟨divinity, divine, immaterial⟩, (fun same => immaterial (same ▸ hypothesis)), fun all => immaterial (all humanity divinity human divine hypothesis)⟩

/-- III.6. Augustines list puts clothing third and the ring fourth. Lombard and his Pauline gloss reverse the two ordinal labels. Their criterion concerning what is changed continues to select the garment. SCTA pl-l3d6c6-d1e126, pl-l3d6c6-d1e132, pl-l3d6c6-d1e154. -/
theorem the_garment_fits_the_same_pattern_in_augustines_third_case_and_lombards_fourth {Example : Type}
    (wisdom food ring garment : Example)
    (added recipient : Example → Prop)
    (augustine lombard : Example → Nat)
    (wisdomCase : ¬ added wisdom ∧ recipient wisdom)
    (foodCase : added food ∧ recipient food)
    (ringCase : ¬ added ring ∧ ¬ recipient ring)
    (garmentCase : added garment ∧ ¬ recipient garment)
    (patristic : augustine garment = 3 ∧ augustine ring = 4)
    (scholastic : lombard garment = 4 ∧ lombard ring = 3) :
    (added garment ∧ ¬ recipient garment) ∧ ¬ (added ring ∧ ¬ recipient ring) ∧ augustine garment = lombard ring ∧ augustine garment ≠ lombard garment := by
  have fitting := the_habit_analogy_selects_change_in_the_assumed_without_change_in_the_assumer wisdom food ring garment added recipient wisdomCase foodCase ringCase garmentCase
  have different : augustine garment ≠ lombard garment := by rw [patristic.1, scholastic.1]; decide
  exact ⟨fitting.1, fitting.2.2.2, patristic.1.trans scholastic.2.symm, different⟩

/-- III.6. Augustines letter to Honoratus gives the scriptural verbal clause where Lombards Sentences and Pauline gloss give the nominal expression God-man. In both the stated purposes are one person and rejection of a conversion of divinity into flesh. SCTA pl-l3d6c5-d1e117. -/
theorem a_grammatical_change_from_word_became_flesh_to_god_man_preserves_the_single_person_without_conversion {Text Reading : Type}
    (letter sentences : Text)
    (verbal nominal : Reading)
    (wording : Text → Reading)
    (onePerson convertsToFlesh : Text → Prop)
    (original : wording letter = verbal)
    (reported : wording sentences = nominal)
    (distinct : verbal ≠ nominal)
    (person : onePerson letter ∧ onePerson sentences)
    (stability : ¬ convertsToFlesh letter ∧ ¬ convertsToFlesh sentences) :
    wording letter ≠ wording sentences ∧ (onePerson letter ∧ ¬ convertsToFlesh letter) ∧ (onePerson sentences ∧ ¬ convertsToFlesh sentences) ∧ ¬ (∀ x y, onePerson x → onePerson y → wording x = wording y) := by
  have words : wording letter ≠ wording sentences := fun same => distinct (original.symm.trans (same.trans reported))
  exact ⟨words, ⟨person.1, stability.1⟩, ⟨person.2, stability.2⟩, fun all => words (all letter sentences person.1 person.2)⟩

/-- III.6. In the source Augustine compares the one Spirit giving grace at Christs beginning and at the beginning of faith. He distinguishes forgiveness of previous fault in the Christian from its complete absence in Christ. SCTA pl-l3d6c2-d1e178. -/
theorem the_same_spirit_can_remit_a_christians_fault_and_preserve_christ_from_ever_contracting_fault {Person Giver : Type}
    (christ christian : Person)
    (spirit : Giver)
    (source : Person → Giver)
    (everSinned forgiven : Person → Prop)
    (conception : source christ = spirit)
    (newBirth : source christian = spirit)
    (innocence : ¬ everSinned christ)
    (remission : forgiven christian)
    (priorFault : ∀ p, forgiven p → everSinned p) :
    (source christ = source christian ∧ ¬ everSinned christ ∧ forgiven christian) ∧ christ ≠ christian ∧ ¬ (∀ x y, source x = source y → (everSinned x ↔ everSinned y)) := by
  have giver := conception.trans newBirth.symm
  have past := priorFault christian remission
  exact ⟨⟨giver, innocence, remission⟩, (fun same => innocence (same ▸ past)), fun all => innocence ((all christ christian giver).2 past)⟩

end Lombard
