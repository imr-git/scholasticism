import Scholasticism.Aquinas.ManifestingPersonalOriginsByCommonAttributes

namespace Aquinas.Prima

/-- ST I. 39.8, arg. 1 Three witnesses to the opening triad. -/
theorem aquinas_uses_augustines_eternity_clause_while_retaining_hilarys_image_and_gift_clauses
    (Person Kind : Type)
    (hilary augustine lombard aquinas : Person)
    (infinity eternity : Kind)
    (first second third : Person → Kind)
    (h : first hilary = infinity)
    (au : first augustine = eternity)
    (l : first lombard = first augustine)
    (differ : infinity ≠ eternity)
    (image : second hilary = second augustine ∧ second augustine = second lombard)
    (gift : third hilary = third augustine ∧ third augustine = third lombard)
    (summa : first aquinas = first lombard ∧ second aquinas = second lombard ∧ third aquinas = third lombard)
    : first aquinas = eternity ∧ first aquinas ≠ first hilary ∧ second aquinas = second hilary ∧ third aquinas = third hilary := by
  have h1 := Lombard.hilarys_baptismal_triad_and_augustines_citation_agree_in_the_last_two_assignments_while_the_first_words_differ hilary augustine lombard infinity eternity first second third h au l differ image gift
  exact ⟨summa.1.trans h1.2.1,fun eq => h1.2.2.1 (eq.symm.trans summa.1),summa.2.1.trans h1.1.1.symm,summa.2.2.trans h1.1.2.symm⟩

/-- ST I. 39.8, arg. 1 The objection from the more general categories. -/
theorem classifying_duration_form_and_use_under_being_and_operation_excludes_the_triad_only_on_an_inheritance_rule
    (Kind : Type)
    (eternity beauty use being operation : Kind)
    (general : Kind → Kind)
    (assigned : Kind → Prop)
    (terms : general eternity = being ∧ general beauty = being ∧ general use = operation)
    (categories : ¬ assigned being ∧ ¬ assigned operation)
    (inheritance : ∀ k, assigned k → assigned (general k))
    : ¬ assigned eternity ∧ ¬ assigned beauty ∧ ¬ assigned use := by
  exact ⟨fun h => categories.1 (terms.1 ▸ inheritance _ h),fun h => categories.1 (terms.2.1 ▸ inheritance _ h),fun h => categories.2 (terms.2.2 ▸ inheritance _ h)⟩

/-- ST I. 39.8, arg. 2 Unity, equality and concord. -/
theorem the_words_on_account_of_in_augustines_triad_cannot_all_mean_formal_dependence_on_the_person_named
    (Person : Type)
    (father son : Person)
    (credited dependsFormally : Person → Person → Prop)
    (wording : credited father son)
    (underived : ¬ dependsFormally father son)
    : (∃ a b, credited a b ∧ ¬ dependsFormally a b) ∧ ¬ (∀ a b, credited a b → dependsFormally a b) := ⟨⟨father,son,wording,underived⟩,fun universal => underived (universal _ _ wording)⟩

/-- ST I. 39.8, arg. 3 Paul’s Christ and Luke’s healing power. -/
theorem two_attributions_of_power_in_scripture_exclude_treating_every_use_as_exclusive_to_the_father
    (Person : Type)
    (father son spirit : Person)
    (designated : Person → Prop)
    (paul : designated son)
    (lukeReading : designated spirit)
    (personal : son ≠ father ∧ spirit ≠ son)
    : (∃ p q, designated p ∧ designated q ∧ p ≠ q) ∧ ¬ (∀ p, designated p → p = father) := ⟨⟨spirit,son,lukeReading,paul,personal.2⟩,fun only => personal.1 (only _ paul)⟩

/-- ST I. 39.8, arg. 4 A first cause in two orders. -/
theorem the_priority_of_the_final_cause_does_not_by_itself_assign_that_causal_relation_to_an_underived_person
    (Kind : Type)
    (endCause personalOrigin : Kind)
    (first : Kind → Prop)
    (priority : first endCause ∧ first personalOrigin)
    (distinction : endCause ≠ personalOrigin)
    : (∃ x y, first x ∧ first y ∧ x ≠ y) ∧ ¬ (∀ x y, first x → first y → x = y) := ⟨⟨endCause,personalOrigin,priority.1,priority.2,distinction⟩,fun one => distinction (one _ _ priority.1 priority.2)⟩

/-- ST I. 39.8, arg. 5 Truth as likeness. -/
theorem perfect_resemblance_to_a_source_yields_a_personal_reference_if_it_exhausts_the_meaning_of_truth
    (Person : Type)
    (son father : Person)
    (trueName image : Person → Prop)
    (fromSource : Person → Person → Prop)
    (word : trueName son ∧ image son)
    (imagery : ∀ p, image p → fromSource p father)
    (underived : ¬ fromSource father father)
    : fromSource son father ∧ ¬ image father ∧ (trueName father → ¬ (∀ p, trueName p → image p)) := by
  have n : ¬ image father := fun h => underived (imagery _ h)
  exact ⟨imagery _ word.2,n,fun tf r => n (r _ tf)⟩

/-- ST I. 39.8, arg. 5 The book in the Psalm. -/
theorem taking_all_books_to_be_written_artifacts_would_give_the_book_a_personal_source
    (Kind : Type)
    (book : Kind)
    (bookName artifact : Kind → Prop)
    (writes : Kind → Kind → Prop)
    (name : bookName book)
    (material : ∀ x, bookName x → artifact x)
    (craft : ∀ x, artifact x → (∃ w, w ≠ x ∧ writes w x))
    : artifact book ∧ (∃ w, w ≠ book ∧ writes w book) := ⟨material _ name,craft _ (material _ name)⟩

/-- ST I. 39.8, arg. 5 The speaker to Moses. -/
theorem the_demonstrative_would_force_one_person_to_be_all_three_only_if_it_must_pick_an_individual_person
    (Person : Type)
    (father son : Person)
    (selected : Person → Prop)
    (persons : father ≠ son)
    (conflation : ∀ p, selected p → p = father ∧ p = son)
    : ¬ (∃ p, selected p) := fun ⟨p,h⟩ => persons ((conflation p h).1.symm.trans (conflation p h).2)

/-- ST I. 39.8, co. Four questions about one thing. -/
theorem the_four_considerations_order_being_unity_active_power_and_the_relation_to_an_effect
    (Kind : Type)
    (being unity power effects : Kind)
    (stage : Kind → Nat)
    (sequence : stage being < stage unity ∧ stage unity < stage power ∧ stage power < stage effects)
    : stage being < stage effects ∧ being ≠ effects ∧ unity ≠ power := by
  have total := Nat.lt_trans sequence.1 (Nat.lt_trans sequence.2.1 sequence.2.2)
  exact ⟨total,fun e => Nat.ne_of_lt total (congrArg stage e),fun e => Nat.ne_of_lt sequence.2.1 (congrArg stage e)⟩

/-- ST I. 39.8, co. Eternity in the first consideration. -/
theorem eternity_resembles_the_fathers_lack_of_origin_without_withholding_eternity_from_the_son
    (Person Kind : Type)
    (father son : Person)
    (present : Person → Kind → Prop)
    (eternal born underived : Person → Prop)
    (arises : Person → Person → Prop)
    (f : underived father)
    (s : born son)
    (origin : arises son father)
    (common : eternal son)
    (times : ∀ p, eternal p → (∀ t, present p t))
    (opposite : ∀ p, underived p → ¬ born p)
    : (arises son father ∧ eternal son) ∧ ¬ (∃ t, present father t ∧ ¬ present son t) ∧ ¬ underived son := by
  have h := Lombard.the_sons_receiving_his_eternal_being_from_the_father_does_not_require_a_time_at_which_the_father_lacked_the_son father son present eternal born underived arises f s origin common times opposite
  exact ⟨h.1,h.2.1,fun prior => opposite _ prior s⟩

/-- ST I. 39.8, co. Beauty in the first consideration. -/
theorem integrity_proportion_and_clarity_supply_different_grounds_for_ascribing_beauty_to_the_son
    (Person : Type)
    (son : Person)
    (fullness exactImage expressedWord integrity proportion clarity beautiful : Person → Prop)
    (titles : fullness son ∧ exactImage son ∧ expressedWord son)
    (complete : ∀ p, fullness p → integrity p)
    (likeness : ∀ p, exactImage p → proportion p)
    (intelligible : ∀ p, expressedWord p → clarity p)
    (analysis : ∀ p, beautiful p ↔ integrity p ∧ proportion p ∧ clarity p)
    : beautiful son ∧ integrity son ∧ proportion son ∧ clarity son := by
  have all : integrity son ∧ proportion son ∧ clarity son := ⟨complete _ titles.1,likeness _ titles.2.1,intelligible _ titles.2.2⟩
  exact ⟨(analysis _).2 all,all⟩

/-- ST I. 39.8, co. The beauty of a representation. -/
theorem a_faithful_image_can_be_beautiful_even_if_its_subject_is_ugly
    (Kind : Type)
    (portrait sitter : Kind)
    (exactPortrayal : Kind → Kind → Prop)
    (beautiful : Kind → Prop)
    (image : exactPortrayal portrait sitter)
    (faithful : ∀ x y, exactPortrayal x y → beautiful x)
    (ugly : ¬ beautiful sitter)
    : beautiful portrait ∧ ¬ (∀ x y, exactPortrayal x y → beautiful x → beautiful y) := by
  have b := faithful _ _ image
  exact ⟨b,fun all => ugly (all _ _ image b)⟩

/-- ST I. 39.8, co. Use and enjoyment in the first consideration. -/
theorem the_broader_use_of_use_contains_joyful_enjoyment_but_is_not_exhausted_by_it
    (Kind : Type)
    (endGood means : Kind)
    (taken delights : Kind → Prop)
    (enjoys : Kind → Prop)
    (enjoyment : ∀ k, enjoys k ↔ taken k ∧ delights k)
    (endCase : taken endGood ∧ delights endGood)
    (instrument : taken means ∧ ¬ delights means)
    : enjoys endGood ∧ (∀ k, enjoys k → taken k) ∧ ¬ (∀ k, taken k → enjoys k) := ⟨(enjoyment _).2 endCase,fun k e => ((enjoyment k).1 e).1,fun all => instrument.2 (((enjoyment _).1 (all _ instrument.1)).2)⟩

/-- ST I. 39.8, co. Love and Gift in the two applications. -/
theorem the_spirit_can_be_named_under_mutual_enjoyment_as_love_and_under_human_enjoyment_as_gift
    (Person Kind : Type)
    (father son human : Person)
    (spirit : Kind)
    (joy : Person → Person → Kind → Prop)
    (bestowed : Kind → Person → Prop)
    (reciprocity : joy father son spirit ∧ joy son father spirit)
    (gift : bestowed spirit human)
    (creature : human ≠ father ∧ human ≠ son)
    : (∃ g, joy father son g ∧ joy son father g ∧ bestowed g human) ∧ (∃ p, bestowed spirit p ∧ p ≠ father ∧ p ≠ son) := by
  have h := Lombard.mutual_joy_and_the_diffusion_of_a_gift_to_creatures_have_distinct_recipients_and_can_both_signify_the_one_spirit father son human spirit joy bestowed reciprocity gift creature
  exact ⟨h.1,⟨human,gift,creature⟩⟩

/-- ST I. 39.8, co. Three ways of being one in the second consideration. -/
theorem absolute_unity_relational_equality_and_concord_of_two_require_different_personal_terms
    (Kind : Type)
    (unity equality concord : Kind)
    (terms : Kind → Nat)
    (absolute : terms unity = 0)
    (relative : terms equality = 1)
    (joint : terms concord = 2)
    : terms unity < terms equality ∧ terms equality < terms concord ∧ unity ≠ concord := by
  have h : terms unity < terms concord := by simp [absolute,joint]
  exact ⟨by simp [absolute,relative],by simp [relative,joint],fun e => Nat.ne_of_lt h (congrArg terms e)⟩

/-- ST I. 39.8, co. What on account of first means. -/
theorem first_disclosure_of_reciprocal_equality_in_the_son_does_not_make_the_son_the_source_of_the_fathers_perfection
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (equalIn derives : Person → Person → Prop)
    (same : nature father = nature son)
    (equality : ∀ p q, nature p = nature q → equalIn p q)
    (sonFrom : derives son father)
    (fatherNotFrom : ¬ derives father son)
    : (equalIn father son ∧ equalIn son father) ∧ ¬ (∀ p q, equalIn p q → derives p q) := by
  have h := Lombard.the_images_received_equality_is_reciprocal_in_perfection_and_asymmetric_in_its_origin father son nature equalIn derives same equality sonFrom fatherNotFrom
  exact ⟨⟨h.1.2,h.1.1⟩,fun r => h.2.2 (r _ _ h.1.2)⟩

/-- ST I. 39.8, co. What is supplied by the bond. -/
theorem a_shared_nature_and_a_named_bond_of_love_have_different_conditions_of_intelligibility
    (Person Kind : Type)
    (father son spirit : Person)
    (full reduced : Kind)
    (represented : Kind → Person → Prop)
    (bond : Kind → Person → Person → Prop)
    (fullTerms : represented full father ∧ represented full son ∧ represented full spirit)
    (reducedTerms : represented reduced father ∧ represented reduced son ∧ ¬ represented reduced spirit)
    (incidence : ∀ k, bond k father son ↔ represented k father ∧ represented k son ∧ represented k spirit)
    : bond full father son ∧ ¬ bond reduced father son ∧ ¬ (∀ k, represented k father → represented k son → bond k father son) := by
  have no : ¬ bond reduced father son := fun h => reducedTerms.2.2 (((incidence _).1 h).2.2)
  exact ⟨(incidence _).2 fullTerms,no,fun rule => no (rule _ reducedTerms.1 reducedTerms.2.1)⟩

/-- ST I. 39.8, co. Sufficiency for causing in the third consideration. -/
theorem power_wisdom_and_goodness_each_match_a_personal_property_and_correct_a_different_creaturely_comparison
    (Kind Person : Type)
    (power wisdom goodness : Kind)
    (father son spirit : Person)
    (fits corrects manifests : Kind → Person → Prop)
    (source : fits power father ∧ corrects power father)
    (word : fits wisdom son ∧ corrects wisdom son)
    (love : fits goodness spirit ∧ corrects goodness spirit)
    (either : ∀ n p, fits n p ∨ corrects n p → manifests n p)
    : (manifests power father ∧ manifests wisdom son ∧ manifests goodness spirit) ∧ (∃ n p, fits n p ∧ corrects n p) := ⟨⟨either _ _ (Or.inl source.1),either _ _ (Or.inl word.1),either _ _ (Or.inr love.2)⟩,⟨goodness,spirit,love⟩⟩

/-- ST I. 39.8, co. Power and what issues from power. -/
theorem an_effect_called_a_powerful_deed_does_not_require_reassigning_the_capacity_which_produces_it
    (Kind : Type)
    (capacity deed : Kind)
    (provides issuesFrom : Kind → Kind → Prop)
    (namedPower : Kind → Prop)
    (cause : provides capacity deed)
    (production : ∀ p d, provides p d → issuesFrom d p)
    (different : deed ≠ capacity)
    (language : namedPower capacity ∧ namedPower deed)
    : issuesFrom deed capacity ∧ (∃ x y, namedPower x ∧ namedPower y ∧ x ≠ y) ∧ ¬ (∀ x, namedPower x → x = capacity) := ⟨production _ _ cause,⟨deed,capacity,language.2,language.1,different⟩,fun only => different (only _ language.2)⟩

/-- ST I. 39.8, co. From whom in the fourth consideration. -/
theorem excluding_material_causation_leaves_an_efficient_reading_of_from_in_the_creation_claim
    (Kind : Type)
    (god effect : Kind)
    (material efficient fromClause : Kind → Kind → Prop)
    (pauline : fromClause effect god)
    (readings : ∀ x y, fromClause x y → material y x ∨ efficient y x)
    (immaterial : ¬ material god effect)
    : efficient god effect ∧ ¬ (∀ x y, fromClause x y → material y x) := ⟨(readings _ _ pauline).elim (fun m => (immaterial m).elim) id,fun universal => immaterial (universal _ _ pauline)⟩

/-- ST I. 39.8, co. Through whom in the fourth consideration. -/
theorem the_personal_and_exemplary_readings_of_through_preserve_the_sons_agency
    (Kind : Type)
    (son hammer art work : Kind)
    (through : Kind → Kind → Prop)
    (receivesOrigin instrument exemplary : Kind → Prop)
    (word : through work son ∧ receivesOrigin son ∧ ¬ instrument son)
    (tool : through work hammer ∧ instrument hammer)
    (ruleOfArt : through work art ∧ exemplary art)
    : (∃ x, through work x ∧ receivesOrigin x ∧ ¬ instrument x) ∧ (∃ x, through work x ∧ exemplary x) ∧ (∃ x, through work x ∧ instrument x) ∧ ¬ (∀ x, through work x → instrument x) := ⟨⟨son,word⟩,⟨art,ruleOfArt⟩,⟨hammer,tool⟩,fun universal => word.2.2 (universal _ word.1)⟩

/-- ST I. 39.8, co. In whom in the fourth consideration. -/
theorem exemplary_presence_in_knowledge_and_preservation_in_goodness_supply_two_senses_of_containment
    (Kind Person : Type)
    (effect : Kind)
    (son spirit : Person)
    (known preserved directed : Kind → Prop)
    (illustratedBy : Kind → Person → Prop)
    (likeness : known effect)
    (government : preserved effect ∧ directed effect)
    (knowledgeRule : ∀ x, known x → illustratedBy x son)
    (goodnessRule : ∀ x, preserved x → directed x → illustratedBy x spirit)
    (persons : son ≠ spirit)
    : (illustratedBy effect son ∧ illustratedBy effect spirit) ∧ ¬ (∀ x p q, illustratedBy x p → illustratedBy x q → p = q) := by
  have s := knowledgeRule _ likeness
  have h := goodnessRule _ government.1 government.2
  exact ⟨⟨s,h⟩,fun unique => persons (unique _ _ _ s h)⟩

/-- ST I. 39.8, co. Why final priority supplies no new personal origin. -/
theorem each_persons_being_the_ultimate_end_excludes_making_personal_origin_a_motion_toward_an_unpossessed_end
    (Person : Type)
    (father son : Person)
    (fromPerson directedTo : Person → Person → Prop)
    (ultimate : Person → Prop)
    (origin : fromPerson son father)
    (perfection : ultimate son)
    (lack : ∀ p q, directedTo p q → ¬ ultimate p)
    : fromPerson son father ∧ ¬ directedTo son father ∧ ¬ (∀ p q, fromPerson p q → directedTo p q) := by
  have no : ¬ directedTo son father := fun h => lack _ _ h perfection
  exact ⟨origin,no,fun rule => no (rule _ _ origin)⟩

/-- ST I. 39.8, ad 1 Truth in the last objection. -/
theorem truth_in_intellect_or_thing_can_be_common_while_perfect_likeness_of_an_origin_is_personal
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (trueNature : Kind → Prop)
    (imageOf : Person → Person → Prop)
    (one : nature father = nature son)
    (trueSon : trueNature (nature son))
    (image : imageOf son father)
    (source : ∀ p, ¬ imageOf father p)
    : (trueNature (nature father) ∧ trueNature (nature son)) ∧ (∃ x, imageOf son x) ∧ ¬ (∀ p, trueNature (nature p) → (∃ x, imageOf p x)) := by
  have trueFather : trueNature (nature father) := one.symm ▸ trueSon
  exact ⟨⟨trueFather,trueSon⟩,⟨father,image⟩,fun rule => (rule _ trueFather).elim (fun x h => source _ h)⟩

/-- ST I. 39.8, ad 1 The book of life in the last objection. -/
theorem the_book_of_life_names_knowledge_of_the_elect_without_requiring_an_external_scribe
    (Kind : Type)
    (person : Kind)
    (chosen selected retained enrolled ink : Kind → Prop)
    (byWriter : Kind → Prop)
    (election : chosen person)
    (choice : ∀ x, chosen x → selected x)
    (memory : ∀ x, selected x → retained x)
    (book : ∀ x, retained x → enrolled x)
    (immaterial : ¬ ink person)
    (artifact : ∀ x, byWriter x → ink x)
    : (enrolled person ∧ ¬ byWriter person) ∧ ¬ (∀ x, enrolled x → byWriter x) := by
  have record := the_analogy_of_a_conscript_roll_applies_to_remembered_selection_without_requiring_a_written_artifact Kind person chosen selected retained enrolled ink election choice memory book immaterial
  have no : ¬ byWriter person := fun h => immaterial (artifact _ h)
  exact ⟨⟨record.1,no⟩,fun all => no (all _ record.1)⟩

/-- ST I. 39.8, ad 1 He who is in the last objection. -/
theorem an_indefinite_he_who_is_and_a_relative_attached_to_the_begotten_subject_have_different_extensions
    (Person : Type)
    (father son : Person)
    (isDivine begotten liberates : Person → Prop)
    (common : isDivine father ∧ isDivine son)
    (birth : begotten son ∧ ¬ begotten father)
    (mission : liberates son)
    : (∃ p, isDivine p ∧ begotten p ∧ liberates p) ∧ ¬ (∀ p, isDivine p → begotten p) := ⟨⟨son,common.2,birth.1,mission⟩,fun all => birth.2 (all _ common.1)⟩

/-- ST I. 39.8, ad 1 This God of mine. -/
theorem grammatical_demonstration_can_pick_out_a_stone_or_a_donkey_as_well_as_a_person
    (Kind : Type)
    (stone donkey deity : Kind)
    (demonstrable personal : Kind → Prop)
    (grammar : demonstrable stone ∧ demonstrable donkey ∧ demonstrable deity)
    (examples : ¬ personal stone ∧ ¬ personal donkey)
    : demonstrable deity ∧ (∃ x, demonstrable x ∧ ¬ personal x) ∧ ¬ (∀ x, demonstrable x → personal x) := ⟨grammar.2.2,⟨donkey,grammar.2.1,examples.2⟩,fun rule => examples.1 (rule _ grammar.1)⟩

end Aquinas.Prima
