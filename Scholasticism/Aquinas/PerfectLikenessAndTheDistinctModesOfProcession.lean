import Scholasticism.Lombard.ImageSoulAndParadiseArguments
import Scholasticism.Aquinas.TheExemplarTheLikenessAndItsOrigin

namespace Aquinas.Prima

/-- ST I. 35.2, arg. 1 The image of the Son in John of Damascus. -/
theorem the_spirit_as_the_sons_image_in_damascenes_text_challenges_the_unqualified_restriction_of_the_title
    (Person : Type)
    (son father spirit : Person)
    (imageOf : Person → Person → Prop)
    (proper : Person → Prop)
    (text : imageOf son father ∧ imageOf spirit son)
    (sameSense : ∀ p q, imageOf p q → proper p)
    (persons : spirit ≠ son)
    : (proper son ∧ proper spirit) ∧ ¬ (∀ p, proper p → p = son) := ⟨⟨sameSense _ _ text.1,sameSense _ _ text.2⟩,fun all => persons (all _ (sameSense _ _ text.2))⟩

/-- ST I. 35.2, arg. 2 Expressed likeness in a procession. -/
theorem taking_every_received_likeness_to_be_an_image_would_include_the_spirit_in_the_same_classification
    (Person : Type)
    (father spirit son : Person)
    (fromSource resembles imageOf : Person → Person → Prop)
    (spiritOrigin : fromSource spirit father)
    (communication : resembles spirit father)
    (definition : ∀ x y, fromSource x y → resembles x y → imageOf x y)
    (distinction : spirit ≠ son)
    : imageOf spirit father ∧ ¬ (∀ x, imageOf x father → x = son) := ⟨definition _ _ spiritOrigin communication,fun all => distinction (all _ (definition _ _ spiritOrigin communication))⟩

/-- ST I. 35.2, arg. 3 Paul’s predicate of a human being. -/
theorem the_same_human_subject_is_named_image_in_paul_and_made_to_the_image_in_genesis
    (Person : Type)
    (human son : Person)
    (image madeTo : Person → Prop)
    (genesis : madeTo human)
    (paul : image human)
    (creature : human ≠ son)
    : (∃ x, madeTo x ∧ image x) ∧ ¬ (∀ x, image x → x = son) := Lombard.being_made_to_the_image_does_not_exclude_being_called_an_image human son image madeTo genesis paul creature

/-- ST I. 35.2, s. c. Augustine’s image of the Father. -/
theorem augustines_analogy_between_filiation_and_image_yields_an_exclusive_personal_application
    (Person : Type)
    (son father : Person)
    (begotten imageOfFather : Person → Prop)
    (relatives : ∀ p, imageOfFather p ↔ begotten p)
    (filiation : ∀ p, begotten p ↔ p = son)
    (fatherhood : father ≠ son)
    : (∀ p, imageOfFather p ↔ p = son) ∧ ¬ imageOfFather father := ⟨fun p => (relatives p).trans (filiation p),fun h => fatherhood ((filiation _).mp ((relatives _).mp h))⟩

/-- ST I. 35.2, co. Image of the invisible God and impress of his substance. -/
theorem the_two_canonical_texts_supply_filial_witnesses_for_image_and_impress
    (Kind Person : Type)
    (colossians hebrews : Kind)
    (son : Person)
    (asImage asImpress testifies : Kind → Person → Prop)
    (paul : asImage colossians son)
    (hebrew : asImpress hebrews son)
    (imageReading : ∀ t p, asImage t p → testifies t p)
    (impressReading : ∀ t p, asImpress t p → testifies t p)
    (distinct : colossians ≠ hebrews)
    : ∃ a c, a ≠ c ∧ testifies a son ∧ testifies c son := ⟨colossians,hebrews,distinct,imageReading _ _ paul,impressReading _ _ hebrew⟩

/-- ST I. 35.2, co. Why a common notion fails as the explanatory ground. -/
theorem a_difference_in_shared_notions_can_coexist_with_equal_perfection_and_likeness_of_nature
    (Person Kind : Type)
    (father son spirit : Person)
    (nature : Person → Kind)
    (principle : Person → Prop)
    (like : Person → Person → Prop)
    (persons : principle father ∧ principle son ∧ ¬ principle spirit)
    (unity : nature spirit = nature father)
    (common : ∀ p q, nature p = nature q → like p q)
    : (like spirit father ∧ ¬ principle spirit) ∧ ¬ (∀ p, like p father → principle p) := by
  have l := common _ _ unity
  exact ⟨⟨l,persons.2.2⟩,fun all => persons.2.2 (all _ l)⟩

/-- ST I. 35.2, co. The three proposed exclusions. -/
theorem three_proposed_obstacles_exhaust_the_reported_denial_only_under_the_authors_restrictions_on_originals
    (Kind : Type)
    (fromSon fromFather fromBoth : Kind)
    (candidate admissible : Kind → Prop)
    (casesRule : ∀ x, candidate x → x = fromSon ∨ x = fromFather ∨ x = fromBoth)
    (one : ¬ admissible fromSon)
    (two : ¬ admissible fromFather)
    (three : ¬ admissible fromBoth)
    : ¬ (∃ x, candidate x ∧ admissible x) := by
  rintro ⟨x,c,h⟩
  rcases casesRule x c with e | e | e
  · exact one (e ▸ h)
  · exact two (e ▸ h)
  · exact three (e ▸ h)

/-- ST I. 35.2, co. One principle for two persons. -/
theorem the_two_persons_can_be_one_principle_so_the_number_of_persons_alone_cannot_multiply_the_exemplar
    (Person Kind : Type)
    (father son : Person)
    (principle : Person → Kind)
    (opposed : Person → Person → Prop)
    (rule : ∀ p q, principle p ≠ principle q → opposed p q)
    (common : ¬ opposed father son)
    (persons : father ≠ son)
    : principle father = principle son ∧ ¬ (∀ x y, principle x = principle y → x = y) := by
  have h := one_spirative_power_of_father_and_son Person Kind father son principle opposed rule common
  exact ⟨h,fun all => persons (all _ _ h)⟩

/-- ST I. 35.2, co. The mode in which the likeness proceeds. -/
theorem the_likeness_belonging_to_the_mode_of_a_word_distinguishes_it_from_the_likeness_received_by_divine_love
    (Person : Type)
    (son spirit : Person)
    (likenessByMode image receivesLikeNature : Person → Prop)
    (word : likenessByMode son)
    (love : ¬ likenessByMode spirit)
    (reading : ∀ p, image p ↔ likenessByMode p)
    (common : receivesLikeNature son ∧ receivesLikeNature spirit)
    : (image son ∧ ¬ image spirit) ∧ ¬ (∀ p, receivesLikeNature p → image p) := by
  have h := the_son_as_image_by_his_mode_of_origin Person son spirit likenessByMode image word love reading
  exact ⟨h,fun all => h.2 (all _ common.2)⟩

/-- ST I. 35.2, ad 1 How Aquinas reads John of Damascus. -/
theorem perfect_likeness_can_license_damascenes_image_title_without_assigning_the_spirit_the_filial_mode_of_origin
    (Person : Type)
    (son spirit : Person)
    (perfectLike : Person → Person → Prop)
    (broad : Person → Prop)
    (filial : Person → Prop)
    (likeness : perfectLike spirit son)
    (use : ∀ x, perfectLike x son → broad x)
    (birth : filial son ∧ ¬ filial spirit)
    : (broad spirit ∧ ¬ filial spirit) ∧ ¬ (∀ x, broad x → filial x) := by
  have h := use _ likeness
  exact ⟨⟨h,birth.2⟩,fun all => birth.2 (all _ h)⟩

/-- ST I. 35.2, ad 2 Two readings of proceeding in likeness. -/
theorem divine_love_is_a_counterexample_to_identifying_likeness_received_in_procession_with_procession_by_way_of_representation
    (Person : Type)
    (spirit : Person)
    (proceeds like representing : Person → Prop)
    (origin : proceeds spirit ∧ like spirit)
    (love : ¬ representing spirit)
    : ¬ (∀ p, proceeds p → like p → representing p) := fun all => love (all _ origin.1 origin.2)

/-- ST I. 35.2, ad 3 The king’s son and the king’s coin. -/
theorem the_kings_son_and_his_coin_show_why_bearing_an_image_can_survive_a_difference_of_nature
    (Kind Person : Type)
    (coin impression king son : Person)
    (nature : Person → Kind)
    (contains depicts named : Person → Person → Prop)
    (within : contains coin impression)
    (represents : depicts impression king)
    (different : coin ≠ impression)
    (naming : ∀ x y z, contains x y → depicts y z → named x z)
    (disparity : nature coin ≠ nature king)
    (filial : nature son = nature king)
    : (named coin king ∧ nature coin ≠ nature king) ∧ nature son = nature king ∧ ¬ (∀ x, named x king → nature x = nature king) := by
  have h := Lombard.image_may_name_the_bearer_of_what_represents_the_exemplar coin impression king contains depicts named within represents different naming
  obtain ⟨_,_,_,denoted⟩ := h
  exact ⟨⟨denoted,disparity⟩,filial,fun all => disparity (all _ denoted)⟩

/-- ST I. 35.2, ad 3 Toward the image. -/
theorem an_imperfect_created_image_can_tend_to_perfection_while_the_perfect_image_lacks_that_distance
    (Person : Type)
    (human son : Person)
    (image perfect toward : Person → Prop)
    (humankind : image human ∧ ¬ perfect human)
    (divine : image son ∧ perfect son)
    (interpretation : ∀ p, toward p ↔ image p ∧ ¬ perfect p)
    : (toward human ∧ image human) ∧ ¬ toward son := ⟨⟨(interpretation _).mpr humankind,humankind.1⟩,fun h => ((interpretation _).mp h).2 divine.2⟩

end Aquinas.Prima
