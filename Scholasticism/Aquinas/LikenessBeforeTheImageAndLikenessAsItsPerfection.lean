import Scholasticism.Aquinas.TheHorseTheStoneAndTheObjectOfAnInteriorWord

namespace Aquinas.Prima

/-- ST I. 93.9, arg. 1 Likeness as a genus. -/
theorem the_genus_of_likeness_includes_every_image_even_though_some_of_its_members_fall_outside_the_species
    (Subject : Type)
    (copy twin : Subject)
    (alike image : Subject → Prop)
    (inclusion : ∀ x, image x → alike x)
    (actual : image copy)
    (unrelated : alike twin ∧ ¬ image twin)
    : (∃ x, alike x ∧ image x) ∧ (∃ x, alike x ∧ ¬ image x) ∧ ¬ (∀ x, alike x → image x) := by
  exact ⟨⟨copy,inclusion _ actual,actual⟩,⟨twin,unrelated⟩,fun all => unrelated.2 (all _ unrelated.1)⟩

/-- ST I. 93.9, arg. 2 The third assignment reported by the Master. -/
theorem the_reference_of_an_image_to_divine_essence_does_not_exclude_a_broader_resemblance_taken_from_immortality
    (Subject : Type)
    (soul : Subject)
    (incorruptible understands broad proper : Subject → Prop)
    (nature : incorruptible soul ∧ understands soul)
    (lasting : ∀ x, incorruptible x → broad x)
    (intellect : ∀ x, understands x → proper x)
    : (broad soul ∧ proper soul) ∧ ¬ (∀ x, proper x → ¬ broad x) := by
  have b := lasting _ nature.1
  have i := intellect _ nature.2
  exact ⟨⟨b,i⟩,fun rule => rule _ i b⟩

/-- ST I. 93.9, arg. 3 The first assignment reported by the Master. -/
theorem one_gracious_perfection_can_be_an_image_under_the_three_grade_account_and_a_perfecting_likeness_under_a_different_account
    (Person : Type)
    (just : Person)
    (hasGrace virtuous renewed like : Person → Prop)
    (goods : hasGrace just ∧ virtuous just)
    (grades : ∀ x, hasGrace x → renewed x)
    (moral : ∀ x, virtuous x → like x)
    : (renewed just ∧ like just) ∧ ¬ (∀ x, renewed x → ¬ like x) := by
  have r := grades _ goods.1
  have l := moral _ goods.2
  exact ⟨⟨r,l⟩,fun all => all _ r l⟩

/-- ST I. 93.9, arg. 4 The second assignment reported by the Master. -/
theorem the_operation_of_one_will_can_have_two_objects_which_play_different_roles_in_its_likeness_to_god
    (Object : Type)
    (word virtue : Object)
    (lovedByWill wordAsKnown virtueAsGood : Object → Prop)
    (common : lovedByWill word ∧ lovedByWill virtue)
    (first : wordAsKnown word ∧ ¬ virtueAsGood word)
    (second : virtueAsGood virtue)
    : (lovedByWill word ∧ lovedByWill virtue) ∧ word ≠ virtue ∧ ¬ (∀ x, lovedByWill x → virtueAsGood x) := by
  exact ⟨common,fun e => first.2 (e ▸ second),fun all => first.2 (all _ common.1)⟩

/-- ST I. 93.9, s. c. The force of Augustine’s proposal. -/
theorem a_nonredundant_reading_of_the_two_terms_of_genesis_can_be_given_without_claiming_that_two_words_always_name_two_realities
    (Subject : Type)
    (mind lower : Subject)
    (image like : Subject → Prop)
    (copy : image mind)
    (inclusion : ∀ x, image x → like x)
    (lesser : like lower ∧ ¬ image lower)
    : (image mind ∧ like mind) ∧ ¬ (∀ x, image x ↔ like x) := by
  exact ⟨⟨copy,inclusion _ copy⟩,fun eq => lesser.2 ((eq _).mpr lesser.1)⟩

/-- ST I. 93.9, co. The two orders of likeness. -/
theorem common_likeness_precedes_the_image_while_accurate_likeness_requires_more_than_having_some_recognizable_portrait
    (Subject : Type)
    (lower portrait : Subject)
    (commonPerfection copiesSpecies broad image finished : Subject → Prop)
    (shared : commonPerfection lower)
    (broadRule : ∀ x, commonPerfection x → broad x)
    (proper : ∀ x, image x → copiesSpecies x)
    (limit : ¬ copiesSpecies lower)
    (portraitCase : image portrait ∧ ¬ finished portrait)
    (before : ∀ x, image x → broad x)
    (after : ∀ x, finished x → image x)
    : ((∀ x, finished x → image x) ∧ ¬ (∀ x, image x → finished x)) ∧ ((∀ x, image x → broad x) ∧ ¬ (∀ x, broad x → image x)) := by
  have low := likeness_can_be_more_extensive_than_image Subject lower broad image commonPerfection copiesSpecies shared broadRule proper limit
  exact ⟨⟨after,fun all => portraitCase.2 (all _ portraitCase.1)⟩,before,fun all => low.2 (all _ low.1)⟩

/-- ST I. 93.9, co. Augustine and the extent of a created likeness. -/
theorem limits_of_resemblance_in_augustines_dialogue_on_the_soul_do_not_allow_its_immortality_to_be_identified_with_uncreated_power
    (Subject Power : Type)
    (soul god portrait body : Subject)
    (makeImmortal bodilyAction : Power)
    (immortal : Subject → Prop)
    (possesses : Subject → Power → Prop)
    (resembles : Subject → Subject → Prop)
    (divineLife : immortal god)
    (createdLife : immortal soul)
    (divinePower : possesses god makeImmortal)
    (limited : ¬ possesses soul makeImmortal)
    (spiritual : resembles soul god)
    (painting : resembles portrait body)
    (bodily : possesses body bodilyAction)
    (inert : ¬ possesses portrait bodilyAction)
    : (immortal soul ∧ immortal god ∧ resembles soul god ∧ soul ≠ god) ∧ ¬ (∀ x, immortal x → possesses x makeImmortal) ∧ ¬ (∀ x y p, resembles x y → possesses y p → possesses x p) := by
  have h := Lombard.the_immortality_of_the_soul_as_a_created_likeness_does_not_give_it_the_creators_power_to_make_an_immortal_being soul god portrait body makeImmortal bodilyAction immortal possesses resembles divineLife createdLife divinePower limited spiritual painting bodily inert
  exact ⟨h.1,fun all => limited (all _ createdLife),h.2.2.2⟩

/-- ST I. 93.9, ad 1 The term admitted by every image. -/
theorem a_distinction_between_lesser_resemblance_and_perfecting_resemblance_preserves_the_common_likeness_in_every_image
    (Time : Type)
    (sketch corrected : Time)
    (image like accurate : Time → Prop)
    (persistence : image sketch ∧ image corrected)
    (general : ∀ t, image t → like t)
    (changes : ¬ accurate sketch ∧ accurate corrected)
    : (like sketch ∧ like corrected) ∧ sketch ≠ corrected ∧ ¬ (∀ t, image t → accurate t) := by
  exact ⟨⟨general _ persistence.1,general _ persistence.2⟩,fun e => changes.1 (e ▸ changes.2),fun every => changes.1 (every _ persistence.1)⟩

/-- ST I. 93.9, ad 2 Being, simplicity and intellectual operation. -/
theorem the_simplicity_of_an_essence_and_the_operation_proper_to_intellect_have_different_scopes
    (Subject : Type)
    (other : Subject)
    (common intellectual proper : Subject → Prop)
    (possibleCase : common other ∧ ¬ intellectual other)
    (criterion : ∀ x, proper x → intellectual x)
    : (common other ∧ ¬ proper other) ∧ ¬ (∀ x, common x → proper x) := by
  have no : ¬ proper other := fun i => possibleCase.2 (criterion _ i)
  exact ⟨⟨possibleCase.1,no⟩,fun all => no (all _ possibleCase.1)⟩

/-- ST I. 93.9, ad 3 Virtue in seed and in act. -/
theorem a_disposition_toward_virtue_can_be_present_before_its_perfect_exercise_without_confusing_natural_seeds_with_the_gracious_image
    (State : Type)
    (beginning mature : State)
    (seed exercise : State → Prop)
    (potential : seed beginning ∧ ¬ exercise beginning)
    (fulfilled : seed mature ∧ exercise mature)
    : (seed beginning ∧ seed mature) ∧ beginning ≠ mature ∧ ¬ (∀ s, seed s → exercise s) := by
  exact ⟨⟨potential.1,fulfilled.1⟩,fun e => potential.2 (e ▸ fulfilled.2),fun all => potential.2 (all _ potential.1)⟩

/-- ST I. 93.9, ad 4 The object of each love. -/
theorem love_of_the_known_word_and_love_of_virtue_have_distinguishable_objects_even_when_both_belong_to_the_same_will
    (Act Object : Type)
    (intellectual moral : Act)
    (word virtue : Object)
    (target : Act → Object)
    (willAct : Act → Prop)
    (one : target intellectual = word ∧ target moral = virtue)
    (objects : word ≠ virtue)
    (faculty : willAct intellectual ∧ willAct moral)
    : (willAct intellectual ∧ willAct moral) ∧ intellectual ≠ moral ∧ ¬ (∀ x y, willAct x → willAct y → target x = target y) := by
  have diff : target intellectual ≠ target moral := fun e => objects (one.1.symm.trans (e.trans one.2))
  exact ⟨faculty,fun e => diff (congrArg target e),fun all => diff (all _ _ faculty.1 faculty.2)⟩

/-- ST I. 93.9, co. The three pairs and the order of Aquinas’s questions. -/
theorem the_three_objections_to_the_masters_distinctions_visit_the_three_accounts_of_likeness_in_a_different_order
    (Reading Ground : Type)
    (first second third objTwo objThree objFour : Reading)
    (powers justice knowledge love otherFeatures essence : Ground)
    (imageBasis likenessBasis : Reading → Ground)
    (firstPair : imageBasis first = powers ∧ likenessBasis first = justice)
    (secondPair : imageBasis second = knowledge ∧ likenessBasis second = love)
    (thirdPair : imageBasis third = otherFeatures ∧ likenessBasis third = essence)
    (distinctions : justice ≠ love ∧ justice ≠ essence ∧ love ≠ essence)
    (order : objTwo = third ∧ objThree = first ∧ objFour = second)
    : (likenessBasis objTwo = essence ∧ likenessBasis objThree = justice ∧ likenessBasis objFour = love) ∧ (objTwo ≠ objThree ∧ objTwo ≠ objFour ∧ objThree ≠ objFour) := by
  have h := Lombard.the_three_distributions_of_image_and_likeness_in_the_created_mind_assign_different_grounds_to_the_same_pair_of_names first second third powers justice knowledge love otherFeatures essence imageBasis likenessBasis firstPair secondPair thirdPair distinctions
  rcases order with ⟨rfl,rfl,rfl⟩
  exact ⟨⟨thirdPair.2,firstPair.2,secondPair.2⟩,h.1.2.1.symm,h.1.2.2.symm,h.1.1⟩

end Aquinas.Prima
