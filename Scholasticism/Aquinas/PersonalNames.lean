import Scholasticism.Aquinas.Persons

namespace Aquinas.Prima

/-- ST I.33.1. Principle as a term of origin. -/
theorem the_father_is_a_principle_of_personal_origin
    (E : Type)
    (father son : E)
    (proceedsFrom : E → E → Prop)
    (principle : E → Prop)
    (filialOrigin : proceedsFrom son father)
    (meaning : ∀ x, principle x ↔ ∃ y, proceedsFrom y x)
    : principle father := (meaning father).mpr ⟨son, filialOrigin⟩

/-- ST I.33.2. Father as a proper personal name. -/
theorem paternity_is_distinctive_of_the_father
    (E : Type)
    (father son : E)
    (begets : E → E → Prop)
    (paternal : E → Prop)
    (generation : begets father son)
    (personalSource : ∀ p, begets p son → p = father)
    (denomination : ∀ p, paternal p ↔ begets p son)
    : ∀ p, paternal p ↔ p = father := by
  intro p
  constructor
  · intro h
    exact personalSource p ((denomination p).mp h)
  · intro same
    exact same ▸ (denomination father).mpr generation

/-- ST I.33.3. Natural sonship and participated sonship. -/
theorem priority_of_the_personal_sense_of_fatherhood
    (E : Type)
    (son creature : E)
    (fullLikeness participated : E → Prop)
    (primaryTo : E → E → Prop)
    (generation : fullLikeness son)
    (adoption : participated creature)
    (order : ∀ x y, fullLikeness x → participated y → primaryTo x y)
    : primaryTo son creature := order son creature generation adoption

/-- ST I.33.4. A principle without a principle. -/
theorem the_father_as_principle_without_a_principle
    (E : Type)
    (father son : E)
    (fromAnother : E → E → Prop)
    (unbegotten : E → Prop)
    (source : fromAnother son father)
    (first : ∀ p, ¬ fromAnother father p)
    (account : ∀ x, unbegotten x ↔ ¬ ∃ y, fromAnother x y)
    : unbegotten father ∧ (∃ p, fromAnother p father) := ⟨(account father).mpr (fun ⟨p, h⟩ => first p h), ⟨son, source⟩⟩

/-- ST I.34.1. Word as a personal name. -/
theorem the_word_signifies_a_personal_origin
    (E F : Type)
    (word : E)
    (conceptOf : E → F → Prop)
    (mind : F)
    (marksOrigin personalName : E → Prop)
    (intelligible : conceptOf word mind)
    (origin : ∀ n m, conceptOf n m → marksOrigin n)
    (names : ∀ n, marksOrigin n → personalName n)
    : marksOrigin word ∧ personalName word := ⟨origin word mind intelligible, names word (origin word mind intelligible)⟩

/-- ST I.34.2. The one Word is the Son. -/
theorem the_word_uniquely_names_the_son
    (E : Type)
    (son : E)
    (verbal intellectualOrigin generated : E → Prop)
    (meaning : ∀ x, verbal x ↔ intellectualOrigin x)
    (generation : ∀ x, intellectualOrigin x → generated x)
    (uniqueness : ∀ x, generated x → x = son)
    (filial : intellectualOrigin son)
    : ∀ x, verbal x ↔ x = son := by
  intro x
  constructor
  · intro h
    exact uniqueness x (generation x ((meaning x).mp h))
  · intro eq
    exact eq ▸ (meaning son).mpr filial

/-- ST I.34.3. The Word expresses creatures and is productive of them. -/
theorem the_one_word_expresses_creatures
    (E F : Type)
    (word : F)
    (father : E)
    (creature knownMade : E → Prop)
    (expresses produces : F → E → Prop)
    (knowledge : ∀ x, creature x → knownMade x)
    (speaking : ∀ x, knownMade x → expresses word x)
    (exemplar : ∀ x, creature x → expresses word x → produces word x)
    (selfKnowledge : expresses word father)
    : expresses word father ∧ (∀ x, creature x → expresses word x ∧ produces word x) := by
  refine ⟨selfKnowledge, ?_⟩
  intro x c
  have expressed := speaking x (knowledge x c)
  exact ⟨expressed, exemplar x c expressed⟩

/-- ST I.35.1. Image and mere likeness. -/
theorem an_image_requires_likeness_with_origin
    (E : Type)
    (image resembles derived : E → E → Prop)
    (account : ∀ a b, image a b ↔ resembles a b ∧ derived a b)
    : ∀ a b, resembles a b → ¬ derived a b → ¬ image a b := fun a b _ unrelated h => unrelated ((account a b).mp h).2

/-- ST I.35.2. Image as the Son's proper name. -/
theorem the_son_as_image_by_his_mode_of_origin
    (E : Type)
    (son spirit : E)
    (likenessByOrigin image : E → Prop)
    (word : likenessByOrigin son)
    (love : ¬ likenessByOrigin spirit)
    (criterion : ∀ p, image p ↔ likenessByOrigin p)
    : image son ∧ ¬ image spirit := ⟨(criterion son).mpr word, fun h => love ((criterion spirit).mp h)⟩

/-- ST I.36.1. The name Holy Spirit. -/
theorem spirit_and_holiness_fit_the_procession_of_love
    (E : Type)
    (personOfLove : E)
    (lovingOrigin impelsTowardGod spiritualMotion holyOrder : E → Prop)
    (origin : lovingOrigin personOfLove)
    (motion : ∀ p, lovingOrigin p → spiritualMotion p)
    (object : ∀ p, lovingOrigin p → impelsTowardGod p)
    (sanctity : ∀ p, impelsTowardGod p → holyOrder p)
    : spiritualMotion personOfLove ∧ holyOrder personOfLove := ⟨motion personOfLove origin, sanctity personOfLove (object personOfLove origin)⟩

/-- ST I.36.2. The Latin argument concerning the Spirit's origin. -/
theorem the_latin_argument_for_procession_from_the_son
    (E : Type)
    (son spirit : E)
    (originates : E → E → Prop)
    (opposed : E → E → Prop)
    (persons : son ≠ spirit)
    (distinctByOrigin : ∀ a b, a ≠ b → opposed a b)
    (opposition : ∀ a b, opposed a b → originates a b ∨ originates b a)
    (precedence : ¬ originates spirit son)
    : originates son spirit := by
  rcases opposition son spirit (distinctByOrigin son spirit persons) with h | h
  · exact h
  · exact (precedence h).elim

/-- ST I.36.3. The Father through the Son. -/
theorem the_father_spirates_through_the_son
    (E : Type)
    (father son spirit : E)
    (communicates : E → E → Prop)
    (spirates : E → E → Prop)
    (actsThrough : E → E → E → Prop)
    (gift : communicates father son)
    (origin : spirates son spirit)
    (throughRule : ∀ a b x, communicates a b → spirates b x → actsThrough a b x)
    : actsThrough father son spirit := throughRule father son spirit gift origin

/-- ST I.36.4. One principle of the Spirit. -/
theorem one_spirative_power_of_father_and_son
    (E F : Type)
    (father son : E)
    (principleOf : E → F)
    (opposedAsPrinciple : E → E → Prop)
    (opposition : ∀ a b, principleOf a ≠ principleOf b → opposedAsPrinciple a b)
    (unopposed : ¬ opposedAsPrinciple father son)
    : principleOf father = principleOf son := Classical.byContradiction (fun two => unopposed (opposition father son two))

/-- ST I.37.1. Love essentially and Love personally. -/
theorem love_as_essential_and_personal
    (E : Type)
    (father son spirit : E)
    (divine loves proceedsAsLove : E → Prop)
    (essential : ∀ p, divine p → loves p)
    (divinity : divine father ∧ divine son ∧ divine spirit)
    (origin : ∀ p, proceedsAsLove p ↔ p = spirit)
    : loves father ∧ loves son ∧ loves spirit ∧ proceedsAsLove spirit := ⟨essential father divinity.1, essential son divinity.2.1, essential spirit divinity.2.2, (origin spirit).mpr rfl⟩

/-- ST I.37.2. Loving by the Holy Spirit. -/
theorem denomination_by_the_term_of_spiration
    (E F : Type)
    (father son : E)
    (spirit : F)
    (spirates denominatedThrough : E → F → Prop)
    (first : spirates father spirit)
    (second : spirates son spirit)
    (naming : ∀ a f, spirates a f → denominatedThrough a f)
    : denominatedThrough father spirit ∧ denominatedThrough son spirit := ⟨naming father spirit first, naming son spirit second⟩

/-- ST I.38.1. What it means to receive a divine person. -/
theorem a_divine_person_can_be_given_to_a_rational_creature
    (E F : Type)
    (person : F)
    (participates rational receivesFromAbove : E → Prop)
    (enjoys : E → F → Prop)
    (union : ∃ x, rational x ∧ participates x)
    (use : ∀ x, participates x → enjoys x person)
    (gift : ∀ x, enjoys x person → receivesFromAbove x)
    : ∃ x, rational x ∧ enjoys x person ∧ receivesFromAbove x := by
  obtain ⟨x, r, shares⟩ := union
  have communion := use x shares
  exact ⟨x, r, communion, gift x communion⟩

/-- ST I.38.2. Gift as the proper name of the Spirit. -/
theorem love_is_first_in_the_order_of_gifts
    (E F : Type)
    (spirit : E)
    (asLove firstGift : E → Prop)
    (gratuitous : F → Prop)
    (movedBy : F → E → Prop)
    (origin : asLove spirit)
    (generosity : ∀ p, asLove p → firstGift p)
    (source : ∀ g p, gratuitous g → firstGift p → movedBy g p)
    : firstGift spirit ∧ (∀ g, gratuitous g → movedBy g spirit) := ⟨generosity spirit origin, fun g h => source g spirit h (generosity spirit origin)⟩

end Aquinas.Prima
