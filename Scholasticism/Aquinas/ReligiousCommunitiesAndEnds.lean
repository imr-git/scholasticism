import Scholasticism.Aquinas.WorksOfTheReligious

namespace Aquinas.ReligiousCommunitiesAndEnds

/-- II-II.188.1, co.. Aquinas explains the plurality of communities by the works of charity or the exercises assigned to them. -/
theorem one_common_end_of_charity_can_be_pursued_through_distinct_works
    {C A E : Type}
    (work : C → A)
    (ultimateEnd : C → E)
    (first second : C)
    (distinctWork : work first ≠ work second)
    (commonEnd : ultimateEnd first = ultimateEnd second) :
    ¬ (∀ x y, ultimateEnd x = ultimateEnd y → work x = work y) := fun h => distinctWork (h first second commonEnd)

/-- II-II.188.2, co.. Aquinas gives active service a place in religious life through charity’s extension to the neighbor. -/
theorem the_love_of_neighbor_can_supply_an_end_for_an_active_religious_community
    {A : Type}
    (helpsNeighbor workOfCharity admissibleAim : A → Prop)
    (hospitality : A)
    (care : helpsNeighbor hospitality)
    (secondLove : ∀ a, helpsNeighbor a → workOfCharity a)
    (institution : ∀ a, workOfCharity a → admissibleAim a) :
    admissibleAim hospitality := institution hospitality (secondLove hospitality care)

/-- II-II.188.3, co.. Aquinas gives defense of the vulnerable as one possible institutional purpose and distinguishes the pursuit of worldly gain. -/
theorem the_historical_argument_for_a_protective_office_turns_on_its_end
    {A : Type}
    (protectsVulnerable servesNeighbor privateGain : A → Prop)
    (office : A)
    (beneficiary : protectsVulnerable office)
    (purpose : ∀ a, protectsVulnerable a → servesNeighbor a)
    (contrastOfEnds : ¬ privateGain office) :
    ∃ a, servesNeighbor a ∧ ¬ privateGain a := ⟨office, purpose office beneficiary, contrastOfEnds⟩

/-- II-II.188.4, co.. Aquinas applies the argument for active service to a community instituted to preach and teach. -/
theorem preaching_can_fit_an_institution_ordered_to_the_spiritual_good_of_others
    {A : Type}
    (teachesSavingTruth servesNeighbor admissibleAim : A → Prop)
    (preaching : A)
    (teaching : teachesSavingTruth preaching)
    (service : ∀ a, teachesSavingTruth a → servesNeighbor a)
    (institution : ∀ a, servesNeighbor a → admissibleAim a) :
    admissibleAim preaching := institution preaching (service preaching teaching)

/-- II-II.188.5, co.. Aquinas gives scriptural study distinct uses in directing contemplation and equipping a teacher to explain and defend the doctrine taught. -/
theorem study_can_support_both_contemplation_and_public_teaching
    {A : Type}
    (clarifiesTruth equipsTeacher aidsContemplation aidsPreaching : A → Prop)
    (study : A)
    (clarity : clarifiesTruth study)
    (preparation : equipsTeacher study)
    (contemplativeAim : ∀ a, clarifiesTruth a → aidsContemplation a)
    (publicAim : ∀ a, equipsTeacher a → aidsPreaching a) :
    aidsContemplation study ∧ aidsPreaching study := ⟨contemplativeAim study clarity, publicAim study preparation⟩

/-- II-II.188.6, co.. Aquinas compares contemplating and imparting what has been contemplated by the analogy of shining and illuminating. -/
theorem sharing_the_fruit_of_contemplation_adds_an_act_for_the_neighbor
    {A : Type}
    (considersTruth communicatesTruth : A → Prop)
    (solitary teacher : A)
    (solitude : considersTruth solitary ∧ ¬ communicatesTruth solitary)
    (teaching : considersTruth teacher ∧ communicatesTruth teacher) :
    (∃ a, considersTruth a ∧ communicatesTruth a) ∧ ¬ (∀ a, considersTruth a → communicatesTruth a) := ⟨⟨teacher, teaching⟩, fun h => solitude.2 (h solitary solitude.1)⟩

/-- II-II.188.7, co.. Aquinas reads the distribution of common resources in Acts as a model distinguishing private ownership and common support. -/
theorem renunciation_of_private_ownership_can_coexist_with_goods_held_for_common_needs
    {G : Type}
    (heldInCommon privatelyHeld distributedByNeed : G → Prop)
    (fund : G)
    (community : heldInCommon fund)
    (allocation : distributedByNeed fund)
    (ownership : ¬ privatelyHeld fund) :
    ∃ g, heldInCommon g ∧ distributedByNeed g ∧ ¬ privatelyHeld g := ⟨fund, community, allocation, ownership⟩

/-- II-II.188.8, co.. Aquinas treats formation for solitary life as ordinarily acquired through common discipline while allowing an exceptional gift of grace. -/
theorem solitude_as_an_instrument_can_presuppose_training_in_community
    {P : Type}
    (readyForSolitude communallyTrained speciallyGifted : P → Prop)
    (beginner : P)
    (ordinaryOrExceptional : ∀ p, readyForSolitude p → communallyTrained p ∨ speciallyGifted p)
    (noTraining : ¬ communallyTrained beginner)
    (noSpecialGift : ¬ speciallyGifted beginner) :
    ¬ readyForSolitude beginner := fun h => (ordinaryOrExceptional beginner h).elim noTraining noSpecialGift

end Aquinas.ReligiousCommunitiesAndEnds
