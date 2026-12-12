import Scholasticism.Aquinas.SharedAngelicNatureAndTheComparisonWithSelfLove
import Scholasticism.Aquinas.CharityAndHatred

namespace Aquinas.Prima

/-- ST I. 60.5, arg. 1 Distance in nature. -/
theorem an_order_of_affection_based_solely_on_likeness_of_nature_would_put_the_angel_and_its_neighbor_before_god
    (Person : Type)
    (self neighbor god : Person)
    (likeness affection : Person → Nat)
    (distances : likeness god < likeness self ∧ likeness god < likeness neighbor)
    (rule : ∀ x y, likeness x < likeness y → affection x < affection y)
    : affection god < affection self ∧ affection god < affection neighbor := by
  exact ⟨rule _ _ distances.1, rule _ _ distances.2⟩

/-- ST I. 60.5, arg. 2 For whose sake a good is loved. -/
theorem if_every_beneficial_object_is_loved_for_the_lovers_sake_then_the_end_priority_rule_ranks_the_lover_first
    (Person : Type)
    (angel god : Person)
    (beneficial soughtFor preferred : Person → Person → Prop)
    (benefit : beneficial god angel)
    (transfer : ∀ x y, beneficial x y → soughtFor x y)
    (endPriority : ∀ x y, soughtFor x y → preferred y x)
    (asymmetry : ∀ x y, preferred x y → ¬ preferred y x)
    : preferred angel god ∧ ¬ preferred god angel := by
  have p := endPriority _ _ (transfer _ _ benefit)
  exact ⟨p,asymmetry _ _ p⟩

/-- ST I. 60.5, arg. 3 Acting to preserve oneself. -/
theorem preserving_oneself_excludes_any_preferred_external_good_only_under_the_objectors_exclusivity_premise
    (Person : Type)
    (angel god : Person)
    (selfPreserving : Person → Prop)
    (ranksAboveSelf : Person → Person → Prop)
    (observation : selfPreserving angel)
    (exclusion : ∀ a x, ranksAboveSelf a x → ¬ selfPreserving a)
    : selfPreserving angel ∧ ¬ ranksAboveSelf angel god := by
  exact ⟨observation, fun p => exclusion _ _ p observation⟩

/-- ST I. 60.5, arg. 4 The Spirit pours charity into hearts. -/
theorem the_gift_of_charity_would_exclude_any_natural_preference_for_god_only_if_every_such_preference_were_an_act_of_the_gift
    (Kind : Type)
    (preference fromGift fromNature : Kind → Prop)
    (exclusive : ∀ act, preference act → fromGift act)
    (origin : ∀ act, fromGift act → ¬ fromNature act)
    : ¬ (∃ act, preference act ∧ fromNature act) := by
  rintro ⟨act,p,n⟩
  exact origin act (exclusive act p) n

/-- ST I. 60.5, arg. 5 The two cities. -/
theorem a_city_marked_by_contempt_of_god_counts_against_a_natural_preference_only_if_its_absence_is_in_the_same_respect
    (Person : Type)
    (earthly : Person)
    (hasNature prefers : Person → Prop)
    (sinner : hasNature earthly)
    (contempt : ¬ prefers earthly)
    : ¬ (∀ x, hasNature x → prefers x) ∧ (∃ x, hasNature x ∧ ¬ prefers x) := by
  exact ⟨fun f => contempt (f _ sinner), earthly, sinner, contempt⟩

/-- ST I. 60.5, s. c. From precept to inclination. -/
theorem the_moral_precept_of_loving_god_belongs_to_natural_law_while_its_application_to_an_angel_requires_the_order_of_natural_inclination
    (Person Kind : Type)
    (angel : Person)
    (loveCommand : Kind)
    (moral inNaturalLaw : Kind → Prop)
    (intellectual : Person → Prop)
    (inclines : Person → Kind → Prop)
    (precept : moral loveCommand)
    (law : ∀ c, moral c → inNaturalLaw c)
    (nature : intellectual angel)
    (accord : ∀ x c, intellectual x → inNaturalLaw c → inclines x c)
    : inNaturalLaw loveCommand ∧ inclines angel loveCommand := by
  have l := law _ precept
  exact ⟨l,accord _ _ nature l⟩

/-- ST I. 60.5, co. Magnitude of the wished good and intensity of affection. -/
theorem the_greater_good_wished_to_god_is_compatible_as_such_with_more_intense_affection_for_oneself_in_the_view_under_examination
    (Person : Type)
    (angel god : Person)
    (goodWished strength : Person → Nat)
    (goods : goodWished angel < goodWished god)
    (proposed : strength god < strength angel)
    : (goodWished angel < goodWished god ∧ strength god < strength angel) ∧ ¬ (∀ x y, goodWished x < goodWished y → strength x < strength y) := by
  exact ⟨⟨goods,proposed⟩,fun f => Nat.lt_asymm proposed (f _ _ goods)⟩

/-- ST I. 60.5, co. The earlier argument from friendship. -/
theorem when_friendship_places_the_beloved_before_benefits_received_the_angels_own_derived_good_cannot_rank_before_the_divine_good
    (Person Kind : Type)
    (angel god : Person)
    (ownGood lovedGood : Kind)
    (fromBeloved : Kind → Person → Prop)
    (friends : Person → Person → Prop)
    (strength : Kind → Nat)
    (friendship : friends angel god)
    (received : fromBeloved ownGood god)
    (priority : ∀ a b k, friends a b → fromBeloved k b → strength k < strength lovedGood)
    : strength ownGood < strength lovedGood ∧ ¬ strength lovedGood < strength ownGood := by
  have h := priority _ _ _ friendship received
  exact ⟨h,Nat.lt_asymm h⟩

/-- ST I. 60.5, co. The protecting hand and the citizen. -/
theorem the_body_and_civic_examples_distinguish_spontaneous_care_for_a_natural_whole_from_an_act_of_political_virtue
    (Person : Type)
    (hand citizen : Person)
    (naturalPart protectsWhole naturallyOrdered undeliberated civic : Person → Prop)
    (body : naturalPart hand ∧ undeliberated hand)
    (impulse : ∀ x, naturalPart x → protectsWhole x)
    (virtue : civic citizen)
    (publicCare : ∀ x, civic x → protectsWhole x)
    (belonging : ∀ x, naturalPart x → naturallyOrdered x)
    : (protectsWhole hand ∧ undeliberated hand) ∧ (protectsWhole citizen ∧ (naturalPart citizen → naturallyOrdered citizen)) := by
  exact ⟨⟨impulse _ body.1,body.2⟩,publicCare _ virtue,belonging _⟩

/-- ST I. 60.5, co. Applying the order of the common good. -/
theorem participation_in_the_universal_good_makes_the_private_good_an_inferior_term_of_preference_without_making_the_creature_a_part_of_god
    (Person Kind : Type)
    (angel god : Person)
    (universal : Kind)
    (privateGood : Person → Kind)
    (embracedBy : Person → Kind → Prop)
    (own : Kind → Person → Prop)
    (prefers : Person → Kind → Kind → Prop)
    (participation : embracedBy angel universal)
    (source : own universal god)
    (priority : ∀ a g, embracedBy a g → own g god → prefers a g (privateGood a))
    (strict : ∀ a g k, prefers a g k → ¬ prefers a k g)
    : prefers angel universal (privateGood angel) ∧ ¬ prefers angel (privateGood angel) universal := by
  have p := the_universal_good_precedes_private_good_in_natural_love Person Kind angel god universal privateGood embracedBy own prefers participation source priority
  exact ⟨p,strict _ _ _ p⟩

/-- ST I. 60.5, co. Charity and the order it perfects. -/
theorem the_charitable_preference_cannot_perfect_a_natural_order_which_ranks_the_same_two_goods_in_the_opposite_direction
    (Kind : Type)
    (divine privateGood : Kind)
    (natural charitable : Kind → Kind → Prop)
    (perfection : ∀ a b, natural a b → charitable a b)
    (charity : charitable divine privateGood)
    (strict : ∀ a b, charitable a b → ¬ charitable b a)
    : ¬ natural privateGood divine ∧ ¬ charitable privateGood divine := by
  have h := strict _ _ charity
  exact ⟨fun p => h (perfection _ _ p),h⟩

/-- ST I. 60.5, ad 1 Peers and the source of their being. -/
theorem the_rule_of_nearness_between_peers_and_the_rule_for_the_whole_source_of_being_do_not_rank_all_others_below_the_self
    (Person : Type)
    (self peer source : Person)
    (coordinate wholeSource : Person → Person → Prop)
    (rank : Person → Nat)
    (peers : coordinate self peer)
    (dependence : wholeSource source self)
    (horizontal : ∀ x y, coordinate x y → rank y < rank x)
    (vertical : ∀ x y, wholeSource x y → rank y < rank x)
    : (rank peer < rank self ∧ rank self < rank source) ∧ ¬ (∀ x, x ≠ self → rank x < rank self) := by
  have p := horizontal _ _ peers
  have q := vertical _ _ dependence
  have d : source ≠ self := fun e => Nat.ne_of_lt q (congrArg rank e.symm)
  exact ⟨⟨p,q⟩, fun all => Nat.lt_asymm q (all _ d)⟩

/-- ST I. 60.5, ad 2 Ground in the lover and end of the act. -/
theorem the_lovers_dependence_can_be_a_ground_for_love_without_making_the_benefit_to_the_lover_its_final_end
    (Person Kind : Type)
    (god angel : Person)
    (love : Kind)
    (groundIn endOf : Kind → Person → Prop)
    (depends : Person → Person → Prop)
    (relation : depends angel god)
    (fitted : ∀ a b, depends a b → groundIn love a)
    (finalEnd : endOf love god)
    (unique : ∀ x y, endOf love x → endOf love y → x = y)
    (difference : god ≠ angel)
    : (groundIn love angel ∧ endOf love god) ∧ ¬ endOf love angel := by
  exact ⟨⟨fitted _ _ relation,finalEnd⟩,fun h => difference (unique _ _ finalEnd h)⟩

/-- ST I. 60.5, ad 3 What nature preserves. -/
theorem the_conservation_of_a_kind_and_the_order_to_the_universal_good_extend_natural_inclination_past_private_survival
    (Kind : Type)
    (individual species universal : Kind)
    (rank : Kind → Nat)
    (generation : rank individual < rank species)
    (common : rank species < rank universal)
    : rank individual < rank universal ∧ (individual ≠ species ∧ species ≠ universal) := by
  exact ⟨Nat.lt_trans generation common, fun e => Nat.ne_of_lt generation (congrArg rank e), fun e => Nat.ne_of_lt common (congrArg rank e)⟩

/-- ST I. 60.5, ad 4 The adverb in the fourth reply. -/
theorem the_source_of_all_natural_goods_and_the_giver_of_supernatural_beatitude_can_be_one_while_natural_power_is_insufficient_for_the_second_good
    (Person Kind : Type)
    (god angel : Person)
    (naturalGood beatitude : Kind)
    (supplies : Person → Kind → Prop)
    (withinNature : Person → Kind → Prop)
    (natural supernatural : Kind → Prop)
    (gifts : supplies god naturalGood ∧ supplies god beatitude)
    (difference : natural naturalGood ∧ supernatural beatitude)
    (limit : ∀ x g, supernatural g → ¬ withinNature x g)
    : (supplies god naturalGood ∧ supplies god beatitude) ∧ ¬ withinNature angel beatitude ∧ ¬ (∀ g, supplies god g → withinNature angel g) := by
  have h := limit angel beatitude difference.2
  exact ⟨gifts,h,fun f => h (f _ gifts.2)⟩

/-- ST I. 60.5, ad 5 The sight of essence. -/
theorem one_act_of_love_reaches_the_divine_essence_seen_and_the_same_reality_as_common_good
    (Person Kind : Type)
    (blessed : Person)
    (essence common : Kind)
    (sees loves : Person → Kind → Prop)
    (vision : sees blessed essence)
    (identity : essence = common)
    (attraction : ∀ a, sees a common → loves a common)
    : (sees blessed common ∧ loves blessed essence) ∧ loves blessed common := by
  subst common
  exact ⟨⟨vision,attraction _ vision⟩,attraction _ vision⟩

/-- ST I. 60.5, ad 5 The sinner’s aversion. -/
theorem aversion_to_an_effect_that_crosses_the_will_can_coexist_with_natural_love_for_its_author_under_the_aspect_of_common_good
    (Kind : Type)
    (common effect : Kind)
    (perceivedHarmful hated apprehendedAsPureGood naturalLove : Kind → Prop)
    (opposition : perceivedHarmful effect)
    (refusal : hated effect)
    (pure : ∀ d, apprehendedAsPureGood d → ¬ perceivedHarmful d)
    (commonAspect : apprehendedAsPureGood common ∧ naturalLove common)
    : (hated effect ∧ naturalLove common) ∧ effect ≠ common := by
  have k := Aquinas.CharityAndHatred.hatred_under_a_perceived_effect_differs_from_hatred_of_goodness_as_good perceivedHarmful hated apprehendedAsPureGood effect opposition refusal pure
  exact ⟨⟨k.1,commonAspect.2⟩,fun e => k.2 (e ▸ commonAspect.1)⟩

end Aquinas.Prima
