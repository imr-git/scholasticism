import Scholasticism.Aquinas.TheDeterminateDegreeOfVisionAndJoyInAnothersGood

namespace Aquinas.Prima

/-- ST I. 63.1, arg. 1 In what respect is a subsistent form in potency?. -/
theorem ruling_out_potency_for_substantial_being_excludes_every_privation_only_if_every_relevant_potency_is_substantial
    (Person Kind : Type)
    (angel : Person)
    (substance : Kind)
    (potential deprived : Person → Kind → Prop)
    (form : ¬ potential angel substance)
    (subject : ∀ x r, deprived x r → potential x r)
    (restriction : ∀ r, potential angel r → r = substance)
    : ∀ r, ¬ deprived angel r := by
  intro r d
  have p := subject _ _ d
  exact form (restriction r p ▸ p)

/-- ST I. 63.1, arg. 2 How much follows from the order of dignity?. -/
theorem a_higher_nature_would_be_exempt_from_fault_if_immunity_to_every_kind_of_evil_passed_up_the_order_of_dignity
    (Person Kind : Type)
    (angel heaven : Person)
    (fault : Kind)
    (outranks : Person → Person → Prop)
    (exposed : Person → Kind → Prop)
    (rank : outranks angel heaven)
    (exempt : ∀ k, ¬ exposed heaven k)
    (inheritance : ∀ x y k, outranks x y → exposed x k → exposed y k)
    : ¬ exposed angel fault := by
  exact fun e => exempt _ (inheritance _ _ _ rank e)

/-- ST I. 63.1, arg. 3 From a standing inclination to a particular choice. -/
theorem a_permanent_natural_love_would_exclude_every_fault_if_every_voluntary_choice_expressed_that_love_in_its_due_order
    (Person Kind : Type)
    (angel : Person)
    (lovesPrinciple : Person → Prop)
    (chooses expressesLove wrong : Person → Kind → Prop)
    (nature : lovesPrinciple angel)
    (extension : ∀ p x, lovesPrinciple p → chooses p x → expressesLove p x)
    (innocence : ∀ p x, expressesLove p x → ¬ wrong p x)
    : ∀ x, chooses angel x → ¬ wrong angel x := by
  exact fun x h => innocence _ _ (extension _ _ nature h)

/-- ST I. 63.1, arg. 4 The apparent good and the truly good. -/
theorem truth_about_every_chosen_object_excludes_fault_only_if_the_intrinsic_goodness_of_the_object_settles_the_rectitude_of_choosing_it
    (Kind : Type)
    (chosen seemsGood good rightChoice : Kind → Prop)
    (appetite : ∀ x, chosen x → seemsGood x)
    (truth : ∀ x, seemsGood x → good x)
    (sufficiency : ∀ x, chosen x → good x → rightChoice x)
    : ∀ x, chosen x → good x ∧ rightChoice x := by
  intro x c
  have g := truth _ (appetite _ c)
  exact ⟨g,sufficiency _ c g⟩

/-- ST I. 63.1, s. c. Eliphaz’s report in Job. -/
theorem a_report_of_fault_in_some_angels_excludes_the_impossibility_of_angelic_fault_without_attributing_it_to_every_angel
    (Person : Type)
    (fallen faithful : Person)
    (angel initiallyGood fault preserved canFall : Person → Prop)
    (cases : angel fallen ∧ angel faithful)
    (created : ∀ p, angel p → initiallyGood p)
    (report : fault fallen ∧ preserved faithful)
    (fidelity : ∀ p, preserved p → ¬ fault p)
    (actual : ∀ p, fault p → canFall p)
    : (initiallyGood fallen ∧ canFall fallen) ∧ ¬ (∀ p, angel p → ¬ canFall p) ∧ ¬ (∀ p, angel p → fault p) := by
  have ability := actual _ report.1
  exact ⟨⟨created _ cases.1,ability⟩,fun all => all _ cases.1 ability,fun all => fidelity _ report.2 (all _ cases.2)⟩

/-- ST I. 63.1, co. The carpenter’s cut and its measure. -/
theorem the_hand_can_make_a_crooked_cut_against_a_separate_standard_although_it_measures_every_cut_correctly_when_it_is_itself_the_rule
    (Kind : Type)
    (cut : Kind)
    (hand standard : Kind → Nat)
    (correct : (Kind → Nat) → Kind → Prop)
    (measure : ∀ rule k, correct rule k ↔ hand k = rule k)
    (crooked : hand cut ≠ standard cut)
    : (∀ k, correct hand k) ∧ ¬ correct standard cut ∧ hand ≠ standard := by
  exact ⟨fun k => (measure _ _).2 rfl,fun h => crooked ((measure _ _).1 h),fun h => crooked (congrFun h cut)⟩

/-- ST I. 63.1, co. What a superior’s command adds. -/
theorem a_will_measured_by_a_higher_end_lacks_natural_indefectibility_although_a_gift_can_secure_its_rectitude
    (Person : Type)
    (angel god : Person)
    (ownRule selfMeasured naturallySecure cannotSin grace : Person → Prop)
    (higher : ¬ ownRule angel)
    (source : ownRule god)
    (secure : ∀ p, naturallySecure p → selfMeasured p)
    (intrinsic : ∀ p, selfMeasured p → ownRule p)
    (gift : ∀ p, cannotSin p → naturallySecure p ∨ grace p)
    : ¬ naturallySecure angel ∧ angel ≠ god ∧ (cannotSin angel → grace angel) := by
  have n := a_created_will_has_a_rule_beyond_itself Person angel ownRule selfMeasured naturallySecure secure intrinsic higher
  exact ⟨n,fun eq => higher (eq ▸ source),fun h => (gift _ h).resolve_left n⟩

/-- ST I. 63.1, ad 1 The remaining potency of an intellective form. -/
theorem potency_for_two_intellectual_directions_does_not_require_potency_for_substantial_loss
    (Kind : Type)
    (toward aside : Kind)
    (available conforms : Kind → Prop)
    (losesBeing : Prop)
    (form : ¬ losesBeing)
    (paths : available toward ∧ available aside)
    (measure : conforms toward ∧ ¬ conforms aside)
    : (¬ losesBeing ∧ (∃ k, available k ∧ ¬ conforms k)) ∧ toward ≠ aside := by
  exact ⟨⟨form,aside,paths.2,measure.2⟩,fun eq => measure.2 (eq ▸ measure.1)⟩

/-- ST I. 63.1, ad 2 A difference between celestial motion and free action. -/
theorem the_angel_has_a_kind_of_operation_missing_from_the_heavenly_body_so_the_bodys_regular_motion_does_not_settle_every_free_choice
    (Person Kind : Type)
    (angel heaven : Person)
    (choice : Kind)
    (performs natural regular : Person → Kind → Prop)
    (necessity : ∀ x, performs heaven x → natural heaven x)
    (order : ∀ p x, natural p x → regular p x)
    (independent : performs angel choice ∧ ¬ regular angel choice)
    : (∀ x, performs heaven x → regular heaven x) ∧ (¬ natural angel choice ∧ ¬ (∀ p x, performs p x → regular p x)) := by
  exact ⟨fun x h => order _ _ (necessity _ h),fun n => independent.2 (order _ _ n),fun all => independent.2 (all _ _ independent.1)⟩

/-- ST I. 63.1, ad 3 One God considered under two goods. -/
theorem natural_love_for_the_giver_of_being_can_endure_in_the_creature_who_turns_away_from_the_graced_end
    (Person Kind : Type)
    (god angel : Person)
    (being vision : Kind)
    (supplies withinNature : Person → Kind → Prop)
    (natural supernatural : Kind → Prop)
    (lovesPrinciple : Person → Person → Prop)
    (refuses : Person → Kind → Prop)
    (gifts : supplies god being ∧ supplies god vision)
    (difference : natural being ∧ supernatural vision)
    (excess : ∀ x g, supernatural g → ¬ withinNature x g)
    (principle : ∀ x, supplies god being → lovesPrinciple x god)
    (aversion : refuses angel vision)
    : (lovesPrinciple angel god ∧ refuses angel vision) ∧ ¬ withinNature angel vision ∧ ¬ (∀ x, lovesPrinciple x god → ¬ refuses x vision) := by
  have h := two_goods_from_one_divine_source_do_not_put_the_vision_of_that_source_within_the_angels_natural_power Person Kind god angel being vision supplies withinNature natural supernatural lovesPrinciple gifts difference excess principle
  exact ⟨⟨h.1.1,aversion⟩,h.2,fun all => all _ h.1.1 aversion⟩

/-- ST I. 63.1, ad 4 What passion or a habit can obscure. -/
theorem a_true_general_judgment_can_coexist_with_an_erroneous_particular_judgment_in_the_human_example
    (Kind : Type)
    (general particular : Kind)
    (affirms correct : Kind → Prop)
    (passion oldHabit distortedFirst : Prop)
    (generalTruth : affirms general ∧ correct general)
    (immediate : affirms particular ∧ ¬ correct particular)
    (explanation : distortedFirst → passion ∨ oldHabit)
    (first : ¬ passion ∧ ¬ oldHabit)
    : (general ≠ particular ∧ (∃ p, affirms p ∧ ¬ correct p)) ∧ ¬ distortedFirst := by
  exact ⟨⟨fun e => immediate.2 (e ▸ generalTruth.2),particular,immediate⟩,fun e => (explanation e).elim first.1 first.2⟩

/-- ST I. 63.1, ad 4 Prayer without attention to its due order. -/
theorem choosing_a_genuine_good_without_attending_to_its_due_rule_can_be_a_fault_of_choice_without_an_antecedent_false_belief
    (Kind : Type)
    (prayer ownGood : Kind)
    (good chosen due considers priorFalse wrong : Kind → Prop)
    (objects : good prayer ∧ good ownGood)
    (cases : chosen prayer ∧ chosen ownGood)
    (norms : due prayer ∧ due ownGood)
    (neglect : ¬ considers prayer ∧ ¬ considers ownGood)
    (first : ¬ priorFalse ownGood)
    (disorder : ∀ x, chosen x → due x → ¬ considers x → wrong x)
    : (good prayer ∧ wrong prayer) ∧ (good ownGood ∧ wrong ownGood ∧ ¬ priorFalse ownGood) ∧ ¬ (∀ x, good x → chosen x → ¬ wrong x) := by
  have p := disorder _ cases.1 norms.1 neglect.1
  have w := disorder _ cases.2 norms.2 neglect.2
  exact ⟨⟨objects.1,p⟩,⟨objects.2,w,first⟩,fun all => all _ objects.1 cases.1 p⟩

end Aquinas.Prima
