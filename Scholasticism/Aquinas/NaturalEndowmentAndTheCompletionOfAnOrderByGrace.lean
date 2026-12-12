import Scholasticism.Aquinas.IndividualOfficesWithinACommonRank

namespace Aquinas.Prima

/-- ST I. 108.4, arg. 1 What the definition of a holy order entails. -/
theorem requiring_grace_for_a_holy_order_only_excludes_nature_if_the_two_grounds_cannot_cooperate
    (Spirit : Type)
    (recipient : Spirit)
    (holy graced disposed : Spirit → Prop)
    (gift : ∀ x, holy x → graced x)
    (caseOf : holy recipient ∧ disposed recipient)
    : (graced recipient ∧ disposed recipient) ∧ ¬ (∀ x, holy x → ¬ disposed x) := by
  exact ⟨⟨gift _ caseOf.1,caseOf.2⟩,fun h => (h _ caseOf.1) caseOf.2⟩

/-- ST I. 108.4, arg. 2 From human hearts to the seraph. -/
theorem the_pauline_gift_of_charity_applies_to_the_seraph_on_the_added_premise_about_the_good_angels_will
    (Creature : Type)
    (human seraph : Creature)
    (saint angel burning upright received : Creature → Prop)
    (humanText : saint human)
    (paul : ∀ p, saint p → received p)
    (orderName : angel seraph ∧ burning seraph)
    (charity : ∀ a, burning a → upright a)
    (extensionToAngels : ∀ a, angel a → upright a → received a)
    : (received human ∧ received seraph) ∧ (angel seraph ∧ upright seraph) := by
  have willGood := charity _ orderName.2
  exact ⟨⟨paul _ humanText,extensionToAngels _ orderName.1 willGood⟩,orderName.1,willGood⟩

/-- ST I. 108.4, arg. 3 The offices of bishop, priest and deacon. -/
theorem two_humans_of_the_same_nature_assigned_different_offices_rule_out_determining_those_offices_by_species_alone
    (Minister Species Office : Type)
    (bishop deacon : Minister)
    (nature : Minister → Species)
    (office : Minister → Office)
    (shared : nature bishop = nature deacon)
    (ordained : office bishop ≠ office deacon)
    : bishop ≠ deacon ∧ ¬ (∃ f : Species → Office, ∀ p, office p = f (nature p)) := by
  refine ⟨fun e => ordained (congrArg office e),?_⟩
  rintro ⟨f,law⟩
  exact ordained ((law bishop).trans ((congrArg f shared).trans (law deacon).symm))

/-- ST I. 108.4, s. c. Gift and participation in Lombard’s definition. -/
theorem two_forms_of_the_masters_definition_agree_on_natural_endowment_and_grace_where_the_grounds_of_sharing_are_made_explicit
    (Spirit : Type)
    (first second : Spirit)
    (sharesGift participates sameGrace sameOrder : Spirit → Spirit → Prop)
    (definitionOfOrder : ∀ a b, sameOrder a b ↔ sameGrace a b ∧ sharesGift a b)
    (vocabulary : ∀ a b, sharesGift a b ↔ participates a b)
    (members : sameOrder first second)
    : (sameGrace first second ∧ participates first second) ∧ (∀ a b, sameOrder a b ↔ sameGrace a b ∧ participates a b) := by
  have law : ∀ a b, sameOrder a b ↔ sameGrace a b ∧ participates a b := by
    intro a b
    rw [definitionOfOrder, vocabulary]
  exact ⟨(law _ _).mp members,law⟩

/-- ST I. 108.4, s. c. The definition and the first instant. -/
theorem the_masters_definition_and_his_later_question_about_the_first_instant_can_be_distinguished_without_assigning_the_summa_a_date_for_grace
    (Spirit Stage : Type)
    (higher lower : Spirit)
    (initial : Stage)
    (subtlety discernment : Spirit → Nat)
    (suited commonGift established : Stage → Prop)
    (first : subtlety lower < subtlety higher)
    (second : discernment lower < discernment higher)
    (nature : suited initial)
    (prior : ¬ commonGift initial)
    (constitution : ∀ t, established t → commonGift t)
    : (suited initial ∧ ¬ established initial) ∧ higher ≠ lower ∧ ¬ (discernment higher ≤ discernment lower) := by
  have h := Lombard.both_natural_comparisons_in_the_fuller_text_can_precede_the_gracious_constitution_of_an_order higher lower initial subtlety discernment suited commonGift established first second nature prior constitution
  exact ⟨⟨nature,h.2.2.2⟩,h.2.1,h.2.2.1⟩

/-- ST I. 108.4, co. Two ends of angelic government. -/
theorem natural_knowledge_and_love_can_be_assigned_without_the_further_gift_required_for_vision_and_unshakable_fruition
    (Case : Type)
    (first second : Case)
    (natural gifted fruition : Case → Prop)
    (capacities : natural first ∧ natural second)
    (gifts : ¬ gifted first ∧ gifted second)
    (completion : ∀ x, natural x → gifted x → fruition x)
    (necessary : ∀ x, fruition x → gifted x)
    : (natural first ∧ ¬ fruition first) ∧ (natural second ∧ fruition second) ∧ first ≠ second := by
  have h := natural_capacity_and_grace_enter_angelic_order_differently Case second natural gifted fruition capacities.2 gifts.2 completion
  exact ⟨⟨capacities.1,fun v => gifts.1 (necessary _ v)⟩,⟨capacities.2,h.1⟩,fun e => gifts.1 (e ▸ gifts.2)⟩

/-- ST I. 108.4, co. Natural disposition and complete rank. -/
theorem the_degree_of_natural_capacity_can_order_the_actual_bestowal_of_grace_without_itself_becoming_the_final_gift
    (Person : Type)
    (higher lower : Person)
    (capacity turns grace glory rank : Person → Person → Prop)
    (comparison : capacity higher lower)
    (unimpeded : ∀ a b, capacity a b → turns a b)
    (measureGrace : ∀ a b, turns a b → grace a b)
    (measureGlory : ∀ a b, turns a b → glory a b)
    (completion : ∀ a b, glory a b → rank a b)
    : (capacity higher lower ∧ grace higher lower) ∧ (glory higher lower ∧ rank higher lower) := by
  have h := unimpeded_full_use_of_unequal_capacity_propagates_a_strict_comparison_through_conversion_to_grace_and_glory Person lower higher capacity turns grace glory comparison unimpeded measureGrace measureGlory
  exact ⟨⟨comparison,h.2.1⟩,h.2.2,completion _ _ h.2.2⟩

/-- ST I. 108.4, ad arg. One answer to the three objections. -/
theorem the_common_need_for_grace_in_holy_office_leaves_open_a_difference_between_angelic_and_human_ranking
    (Subject : Type)
    (humanOne humanTwo high low : Subject)
    (natural degree : Subject → Nat)
    (holy loves received : Subject → Prop)
    (persons : holy high ∧ loves low)
    (gifts : ∀ x, holy x ∨ loves x → received x)
    (angelic : natural low < natural high ∧ degree low < degree high)
    (ecclesial : natural humanOne = natural humanTwo ∧ degree humanOne ≠ degree humanTwo)
    : (received high ∧ received low) ∧ (natural low < natural high ∧ degree low < degree high) ∧ ¬ (∀ x y, natural x = natural y → degree x = degree y) := by
  exact ⟨⟨gifts _ (Or.inl persons.1),gifts _ (Or.inr persons.2)⟩,angelic,fun law => ecclesial.2 (law _ _ ecclesial.1)⟩

end Aquinas.Prima
