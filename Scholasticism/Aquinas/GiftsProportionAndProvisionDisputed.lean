import Scholasticism.Aquinas.AlmsAndTheWorksOfMercyDisputed

namespace Aquinas.GiftsProportionAndProvisionDisputed

/-- II-II.32.4, arg. 1. The objection compares a bodily gift and a spiritual effect through the maxim that the effect cannot exceed its cause. -/
theorem the_objection_from_causal_rank_excludes_a_spiritual_effect_only_when_the_material_gift_is_the_whole_cause
    {E : Type}
    (rankAbove causedBy : E → E → Prop)
    (spiritual bodily : E)
    (comparison : rankAbove spiritual bodily)
    (limit : ∀ e c, causedBy e c → ¬ rankAbove e c) :
    ¬ causedBy spiritual bodily := fun h => limit spiritual bodily h comparison

/-- II-II.32.4, arg. 2. The objector treats giving a bodily good in view of spiritual fruit as a purchase and invokes the prohibition of simony. -/
theorem the_objection_from_simony_requires_treating_the_expected_spiritual_good_as_an_item_purchased
    {A : Type}
    (seeksFruit purchasesSpiritual permissible : A → Prop)
    (gift : A)
    (aim : seeksFruit gift)
    (exchangeReading : ∀ a, seeksFruit a → purchasesSpiritual a)
    (simony : ∀ a, purchasesSpiritual a → ¬ permissible a) :
    ¬ permissible gift := simony gift (exchangeReading gift aim)

/-- II-II.32.4, arg. 3. The objection reads Luke 21 as a reversal between monetary amount and the value of giving, challenging the assumed proportional law. -/
theorem the_widows_offering_blocks_a_strict_law_from_larger_material_gift_to_greater_spiritual_fruit
    {A : Type}
    (larger higherSpiritualValue : A → A → Prop)
    (other widow : A)
    (amount : larger other widow)
    (luke : higherSpiritualValue widow other)
    (order : ∀ a b, higherSpiritualValue a b → ¬ higherSpiritualValue b a) :
    ¬ (∀ a b, larger a b → higherSpiritualValue a b) := fun h => order widow other luke (h other widow amount)

/-- II-II.32.4, s. c.. The opposing text treats preserving grace as an effect of alms. The proof exhibits this instance under the text’s classification of grace. -/
theorem sirachs_preservation_of_grace_attributes_a_spiritual_fruit_to_almsgiving
    {A E : Type}
    (effectOf : E → A → Prop)
    (spiritual : E → Prop)
    (preservedGrace : E)
    (gift : A)
    (sirach : effectOf preservedGrace gift)
    (grace : spiritual preservedGrace) :
    ∃ e, spiritual e ∧ effectOf e gift := ⟨preservedGrace, grace, sirach⟩

/-- II-II.32.4, ad 1. The reply restricts the first objection to the gift’s substance. The body gives the recipient’s response as a separate route to spiritual fruit. -/
theorem the_material_effect_of_bodily_aid_does_not_exhaust_the_further_effect_of_the_recipients_prayer
    {P A : Type}
    (receivesBodilyAid praysForBenefactor : P → A → Prop)
    (gift : A)
    (recipient : P)
    (relief : receivesBodilyAid recipient gift)
    (response : ∀ p, receivesBodilyAid p gift → praysForBenefactor p gift) :
    ∃ p, receivesBodilyAid p gift ∧ praysForBenefactor p gift := Aquinas.CharityAndAlms.a_bodily_gift_can_have_a_spiritual_effect_through_the_recipient receivesBodilyAid praysForBenefactor gift recipient relief response

/-- II-II.32.4, ad 2. Aquinas distinguishes the affect of charity through which fruit is hoped for from pricing or buying a spiritual good. -/
theorem intention_of_spiritual_fruit_does_not_by_itself_imply_intention_to_buy_a_spiritual_good
    {A : Type}
    (intendsFruit intendsPurchase fromCharity : A → Prop)
    (gift : A)
    (aim : intendsFruit gift)
    (motive : fromCharity gift)
    (exchange : ¬ intendsPurchase gift) :
    fromCharity gift ∧ ¬ (∀ a, intendsFruit a → intendsPurchase a) := ⟨motive, fun h => exchange (h gift aim)⟩

/-- II-II.32.4, ad 3. Luke’s widow gives less absolutely and more in proportion. A numerical illustration compares two of two units with twenty of a hundred. The illustrative sums for the second donor are not supplied by the Gospel. -/
theorem a_smaller_gift_can_represent_a_strictly_larger_share_of_the_donors_resources :
    ∃ (smaller larger firstMeans secondMeans : Nat),
      0 < firstMeans ∧ 0 < secondMeans ∧ smaller ≤ firstMeans ∧ larger ≤ secondMeans ∧
      smaller < larger ∧ larger * firstMeans < smaller * secondMeans := by
  exact ⟨2, 20, 2, 100, by decide⟩

/-- II-II.32.5, arg. 1. The objection reads the prophet’s advice as assigning giving only to counsel and relies on the distinction from precepts. -/
theorem the_objection_from_daniels_counsel_needs_a_single_scope_for_counsel_and_command
    {A : Type}
    (mereCounsel precept : A → Prop)
    (advice : A)
    (danielReading : mereCounsel advice)
    (division : ∀ a, mereCounsel a → ¬ precept a) :
    ¬ precept advice := division advice danielReading

/-- II-II.32.5, arg. 2. The objector reasons from the owner’s permission to retain to the absence of an obligation of alms. -/
theorem an_unqualified_permission_to_keep_ones_property_excludes_a_duty_to_give_only_if_it_covers_this_occasion
    {G : Type}
    (owned mayKeep mustGive : G → Prop)
    (good : G)
    (title : owned good)
    (permission : ∀ g, owned g → mayKeep g)
    (contrary : ∀ g, mustGive g → ¬ mayKeep g) :
    ¬ mustGive good := fun h => contrary good h (permission good title)

/-- II-II.32.5, arg. 3. The objection appeals to possible later need and possible alternative help and challenges an affirmative obligation by denying every determinable case. -/
theorem the_objection_from_uncertain_future_need_requires_there_to_be_no_determinable_occasion_of_duty
    {S : Type}
    (timeOfDuty : S → Prop)
    (underPrecept : Prop)
    (affirmative : underPrecept → ∃ s, timeOfDuty s)
    (uncertainty : ∀ s, ¬ timeOfDuty s) :
    ¬ underPrecept := fun h => by
  obtain ⟨s, due⟩ := affirmative h
  exact uncertainty s due

/-- II-II.32.5, arg. 4. The objection reasons from the relation of all precepts to the Decalogue and treats explicit statement as the necessary relation. -/
theorem absence_of_an_explicit_alms_clause_in_the_decalogue_excludes_a_precept_only_on_a_literal_membership_test
    {A : Type}
    (explicitlyListed underPrecept : A → Prop)
    (alms : A)
    (list : ¬ explicitlyListed alms)
    (literalReading : ∀ a, underPrecept a → explicitlyListed a) :
    ¬ underPrecept alms := fun h => list (literalReading alms h)

/-- II-II.32.5, s. c.. The opposing text treats omission in Matthew 25 as carrying the ultimate sanction. The inference adds the principle that an omission so judged concerns a precept. -/
theorem matthews_judgment_on_omitted_assistance_implies_a_precept_under_the_argument_about_omissions
    {A : Type}
    (omissionSoJudged underPrecept : A → Prop)
    (relief : A)
    (matthew : omissionSoJudged relief)
    (accountability : ∀ a, omissionSoJudged a → underPrecept a) :
    underPrecept relief := accountability relief matthew

/-- II-II.32.5, ad 1. Aquinas offers two readings of Daniel. The proof formalizes the first, on which the king’s relation to the law explains the advisory manner of address. -/
theorem giving_a_precept_to_a_king_in_the_form_of_advice_need_not_change_its_normative_content
    {U : Type}
    (addressedAsAdvice conveysPrecept : U → Prop)
    (address : U)
    (manner : addressedAsAdvice address)
    (legalContent : conveysPrecept address) :
    ¬ (∀ u, addressedAsAdvice u → ¬ conveysPrecept u) := fun h => h address manner legalContent

/-- II-II.32.5, ad 2. Aquinas reads Basil and Ambrose as distinguishing title to temporal goods from the obligation governing their use when someone in need can be sustained. -/
theorem ownership_of_surplus_can_coexist_with_a_duty_to_use_it_for_anothers_support
    {P G : Type}
    (owns holdsSurplus : P → G → Prop)
    (canSustain : G → P → Prop)
    (owesUseFor : P → G → P → Prop)
    (donor needy : P)
    (bread : G)
    (title : owns donor bread)
    (surplus : holdsSurplus donor bread)
    (need : canSustain bread needy)
    (commonUse : ∀ p g q, holdsSurplus p g → canSustain g q → owesUseFor p g q) :
    owns donor bread ∧ owesUseFor donor bread needy := ⟨title, commonUse donor bread needy surplus need⟩

/-- II-II.32.5, ad 3. The reply requires reasonably assessed surplus, evident need and no ready source of aid. It rejects assessing future need by every imaginable contingency. -/
theorem evident_urgent_need_and_available_surplus_give_a_determinate_case_of_the_precept
    {P G : Type}
    (urgent lacksOtherAid : P → Prop)
    (surplus : G → Prop)
    (dutyToGive : G → P → Prop)
    (person : P)
    (goods : G)
    (need : urgent person)
    (noOther : lacksOtherAid person)
    (means : surplus goods)
    (duty : ∀ g p, surplus g → urgent p → lacksOtherAid p → dutyToGive g p) :
    ∃ g, surplus g ∧ dutyToGive g person := Aquinas.CharityAndAlms.an_unmet_extreme_need_can_make_assistance_obligatory urgent lacksOtherAid surplus dutyToGive person goods need noOther means duty

/-- II-II.32.5, ad 4. Aquinas interprets honoring parents through piety, citing the promised life in First Timothy 4, and includes the giving of alms under piety. -/
theorem the_appeal_to_piety_in_first_timothy_connects_alms_to_the_decalogue_by_an_including_precept
    {A K : Type}
    (expresses : A → K → Prop)
    (coveredByDecalogue : K → Prop)
    (alms : A)
    (piety : K)
    (workOfPiety : expresses alms piety)
    (command : coveredByDecalogue piety) :
    ∃ k, expresses alms k ∧ coveredByDecalogue k := ⟨piety, workOfPiety, command⟩

/-- II-II.32.6, arg. 1. The objector takes a gift to disrupt the order of charity by removing what the donor needs for their own proper care. -/
theorem the_order_objection_uses_the_duty_to_provide_for_ones_own_in_the_case_of_indispensable_goods
    {A : Type}
    (stripsIndispensable disruptsDueOrder permissible : A → Prop)
    (gift : A)
    (loss : stripsIndispensable gift)
    (order : ∀ a, stripsIndispensable a → disruptsDueOrder a)
    (precept : ∀ a, permissible a → ¬ disruptsDueOrder a) :
    ¬ permissible gift := fun h => precept gift h (order gift loss)

/-- II-II.32.6, arg. 2. The objector cites Ethics IV and treats giving from what is necessary as a wasteful alienation of goods. -/
theorem the_argument_from_prodigality_requires_counting_the_particular_gift_as_dissipation_of_substance
    {A : Type}
    (dissipatesSubstance prodigal rightlyChosen : A → Prop)
    (gift : A)
    (classification : dissipatesSubstance gift)
    (aristotle : ∀ a, dissipatesSubstance a → prodigal a)
    (virtue : ∀ a, prodigal a → ¬ rightlyChosen a) :
    ¬ rightlyChosen gift := virtue gift (aristotle gift classification)

/-- II-II.32.6, arg. 3. The objection takes First Timothy 5 as requiring care for dependents. It applies to a gift that actually removes the provision that care requires. -/
theorem the_household_duty_in_first_timothy_applies_when_a_gift_would_leave_dependents_without_due_care
    {G : Type}
    (leavesWithoutProvision compatibleWithCare permissible : G → Prop)
    (gift : G)
    (dependency : leavesWithoutProvision gift)
    (lack : ∀ g, leavesWithoutProvision g → ¬ compatibleWithCare g)
    (paul : ∀ g, permissible g → compatibleWithCare g) :
    ¬ permissible gift := fun h => lack gift dependency (paul gift h)

/-- II-II.32.6, s. c.. Matthew 19 gives the sale and gift of all to the poor in the counsel of perfection. The proof exhibits a necessary item within such a distribution. -/
theorem the_counsel_to_give_all_goes_beyond_existing_surplus_if_the_giver_owns_any_necessary_item
    {G : Type}
    (owned necessary distributed : G → Prop)
    (good : G)
    (means : owned good ∧ necessary good)
    (allGoods : ∀ g, owned g → distributed g) :
    ∃ g, necessary g ∧ distributed g := ⟨good, means.2, allGoods good means.1⟩

/-- II-II.32.6, ad arg.. The single reply refers to the distinction in the body between indispensable support and what suits one’s customary station. The model isolates a gift preserving subsistence; the source also considers changes of station, replenishable goods, and emergencies. -/
theorem a_gift_can_come_from_customary_provision_while_leaving_minimum_household_support_intact
    {G : Type}
    (customary indispensable canGive : G → Prop)
    (good : G)
    (status : customary good)
    (notIndispensable : ¬ indispensable good)
    (judgment : ∀ g, customary g → ¬ indispensable g → canGive g) :
    ∃ g, customary g ∧ ¬ indispensable g ∧ canGive g := ⟨good, status, notIndispensable, judgment good status notIndispensable⟩

end Aquinas.GiftsProportionAndProvisionDisputed
