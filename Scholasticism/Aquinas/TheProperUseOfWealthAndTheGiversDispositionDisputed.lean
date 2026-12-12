import Scholasticism.Aquinas.QuarrelsTheirCausesAndDifferentMeasuresOfGravityDisputed
import Scholasticism.Aquinas.LiberalityAndUse

namespace Aquinas.TheProperUseOfWealthAndTheGiversDispositionDisputed

/-- II-II.117.1, arg. 1. The objection contrasts the liberal person in Ethics 4 with natural self-provision. Its inference presupposes the incompatibility of allocating more to others with the natural priority in question. -/
theorem the_argument_from_self_provision_assumes_that_giving_more_to_others_conflicts_with_every_natural_order_of_care
    {A : Type}
    (givesMoreToOthers contraryToNature virtuous : A → Prop)
    (act : A)
    (gives : givesMoreToOthers act)
    (allegedConflict : ∀ a, givesMoreToOthers a → contraryToNature a)
    (excludes : ∀ a, virtuous a → ¬ contraryToNature a) :
    ¬ virtuous act := fun h => excludes act h (allegedConflict act gives)

/-- II-II.117.1, arg. 2. The objection cites the instrumental role of wealth in Ethics 1. Giving away wealth would frustrate the relevant activity if it exhausted what was needed to sustain that activity. -/
theorem the_argument_from_wealth_as_an_instrument_requires_that_giving_deprive_the_donor_of_the_means_needed_for_happiness
    {A : Type}
    (gives exhaustsNecessary enablesActivity : A → Prop)
    (act : A)
    (disbursement : gives act)
    (allegedExhaustion : ∀ a, gives a → exhaustsNecessary a)
    (requiredMeans : ∀ a, exhaustsNecessary a → ¬ enablesActivity a) :
    ¬ enablesActivity act := requiredMeans act (allegedExhaustion act disbursement)

/-- II-II.117.1, arg. 3. Aquinas is asked about virtuous people with little to give and lavish spenders with other vices. The second group is a counterexample to inferring full moral virtue from the amount spent. -/
theorem the_objection_from_connecting_the_virtues_uses_large_expenditure_as_a_measure_of_the_habit
    {P : Type}
    (spendsMuch morallyVirtuous : P → Prop)
    (spendthrift : P)
    (expense : spendsMuch spendthrift)
    (defect : ¬ morallyVirtuous spendthrift) :
    ¬ (∀ p, spendsMuch p → morallyVirtuous p) := fun h => defect (h spendthrift expense)

/-- II-II.117.1, s. c.. Ambrose is cited for the Gospel’s teaching about just liberality. A premise connecting such commendatory instruction to virtue gives the conclusion under that description. -/
theorem ambroses_observation_about_gospel_teaching_places_just_liberality_among_the_virtues
    {A : Type}
    (taughtAsGood belongsToVirtue : A → Prop)
    (justLiberality : A)
    (ambrose : taughtAsGood justLiberality)
    (gospel : ∀ a, taughtAsGood a → belongsToVirtue a) :
    belongsToVirtue justLiberality := gospel justLiberality ambrose

/-- II-II.117.1, ad 1. An arithmetic example preserves both requirements on temporal provision. -/
theorem spending_more_on_others_can_leave_sufficient_resources_for_oneself_and_ones_dependents (required : Nat) :
    ∃ household gift resources : Nat,
      required ≤ household ∧ household < gift ∧ household + gift = resources :=
  ⟨required,required + 1,required + (required + 1),Nat.le_refl _,by omega,rfl⟩

/-- II-II.117.1, ad 2. Aquinas again invokes Elisha as an exceptional departure from ordinary household responsibilities. The argument from almsgiving supplies the relevant conditional example. The duty of ordinary provision remains in the source. -/
theorem elishas_case_of_a_change_of_station_does_not_identify_all_liberality_with_exhausting_the_means_of_future_service
    {P : Type}
    (changesStation continuingDomesticObligation givesAll : P → Prop)
    (elisha : P)
    (departure : changesStation elisha)
    (gift : givesAll elisha)
    (change : ∀ p, changesStation p → ¬ continuingDomesticObligation p) :
    ∃ p, givesAll p ∧ ¬ continuingDomesticObligation p := Aquinas.ClaimsStewardshipAndDistributionDisputed.a_change_of_station_can_make_a_comprehensive_gift_different_from_exhausting_resources_under_continuing_obligations changesStation continuingDomesticObligation givesAll elisha departure gift change

/-- II-II.117.1, ad 3. The reply distinguishes prodigality and virtuous generosity, as well as a good act performed before a stable habit is formed. The earlier theorem on equal gifts supplies the limit on inference from the quantity given. -/
theorem the_quantity_of_a_transfer_cannot_determine_the_givers_liberal_disposition
    {G M I : Type}
    (amount : G → M)
    (disposition : G → I)
    (sincere ostentatious : G)
    (amountEqual : amount sincere = amount ostentatious)
    (opposedIntentions : disposition sincere ≠ disposition ostentatious) :
    ¬ (∀ x y, amount x = amount y → disposition x = disposition y) := Aquinas.GratitudeAndBenefit.equal_transfers_can_differ_in_generosity_of_intention amount disposition sincere ostentatious amountEqual opposedIntentions

/-- II-II.117.2, arg. 1. The objection argues from the proposed division of moral virtues to liberality’s concern with passions. The further exclusion of money presupposes that passions cannot have an external object. -/
theorem eliminating_justice_from_a_division_into_operations_and_passions_still_allows_an_external_object_of_those_passions
    {V : Type}
    (concernsActs concernsPassions concernsExternal : V → Prop)
    (liberality : V)
    (division : concernsActs liberality ∨ concernsPassions liberality)
    (otherVirtue : ¬ concernsActs liberality)
    (exclusion : ∀ v, concernsPassions v → ¬ concernsExternal v) :
    ¬ concernsExternal liberality := division.elim (fun h => False.elim (otherVirtue h)) (exclusion liberality)

/-- II-II.117.2, arg. 2. The objection contrasts natural wealth with artificial money, following Aristotle’s Politics. A transferable natural good outside coinage is then a counterexample to restricting all the matter to coins. -/
theorem natural_wealth_falls_outside_the_proposed_account_only_if_money_means_coined_currency_alone
    {G : Type}
    (transferable coin : G → Prop)
    (produce : G)
    (wealth : transferable produce)
    (naturalGood : ¬ coin produce) :
    ¬ (∀ g, transferable g → coin g) := fun h => naturalGood (h produce wealth)

/-- II-II.117.2, arg. 3. The objection assigns external goods to justice and then excludes them from liberality. The inference requires uniqueness of the virtue for any given material object. -/
theorem excluding_external_goods_from_liberality_requires_that_two_distinct_virtues_cannot_concern_the_same_material_thing
    {V G : Type}
    (concerns : V → G → Prop)
    (justice liberality : V)
    (wealth : G)
    (justiceUse : concerns justice wealth)
    (different : justice ≠ liberality)
    (uniqueness : ∀ v w g, concerns v g → concerns w g → v = w) :
    ¬ concerns liberality wealth := fun h => different (uniqueness justice liberality wealth justiceUse h)

/-- II-II.117.2, s. c.. The contrary invokes Ethics 4 on liberality as a mean concerning money. The inference locates a standard of conduct with respect to the relevant thing. -/
theorem aristotles_mean_about_wealth_supplies_a_case_of_liberality_concerning_an_external_good
    {V G : Type}
    (regulatesUse concerns : V → G → Prop)
    (liberality : V)
    (wealth : G)
    (ethics : regulatesUse liberality wealth)
    (relation : ∀ v g, regulatesUse v g → concerns v g) :
    concerns liberality wealth := relation liberality wealth ethics

/-- II-II.117.2, ad 1. Aquinas distinguishes the immediate matter, the giver’s affection, from the object of that affection. Giving can stand to wealth through this intermediate relation. -/
theorem the_passion_moderated_by_liberality_can_have_an_external_possession_as_its_object
    {V P G : Type}
    (moderates : V → P → Prop)
    (hasObject : P → G → Prop)
    (liberality : V)
    (affection : P)
    (wealth : G)
    (immediate : moderates liberality affection)
    (external : hasObject affection wealth) :
    ∃ p, moderates liberality p ∧ hasObject p wealth := ⟨affection,immediate,external⟩

/-- II-II.117.2, ad 2. Aquinas brings Augustine’s usage together with Aristotle’s account of what can be measured by currency. The example distinguishes the unit of measurement from the object measured. -/
theorem a_good_measurable_in_money_can_belong_to_the_broad_sense_of_wealth_without_being_coin
    {G : Type}
    (measurable pecunia coin : G → Prop)
    (possession : G)
    (value : measurable possession)
    (usage : ∀ g, measurable g → pecunia g)
    (form : ¬ coin possession) :
    ∃ g, pecunia g ∧ ¬ coin g := ⟨possession,usage possession value,form⟩

/-- II-II.117.2, ad 3. Justice considers equality in external goods, whereas liberality moderates the affection bearing on them. The one thing can therefore be considered under both relations. -/
theorem a_single_transfer_can_present_a_question_about_equality_and_a_question_about_the_givers_affection
    {T G P : Type}
    (externalObject : T → G)
    (affectionOfGiver : T → P)
    (assessesEquality : G → Prop)
    (moderates : P → Prop)
    (transfer : T)
    (justice : assessesEquality (externalObject transfer))
    (liberality : moderates (affectionOfGiver transfer)) :
    ∃ t, assessesEquality (externalObject t) ∧ moderates (affectionOfGiver t) := ⟨transfer,justice,liberality⟩

/-- II-II.117.3, arg. 1. The objector notes justice and magnificence also use wealth. Its exclusivity premise treats the material use of wealth as sufficient to discriminate the virtues. -/
theorem the_objection_to_use_as_a_proper_act_treats_all_uses_of_money_as_formally_identical
    {V A : Type}
    (properAct : V → A → Prop)
    (justice liberality : V)
    (use : A)
    (otherUse : properAct justice use)
    (distinct : justice ≠ liberality)
    (uniqueness : ∀ v w a, properAct v a → properAct w a → v = w) :
    ¬ properAct liberality use := fun h => distinct (uniqueness justice liberality use otherUse h)

/-- II-II.117.3, arg. 2. The objection counts acquisition and preservation among the acts pertaining to liberality. A preparation for later use can defeat an account which restricts all such acts to actual present use. -/
theorem acquisition_and_preservation_challenge_a_definition_requiring_every_relevant_act_to_be_a_present_use
    {A : Type}
    (pertainsToLiberality presentUse : A → Prop)
    (preserving : A)
    (inScope : pertainsToLiberality preserving)
    (preparation : ¬ presentUse preserving) :
    ¬ (∀ a, pertainsToLiberality a → presentUse a) := fun h => preparation (h preserving inScope)

/-- II-II.117.3, arg. 3. The objection contrasts personal expenditure and giving, citing Seneca. An instance of personal expenditure that is no gift to another suffices to show that use is more extensive than giving. -/
theorem senecas_denial_of_a_gift_to_oneself_leaves_a_case_of_personal_expenditure_as_a_use_of_wealth
    {A : Type}
    (use giftToAnother : A → Prop)
    (expense : A)
    (disbursed : use expense)
    (selfProvision : ¬ giftToAnother expense) :
    ¬ (∀ a, use a → giftToAnother a) := fun h => selfProvision (h expense disbursed)

/-- II-II.117.3, s. c.. The contrary applies Aristotle’s rule on good use by one who has the virtue proper to an object. The required instance is liberality in relation to wealth. -/
theorem aristotles_rule_about_using_the_object_of_a_virtue_applies_to_the_liberal_person_and_wealth
    {P G : Type}
    (hasRelevantVirtue usesWell : P → G → Prop)
    (giver : P)
    (wealth : G)
    (disposition : hasRelevantVirtue giver wealth)
    (ethics : ∀ p g, hasRelevantVirtue p g → usesWell p g) :
    usesWell giver wealth := ethics giver wealth disposition

/-- II-II.117.3, ad 1. Aquinas compares three applications of wealth. Liberality considers its use as such, justice what is due, and magnificence provision for a great work. Two of these aspects can coincide in one transfer without becoming identical. -/
theorem justice_and_magnificence_add_distinct_aspects_to_the_use_of_external_goods
    {A : Type}
    (usesWealth dueToAnother supportsGreatWork : A → Prop)
    (payment : A)
    (use : usesWealth payment)
    (debt : dueToAnother payment)
    (scale : supportsGreatWork payment) :
    ∃ a, usesWealth a ∧ dueToAnother a ∧ supportsGreatWork a := ⟨payment,use,debt,scale⟩

/-- II-II.117.3, ad 2. The reply includes the care that makes a proper use possible. The model states this order of preparation using preservation and a later suitable use. -/
theorem keeping_a_resource_ready_can_belong_to_the_virtue_indirectly_through_an_order_to_future_use
    {A : Type}
    (prepares : A → A → Prop)
    (properUse belongsToVirtue : A → Prop)
    (preservation distribution : A)
    (care : prepares preservation distribution)
    (later : properUse distribution)
    (enabling : ∀ a b, prepares a b → properUse b → belongsToVirtue a) :
    belongsToVirtue preservation := enabling preservation distribution care later

/-- II-II.117.3, ad 3. The reply gives personal expenditure and gifts as two kinds of disbursement. Seneca’s point concerns the particular sense of giving, while liberality about use also extends to fitting expenses. -/
theorem personal_expense_and_a_gift_to_another_can_both_be_uses_of_wealth_even_though_only_one_is_a_gift
    {A : Type}
    (expense gift disbursement : A → Prop)
    (provision donation : A)
    (ownUse : expense provision ∧ ¬ gift provision)
    (otherUse : gift donation)
    (bothUses : ∀ a, expense a ∨ gift a → disbursement a) :
    (disbursement provision ∧ ¬ gift provision) ∧ disbursement donation := ⟨⟨bothUses provision (Or.inl ownUse.1),ownUse.2⟩,bothUses donation (Or.inr otherUse)⟩

end Aquinas.TheProperUseOfWealthAndTheGiversDispositionDisputed
