import Scholasticism.Aquinas.TheNamesTheSupperAndTheThreeRespectsOfPrefiguration

namespace Aquinas.TheEndsOfTheEucharisticMatterAndTheQuestionOfQuantity

/-- III.74.1, arg. 1. The objector argues from the greater vividness of the earlier sacrificial matter. It takes vividness as the decisive criterion in the new rite. -/
theorem material_that_more_vividly_depicts_the_passion_ranks_first_only_if_that_likeness_sets_the_entire_standard
    {M : Type}
    (flesh bread : M)
    (depictsBetter preferred : M → M → Prop)
    (vivid : depictsBetter flesh bread)
    (standard : ∀ x y, depictsBetter x y → preferred x y) :
    preferred flesh bread := standard _ _ vivid

/-- III.74.1, ad 1. Aquinas grants the objector’s first comparison but includes common food and the signification of many becoming one. The model keeps this disagreement about the standards explicit. -/
theorem closer_likeness_in_one_respect_does_not_ensure_superiority_for_common_use_and_ecclesial_unity
    {M : Type}
    (flesh bread : M)
    (depictsBetter servesCommonUseBetter : M → M → Prop)
    (first : depictsBetter flesh bread)
    (other : servesCommonUseBetter bread flesh)
    (asymmetry : ∀ x y, servesCommonUseBetter x y → ¬ servesCommonUseBetter y x) :
    depictsBetter flesh bread ∧ ¬ (∀ x y, depictsBetter x y → servesCommonUseBetter x y) := ⟨first,fun h => asymmetry _ _ other (h _ _ first)⟩

/-- III.74.1, arg. 2. The objection uses the absence of bread or wine in some places and the intended universal use of the rite. The disputed bridge is the requirement of a local crop. -/
theorem absence_of_local_production_rules_out_universal_celebration_if_each_place_must_produce_its_own_materials
    {L : Type}
    (region : L)
    (locallyProduced canCelebrate : L → Prop)
    (scarcity : ¬ locallyProduced region)
    (localRequirement : ∀ l, canCelebrate l → locallyProduced l) :
    ¬ (∀ l, canCelebrate l) := fun h => scarcity (localRequirement _ (h _))

/-- III.74.1, ad 2. The transportability argument of III.72.2 applies to the eucharistic matter. The reply adds that if either is lacking the complete rite cannot be made with the other alone. -/
theorem bread_and_wine_can_reach_a_community_even_where_the_two_crops_are_not_locally_produced
    {L : Type}
    (region : L)
    (localCrops deliverable : L → Prop)
    (carriage : ∀ l, deliverable l)
    (shortage : ¬ localCrops region) :
    (∀ l, deliverable l) ∧ ¬ (∀ l, deliverable l → localCrops l) := Aquinas.ThePromisedSpiritAndTheConsecrationOfChrism.transportability_can_satisfy_a_distribution_requirement_in_a_place_without_local_production region localCrops deliverable carriage shortage

/-- III.74.1, arg. 3. The objector argues from a sick recipient and the intent that the sacrament serve the sick as well as the healthy. The argument presupposes a uniform requirement regarding both kinds. -/
theorem a_problem_with_the_chalice_for_one_recipient_would_exclude_wine_only_if_every_recipient_must_receive_both_kinds
    {P : Type}
    (patient : P)
    (canReceiveCup admitted : P → Prop)
    (difficulty : ¬ canReceiveCup patient)
    (generalRule : ∀ p, admitted p → canReceiveCup p) :
    ¬ admitted patient := fun h => difficulty (generalRule _ h)

/-- III.74.1, ad 3. The reply expressly permits reception of the body where there is a reason against drinking from the chalice. The inference treats Aquinas’s distinction between the material of the rite and what every individual must receive. -/
theorem admission_to_receive_the_body_need_not_impose_receipt_of_the_chalice_on_every_individual
    {P : Type}
    (recipient : P)
    (mayReceiveBody mustReceiveCup : P → Prop)
    (admitted : mayReceiveBody recipient)
    (exceptionGiven : ¬ mustReceiveCup recipient) :
    ¬ (∀ p, mayReceiveBody p → mustReceiveCup p) := fun h => exceptionGiven (h _ admitted)

/-- III.74.1, s. c.. The first Pseudo-Isidorian Alexander letter names the permitted offering and excludes a cup of water alone. This is a rule about proper offering. The distinct question of validity after an omission comes in III.74.7. -/
theorem the_decretal_prescribes_bread_and_wine_mixed_with_water_and_excludes_an_offering_of_water_alone
    {C : Type}
    (waterOnly : C)
    (includesWine correctlyOffered : C → Prop)
    (onlyWater : ¬ includesWine waterOnly)
    (prescription : ∀ c, correctlyOffered c → includesWine c) :
    ¬ correctlyOffered waterOnly := fun h => onlyWater (prescription _ h)

/-- III.74.1, co.. The third of four reasons attributes different significations to the species in language parallel to Lombard IV.11 c.4. Ambrosiaster’s commentary on 1 Corinthians 11:26 expressly treats the chalice as benefiting body and soul. The distinction is between signification and the benefit of receiving the whole Christ. -/
theorem the_assignment_of_bread_to_body_and_wine_to_soul_can_coexist_with_both_kinds_benefiting_the_whole_person
    {K P : Type}
    (bread wine : K)
    (body soul : P)
    (signifies protects : K → P → Prop)
    (receivesWhole : K → Prop)
    (breadSign : signifies bread body)
    (wineSign : signifies wine soul)
    (first : receivesWhole bread)
    (second : receivesWhole wine)
    (whole : ∀ k, receivesWhole k → protects k body ∧ protects k soul) :
    (signifies bread body ∧ signifies wine soul) ∧ (protects bread body ∧ protects bread soul) ∧ (protects wine body ∧ protects wine soul) := Lombard.both_kinds_can_protect_body_and_soul_although_their_visible_significance_is_distinguished bread wine body soul signifies protects receivesWhole breadSign wineSign first second whole

/-- III.74.2, arg. 1. The objector uses Aristotle on natural size and growth and the orderliness of grace. It assumes every orderly effect of grace carries a numerical limit of the same kind. -/
theorem an_upper_limit_for_natural_growth_transfers_to_sacramental_quantity_only_if_the_two_have_the_same_kind_of_measuring_end
    {E : Type}
    (rite : E)
    (ordered fixedLimit : E → Prop)
    (grace : ordered rite)
    (analogy : ∀ e, ordered e → fixedLimit e) :
    fixedLimit rite := analogy _ grace

/-- III.74.2, ad 1. The natural item has a determinate form, whereas potential use by the faithful lacks a fixed headcount. The model makes the inferential condition explicit: any proposed maximum that can be exceeded by an eligible occasion fails to bound all occasions. -/
theorem the_indefinite_number_of_potential_recipients_removes_the_premise_for_a_universal_upper_quantity_bound
    {C : Type}
    (quantity : C → Nat)
    (unbounded : ∀ n, ∃ c, n < quantity c) :
    ¬ (∃ n, ∀ c, quantity c ≤ n) := by
  rintro ⟨n,limit⟩
  obtain ⟨c,greater⟩ := unbounded n
  exact (Nat.not_lt_of_ge (limit c)) greater

/-- III.74.2, arg. 2. The objection appeals to Pauline power for building up in 2 Corinthians 10:8. To infer inability to consecrate, it equates misuse of a power with absence of its proper effect. -/
theorem the_objection_from_mockery_takes_the_wrongfulness_of_a_ministers_further_intention_to_invalidate_his_act
    {A : Type}
    (act : A)
    (wrongEnd legitimateEnd valid : A → Prop)
    (wrong : wrongEnd act)
    (contraries : ∀ a, wrongEnd a → ¬ legitimateEnd a)
    (restriction : ∀ a, valid a → legitimateEnd a) :
    ¬ valid act := fun h => contraries _ wrong (restriction _ h)

/-- III.74.2, ad 2. The sacramental intention in III.64.10 supplies Aquinas’s distinction. The judgment that an ulterior end is wrongful and the judgment of the act’s efficacy can both hold. -/
theorem the_proper_act_of_consecration_and_its_ministers_ulterior_purpose_receive_different_judgments
    {P : Type}
    (minister : P)
    (intendsRite wrongful valid culpable : P → Prop)
    (proximate : intendsRite minister)
    (ultimate : wrongful minister)
    (rite : ∀ p, intendsRite p → valid p)
    (moral : ∀ p, wrongful p → culpable p) :
    valid minister ∧ culpable minister := Aquinas.IntentionFaithAndTheMoralObjectOfMinistry.a_rite_truly_intended_by_the_minister_can_be_valid_even_when_the_ministers_further_end_is_culpable minister intendsRite wrongful valid culpable proximate ultimate rite moral

/-- III.74.2, arg. 3. The objection gives the example of someone baptized at sea. The inference about excluded water is valid for baptism on its stated premise. Transfer to eucharistic consecration requires a further identification of acts. -/
theorem only_the_part_of_the_sea_used_for_washing_falls_within_the_scope_of_that_baptismal_act
    {M : Type}
    (remoteWater : M)
    (washedWith sanctifiedInWashing : M → Prop)
    (unused : ¬ washedWith remoteWater)
    (application : ∀ m, sanctifiedInWashing m → washedWith m) :
    ¬ sanctifiedInWashing remoteWater := fun h => unused (application _ h)

/-- III.74.2, ad 3. Aquinas refers back to III.73.1. The Eucharist is complete upon consecration. Baptism is complete upon actual washing. Material still awaiting distribution therefore need not fall outside a completed eucharistic act. -/
theorem unapplied_eucharistic_matter_can_fall_under_a_consecration_although_unused_water_is_outside_the_baptismal_washing
    {M : Type}
    (reserve : M)
    (consecrated used completed : M → Prop)
    (blessing : consecrated reserve)
    (laterUse : ¬ used reserve)
    (completeness : ∀ m, consecrated m → completed m) :
    (completed reserve ∧ ¬ used reserve) ∧ ¬ (∀ m, completed m → used m) := ⟨⟨completeness _ blessing,laterUse⟩,fun h => laterUse (h _ (completeness _ blessing))⟩

/-- III.74.2, s. c.. That no quantity is excluded for smallness does not alone exclude a limit for largeness. The inference from opposite quantities requires the premise that the alleged upper restriction would have a corresponding lower one. -/
theorem the_argument_from_small_quantities_to_large_ones_requires_a_symmetry_principle
    {Q : Type}
    (excessive tooSmall inadmissible : Q → Prop)
    (smallCases : ∀ q, tooSmall q → ¬ inadmissible q)
    (symmetry : ∀ q, excessive q → inadmissible q → ∃ s, tooSmall s ∧ inadmissible s) :
    ∀ q, excessive q → ¬ inadmissible q := by
  intro q large barred
  obtain ⟨s,tiny,rejected⟩ := symmetry q large barred
  exact smallCases _ tiny rejected

end Aquinas.TheEndsOfTheEucharisticMatterAndTheQuestionOfQuantity
