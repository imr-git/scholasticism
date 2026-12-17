import Scholasticism.Aquinas.OneDivineOperationMissionAndTheMeaningOfFrom

namespace Aquinas.NaturalFiliationAdoptionAndThePreparationOfMatter

/-- III.32.3, arg. 1. The objection treats maternal and paternal naming as following from the two causal roles alone. Given that every active cause is the father, the conclusion follows. The following reply examines the additional condition of likeness in generation. -/
theorem parallel_language_for_maternal_matter_and_formative_agency_does_not_supply_the_missing_condition_for_paternity
    {P : Type}
    (active father : P → Prop)
    (spirit : P)
    (work : active spirit)
    (analogy : ∀ p, active p → father p) :
    father spirit := analogy _ work

/-- III.32.3, ad 1. Mary supplies the material in a birth according to the same human species. The Spirit forms the body without generating it in likeness of species. Proper parental naming on Aquinas’s terms thus need not attach to all the active causes of a human birth. -/
theorem the_role_of_an_active_principle_does_not_yield_the_parental_relation_without_generation_in_likeness
    {P : Type}
    (forms likeness properParent : P → Prop)
    (spirit mary : P)
    (operation : forms spirit)
    (difference : ¬ likeness spirit)
    (rule : ∀ p, properParent p → likeness p)
    (mother : properParent mary) :
    (properParent mary ∧ forms spirit) ∧ ¬ properParent spirit := ⟨⟨mother,operation⟩,fun paternal => difference (rule _ paternal)⟩

/-- III.32.3, arg. 2. The objection compares the Spirit’s formation of the saints’ minds with the formation of Christ’s body. A conclusion about sonship requires transfer of the grace-based relation from the first to the second. -/
theorem transferring_adoptive_filiation_from_sanctified_believers_to_christ_requires_the_same_kind_of_formation_and_sonship
    {P : Type}
    (formed adopted : P → Prop)
    (saint christ : P)
    (exampleOfGrace : formed saint ∧ adopted saint)
    (formation : formed christ)
    (transfer : ∀ a b, formed a → adopted a → formed b → adopted b) :
    adopted christ := transfer _ _ exampleOfGrace.1 exampleOfGrace.2 formation

/-- III.32.3, ad 2. Aquinas describes the saints’ adopted sonship through a likeness of grace shared from the Trinity. In Christ he treats the same personal subject as already Son in the proper sense. Extending a lesser designation to every recipient of a divine effect therefore requires an additional ground. -/
theorem a_title_by_grace_applied_to_the_saints_does_not_replace_the_natural_filiation_already_ascribed_to_christ
    {P : Type}
    (formedBySpirit naturalSon describedAsAdopted : P → Prop)
    (believer christ : P)
    (believerCase : formedBySpirit believer ∧ describedAsAdopted believer)
    (christCase : formedBySpirit christ ∧ naturalSon christ)
    (proper : ∀ p, naturalSon p → ¬ describedAsAdopted p) :
    (describedAsAdopted believer ∧ naturalSon christ) ∧ ¬ (∀ p, formedBySpirit p → describedAsAdopted p) := ⟨⟨believerCase.2,christCase.2⟩,fun all => proper _ christCase.2 (all _ christCase.1)⟩

/-- III.32.3, arg. 3. Deuteronomy 32 gives the people a paternal designation grounded in creation. The objector generalizes that designation to every sufficiently similar relation of being made. The reply points back to the distinction between proper and participated filiation. -/
theorem calling_god_father_as_creator_does_not_yield_the_same_title_for_christ_without_a_uniform_rule_for_all_created_effects
    {P : Type}
    (makesFor fatherOf : P → P → Prop)
    (spirit child people : P)
    (peopleCase : makesFor spirit people ∧ fatherOf spirit people)
    (formation : makesFor spirit child)
    (rule : ∀ a x y, makesFor a x → fatherOf a x → makesFor a y → fatherOf a y) :
    fatherOf spirit child := rule _ _ _ peopleCase.1 peopleCase.2 formation

/-- III.32.3, s. c.. Aquinas cites Augustine on Christ born of the Spirit without being his son, and of Mary as her son. These two uses of born of yield a positive case of maternal filiation and a direct counterexample to an unrestricted inference from birth of to son of. -/
theorem born_of_the_spirit_and_born_of_mary_do_not_here_imply_the_same_parental_relation
    {P : Type}
    (source actualParent : P → Prop)
    (mary spirit : P)
    (mother : source mary ∧ actualParent mary)
    (other : source spirit ∧ ¬ actualParent spirit) :
    (source mary ∧ actualParent mary) ∧ ¬ (∀ p, source p → actualParent p) := ⟨mother,fun all => other.2 (all _ other.1)⟩

/-- III.32.3, co.. Lombard III.4 c.2 also reads Augustine on being born from water without being a child of water and on an adopted child without birth from the adopter. The two failures of implication frame Aquinas’s further criterion of generation in likeness for proper filiation. The example of hair in the Summa supplies another failure in the first direction. -/
theorem augustines_cases_of_baptism_and_adoption_separate_born_of_from_called_a_child_before_the_account_of_proper_filiation
    {P : Type}
    (baptized water adopted adopter hair human : P)
    (bornFrom childOf : P → P → Prop)
    (baptism : bornFrom baptized water)
    (waterCase : ¬ childOf baptized water)
    (adoption : childOf adopted adopter)
    (adoptiveCase : ¬ bornFrom adopted adopter)
    (hairCase : bornFrom hair human ∧ ¬ childOf hair human) :
    (¬ (∀ x y, bornFrom x y → childOf x y) ∧ ¬ (∀ x y, childOf x y → bornFrom x y)) ∧ (bornFrom hair human ∧ ¬ childOf hair human) := ⟨Lombard.birth_from_and_being_called_a_child_fail_to_imply_each_other baptized water adopted adopter bornFrom childOf baptism waterCase adoption adoptiveCase,hairCase⟩

/-- III.32.4, arg. 1. The objection distinguishes a natural receptive capacity from Damascene’s additional gift. Inferring a specifically active role presupposes that no other kind of additional capacity is possible. -/
theorem the_damascene_formula_implies_an_added_active_power_only_if_every_additional_generative_gift_has_that_kind
    {G : Type}
    (furtherGift active : G → Prop)
    (gift : G)
    (damascene : furtherGift gift)
    (dichotomy : ∀ g, furtherGift g → active g) :
    active gift := dichotomy _ damascene

/-- III.32.4, ad 1. Aquinas divides Damascene’s words among three privileges: preservation, reception of the Word, and generation while remaining virgin. His construal of the third concerns the new circumstance under which reception is possible. The formal model distinguishes that gift from serving as immediate agent of formation. -/
theorem a_new_ability_to_conceive_while_remaining_virgin_need_not_include_immediate_formative_agency
    {P : Type}
    (preserves receivesWord virginallyGenerates immediateAgent : P → Prop)
    (mary : P)
    (first : preserves mary)
    (second : receivesWord mary)
    (third : virginallyGenerates mary ∧ ¬ immediateAgent mary) :
    (preserves mary ∧ receivesWord mary ∧ virginallyGenerates mary) ∧ ¬ (∀ p, virginallyGenerates p → immediateAgent p) := ⟨⟨first,second,third.1⟩,fun all => third.2 (all _ third.1)⟩

/-- III.32.4, arg. 2. The objection invokes the Commentator’s generalization about vegetative powers. The specific conclusion follows only if active means immediately giving form in every member of this class. -/
theorem classifying_a_capacity_under_the_vegetative_soul_yields_immediate_formative_agency_only_when_all_such_capacities_are_so_classified
    {P : Type}
    (vegetative immediatelyForms : P → Prop)
    (capacity : P)
    (member : vegetative capacity)
    (interpretation : ∀ p, vegetative p → immediatelyForms p) :
    immediatelyForms capacity := interpretation _ member

/-- III.32.4, ad 2. Aquinas compares the preparatory art with the art that gives the material its final form. The earlier result on preparation shows the logical distinction within his historical model. A subject can furnish material by a prior act while a different agent is assigned immediate formation. -/
theorem an_activity_that_prepares_the_material_can_be_real_work_without_giving_the_final_form
    {P : Type}
    (mary : P)
    (prepares forms furnishes : P → Prop)
    (work : prepares mary)
    (supplies : ∀ p, prepares p → furnishes p)
    (immediate : ¬ forms mary) :
    (prepares mary ∧ furnishes mary) ∧ ¬ (∀ p, prepares p → forms p) := by
  have prior := Aquinas.Tertia.a_prior_act_of_preparation_is_distinct_from_immediate_efficient_formation P mary prepares forms furnishes work supplies immediate
  exact ⟨⟨work,prior.1⟩,fun all => prior.2 (all _ work)⟩

/-- III.32.4, arg. 3. The objector infers an inner active source from the natural matter involved and from the definition of nature as an intrinsic principle of movement. The conclusion requires ruling out a receptive principle as an alternative. -/
theorem a_natural_change_implies_an_inner_active_principle_only_if_every_intrinsic_principle_is_an_agent
    {M : Type}
    (intrinsic active : M → Prop)
    (matter : M)
    (nature : intrinsic matter)
    (interpretation : ∀ m, intrinsic m → active m) :
    active matter := interpretation _ nature

/-- III.32.4, ad 3. Aquinas appeals to the distinction of actual and potential in his discussion of natural change. If a subject can receive a form by an inward capacity while its actual formation comes from another agent, inner capacity does not entail self-formation. -/
theorem an_intrinsic_receptive_principle_suffices_to_block_the_inference_to_an_intrinsic_active_cause
    {M : Type}
    (receptive intrinsic selfForms : M → Prop)
    (matter : M)
    (potential : receptive matter)
    (basis : ∀ m, receptive m → intrinsic m)
    (action : ¬ selfForms matter) :
    intrinsic matter ∧ ¬ (∀ m, intrinsic m → selfForms m) := by
  have inward := basis _ potential
  exact ⟨inward,fun all => action (all _ inward)⟩

/-- III.32.4, s. c.. The contrary cites Augustine’s Literal Meaning of Genesis X. Its conditional argument identifies an immediate human agent with a human seminal principle and takes such an immediate principle to be absent. Both descriptions concern Aquinas’s explanation of this conception. -/
theorem distinguishing_the_maternal_material_from_the_formative_principle_locates_the_scope_of_the_augustinian_citation
    {P : Type}
    (humanActive humanSeminal furnished : P → Prop)
    (mary : P)
    (material : furnished mary)
    (augustine : ¬ humanSeminal mary)
    (interpretation : ∀ p, humanActive p → humanSeminal p) :
    furnished mary ∧ ¬ humanActive mary := ⟨material,fun active => augustine (interpretation _ active)⟩

end Aquinas.NaturalFiliationAdoptionAndThePreparationOfMatter
