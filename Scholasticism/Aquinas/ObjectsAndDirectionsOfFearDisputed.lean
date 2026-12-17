import Scholasticism.Aquinas.HopeAndTheStateOfItsBearerDisputed
import Scholasticism.Aquinas.HopeAndFear

namespace Aquinas.ObjectsAndDirectionsOfFearDisputed

/-- The orientation considered in question 19 is specified by what draws the
agent toward or away from God. Natural fear can precede this orientation. -/
inductive GodwardMotive where
  | penalty
  | offense
  | both

inductive Orientation where
  | priorToChoice
  | away
  | toward (motive : GodwardMotive)

/-- II-II.19.1, arg. 1. The objection takes future evil as the object of fear and God as lacking every evil. -/
theorem the_future_evil_aspect_of_fear_excludes_identifying_its_evil_with_god
    {O : Type}
    (fearedAsEvil evil : O → Prop)
    (god : O)
    (formalObject : ∀ x, fearedAsEvil x → evil x)
    (goodness : ¬ evil god) :
    ¬ fearedAsEvil god := fun h => goodness (formalObject god h)

/-- II-II.19.1, arg. 2. The objector takes the hope placed in God to exclude fear directed to the same object. -/
theorem the_incompatibility_of_hope_and_fear_applies_directly_only_under_a_common_description
    {O : Type}
    (hoped feared : O → Prop)
    (god : O)
    (hope : hoped god)
    (unqualifiedOpposition : ∀ x, hoped x → ¬ feared x) :
    ¬ feared god := unqualifiedOpposition god hope

/-- II-II.19.1, arg. 3. Hosea 13 attributes ruin to Israel and help to God. The objection combines this attribution with the account of fearing the source of an evil. -/
theorem the_objection_from_hosea_requires_identifying_every_feared_evil_with_the_ruin_attributed_to_the_agent
    {P : Type}
    (sourceOfRuin toBeFeared : P → Prop)
    (god : P)
    (hoseaReading : ¬ sourceOfRuin god)
    (extension : ∀ p, toBeFeared p → sourceOfRuin p) :
    ¬ toBeFeared god := fun h => hoseaReading (extension god h)

/-- II-II.19.1, s. c.. Jeremiah 10 addresses the king of nations and Malachi 1 the lord. Aquinas reads their rhetorical questions as calling for fear of God. -/
theorem the_prophets_address_the_same_divine_addressee_under_kingship_and_lordship
    {P : Type}
    (calledKing calledLord fittingFear : P → Prop)
    (god : P)
    (jeremiah : calledKing god)
    (malachi : calledLord god)
    (propheticReading : ∀ p, calledKing p → calledLord p → fittingFear p) :
    fittingFear god := propheticReading god jeremiah malachi

/-- II-II.19.1, ad 1. Aquinas limits the first objection to the evil itself. Fear of separation has a valued good as its necessary correlate. -/
theorem a_good_one_fears_to_lose_can_be_distinct_from_the_evil_of_losing_it
    {G E : Type}
    (valued : G → Prop)
    (loses : E → G → Prop)
    (fearedAsLoss : E → Prop)
    (separation : E)
    (divineGood : G)
    (good : valued divineGood)
    (relation : loses separation divineGood)
    (fearfulLoss : ∀ e g, loses e g → valued g → fearedAsLoss e) :
    fearedAsLoss separation := Aquinas.HopeAndFear.fearing_separation_can_presuppose_loving_the_good valued loses fearedAsLoss separation divineGood good relation fearfulLoss

/-- II-II.19.1, ad 2. The reply considers the punishment due in justice and the liberation hoped for through mercy. -/
theorem justice_and_mercy_yield_different_respects_in_which_the_same_god_is_feared_and_hoped_in
    {O R : Type}
    (fearUnder hopeUnder : O → R → Prop)
    (god : O)
    (justice mercy : R)
    (judgment : fearUnder god justice)
    (deliverance : hopeUnder god mercy)
    (differentRespects : justice ≠ mercy) :
    ∃ x r s, fearUnder x r ∧ hopeUnder x s ∧ r ≠ s := ⟨god, justice, mercy, judgment, deliverance, differentRespects⟩

/-- II-II.19.1, ad 3. Aquinas distinguishes the fault of the person who withdraws from God from the justice of the corresponding penalty. -/
theorem inflicting_a_just_penalty_does_not_make_the_judge_author_of_the_fault
    {E : Type}
    (justPenalty fault divineAuthorship : E → Prop)
    (penalty offense : E)
    (justice : justPenalty penalty)
    (wrong : fault offense)
    (punitiveOrder : ∀ x, justPenalty x → divineAuthorship x)
    (culpableOrder : ∀ x, fault x → ¬ divineAuthorship x) :
    penalty ≠ offense := fun h => culpableOrder offense wrong (h ▸ punitiveOrder penalty justice)

/-- II-II.19.2, arg. 1. John Damascene names kinds of the passion of fear that the objector does not find among Lombard’s four descriptions. -/
theorem a_division_by_passions_would_challenge_the_fourfold_list_if_every_division_had_to_list_the_same_items
    {K : Type}
    (namedByDamascene listedInFour : K → Prop)
    (shame : K)
    (passionClassification : namedByDamascene shame)
    (missing : ¬ listedInFour shame) :
    ¬ (∀ k, namedByDamascene k → listedInFour k) := fun h => missing (h shame passionClassification)

/-- II-II.19.2, arg. 2. The objection compares the trembling reported of the demons in James 2 with the fear reported of Christ in Mark 14 and appeals to the condition common to both. -/
theorem a_natural_fear_neutral_in_itself_would_escape_a_division_restricted_to_moral_good_and_evil
    {A : Type}
    (morallyGood morallyBad coveredByMoralDivision : A → Prop)
    (naturalFear : A)
    (naturalAsSuch : ¬ morallyGood naturalFear ∧ ¬ morallyBad naturalFear)
    (division : ∀ a, coveredByMoralDivision a → morallyGood a ∨ morallyBad a) :
    ¬ coveredByMoralDivision naturalFear := fun h => (division naturalFear h).elim naturalAsSuch.1 naturalAsSuch.2

/-- II-II.19.2, arg. 3. The objection compares servant and master, child and parent, and spouse and spouse. It assumes that different interpersonal patterns give different kinds of fear. -/
theorem distinguishing_every_kind_of_fear_by_its_familial_image_would_add_a_spousal_kind
    {R K : Type}
    (fearKind : R → K)
    (filial spousal : R)
    (relationsDiffer : filial ≠ spousal)
    (imageDeterminesKind : ∀ x y, fearKind x = fearKind y → x = y) :
    fearKind filial ≠ fearKind spousal := fun h => relationsDiffer (imageDeterminesKind filial spousal h)

/-- II-II.19.2, arg. 4. The objection appeals to an object shared by worldly, servile and initial fear and ignores their different directions and priorities. -/
theorem one_coarse_object_test_would_identify_the_kinds_that_all_fear_a_penalty
    {F K : Type}
    (fearsPenalty : F → Prop)
    (kind : F → K)
    (servile initial : F)
    (penalty : fearsPenalty servile ∧ fearsPenalty initial)
    (coarseTest : ∀ x y, fearsPenalty x → fearsPenalty y → kind x = kind y) :
    kind servile = kind initial := coarseTest servile initial penalty.1 penalty.2

/-- II-II.19.2, arg. 5. The objection distinguishes bodily injury from loss of possessions by analogy with different material objects of desire. -/
theorem different_temporal_losses_would_split_human_and_worldly_fear_if_only_the_material_loss_counted
    {F G : Type}
    (lossFeared : F → G)
    (humanFear worldlyFear : F)
    (bodilyHarm lossOfGoods : G)
    (firstLoss : lossFeared humanFear = bodilyHarm)
    (secondLoss : lossFeared worldlyFear = lossOfGoods)
    (materialDifference : bodilyHarm ≠ lossOfGoods) :
    humanFear ≠ worldlyFear := fun h => materialDifference (firstLoss.symm.trans ((congrArg lossFeared h).trans secondLoss))

/-- II-II.19.2, s. c.. Lombard supplies the cited division. On the respondeo’s analysis by direction and motive, every specified moral orientation falls into one of its four cases. -/
theorem lombards_fourfold_division_exhausts_specified_orientations_of_fear
    (f : Orientation) (specified : f ≠ .priorToChoice) :
    f = .away ∨ f = .toward .penalty ∨ f = .toward .offense ∨ f = .toward .both := by
  cases f with
  | priorToChoice => exact False.elim (specified rfl)
  | away => exact Or.inl rfl
  | toward motive =>
    cases motive with
    | penalty => exact Or.inr (Or.inl rfl)
    | offense => exact Or.inr (Or.inr (Or.inl rfl))
    | both => exact Or.inr (Or.inr (Or.inr rfl))

/-- II-II.19.2, ad 1. Damascene divides a passion. The classification in question instead records how fear draws someone toward or away from God. -/
theorem the_same_kind_of_passion_can_be_specified_by_different_relations_to_god
    {A K R : Type}
    (passionKind : A → K)
    (direction : A → R)
    (first second : A)
    (commonPassion : passionKind first = passionKind second)
    (moralDifference : direction first ≠ direction second) :
    ¬ (∀ x y, passionKind x = passionKind y → direction x = direction y) := fun h => moralDifference (h first second commonPassion)

/-- II-II.19.2, ad 2. The moral division presupposes an orientation by choice. Aquinas places the natural passion considered in itself before that distinction. -/
theorem natural_fear_considered_before_moral_choice_precedes_the_fourfold_division
    (motive : GodwardMotive) :
    Orientation.priorToChoice ≠ .away ∧ Orientation.priorToChoice ≠ .toward motive := by
  constructor <;> intro h <;> cases h

/-- II-II.19.2, ad 3. Romans 8 and Second Corinthians 11 supply different images. In the reply both describe relation to God through charity. -/
theorem filial_and_spousal_images_can_share_the_same_formal_principle_of_loving_union
    {R M : Type}
    (motive : R → M)
    (filial spousal : R)
    (charity : M)
    (adoption : motive filial = charity)
    (union : motive spousal = charity) :
    motive filial = motive spousal := adoption.trans union.symm

/-- II-II.19.2, ad 4. A threatened penalty can draw away from God, or draw toward God as sole motive, or alongside fear of fault. The three resulting profiles are distinct. -/
theorem worldly_servile_and_initial_fear_can_all_regard_penalty_without_one_orientation :
    Orientation.away ≠ .toward .penalty ∧ Orientation.away ≠ .toward .both ∧
    Orientation.toward .penalty ≠ .toward .both := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

/-- II-II.19.2, ad 5. Aquinas groups together withdrawal for fear of bodily harm and withdrawal for fear of losing possessions under the common direction of the act. -/
theorem different_temporal_losses_can_have_the_same_moral_orientation
    {F G D : Type}
    (materialLoss : F → G)
    (direction : F → D)
    (first second : F)
    (withdrawal : D)
    (materialDifference : materialLoss first ≠ materialLoss second)
    (bodily : direction first = withdrawal)
    (possession : direction second = withdrawal) :
    ∃ x y, materialLoss x ≠ materialLoss y ∧ direction x = direction y := ⟨first, second, materialDifference, bodily.trans possession.symm⟩

/-- II-II.19.3, arg. 1. Luke 18 supplies the case of the judge who reverenced neither God nor persons. The inference to worldly fear requires putting proper regard for another person under that name. -/
theorem the_unjust_judge_in_luke_makes_failure_of_human_regard_an_object_of_reproach
    {P : Type}
    (lacksRegard censuredForDisregard : P → Prop)
    (judge : P)
    (luke : lacksRegard judge)
    (interpretation : censuredForDisregard judge) :
    ∃ p, lacksRegard p ∧ censuredForDisregard p := ⟨judge, luke, interpretation⟩

/-- II-II.19.3, arg. 2. The objector uses Paul’s account of civic authority in Romans 13 to challenge the unqualified condemnation of fearing a secular penalty. -/
theorem the_example_of_civic_authority_supplies_an_instance_in_which_fear_can_encourage_good_action
    {P : Type}
    (fearsCivilPenalty refrainsFromWrong : P → Prop)
    (citizen : P)
    (apprehension : fearsCivilPenalty citizen)
    (deterrence : ∀ p, fearsCivilPenalty p → refrainsFromWrong p) :
    ∃ p, fearsCivilPenalty p ∧ refrainsFromWrong p := ⟨citizen, apprehension, deterrence citizen apprehension⟩

/-- II-II.19.3, arg. 3. The objection considers the natural desire to preserve the body and the goods sustaining present life. -/
theorem natural_concern_for_bodily_harm_refutes_counting_every_concern_for_temporal_goods_as_already_wrong
    {A : Type}
    (fearsTemporalLoss naturalAsSuch wrongAsSuch : A → Prop)
    (response : A)
    (reaction : fearsTemporalLoss response ∧ naturalAsSuch response)
    (naturalGood : ∀ a, naturalAsSuch a → ¬ wrongAsSuch a) :
    ¬ (∀ a, fearsTemporalLoss a → wrongAsSuch a) := fun h => naturalGood response reaction.2 (h response reaction.1)

/-- II-II.19.3, s. c.. Matthew 10 forbids fearing those who can kill the body. The sed contra applies this to worldly fear in the sense under discussion. -/
theorem the_judgment_on_worldly_fear_uses_the_interpretation_of_the_prohibition_in_matthew
    {A : Type}
    (namedByProhibition morallyWrong : A → Prop)
    (worldly : A)
    (matthewReading : namedByProhibition worldly)
    (norm : ∀ a, namedByProhibition a → morallyWrong a) :
    morallyWrong worldly := norm worldly matthewReading

/-- II-II.19.3, ad 1. The reply distinguishes the regard for another person praised by implication in Luke from deference to a ruler precisely in opposition to God. -/
theorem respect_for_a_person_under_the_image_of_god_differs_from_deference_to_opposition_against_god
    {A R : Type}
    (reasonFor : A → R)
    (regard deference : A)
    (divineImage opposition : R)
    (first : reasonFor regard = divineImage)
    (second : reasonFor deference = opposition)
    (distinctRespects : divineImage ≠ opposition) :
    regard ≠ deference := fun h => distinctRespects (first.symm.trans ((congrArg reasonFor h).trans second))

/-- II-II.19.3, ad 2. Aquinas reads the figure of the minister in Romans 13 as acting to restrain wrongdoing and classifies this effect with servile or initial fear. -/
theorem a_secular_penalty_can_prompt_avoidance_of_fault_without_becoming_an_occasion_of_withdrawal
    {A : Type}
    (fearsCivicPenalty turnsFromWrong withdrawsFromJustice : A → Prop)
    (response : A)
    (fear : fearsCivicPenalty response)
    (restraint : turnsFromWrong response)
    (direction : ∀ a, turnsFromWrong a → ¬ withdrawsFromJustice a) :
    ¬ (∀ a, fearsCivicPenalty a → withdrawsFromJustice a) := fun h => direction response restraint (h response fear)

/-- II-II.19.3, ad 3. The reply grants the natural avoidance of harm while rejecting the further choice that makes bodily security the overriding end. -/
theorem the_natural_desire_to_avoid_bodily_loss_can_be_distinguished_from_a_choice_to_abandon_justice
    {A : Type}
    (avoidsBodilyHarm adheresToJustice : A → Prop)
    (response : A)
    (naturalConcern : avoidsBodilyHarm response)
    (justice : adheresToJustice response) :
    ¬ (∀ a, avoidsBodilyHarm a → ¬ adheresToJustice a) := fun h => h response naturalConcern justice

/-- II-II.19.4, arg. 1. The objection reads the gloss on Romans 8 as treating every act of servile fear as done badly even when its material deed is good. -/
theorem a_bad_use_would_disqualify_all_such_fear_only_if_the_features_of_that_use_were_essential
    {A : Type}
    (fearsPenalty badlyMotivated goodUse : A → Prop)
    (generalReading : ∀ a, fearsPenalty a → badlyMotivated a)
    (incompatible : ∀ a, badlyMotivated a → ¬ goodUse a) :
    ∀ a, fearsPenalty a → ¬ goodUse a := fun a h => incompatible a (generalReading a h)

/-- II-II.19.4, arg. 2. Gregory’s description in his commentary on Job concerns fear for present punishment accompanied by disregard for the loss of God’s presence. -/
theorem gregorys_example_conjoins_fear_of_penalty_with_failure_to_love_the_divine_good
    {A : Type}
    (fearsPenalty lovesDivineGood arisesFromPride : A → Prop)
    (act : A)
    (description : fearsPenalty act ∧ ¬ lovesDivineGood act)
    (gregory : ∀ a, fearsPenalty a → ¬ lovesDivineGood a → arisesFromPride a) :
    ∃ a, fearsPenalty a ∧ arisesFromPride a := ⟨act, description.1, gregory act description.1 description.2⟩

/-- II-II.19.4, arg. 3. The objector takes servile fear to oppose chaste fear in the same way that mercenary love opposes charity. -/
theorem transferring_the_judgment_about_mercenary_love_requires_an_analogy_of_formal_opposition
    {K : Type}
    (opposedAsSuch disordered : K → Prop)
    (servile mercenary : K)
    (mercenaryLove : opposedAsSuch mercenary)
    (analogy : opposedAsSuch mercenary → opposedAsSuch servile)
    (moralJudgment : ∀ k, opposedAsSuch k → disordered k) :
    disordered servile := moralJudgment servile (analogy mercenaryLove)

/-- II-II.19.4, s. c.. The gloss on Romans 8 attributes both kinds of fear to one Spirit. The inference uses the theological premise that intrinsic evil is no effect of the Holy Spirit. -/
theorem the_glosses_common_attribution_to_the_spirit_rules_out_an_intrinsic_evil_of_the_attributed_fear
    {F : Type}
    (fromSpirit intrinsicallyEvil : F → Prop)
    (servile chaste : F)
    (gloss : fromSpirit servile ∧ fromSpirit chaste)
    (goodness : ∀ f, fromSpirit f → ¬ intrinsicallyEvil f) :
    ¬ intrinsicallyEvil servile ∧ ¬ intrinsicallyEvil chaste := ⟨goodness servile gloss.1, goodness chaste gloss.2⟩

/-- II-II.19.4, ad 1. Aquinas takes Augustine’s judgment to concern the agent who fears punishment alone and does not love justice. -/
theorem acting_only_to_avoid_a_penalty_is_a_restriction_on_the_agent_described_by_the_gloss
    {A : Type}
    (fearsPenalty lovesJustice actedFromFearAlone : A → Prop)
    (act : A)
    (avoidance : fearsPenalty act)
    (love : lovesJustice act)
    (alone : ∀ a, actedFromFearAlone a → ¬ lovesJustice a) :
    ¬ (∀ a, fearsPenalty a → actedFromFearAlone a) := fun h => alone act (h act avoidance) love

/-- II-II.19.4, ad 2. The reply ascribes to pride the refusal of loving subjection to justice. A person can fear penalty while willingly adhering to justice. -/
theorem pride_explains_the_refusal_of_justice_without_becoming_the_necessary_origin_of_fearing_penalty
    {P : Type}
    (fearsPenalty acceptsJusticeByLove refusesJustice : P → Prop)
    (person : P)
    (avoidance : fearsPenalty person)
    (acceptance : acceptsJusticeByLove person)
    (opposed : ∀ p, acceptsJusticeByLove p → ¬ refusesJustice p) :
    ¬ (∀ p, fearsPenalty p → refusesJustice p) := fun h => opposed person acceptance (h person avoidance)

/-- II-II.19.4, ad 3. The reply returns to the respondeo’s distinction between fearing a penalty and making its avoidance primary. -/
theorem penalty_can_be_feared_without_its_being_the_chief_evil_as_mercenary_love_makes_a_temporal_good_its_end
    {P : Type}
    (fearsPenalty makesPenaltyChief : P → Prop)
    (person : P)
    (avoidance : fearsPenalty person)
    (priority : ¬ makesPenaltyChief person) :
    ¬ (∀ p, fearsPenalty p → makesPenaltyChief p) := Aquinas.HopeAndFear.one_can_avoid_a_penalty_without_treating_it_as_the_chief_evil fearsPenalty makesPenaltyChief person avoidance priority

end Aquinas.ObjectsAndDirectionsOfFearDisputed
