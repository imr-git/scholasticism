import Scholasticism.Aquinas.MoralRitualReasons
import Scholasticism.Aquinas.ScripturalSenses
import Scholasticism.Lombard.ImageSoulAndParadiseArguments
import Scholasticism.Aquinas.TheMultiplicityAndOfficesOfCeremonialPrecepts

namespace Aquinas.WhyAnInstitutedSignCanHaveHistoricalAndFiguralReasons

/-- I-II.102.1, arg. 1. The gloss on Ephesians 2:15 opposes old carnal ordinances to rational Gospel precepts. The objection assumes a rationally instituted practice could never cease. -/
theorem the_supersession_of_an_older_form_by_rational_gospel_decrees_refutes_its_having_a_reason_only_if_all_rational_forms_must_last
    {P : Type}
    (oldRite : P)
    (rational stillBinds : P → Prop)
    (replacement : ¬ stillBinds oldRite)
    (permanence : ∀ p, rational p → stillBinds p) :
    ¬ rational oldRite := fun h => replacement (permanence oldRite h)

/-- I-II.102.1, ad 1. Aquinas distinguishes the material practice from a signifying or preventive purpose for its institution. The Gospel precepts of faith and love have a rationale in the acts themselves. -/
theorem an_indifferent_combination_of_wool_and_linen_can_have_an_extrinsic_reason_when_its_prohibition_signifies_or_excludes_something_else
    {P : Type}
    (woven love : P)
    (intrinsicallyRational purposeful hasReason : P → Prop)
    (cloth : ¬ intrinsicallyRational woven ∧ purposeful woven)
    (charity : intrinsicallyRational love)
    (orderedEnd : ∀ p, purposeful p → hasReason p) :
    (hasReason woven ∧ ¬ intrinsicallyRational woven) ∧ love ≠ woven ∧ ¬ (∀ p, hasReason p → intrinsicallyRational p) := by
  have h := orderedEnd woven cloth.2
  exact ⟨⟨h,cloth.1⟩,fun e => cloth.1 (e ▸ charity),fun all => cloth.1 (all woven h)⟩

/-- I-II.102.1, arg. 2. The objection on the Leonine page names the tree of life. The reply and Augustine’s account of obedience name the tree of knowledge. The proof checks why the identity of the referent cannot be transferred from the wording of one passage to the other. -/
theorem the_tree_named_in_the_objection_and_the_tree_subject_to_the_original_prohibition_belong_to_different_roles_in_augustines_genesis_reading
    {T : Type}
    (life knowledge : T)
    (namedInObjection grantedForBodilyLife originalProhibition : T → Prop)
    (citation : namedInObjection life)
    (originalGift : grantedForBodilyLife life ∧ ¬ originalProhibition life)
    (genesis : originalProhibition knowledge) :
    (namedInObjection life ∧ grantedForBodilyLife life ∧ originalProhibition knowledge) ∧ life ≠ knowledge ∧ ¬ (∀ t, namedInObjection t → originalProhibition t) := ⟨⟨citation,originalGift.1,genesis⟩,fun e => originalGift.2 (e.symm ▸ genesis),fun all => originalGift.2 (all life citation)⟩

/-- I-II.102.1, ad 2. The passage shared with Lombard and Augustine distinguishes the ground of guilt in a prohibited act and the natural character of the fruit. Aquinas adds the particular ground of signification to explain the institution by its relation to another thing. -/
theorem lombards_distinction_of_three_grounds_of_harm_leaves_a_figural_reason_for_the_prohibition_of_the_tree_of_knowledge_without_treating_its_fruit_as_poison
    {T : Type}
    (herb money fruit : T)
    (harmsTaker harmsOwner prohibitedTaken guilty signifies furtherReason : T → Prop)
    (poison : harmsTaker herb)
    (property : ¬ harmsTaker money ∧ harmsOwner money)
    (innocuous : ¬ harmsTaker fruit ∧ ¬ harmsOwner fruit)
    (breach : prohibitedTaken fruit)
    (accountable : ∀ t, prohibitedTaken t → guilty t)
    (figure : signifies fruit)
    (orderRule : ∀ t, signifies t → furtherReason t) :
    (guilty fruit ∧ furtherReason fruit ∧ ¬ harmsTaker fruit) ∧ ¬ (∀ t, guilty t → harmsTaker t ∨ harmsOwner t) := by
  have distinctions := Lombard.the_poison_the_neighbors_money_and_the_forbidden_fruit_distinguish_three_grounds_of_harm herb money fruit harmsTaker harmsOwner prohibitedTaken guilty poison property innocuous breach accountable
  exact ⟨⟨distinctions.2.1,orderRule fruit figure,innocuous.1⟩,distinctions.2.2⟩

/-- I-II.102.1, arg. 3. The objection uses the source of moral acts in reason to assimilate every rational law to moral precepts in the strict classification. -/
theorem the_rational_character_of_a_human_act_collapses_ceremonial_into_moral_law_only_if_rational_has_one_relevant_sense
    {P : Type}
    (rite : P)
    (hasReason moralInBroadSense moralInClassification : P → Prop)
    (rationale : hasReason rite)
    (acts : ∀ p, hasReason p → moralInBroadSense p)
    (transfer : ∀ p, moralInBroadSense p → moralInClassification p) :
    moralInClassification rite := transfer rite (acts rite rationale)

/-- I-II.102.1, ad 3. The reply distinguishes wrongs recognizable through their own moral object from ceremonial matters whose reason is an ordered relation to another end. -/
theorem the_prohibition_of_theft_and_an_instituted_rite_can_both_be_rational_under_different_grounds
    {P : Type}
    (theft rite : P)
    (intrinsic relative reasonable : P → Prop)
    (moral : intrinsic theft)
    (ceremonial : relative rite ∧ ¬ intrinsic rite)
    (one : ∀ p, intrinsic p → reasonable p)
    (another : ∀ p, relative p → reasonable p) :
    (reasonable theft ∧ reasonable rite) ∧ ¬ (∀ p, reasonable p → intrinsic p) := ⟨⟨one theft moral,another rite ceremonial.1⟩,fun all => ceremonial.2 (all rite (another rite ceremonial.1))⟩

/-- I-II.102.1, s. c.. Psalm 18:9 assigns light to the divine command. The counterauthority adds that a command could not illumine understanding in this way unless it had a rational ground. -/
theorem the_brightness_of_the_divine_command_in_the_psalm_is_applied_to_a_ceremonial_rule_through_its_ascription_to_god
    {P : Type}
    (rite : P)
    (fromGod illumines rational : P → Prop)
    (source : fromGod rite)
    (psalm : ∀ p, fromGod p → illumines p)
    (intelligibility : ∀ p, illumines p → rational p) :
    illumines rite ∧ rational rite := ⟨psalm rite source,intelligibility rite (psalm rite source)⟩

/-- I-II.102.2, arg. 1. Genesis 17:11 and Exodus 13:9 name signs. The objection assumes that being a sign excludes having a historical or literal rationale. -/
theorem the_covenant_sign_and_the_memorial_of_passover_exclude_literal_reasons_only_if_every_sign_functions_exclusively_as_a_future_figure
    {R : Type}
    (circumcision passover : R)
    (sign hasLiteralReason : R → Prop)
    (genesis : sign circumcision)
    (exodus : sign passover)
    (opposition : ∀ r, sign r → ¬ hasLiteralReason r) :
    ¬ hasLiteralReason circumcision ∧ ¬ hasLiteralReason passover := ⟨opposition circumcision genesis,opposition passover exodus⟩

/-- I-II.102.2, ad 1. Aquinas uses the rule of literal sense for an intended metaphor by analogy for rites. The recollection of deliverance and the covenant of Abraham are expressly intended historical effects of the Mosaic signs. -/
theorem the_literal_meaning_of_an_intended_metaphor_explains_why_a_ritual_commemoration_of_the_exodus_can_be_a_sign_with_a_literal_reason
    {R T : Type}
    (passover circumcision : R)
    (liberation covenant unrelated : T)
    (intended : R → T)
    (literal : R → T → Prop)
    (memorial : intended passover = liberation)
    (rule : ∀ r t, literal r t ↔ intended r = t)
    (distinction : liberation ≠ unrelated)
    (genesis : intended circumcision = covenant) :
    (literal passover liberation ∧ ¬ literal passover unrelated) ∧ literal circumcision covenant := by
  have analogy := Aquinas.ScripturalSenses.the_arm_signifies_operative_power_in_the_literal_sense passover liberation unrelated intended literal memorial rule distinction
  exact ⟨analogy,(rule circumcision covenant).2 genesis⟩

/-- I-II.102.2, arg. 2. The objection moves from a figurative effect of every rite to the denial of a literal reason. It needs an exclusivity assumption about explanations. -/
theorem the_proportion_of_effect_to_cause_excludes_a_literal_reason_only_if_figurative_effects_have_exclusively_figurative_causes
    {R : Type}
    (rite : R)
    (figurativeEffect onlyFiguralCause literalCause : R → Prop)
    (effect : figurativeEffect rite)
    (proportionality : ∀ r, figurativeEffect r → onlyFiguralCause r)
    (exclusivity : ∀ r, onlyFiguralCause r → ¬ literalCause r) :
    ¬ literalCause rite := exclusivity rite (proportionality rite effect)

/-- I-II.102.2, ad 2. The reply observes that the objection would hold only if the whole purpose of ceremony were prefiguration. The rite’s direct service to worship gives a separate reason for that same observance. -/
theorem the_present_purpose_of_worship_supplies_the_second_reason_missing_from_the_argument_from_figurative_effects
    {R : Type}
    (rite : R)
    (serves signifies literal figurative : R → Prop)
    (purposes : serves rite ∧ signifies rite)
    (history : ∀ r, serves r → literal r)
    (typing : ∀ r, signifies r → figurative r) :
    (literal rite ∧ figurative rite) ∧ ¬ (∀ r, figurative r → ¬ literal r) := by
  have both := Aquinas.MoralRitualReasons.a_rite_can_admit_literal_and_figurative_reasons serves signifies literal figurative rite purposes history typing
  exact ⟨both,fun all => all rite both.2 both.1⟩

/-- I-II.102.2, arg. 3. The objection notes numerical circumstances of the prescribed offerings and infers lack of rationale for the rite. It needs every detail to be deducible from the same literal reason. -/
theorem the_apparent_indifference_of_a_numerical_detail_would_refute_a_literal_reason_for_the_whole_rite_only_if_the_wholes_reason_fixed_every_detail
    {R D : Type}
    (rite : R)
    (number : D)
    (belongsTo : D → R → Prop)
    (hasLiteralReason : R → Prop)
    (fixedByReason : D → Prop)
    (particular : belongsTo number rite)
    (openChoice : ¬ fixedByReason number)
    (inference : ∀ d r, belongsTo d r → hasLiteralReason r → fixedByReason d) :
    ¬ hasLiteralReason rite := fun h => openChoice (inference number rite particular h)

/-- I-II.102.2, ad 3. Aquinas transfers the distinction about general and particular conditions of a human law. A detail can have a figurative explanation even where the historical purpose explains the class but does not decide that exact detail. -/
theorem a_general_literal_reason_for_institution_can_leave_a_particular_number_to_determination_and_figural_explanation
    {R D : Type}
    (rite : R)
    (number : D)
    (belongsTo : D → R → Prop)
    (literalPurpose : R → Prop)
    (fixedByPurpose figural : D → Prop)
    (ordinance : literalPurpose rite)
    (detail : belongsTo number rite ∧ ¬ fixedByPurpose number)
    (interpretation : figural number) :
    (literalPurpose rite ∧ figural number) ∧ ¬ (∀ d r, belongsTo d r → literalPurpose r → fixedByPurpose d) := ⟨⟨ordinance,interpretation⟩,fun all => detail.2 (all number rite detail.1 ordinance)⟩

/-- I-II.102.2, s. c.. The counterauthority appeals to 1 Corinthians 10:11. Its comparison to ceremonies uses a history which was both experienced and read as a figure, showing that the predicates need not exclude each other. -/
theorem pauls_typological_reading_of_events_presupposes_an_event_that_can_also_be_told_historically
    {E : Type}
    (exodus : E)
    (tookPlace figurative supportsHistory : E → Prop)
    (history : tookPlace exodus)
    (paul : figurative exodus)
    (narrative : ∀ e, tookPlace e → supportsHistory e) :
    (figurative exodus ∧ supportsHistory exodus) ∧ ¬ (∀ e, figurative e → ¬ supportsHistory e) := ⟨⟨paul,narrative exodus history⟩,fun all => all exodus paul (narrative exodus history)⟩

/-- I-II.102.2, co.. Jerome reads Hosea 11:1 historically of Israel as well as in relation to Christ in Matthew 2:15. Aquinas uses prophecy with two horizons to explain historical and Christological purposes of observances. The example is a comparison with Jerome’s text. -/
theorem the_call_from_egypt_in_jeromes_hosea_commentary_illustrates_one_history_that_can_have_a_later_christological_reading
    {E : Type}
    (israel christ : E)
    (calledFromEgypt : E → Prop)
    (figures : E → E → Prop)
    (rebellionAttributed : E → Prop)
    (history : calledFromEgypt israel)
    (gospel : calledFromEgypt christ)
    (typology : figures israel christ)
    (followingVerse : rebellionAttributed israel ∧ ¬ rebellionAttributed christ) :
    (calledFromEgypt israel ∧ calledFromEgypt christ ∧ figures israel christ) ∧ israel ≠ christ ∧ ¬ (∀ x y, figures x y → rebellionAttributed x → rebellionAttributed y) := ⟨⟨history,gospel,typology⟩,fun e => followingVerse.2 (e ▸ followingVerse.1),fun all => followingVerse.2 (all israel christ typology followingVerse.1)⟩

end Aquinas.WhyAnInstitutedSignCanHaveHistoricalAndFiguralReasons
