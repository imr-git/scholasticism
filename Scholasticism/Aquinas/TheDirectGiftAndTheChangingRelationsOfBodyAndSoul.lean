import Scholasticism.Lombard.DeathAndPersonalUnionArguments
import Scholasticism.Aquinas.TheLastInstantAndTheGrammarOfConversion

namespace Aquinas.TheDirectGiftAndTheChangingRelationsOfBodyAndSoul

/-- III.76.1, arg. 1. The objection starts from the fact that bread and wine do not turn into the divinity or soul. It needs direct conversion to exhaust the ways something belongs to the sacrament. -/
theorem excluding_divinity_and_soul_from_direct_conversion_excludes_them_from_all_presence_only_if_direct_conversion_is_the_only_mode
    {R : Type}
    (soul divinity : R)
    (direct present : R → Prop)
    (excluded : ¬ direct soul ∧ ¬ direct divinity)
    (exhausts : ∀ x, present x → direct x) :
    ¬ present soul ∧ ¬ present divinity := ⟨fun h => excluded.1 (exhausts _ h),fun h => excluded.2 (exhausts _ h)⟩

/-- III.76.1, ad 1. Aquinas’s counterfactual triduum rite requires two distinct relations. Lombard III.21 treats the union in death, and the proof from III.22 c.1 distinguishes the Word’s continuing assumption of both parts from their actual separation during death. The same dependence of the soul on union with the body gives different results during death and after resurrection. -/
theorem the_retention_of_both_parts_by_the_word_during_death_does_not_entail_the_souls_presence_through_its_union_with_the_body
    {T P : Type}
    (risen triduum : T)
    (soul flesh : P)
    (held : T → P → Prop)
    (informs presentWithBody : T → Prop)
    (assumption : held risen soul ∧ held risen flesh)
    (retained : ∀ p, held risen p → held triduum p)
    (living : informs risen)
    (death : ¬ informs triduum)
    (modeRule : ∀ t, presentWithBody t ↔ informs t) :
    (held triduum soul ∧ held triduum flesh) ∧ ¬ presentWithBody triduum ∧ presentWithBody risen := by
  have abiding := Lombard.the_word_retains_both_assumed_parts_while_death_ends_their_union_with_each_other risen triduum soul flesh held informs assumption retained living death
  exact ⟨abiding.1,fun h => abiding.2.1 ((modeRule _).1 h),(modeRule _).2 living⟩

/-- III.76.1, arg. 2. The objection reads the two food descriptions of John 6 as a complete list of the bodily constituents present. -/
theorem naming_flesh_and_blood_as_food_would_exclude_bones_only_if_the_food_terms_exhaust_the_contents
    {P : Type}
    (bone : P)
    (namedAsFood present : P → Prop)
    (silence : ¬ namedAsFood bone)
    (exhaustive : ∀ p, present p → namedAsFood p) :
    ¬ present bone := fun h => silence (exhaustive _ h)

/-- III.76.1, ad 2. The words of institution name the body. Aquinas interprets flesh in John 6 as standing for that whole, since flesh is the ordinary term for the food in this comparison. -/
theorem the_words_of_institution_can_reach_a_bodily_part_that_the_ordinary_word_for_food_does_not_name
    {P : Type}
    (bone : P)
    (belongsToBody namedAsFood contained : P → Prop)
    (anatomy : belongsToBody bone)
    (foodLanguage : ¬ namedAsFood bone)
    (whole : ∀ p, belongsToBody p → contained p) :
    contained bone ∧ ¬ (∀ p, contained p → namedAsFood p) := by
  have present := whole _ anatomy
  exact ⟨present,fun h => foodLanguage (h _ present)⟩

/-- III.76.1, arg. 3. The objection treats sacramental presence as the fitting of bodily magnitude inside a spatial container. -/
theorem a_dimensionally_smaller_sign_could_not_contain_a_larger_body_if_containment_required_its_dimensions_to_fit
    {B : Type}
    (sign : B)
    (dimensionsFit wholePresent : B → Prop)
    (size : ¬ dimensionsFit sign)
    (containment : ∀ b, wholePresent b → dimensionsFit b) :
    ¬ wholePresent sign := fun h => size (containment _ h)

/-- III.76.1, ad 3. Aquinas illustrates the substantial mode of presence by air and by human nature in bodies of differing size. The contradiction from size applies to presence by dimensions. The analogy by itself supplies no premise identifying the sacramental content. -/
theorem a_small_and_a_large_instance_can_share_a_complete_nature_without_sharing_measure
    {I N Q : Type}
    (small large : I)
    (nature : I → N)
    (measure : I → Q)
    (sameNature : nature small = nature large)
    (scale : measure small ≠ measure large) :
    ¬ (∀ a b, nature a = nature b → measure a = measure b) := fun h => scale (h _ _ sameNature)

/-- III.76.1, s. c.. The counterauthority says Christ is in the sacrament. Ambrose’s fuller sentence in De mysteriis 9.58 adds because it is Christ’s body. The inference has a personal identification beyond a generic corporeal description. -/
theorem ambroses_reason_for_naming_christ_in_the_sacrament_is_the_identity_of_the_body_given
    {S : Type}
    (rite : S)
    (christsBody personPresent : S → Prop)
    (gift : christsBody rite)
    (identity : ∀ s, christsBody s → personPresent s) :
    christsBody rite ∧ personPresent rite := ⟨gift,identity _ gift⟩

/-- III.76.2, arg. 1. The objection begins with the received reality as the source of benefit. It makes that benefit the only possible distinguishing end of the signs. -/
theorem the_same_salvific_reality_under_two_signs_makes_one_superfluous_only_if_every_sufficient_reason_for_the_signs_is_the_same
    {S P : Type}
    (bread wine : S)
    (given : S → P)
    (redundant : S → S → Prop)
    (sameGift : given bread = given wine)
    (soleEnd : ∀ x y, given x = given y → redundant x y) :
    redundant bread wine := soleEnd _ _ sameGift

/-- III.76.2, ad 1. Aquinas expressly returns to the earlier account of the benefits to body and soul. III.74.1 also explains why that distinction leaves room for the benefit of the whole Christ under each. Here the distinct signs also portray the Passion and serve food and drink. -/
theorem the_same_whole_gift_under_bread_and_wine_coexists_with_different_signs_for_the_good_of_body_and_soul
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
    (signifies bread body ∧ signifies wine soul) ∧ (protects bread body ∧ protects bread soul) ∧ (protects wine body ∧ protects wine soul) := Aquinas.TheEndsOfTheEucharisticMatterAndTheQuestionOfQuantity.the_assignment_of_bread_to_body_and_wine_to_soul_can_coexist_with_both_kinds_benefiting_the_whole_person bread wine body soul signifies protects receivesWhole breadSign wineSign first second whole

/-- III.76.2, arg. 2. Blood and bones can both be bodily parts. To require the same signification for them it must be assumed that the mere status of being a part sets the whole rule. -/
theorem the_objection_to_a_separate_chalice_treats_every_bodily_part_alike_regardless_of_its_role_in_the_passion
    {P : Type}
    (blood bone : P)
    (bodilyPart separatelySignified : P → Prop)
    (parts : bodilyPart blood ∧ bodilyPart bone)
    (boneCase : ¬ separatelySignified bone)
    (parity : ∀ x y, bodilyPart x → bodilyPart y → separatelySignified x → separatelySignified y) :
    ¬ separatelySignified blood := fun h => boneCase (parity _ _ parts.1 parts.2 h)

/-- III.76.2, ad 2. For the memorial Aquinas turns from mere bodily membership to what happened in the Passion. He cites Exodus 12:46 for the unbroken bone. The two cases differ under that criterion. -/
theorem the_report_of_the_shed_blood_and_the_unbroken_bones_distinguishes_members_that_are_both_parts_of_the_body
    {P : Type}
    (blood bone : P)
    (bodilyPart separated separateMemorial : P → Prop)
    (members : bodilyPart blood ∧ bodilyPart bone)
    (history : separated blood ∧ ¬ separated bone)
    (memorial : ∀ p, separateMemorial p ↔ separated p) :
    (bodilyPart blood ∧ bodilyPart bone) ∧ separateMemorial blood ∧ ¬ separateMemorial bone := ⟨members,(memorial _).2 history.1,fun h => history.2 ((memorial _).1 h)⟩

/-- III.76.2, arg. 3. The objection takes completion under bread to exclude subsequent direct institution of the same body. It assumes the second action has the same immediate term. -/
theorem a_second_direct_making_of_the_body_would_duplicate_the_effect_if_it_were_already_directly_present_in_the_same_way
    {E : Type}
    (first second : E)
    (directFirst directSecond : E → Prop)
    (done : directFirst first)
    (sameAct : directSecond second → ¬ directFirst first) :
    ¬ directSecond second := fun h => sameAct h done

/-- III.76.2, ad 3. Aquinas distinguishes two immediate terms. Lombard IV.11 c.4 likewise shows that consecrating the second kind does not repeat the very act of consecrating the first kind. Actual union accounts for the presence of the body there. -/
theorem the_second_act_can_terminate_directly_in_blood_while_the_body_is_present_through_actual_union
    {A S : Type}
    (overBread overWine : A)
    (bread wine : S)
    (kind : A → S)
    (presentByUnion : A → Prop)
    (first : kind overBread = bread)
    (nextBread : kind overWine = wine)
    (distinction : bread ≠ wine)
    (bodyUnited : presentByUnion overWine) :
    (kind overBread ≠ kind overWine ∧ overBread ≠ overWine) ∧ presentByUnion overWine := ⟨Lombard.two_different_consecrated_species_do_not_repeat_the_blessing_of_one_and_the_same_species overBread overWine kind bread wine first nextBread distinction,bodyUnited⟩

/-- III.76.2, s. c.. The gloss says the same is received under bread and wine. Lombard IV.11 c.4 distinguishes identity of the one Christ present from sameness of the species. The whole Christ is the additional personal premise in the counterauthority. -/
theorem the_gloss_on_the_chalice_can_assert_one_recipient_gift_under_marks_that_remain_distinct
    {S P : Type}
    (bread wine : S)
    (christ : P)
    (present : S → P)
    (different : bread ≠ wine)
    (underBread : present bread = christ)
    (underWine : present wine = christ) :
    ¬ (∀ x y, present x = present y → x = y) := Lombard.two_distinct_species_do_not_double_the_person_present bread wine christ present different underBread underWine

end Aquinas.TheDirectGiftAndTheChangingRelationsOfBodyAndSoul
