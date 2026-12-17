import Scholasticism.Aquinas.EquityLegislativeIntentionAndTheScopeOfJudgmentDisputed
import Scholasticism.Aquinas.FilialPietyAndBeatitude
import Scholasticism.Aquinas.MoralGifts

namespace Aquinas.FilialWorshipAndTwoCorrespondencesOfTheBeatitudesDisputed

/-- II-II.121.1, arg. 1. The objection presupposes the earlier distinction between gifts and virtues. That argument separates the habits under the descriptions of their movers. Applying it to piety still leaves open which habit the word denotes. -/
theorem the_earlier_distinction_of_gift_and_moral_virtue_by_their_movers_does_not_make_the_shared_name_univocal
    {H P : Type}
    (sourceOfMotion : H → P)
    (filialGift filialVirtue : H)
    (spirit reason : P)
    (inspiration : sourceOfMotion filialGift = spirit)
    (deliberation : sourceOfMotion filialVirtue = reason)
    (distinct : spirit ≠ reason) :
    filialGift ≠ filialVirtue := Aquinas.MoralGifts.distinct_movers_explain_the_distinction_of_gifts sourceOfMotion filialGift filialVirtue spirit reason inspiration deliberation distinct

/-- II-II.121.1, arg. 2. The objector puts religion above piety among the affiliated moral virtues, then asks why piety deserves the name of a gift. The inference needs the ordering in the first comparison to control the second. -/
theorem the_objection_from_religions_rank_requires_the_order_of_the_moral_virtues_to_fix_the_order_of_gifts
    {V : Type}
    (higherMoral preferredForGift : V → V → Prop)
    (religion piety : V)
    (justiceOrder : higherMoral religion piety)
    (transfer : ∀ a b, higherMoral a b → preferredForGift a b) :
    preferredForGift religion piety := transfer religion piety justiceOrder

/-- II-II.121.1, arg. 3. The objection invokes Gregory’s account of works of mercy and the absence of misery in the life to come. To conclude that piety cannot endure requires identifying all its characteristic acts with this one. -/
theorem the_objection_from_the_cessation_of_misery_identifies_the_continuing_act_of_piety_with_aid_to_the_miserable
    {A : Type}
    (remainsAsPiety relievesMisery : A → Prop)
    (blessedAct : A)
    (noNeed : ¬ relievesMisery blessedAct)
    (allegedRestriction : ∀ a, remainsAsPiety a → relievesMisery a) :
    ¬ remainsAsPiety blessedAct := fun h => noNeed (allegedRestriction blessedAct h)

/-- II-II.121.1, s. c.. Isaiah 11 supplies the contrary’s enumeration. Aquinas reads the gift’s activity through the Spirit of adoption in Romans 8. The theorem from the answer relates that motion to the definition of a gift. -/
theorem isaiahs_listing_of_piety_as_a_gift_can_be_interpreted_through_pauls_filial_invocation
    {A : Type}
    (filialBySpirit responsiveToSpirit manifestsGift : A → Prop)
    (worship : A)
    (adoption : filialBySpirit worship)
    (movement : ∀ a, filialBySpirit a → responsiveToSpirit a)
    (disposition : ∀ a, responsiveToSpirit a → manifestsGift a) :
    manifestsGift worship := Aquinas.FilialPietyAndBeatitude.filial_reverence_moved_by_the_spirit_falls_under_the_account_of_a_gift filialBySpirit responsiveToSpirit manifestsGift worship adoption movement disposition

/-- II-II.121.1, ad 1. Aquinas distinguishes service to an earthly father under the virtue from worship of God as Father under the gift. The argument from the earlier question on piety gives the grounding of the first service. -/
theorem the_parental_service_of_the_moral_virtue_has_a_specific_ground_in_proximate_origin
    {P : Type}
    (proximateOrigin properPietalDebt owesDistinctService : P → Prop)
    (parent : P)
    (origin : proximateOrigin parent)
    (debt : ∀ p, proximateOrigin p → properPietalDebt p)
    (office : ∀ p, properPietalDebt p → owesDistinctService p) :
    owesDistinctService parent := Aquinas.PietyAndRelations.a_connatural_principle_gives_piety_its_proper_kind_of_debt proximateOrigin properPietalDebt owesDistinctService parent origin debt office

/-- II-II.121.1, ad 2. Aquinas ranks worship of God as Creator above honor to an earthly father and worship of God as Father above the former. Transitivity puts the gift above the moral virtue without reversing the earlier judgment about religion. -/
theorem the_three_comparisons_of_parental_service_religion_and_the_gift_of_piety_form_a_consistent_order
    {V : Type}
    (outranks : V → V → Prop)
    (temporalPiety religion filialGift : V)
    (first : outranks religion temporalPiety)
    (second : outranks filialGift religion)
    (transitive : ∀ a b c, outranks a b → outranks b c → outranks a c) :
    outranks religion temporalPiety ∧ outranks filialGift temporalPiety := ⟨first,transitive filialGift religion temporalPiety second first⟩

/-- II-II.121.1, ad 3. The reply locates the primary act in filial reverence and mentions mutual honor among saints. The earlier proof on the gifts in glory shows why cessation of an earthly need does not remove the enduring disposition. -/
theorem the_gifts_enduring_response_to_the_spirit_can_remain_when_the_earthly_matter_of_works_of_mercy_has_ceased
    {A : Type}
    (subjectToGod followsSpirit earthlyNeed : A → Prop)
    (blessed : A)
    (consummation : subjectToGod blessed)
    (direction : ∀ a, subjectToGod a → followsSpirit a)
    (conditionChanged : ¬ earthlyNeed blessed) :
    followsSpirit blessed ∧ ¬ earthlyNeed blessed := Aquinas.MoralGifts.the_essence_of_a_gift_remains_in_glory subjectToGod followsSpirit earthlyNeed blessed consummation direction conditionChanged

/-- II-II.121.2, arg. 1. The objection appeals to the relation of piety to justice and mercy. A conclusion against meekness needs the added assumption that only one beatitude can correspond under all possible descriptions. -/
theorem the_hunger_for_justice_and_the_beatitude_of_mercy_have_a_claim_by_object_without_settling_the_ordinal_correspondence
    {B : Type}
    (corresponds : B → Prop)
    (justice meekness : B)
    (byObject : corresponds justice)
    (different : meekness ≠ justice)
    (unique : ∀ a b, corresponds a → corresponds b → a = b) :
    ¬ corresponds meekness := fun h => different (unique meekness justice h byObject)

/-- II-II.121.2, arg. 2. The objection treats the directing gift and the executing gift as reaching the same object. The inference extends the beatitude of mourning by that account of the correspondence. -/
theorem coordination_of_knowledge_and_piety_yields_a_common_beatitude_only_under_the_corresponding_relation_of_object
    {G B : Type}
    (beatitudeOf : G → B)
    (knowledge piety : G)
    (mourning : B)
    (knowledgeTerm : beatitudeOf knowledge = mourning)
    (coordination : beatitudeOf piety = beatitudeOf knowledge) :
    beatitudeOf piety = mourning := coordination.trans knowledgeTerm

/-- II-II.121.2, arg. 3. The objector compares goodness and kindness among the fruits with meekness. Direct correspondence for one fruit need not exhaust the possible relations of the others to the same gift. -/
theorem a_closer_fit_for_goodness_and_kindness_would_exclude_meekness_only_with_exclusive_correspondence
    {F : Type}
    (corresponds : F → Prop)
    (kindness meekness : F)
    (direct : corresponds kindness)
    (distinct : meekness ≠ kindness)
    (unique : ∀ a b, corresponds a → corresponds b → a = b) :
    ¬ corresponds meekness := fun h => distinct (unique meekness kindness h direct)

/-- II-II.121.2, s. c.. The contrary cites Augustine’s Sermon on the Mount. The argument from the answer supplies an indirect relation through the removal of an impediment to acts of piety. -/
theorem augustines_adaptation_of_meekness_to_piety_is_consistent_with_a_distinction_of_their_immediate_objects
    {A : Type}
    (removesObstacle assistsPiety immediateObject : A → Prop)
    (meekness : A)
    (moderates : removesObstacle meekness)
    (serves : ∀ a, removesObstacle a → assistsPiety a)
    (distinct : ¬ immediateObject meekness) :
    ∃ a, assistsPiety a ∧ ¬ immediateObject a := Aquinas.FilialPietyAndBeatitude.a_beatitude_can_suit_piety_by_removing_an_obstacle removesObstacle assistsPiety immediateObject meekness moderates serves distinct

/-- II-II.121.2, ad 2. The object correspondence shares a value while the order correspondence separates its two inputs. -/
theorem the_same_beatitude_by_object_and_different_beatitudes_by_order_are_jointly_possible :
    ∃ byObject byOrder : Bool → Nat,
      byObject false = byObject true ∧ byOrder false ≠ byOrder true :=
  ⟨fun _ => 3,fun isPiety => if isPiety then 2 else 3,rfl,by decide⟩

/-- II-II.121.2, ad 3. The reply attributes goodness and kindness directly and meekness indirectly. Its classification can assign a positive relation to all three while distinguishing the grounds. -/
theorem goodness_and_kindness_can_be_direct_fruits_while_meekness_contributes_by_removing_an_impediment
    {F : Type}
    (direct removesObstacle assists : F → Prop)
    (goodness kindness meekness : F)
    (one : direct goodness)
    (two : direct kindness)
    (preparation : removesObstacle meekness)
    (support : ∀ f, removesObstacle f → assists f) :
    direct goodness ∧ direct kindness ∧ assists meekness := ⟨one,two,support meekness preparation⟩

end Aquinas.FilialWorshipAndTwoCorrespondencesOfTheBeatitudesDisputed
