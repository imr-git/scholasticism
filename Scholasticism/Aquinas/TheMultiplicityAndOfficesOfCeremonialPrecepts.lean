import Scholasticism.Aquinas.TheNamesTheSupperAndTheThreeRespectsOfPrefiguration
import Scholasticism.Aquinas.SacramentalPowerFromThePassionAndTheFaithOfTheFathers
import Scholasticism.Aquinas.PreparationsForWorshipAndTheChangingReferenceOfFigures

namespace Aquinas.TheMultiplicityAndOfficesOfCeremonialPrecepts

/-- I-II.101.3, arg. 1. The objection applies 1 Corinthians 8:6 to worship and figuration. The move from unity of the end to identity of rites requires uniqueness of the means for that end. -/
theorem pauls_one_god_and_one_lord_prohibit_multiple_figures_only_if_a_common_end_determines_a_unique_means
    {R G : Type}
    (first second : R)
    (endOfRite : R → G)
    (commonEnd : G)
    (firstEnd : endOfRite first = commonEnd)
    (secondEnd : endOfRite second = commonEnd)
    (uniqueness : ∀ a b, endOfRite a = endOfRite b → a = b) :
    first = second := uniqueness first second (firstEnd.trans secondEnd.symm)

/-- I-II.101.3, ad 1. The medical analogy allows a single means where it suffices. The reply instead applies Hebrews 7 to limited rites and identifies the need for complementary means when each alone fails. -/
theorem one_end_can_require_several_remedies_if_each_alone_lacks_something_needed_for_the_whole
    {R N : Type}
    (first second : R)
    (a b : N)
    (provides : R → N → Prop)
    (one : provides first a ∧ ¬ provides first b)
    (another : provides second b ∧ ¬ provides second a) :
    first ≠ second ∧ (provides first a ∧ provides second b) ∧ ¬ (provides first a ∧ provides first b) ∧ ¬ (provides second a ∧ provides second b) := ⟨fun e => one.2 (e.symm ▸ another.1),⟨one.1,another.1⟩,fun h => one.2 h.2,fun h => another.2 h.1⟩

/-- I-II.101.3, arg. 2. Acts 15 provides the yoke borne with difficulty. The objection takes the risk of transgression as sufficient to disqualify the arrangement from serving human welfare. -/
theorem peters_complaint_about_a_burden_excludes_many_rules_only_if_every_foreseeable_occasion_of_transgression_defeats_the_purpose_of_law
    {L : Type}
    (code : L)
    (burdensome occasionOfFault promotesWelfare fitsLaw : L → Prop)
    (acts : burdensome code)
    (exposure : ∀ l, burdensome l → occasionOfFault l)
    (disqualification : ∀ l, occasionOfFault l → ¬ promotesWelfare l)
    (isidore : ∀ l, fitsLaw l → promotesWelfare l) :
    ¬ fitsLaw code := fun h => disqualification code (exposure code acts) (isidore code h)

/-- I-II.101.3, ad 2. Aquinas says the wise lawgiver can permit lesser faults to avert greater ones. He gives idolatry and pride as the graver risks in this historical account. Permission of the occasion is distinguished from approval of the fault. -/
theorem permitting_exposure_to_a_lesser_transgression_does_not_entail_approving_it_when_the_arrangement_guards_against_a_graver_one
    {L F : Type}
    (code : L)
    (lesser greater : F)
    (risk guardsAgainst : L → F → Prop)
    (approved : F → Prop)
    (exposure : risk code lesser)
    (aim : guardsAgainst code greater)
    (fault : ¬ approved lesser)
    (gravity : lesser ≠ greater) :
    (∃ f g, f ≠ g ∧ risk code f ∧ guardsAgainst code g) ∧ ¬ (∀ f, risk code f → approved f) := ⟨⟨lesser,greater,gravity,exposure,aim⟩,fun all => fault (all lesser exposure)⟩

/-- I-II.101.3, arg. 3. The objector takes preparation for worship in spirit and truth to require a reduction of external observance. It then assumes that many precepts must increase actual bodily worship. -/
theorem the_appeal_to_john_against_many_external_rites_assumes_that_the_number_of_rules_measures_the_volume_of_bodily_worship
    {L : Type}
    (code : L)
    (preparesForSpirit reducesExternal hasManyRules : L → Prop)
    (john : preparesForSpirit code)
    (aim : ∀ l, preparesForSpirit l → reducesExternal l)
    (assumption : ∀ l, hasManyRules l → ¬ reducesExternal l) :
    ¬ hasManyRules code := fun h => assumption code h (aim code john)

/-- I-II.101.3, ad 3. Maimonides and Aquinas both cite restrictions of place and minister. The proof isolates their effect on the range of admissible offerings. The existence of detailed rules and a narrower permitted range are compatible. -/
theorem restricting_where_and_by_whom_sacrifice_is_offered_reduces_the_scope_of_practice_while_preserving_an_authorized_case
    {S M : Type}
    (sanctuary otherSite : S)
    (priest otherMinister : M)
    (allowed : S → M → Prop)
    (central : allowed sanctuary priest)
    (place : ∀ s m, allowed s m → s = sanctuary)
    (office : ∀ s m, allowed s m → m = priest)
    (alternatives : otherSite ≠ sanctuary ∧ otherMinister ≠ priest) :
    allowed sanctuary priest ∧ ¬ allowed otherSite priest ∧ ¬ allowed sanctuary otherMinister ∧ ¬ (∀ s m, allowed s m) := ⟨central,fun h => alternatives.1 (place otherSite priest h),fun h => alternatives.2 (office sanctuary otherMinister h),fun all => alternatives.1 (place otherSite priest (all otherSite priest))⟩

/-- I-II.101.3, s. c.. Both Hosea forms speak of many laws. The Summa reads intus where the Clementine verse uses meas. In the Isaiah exposition Aquinas too has meas and continues with the laws being accounted alien. The plurality is common, an inference to inward inscription would need the particular wording. -/
theorem the_shared_mention_of_many_laws_in_hosea_survives_the_difference_between_the_summas_inward_wording_and_the_vulgates_possessive
    {W : Type}
    (summa vulgate isaiah : W)
    (plural inwardWord possessiveWord : W → Prop)
    (summaText : plural summa ∧ inwardWord summa)
    (biblicalText : plural vulgate ∧ possessiveWord vulgate ∧ ¬ inwardWord vulgate)
    (commentary : plural isaiah ∧ possessiveWord isaiah) :
    (plural summa ∧ plural vulgate ∧ plural isaiah) ∧ (possessiveWord vulgate ∧ possessiveWord isaiah) ∧ summa ≠ vulgate ∧ ¬ (∀ w, plural w → inwardWord w) := ⟨⟨summaText.1,biblicalText.1,commentary.1⟩,⟨biblicalText.2.1,commentary.2⟩,fun e => biblicalText.2.2 (e ▸ summaText.2),fun all => biblicalText.2.2 (all vulgate biblicalText.1)⟩

/-- I-II.101.3, co.. Aquinas distinguishes corrective and educative purposes in the people and several effects of one mystery. The proof derives two rites from the diversity of represented benefits and keeps the ultimate Christological referent fixed. -/
theorem diverse_benefits_of_one_christ_and_the_need_to_teach_and_restrain_different_hearers_give_independent_reasons_for_multiple_rites
    {R B E : Type}
    (first second : R)
    (benefit : R → B)
    (ultimate : R → E)
    (christ : E)
    (restrains teaches : R → Prop)
    (differentBenefits : benefit first ≠ benefit second)
    (oneMystery : ultimate first = christ ∧ ultimate second = christ)
    (targeted : restrains first ∧ teaches second) :
    (first ≠ second ∧ ultimate first = ultimate second) ∧ (∃ a b, restrains a ∧ teaches b ∧ a ≠ b) := by
  have distinct := Aquinas.MoralCeremonies.one_mystery_can_call_for_multiple_figures benefit first second differentBenefits
  exact ⟨⟨distinct,oneMystery.1.trans oneMystery.2.symm⟩,⟨first,second,targeted.1,targeted.2,distinct⟩⟩

/-- I-II.101.4, arg. 1. The appeal to Ephesians 5 identifies the offering of Christ. The objection assumes every other ceremonial sign would have to signify that sacrifice in precisely the same way. -/
theorem the_christological_purpose_of_every_rite_reduces_all_to_sacrifices_only_if_its_only_possible_referent_is_christs_oblation
    {R : Type}
    (ceremonial figuresChrist sacrificial : R → Prop)
    (purpose : ∀ r, ceremonial r → figuresChrist r)
    (restriction : ∀ r, figuresChrist r → sacrificial r) :
    ∀ r, ceremonial r → sacrificial r := fun r h => restriction r (purpose r h)

/-- I-II.101.4, ad 1. The reply extends the scope of Christological reference to persons, places and ecclesial conduct. The reading of Aaron’s consecration in the Tertia supplies a concrete case through the consecrated minister’s order to worship. -/
theorem aarons_consecration_can_belong_to_christian_prefiguration_even_though_the_minister_being_consecrated_is_not_the_sacrificial_offering
    {P : Type}
    (aaron : P)
    (invested servesCult figuresPassion offeredAsVictim : P → Prop)
    (robe : invested aaron)
    (dedication : ∀ p, invested p → servesCult p)
    (figure : ∀ p, servesCult p → figuresPassion p)
    (minister : ¬ offeredAsVictim aaron) :
    (servesCult aaron ∧ figuresPassion aaron) ∧ ¬ (∀ p, figuresPassion p → offeredAsVictim p) := by
  have h := Aquinas.SacramentalPowerFromThePassionAndTheFaithOfTheFathers.aarons_consecration_in_vestments_can_signify_the_passion_through_its_order_to_worship aaron invested servesCult figuresPassion robe dedication figure
  exact ⟨h,fun all => minister (all aaron h.2)⟩

/-- I-II.101.4, arg. 2. The objection takes the Eucharist to be both, and treats the old dispensation’s orientation to the new as warrant for the same predicate of each corresponding offering. -/
theorem the_overlap_of_sacrament_and_sacrifice_in_the_eucharist_entails_their_overlap_in_every_old_offering_only_if_the_relation_transfers_across_the_two_laws
    {R : Type}
    (oldRite supper : R)
    (foreshadows : R → R → Prop)
    (sacrifice sacrament : R → Prop)
    (older : sacrifice oldRite ∧ foreshadows oldRite supper)
    (christian : sacrifice supper ∧ sacrament supper)
    (transfer : ∀ a b, sacrifice a → foreshadows a b → sacrifice b → sacrament b → sacrament a) :
    sacrament oldRite := transfer oldRite supper older.1 older.2 christian.1 christian.2

/-- I-II.101.4, ad 2. Hebrews 13:12 supplies sanctification through Christ’s blood. The Tertia’s distinction between the represented Passion and the contained victim explains how the Eucharist has both offices, while the older offering has only a prospective relation here. -/
theorem the_sacrifice_containing_the_author_of_sanctification_can_be_a_sacrament_while_an_older_offering_can_figure_him_without_containing_him
    {R E P : Type}
    (supper oldOffering : R)
    (passion : E)
    (christ : P)
    (represents : R → E → Prop)
    (contains : R → P → Prop)
    (offered : P → Prop)
    (sacrifice victim sacrament : R → Prop)
    (memorial : represents supper passion)
    (presence : contains supper christ)
    (oblation : offered christ)
    (eventName : ∀ r, represents r passion → sacrifice r)
    (personName : ∀ r p, contains r p → offered p → victim r)
    (sanctification : ∀ r, contains r christ → sacrament r)
    (former : represents oldOffering passion ∧ ¬ contains oldOffering christ) :
    (sacrifice supper ∧ victim supper ∧ sacrament supper) ∧ (represents oldOffering passion ∧ ¬ contains oldOffering christ) ∧ oldOffering ≠ supper := by
  have names := Aquinas.TheNamesTheSupperAndTheThreeRespectsOfPrefiguration.the_term_sacrifice_can_name_a_represented_event_while_victim_names_the_christ_contained supper passion christ represents contains offered sacrifice victim memorial presence oblation eventName personName
  exact ⟨⟨names.1,names.2,sanctification supper presence⟩,former,fun e => former.2 (e.symm ▸ presence)⟩

/-- I-II.101.4, arg. 3. Leonine VII p. 226 prints sacrificari while BCDEFGHIKL have sanctificari. In the objection the preceding definition concerns things dedicated to God. The reply distinguishes an instrument set apart for worship from a sacrifice. -/
theorem the_alternative_verbs_for_the_tabernacle_vessels_support_their_dedication_without_making_each_vessel_a_sacrificial_offering
    {R : Type}
    (vessel offering : R)
    (dedicated sacred instrument sacrificed : R → Prop)
    (tabernacle : dedicated vessel ∧ instrument vessel)
    (oblation : sacrificed offering)
    (lexicalFrame : ∀ r, dedicated r → sacred r)
    (division : ∀ r, instrument r → ¬ sacrificed r) :
    (sacred vessel ∧ ¬ sacrificed vessel) ∧ vessel ≠ offering ∧ ¬ (∀ r, sacred r → sacrificed r) := by
  have h := lexicalFrame vessel tabernacle.1
  have n := division vessel tabernacle.2
  exact ⟨⟨h,n⟩,fun e => n (e.symm ▸ oblation),fun all => n (all vessel h)⟩

/-- I-II.101.4, ad 3. The reply distinguishes the wide predicate dedicated to God from the class conventionally named sacred things. A dedicated vessel outside the other two classes supplies the residual case. -/
theorem sacred_in_the_common_sense_applies_to_offerings_and_sacraments_while_the_narrow_class_can_be_reserved_for_the_remaining_instruments
    {R : Type}
    (vessel offering : R)
    (sacred sacrifice sacrament narrowSacred : R → Prop)
    (vesselCase : sacred vessel ∧ ¬ sacrifice vessel ∧ ¬ sacrament vessel)
    (oblation : sacrifice offering ∧ sacred offering)
    (residual : ∀ r, narrowSacred r ↔ sacred r ∧ ¬ sacrifice r ∧ ¬ sacrament r) :
    (narrowSacred vessel ∧ sacred offering ∧ ¬ narrowSacred offering) ∧ ¬ (∀ r, sacred r → narrowSacred r) := by
  have n := fun h => ((residual offering).1 h).2.1 oblation.1
  exact ⟨⟨(residual vessel).2 vesselCase,oblation.2,n⟩,fun all => n (all offering oblation.2)⟩

/-- I-II.101.4, arg. 4. The objection appeals to Deuteronomy 8. It transfers the verb to a technical class only by treating required observance as the entire meaning of that class. -/
theorem the_command_to_observe_all_the_ordinances_supports_a_wide_verbal_use_without_identifying_every_ordinance_with_the_named_class_of_observances
    {R : Type}
    (requiresObservance command technicalObservance : R → Prop)
    (deuteronomy : ∀ r, command r → requiresObservance r)
    (transfer : ∀ r, requiresObservance r → technicalObservance r) :
    ∀ r, command r → technicalObservance r := fun r h => transfer r (deuteronomy r h)

/-- I-II.101.4, ad 4. The distinctive conduct of worshippers has an indirect relation to worship. The term observance is retained for such a case even though all laws must be observed in a broader sense. -/
theorem customs_of_food_and_clothing_can_belong_to_worship_by_the_fitness_of_the_people_while_differing_from_implements_immediately_used_in_the_cult
    {R : Type}
    (diet vessel : R)
    (conditionsPeople directlyUsedForCult ceremonial : R → Prop)
    (custom : conditionsPeople diet ∧ ¬ directlyUsedForCult diet)
    (tool : directlyUsedForCult vessel)
    (fitness : ∀ r, conditionsPeople r → ceremonial r) :
    (ceremonial diet ∧ ¬ directlyUsedForCult diet) ∧ diet ≠ vessel ∧ ¬ (∀ r, ceremonial r → directlyUsedForCult r) := by
  have h := fitness diet custom.1
  exact ⟨⟨h,custom.2⟩,fun e => custom.2 (e.symm ▸ tool),fun all => custom.2 (all diet h)⟩

/-- I-II.101.4, arg. 5. The objector notes festivals in Colossians and gifts in Hebrews and treats them as falling outside the four heads. The reply supplies the disputed placements. -/
theorem a_festival_or_gift_unclassified_under_the_four_heads_would_refute_exhaustiveness_if_it_really_belonged_to_none_of_them
    {R : Type}
    (feast : R)
    (ceremony covered : R → Prop)
    (text : ceremony feast)
    (apparentOmission : ¬ covered feast) :
    ¬ (∀ r, ceremony r → covered r) := fun all => apparentOmission (all feast text)

/-- I-II.101.4, ad 5. Aquinas compares the appointed time of sacrifice to its appointed place, and reads Hebrews 5:1 on the priest’s offering of gifts and sacrifices. Festivals count with sacra while oblations are grouped with sacrifices. -/
theorem the_determined_time_of_an_offering_and_the_gift_offered_to_god_are_classified_through_different_roles
    {R : Type}
    (feast gift : R)
    (appointedTime offeredToGod countedSacred countedWithSacrifice : R → Prop)
    (calendar : appointedTime feast)
    (offering : offeredToGod gift)
    (occasion : ∀ r, appointedTime r → countedSacred r)
    (grouping : ∀ r, offeredToGod r → countedWithSacrifice r) :
    countedSacred feast ∧ countedWithSacrifice gift := ⟨occasion feast calendar,grouping gift offering⟩

/-- I-II.101.4, s. c.. The counterauthority appeals respectively to Numbers 15, Leviticus 7, Exodus 38 and 1 Kings 9. Each gives an instance called a ceremony in the Latin scriptural wording. -/
theorem the_four_scriptural_uses_of_ceremony_provide_witnesses_for_offering_consecration_instrument_and_observance
    {R : Type}
    (bull anointing vessel conduct : R)
    (ceremony offering consecration instrument observance : R → Prop)
    (numbers : ceremony bull ∧ offering bull)
    (leviticus : ceremony anointing ∧ consecration anointing)
    (exodus : ceremony vessel ∧ instrument vessel)
    (kings : ceremony conduct ∧ observance conduct) :
    (∃ r, ceremony r ∧ offering r) ∧ (∃ r, ceremony r ∧ consecration r) ∧ (∃ r, ceremony r ∧ instrument r) ∧ (∃ r, ceremony r ∧ observance r) := ⟨⟨bull,numbers⟩,⟨anointing,leviticus⟩,⟨vessel,exodus⟩,⟨conduct,kings⟩⟩

end Aquinas.TheMultiplicityAndOfficesOfCeremonialPrecepts
