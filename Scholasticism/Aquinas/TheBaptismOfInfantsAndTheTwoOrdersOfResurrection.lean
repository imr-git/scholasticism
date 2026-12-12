import Scholasticism.Aquinas.TheNumberOfFaultsAndTheLanguageOfThePsalmAndGospel
import Scholasticism.Lombard.RemissionAndVisitationArguments
import Scholasticism.Lombard.ResurrectionMemoryAndSuffragesArguments
import Scholasticism.Aquinas.TertiaConception
import Scholasticism.Aquinas.TheFiveSignsAndTheirObjects
import Scholasticism.Aquinas.TheCounterfactualOfEveAndThePurityOfMary

namespace Aquinas.TheBaptismOfInfantsAndTheTwoOrdersOfResurrection

/-- I-II.81.1, s. c.. Augustine and Lombard quote the further Latin sentence expressly naming imitation. The Greek and the English reading about experiencing death directly support a different predicate. One can test the entailment by assigning imitation differently while holding experience and partisanship fixed. -/
theorem the_wisdom_clause_about_experiencing_death_does_not_by_itself_name_imitation_as_the_way_of_belonging_to_a_side
    {P : Type}
    (hearer : P)
    (side experiences : P → Prop)
    (memberOfSide : side hearer)
    (reading : ∀ p, side p → experiences p) :
    experiences hearer ∧ (∃ imitates : P → Prop, (∀ p, side p → experiences p) ∧ imitates hearer) ∧ (∃ imitates : P → Prop, (∀ p, side p → experiences p) ∧ ¬ imitates hearer) := by
  exact ⟨reading _ memberOfSide,⟨fun _ => True,reading,True.intro⟩,⟨fun _ => False,reading,fun h => h⟩⟩

/-- I-II.81.1, co.. Augustine separates assent to the baptismal words from assent to a real remission. In Merits and Forgiveness I.34.64 he combines that remission with the absence of any personal deed and division of the possible faults. Only then can he exclude personal authorship. -/
theorem an_infants_lack_of_a_personal_deed_and_a_real_remission_together_identify_the_inherited_fault_in_augustines_argument
    {P F : Type}
    (infant : P)
    (remitted personal original : P → F → Prop)
    (committed consent holdsInherited : P → Prop)
    (washing : ∃ f, remitted infant f)
    (classification : ∀ p f, remitted p f → personal p f ∨ original p f)
    (deed : ∀ p f, personal p f → committed p)
    (newborn : ¬ committed infant)
    (possession : ∀ p f, original p f → holdsInherited p)
    (election : ∀ p, consent p → committed p) :
    (∃ f, remitted infant f ∧ original infant f ∧ ¬ personal infant f) ∧ ¬ consent infant ∧ ¬ (∀ p, holdsInherited p → consent p) := by
  obtain ⟨f,hf⟩ := washing
  have n : ¬ personal infant f := fun hp => newborn (deed infant f hp)
  have o := (classification _ _ hf).resolve_left n
  have h := Lombard.the_childs_own_act_cannot_explain_a_fault_held_to_precede_every_personal_act infant consent committed holdsInherited (possession _ _ o) newborn election
  exact ⟨⟨f,hf,o,n⟩,h⟩

/-- I-II.81.1, co.. The Ephesians lecture applies the Pauline expression to Jews and gentiles, calls the instituted nature good, and glosses wrath as punishment. The interpretation of anger by its effect was separately established in the Prima. -/
theorem the_wrath_named_in_ephesians_can_designate_penalty_in_both_peoples_without_turning_the_created_good_or_divine_impassibility_into_their_opposites
    {P K : Type}
    (first second : P)
    (sentenceKind : K)
    (hasNature hasDefect liable : P → Prop)
    (calledAnger literalAnger involvesPassion : K → Prop)
    (createdGood : P → Prop)
    (origin : hasNature first ∧ hasDefect first ∧ hasNature second ∧ hasDefect second)
    (natureGood : ∀ p, hasNature p → createdGood p)
    (penalty : ∀ p, hasDefect p → liable p)
    (language : calledAnger sentenceKind)
    (proper : ∀ x, literalAnger x → involvesPassion x)
    (impassible : ¬ involvesPassion sentenceKind) :
    (createdGood first ∧ liable first) ∧ (createdGood second ∧ liable second) ∧ calledAnger sentenceKind ∧ ¬ literalAnger sentenceKind := by
  have h := Aquinas.Prima.calling_a_punishment_anger_does_not_entail_a_divine_passion K sentenceKind calledAnger literalAnger involvesPassion language proper impassible
  exact ⟨⟨natureGood _ origin.1,penalty _ origin.2.1⟩,⟨natureGood _ origin.2.2.1,penalty _ origin.2.2.2⟩,h⟩

/-- I-II.81.2, ad 1. In letter 250.2–3 Augustine tests both possibilities regarding Classicianus. Even if the father deserved a spiritual sanction, another person outside the fault has a distinct claim. If the father did no wrong, neither can his own act ground his penalty. -/
theorem the_households_exclusion_requires_its_own_ground_even_if_classicianus_himself_deserved_a_sanction
    {P : Type}
    (father child : P)
    (committed shares sentenced : P → Prop)
    (afterBirth : ¬ shares child)
    (absent : ¬ committed child)
    (justice : ∀ p, sentenced p → committed p ∨ shares p)
    (fatherCase : ¬ shares father) :
    (committed father → ¬ sentenced child) ∧ (¬ committed father → ¬ sentenced father ∧ ¬ sentenced child) ∧ ¬ sentenced child := by
  have exempt := fun h => (justice _ h).elim absent afterBirth
  exact ⟨fun _ => exempt,fun n => ⟨fun h => (justice _ h).elim n fatherCase,exempt⟩,exempt⟩

/-- I-II.81.2, ad 3. Revelation 22:11 supplies a possible personal increase. Anselm’s subtraction argument shows why that increase need not remove a further element of the endowment already wholly absent. -/
theorem an_increase_in_a_personal_disposition_is_compatible_with_no_further_subtraction_from_the_gift_lost_by_the_first_parent
    {G : Type}
    (due before after : G → Prop)
    (witness : G)
    (first later : Nat)
    (endowment : due witness)
    (total : ∀ x, due x → ¬ before x)
    (onlyRemoval : ∀ x, after x → before x)
    (increase : first < later) :
    (first < later ∧ (∀ x, due x → ¬ after x)) ∧ ¬ (∃ x, due x ∧ before x ∧ ¬ after x) := by
  have h := Aquinas.TheNumberOfFaultsAndTheLanguageOfThePsalmAndGospel.a_later_parent_cannot_subtract_additional_justice_from_a_child_whose_original_endowment_is_already_entirely_wanting due before after witness endowment total onlyRemoval
  exact ⟨⟨increase,h.1⟩,h.2.1⟩

/-- I-II.81.3, ad 1. The Thessalonians lecture orders resurrection to meeting and compares two orders between groups. A common instant of resurrection cannot be strictly before itself. The universal death conclusion can hold under that simultaneous reading. -/
theorem a_simultaneous_resurrection_of_the_two_groups_can_still_precede_their_common_meeting_with_christ
    {P : Type}
    (old livingOne : P)
    (aliveAtComing alreadyDead dies rises : P → Prop)
    (resurrectionTime : P → Nat)
    (meeting : Nat)
    (groups : ∀ p, aliveAtComing p ∨ alreadyDead p)
    (atComing : ∀ p, aliveAtComing p → dies p)
    (earlier : ∀ p, alreadyDead p → dies p)
    (revival : ∀ p, dies p → rises p)
    (witnesses : alreadyDead old ∧ aliveAtComing livingOne)
    (simultaneous : resurrectionTime old = resurrectionTime livingOne)
    (prior : resurrectionTime livingOne < meeting) :
    (alreadyDead old ∧ aliveAtComing livingOne) ∧ (dies old ∧ rises old) ∧ (dies livingOne ∧ rises livingOne) ∧ resurrectionTime old < meeting ∧ ¬ (resurrectionTime old < resurrectionTime livingOne) := by
  have h := Lombard.those_alive_at_the_last_summons_can_share_in_a_universal_resurrection_if_they_die_in_the_rapture aliveAtComing alreadyDead dies rises groups atComing earlier revival
  exact ⟨witnesses,h old,h livingOne,simultaneous ▸ prior,by omega⟩

/-- I-II.81.4, ad 3. Anselm, Virgin Conception 11, distinguishes four modes and argues from Mary’s own descent to the humanity of her son from Adam. III.31.4 likewise enumerates the four modes. Material descent does not add a human father to the fourth. -/
theorem the_four_modes_of_human_origin_include_a_person_from_a_woman_alone_who_can_still_descend_materially_from_adam
    {P : Type}
    (adam eve ordinary christ mary : P)
    (fromMan fromWoman descended : P → Prop)
    (fromMother : P → P → Prop)
    (earth : ¬ fromMan adam ∧ ¬ fromWoman adam)
    (rib : fromMan eve ∧ ¬ fromWoman eve)
    (common : fromMan ordinary ∧ fromWoman ordinary)
    (virgin : ¬ fromMan christ ∧ fromWoman christ)
    (mother : fromMother christ mary)
    (line : descended mary)
    (material : ∀ child parent, fromMother child parent → descended parent → descended child) :
    ((∃ x, ¬ fromMan x ∧ ¬ fromWoman x) ∧ (∃ x, fromMan x ∧ ¬ fromWoman x) ∧ (∃ x, fromMan x ∧ fromWoman x) ∧ (∃ x, ¬ fromMan x ∧ fromWoman x)) ∧ (descended christ ∧ ¬ fromMan christ) ∧ ¬ (∀ p, descended p → fromMan p) := by
  have h := Aquinas.Tertia.the_four_modes_of_origin_include_from_woman_without_man P adam eve ordinary christ fromMan fromWoman earth rib common virgin
  have a := material _ _ mother line
  exact ⟨h,⟨a,virgin.1⟩,fun all => virgin.1 (all _ a)⟩

/-- I-II.81.5, ad 3. Augustine and Lombard read the worldwide house as enduring though many individuals fall. Aquinas applies the predicate of fitting holiness to Mary as mother of God. Neither inference needs a claim that every individual member remains upright. -/
theorem the_holiness_of_the_enduring_house_in_the_psalm_and_the_fitting_purity_of_the_mother_apply_the_image_under_different_descriptions
    {P : Type}
    (church member mary : P)
    (isHouse remains falls receivesGod purityFitting purified maternalRoute : P → Prop)
    (building : isHouse church)
    (steadfast : ∀ h, isHouse h → remains h)
    (person : falls member)
    (failure : ∀ p, falls p → ¬ remains p)
    (motherhood : receivesGod mary)
    (psalm : ∀ p, receivesGod p → purityFitting p)
    (preparation : ∀ p, purityFitting p → purified p)
    (generation : ¬ maternalRoute mary) :
    (remains church ∧ ¬ remains member) ∧ (purityFitting mary ∧ purified mary) ∧ ¬ (∀ p, purified p → maternalRoute p) := by
  have h := Aquinas.TheCounterfactualOfEveAndThePurityOfMary.the_holiness_befitting_gods_house_supplies_a_ground_for_purification_even_when_no_maternal_transmission_requires_it mary receivesGod purityFitting purified maternalRoute motherhood psalm preparation generation
  exact ⟨⟨steadfast _ building,failure _ person⟩,⟨h.1.1,h.1.2.1⟩,h.2⟩

/-- I-II.81.1, arg. 1. The objection takes the burden denied in Ezekiel 18 to follow from any account of derivation from a parent. The first reply distinguishes the descendant’s own participation. -/
theorem if_every_transmission_of_an_ancestors_fault_required_bearing_that_persons_own_deed_then_ezekiels_exclusion_would_exclude_all_such_transmission
    {P : Type}
    (father child : P)
    (derives bears : P → P → Prop)
    (prophet : ¬ bears child father)
    (unrestricted : ∀ c p, derives c p → bears c p) :
    ¬ derives child father := fun h => prophet (unrestricted _ _ h)

/-- I-II.81.1, arg. 2. The objection adduces the nonmigration of accidents and the creation of the rational soul. Its disputed step treats the transmission at issue as transmission of an accident belonging to that very subject. -/
theorem an_accident_can_descend_only_with_its_subject_under_the_objectors_unqualified_rule_and_the_rational_soul_does_not_descend
    {F S : Type}
    (fault : F)
    (soul : S)
    (inheres : F → S → Prop)
    (passesF : F → Prop)
    (passesS : S → Prop)
    (seat : inheres fault soul)
    (route : ∀ f s, inheres f s → passesF f → passesS s)
    (creation : ¬ passesS soul) :
    ¬ passesF fault ∧ ¬ (∀ f, inheres f soul → passesF f) := by
  have n := fun h => creation (route _ _ seat h)
  exact ⟨n,fun all => n (all _ seat)⟩

/-- I-II.81.1, arg. 3. Every transmitted feature must be caused by the generating principle in the objector’s argument. The rational power required to cause fault is missing there. The reply specifies another causal role. -/
theorem requiring_the_semen_to_cause_fault_as_a_rational_agent_would_exclude_originary_transmission
    {S F : Type}
    (source : S)
    (fault : F)
    (rational : S → Prop)
    (causes : S → F → Prop)
    (inherited : F → Prop)
    (route : ∀ f, inherited f → causes source f)
    (requirement : ∀ s, causes s fault → rational s)
    (absent : ¬ rational source) :
    ¬ causes source fault ∧ ¬ inherited fault := by
  have n := fun h => absent (requirement _ h)
  exact ⟨n,fun h => n (route _ h)⟩

/-- I-II.81.1, arg. 4. The fourth objection appeals to continued embodiment during cleansing, then upgrades a power from the less to the more naturally perfect flesh. The power comparison is independently contestable. -/
theorem successful_cleansing_while_embodied_excludes_the_smaller_source_only_if_maturity_preserves_every_power_to_transmit
    {S : Type}
    (mature generative : S)
    (higher : S → S → Prop)
    (sufficientForDisorder : S → Prop)
    (cleansed : Prop)
    (embodied : cleansed)
    (obstacle : sufficientForDisorder mature → ¬ cleansed)
    (comparison : higher mature generative)
    (monotone : ∀ x y, higher x y → sufficientForDisorder y → sufficientForDisorder x) :
    ¬ sufficientForDisorder mature ∧ ¬ sufficientForDisorder generative := by
  have n := fun h => obstacle h embodied
  exact ⟨n,fun h => n (monotone _ _ comparison h)⟩

/-- I-II.81.3, ad 2. Lombard II.31 adduces Augustine’s grain with its chaff and distinguishes personal renewal from the mode of bodily generation. Aquinas’s Ephesians lecture applies this to the child needing baptism or circumcision after a parent has received it. -/
theorem the_winnowed_grain_and_the_renewed_parent_exclude_automatic_inheritance_of_an_acquired_cleansing
    {G P : Type}
    (seed harvest : G)
    (clean : G → Prop)
    (comesFrom : G → G → Prop)
    (parent child : P)
    (renewed carriesOldCondition requiresRite : P → Prop)
    (bodilyGeneration : P → P → Prop)
    (winnowed : clean seed)
    (newEar : comesFrom seed harvest)
    (chaff : ¬ clean harvest)
    (cleansed : renewed parent)
    (old : carriesOldCondition parent)
    (birth : bodilyGeneration parent child)
    (accordingToOld : ∀ p q, bodilyGeneration p q → carriesOldCondition p → carriesOldCondition q)
    (beforeInitiation : ¬ renewed child)
    (remedy : ∀ q, carriesOldCondition q → ¬ renewed q → requiresRite q) :
    (clean seed ∧ ¬ clean harvest) ∧ (renewed parent ∧ carriesOldCondition child ∧ requiresRite child) ∧ ¬ (∀ p q, bodilyGeneration p q → renewed p → ¬ requiresRite q) := by
  have h := Lombard.the_parent_can_be_renewed_by_baptism_without_passing_that_renewal_on_by_bodily_generation seed harvest clean comesFrom parent child renewed carriesOldCondition bodilyGeneration winnowed newEar chaff cleansed old birth accordingToOld
  have prior := h.1.2
  have need := remedy _ prior beforeInitiation
  exact ⟨⟨winnowed,chaff⟩,⟨cleansed,prior,need⟩,fun all => all _ _ birth cleansed need⟩

end Aquinas.TheBaptismOfInfantsAndTheTwoOrdersOfResurrection
