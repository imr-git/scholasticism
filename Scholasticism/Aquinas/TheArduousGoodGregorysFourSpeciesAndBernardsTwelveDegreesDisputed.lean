import Scholasticism.Aquinas.RationalChoice
import Scholasticism.Aquinas.ThePromiseToZionAndTheSpeakerInThePrideObjectionDisputed

namespace Aquinas.TheArduousGoodGregorysFourSpeciesAndBernardsTwelveDegreesDisputed

/-- II-II.162.3, arg. 1. Gregory describes pride as clouding the mind. An appetite can obstruct the exercise of a different power. The conclusion that pride belongs to reason would need an identity between the power affected and the subject of the obstacle. -/
theorem impeding_the_exercise_of_reason_does_not_locate_the_impeding_disposition_in_reason
    {F : Type}
    (subject impaired : F)
    (dispositionOf obstructs : F → Prop)
    (owner : dispositionOf subject)
    (obstacle : obstructs impaired)
    (distinction : subject ≠ impaired) :
    ∃ s t, dispositionOf s ∧ obstructs t ∧ s ≠ t := ⟨subject,impaired,owner,obstacle,distinction⟩

/-- II-II.162.3, arg. 2. The second Gregorian objection observes selective comparison with others. A particular consideration can cause a desire for precedence while differing from the desire it occasions. -/
theorem the_consideration_of_anothers_defects_can_stimulate_an_appetite_without_being_that_appetite
    {A : Type}
    (moves : A → A → Prop)
    (considers desires : A → Prop)
    (comparison aspiration : A)
    (cause : moves comparison aspiration)
    (judgment : considers comparison)
    (appetite : desires aspiration)
    (difference : ¬ desires comparison) :
    ∃ x y, considers x ∧ desires y ∧ moves x y ∧ x ≠ y := ⟨comparison,aspiration,judgment,appetite,cause,fun eq => difference (eq.symm ▸ appetite)⟩

/-- II-II.162.3, arg. 3. The objection correctly limits the strictly bodily faculty. Its case of aspiration after a spiritual good gives a desire outside that strict sense, a result Aquinas accepts when he distinguishes the broad usage. -/
theorem spiritual_excellence_excludes_a_purely_sensible_classification_when_sensible_appetite_is_restricted_to_sensible_goods
    {A : Type}
    (arduous broad bodily : A → Prop)
    (aspiration : A)
    (excellence : arduous aspiration)
    (inclusive : ∀ a, arduous a → broad a)
    (spiritual : ¬ bodily aspiration) :
    ∃ a, broad a ∧ ¬ bodily a := Aquinas.PrideAndItsCausality.an_intellectual_desire_of_excellence_can_share_the_arduous_object arduous broad bodily aspiration excellence inclusive spiritual

/-- II-II.162.3, arg. 4. The collection attributed to Prosper calls pride love of one’s own excellence. If love occasions a distinct presumption, locating the former as a passion does not by itself locate the latter there. -/
theorem prosper_speaks_of_love_but_the_conclusion_about_its_faculty_requires_love_and_its_effect_to_be_the_same_act
    {A : Type}
    (causes : A → A → Prop)
    (inDesiringFaculty : A → Prop)
    (love presumption : A)
    (motion : causes love presumption)
    (location : inDesiringFaculty love)
    (distinct : ¬ inDesiringFaculty presumption) :
    ¬ (∀ a b, causes a b → inDesiringFaculty a → inDesiringFaculty b) := fun h => distinct (h love presumption motion location)

/-- II-II.162.3, s. c.. The contrary starts with Gregory’s opposition of fear to pride. Transferring the broad arduous classification from fear to pride depends on why opposed dispositions are treated together. -/
theorem gregorys_opposition_between_fear_and_pride_points_to_an_arduous_object_under_a_shared_object_rule
    {H : Type}
    (opposed : H → H → Prop)
    (arduous : H → Prop)
    (fear pride : H)
    (gregory : opposed fear pride)
    (fearObject : arduous fear)
    (commonObject : ∀ h k, opposed h k → arduous h → arduous k) :
    arduous pride := commonObject fear pride gregory fearObject

/-- II-II.162.3, ad 1. Aquinas distinguishes indirect obstacles to speculative knowledge from direct aversion to the savor of truth. Gregory allows understanding without relish. Matthew 11 and Sirach 6 support the further role of teachability in learning. -/
theorem an_agent_can_grasp_a_truth_without_relishing_it_and_can_miss_instruction_by_declining_to_listen
    {P : Type}
    (understands relishes listens learnsFromTeacher : P → Prop)
    (knower learner : P)
    (speculation : understands knower)
    (distaste : ¬ relishes knower)
    (refusal : ¬ listens learner)
    (instruction : ∀ p, learnsFromTeacher p → listens p) :
    (∃ p, understands p ∧ ¬ relishes p) ∧ ¬ learnsFromTeacher learner := ⟨⟨knower,speculation,distaste⟩,fun h => refusal (instruction learner h)⟩

/-- II-II.162.3, ad 2. The reply assigns a causal role to contemplating others’ defects and to the desire that encourages a flattering judgment. The Prima Pars distinguishes presentation of an end from movement to exercise. These two modes permit reciprocal influence without identifying the faculties. -/
theorem a_judgment_can_present_a_false_good_while_a_prior_desire_influences_which_comparisons_are_considered
    {E : Type}
    (intellect will : E)
    (presents moves exerciseAsEnd efficient : E → E → Prop)
    (comparison : presents intellect will)
    (selection : moves will intellect)
    (endRule : ∀ x y, presents x y → exerciseAsEnd x y)
    (activity : ∀ x y, moves x y → efficient x y) :
    exerciseAsEnd intellect will ∧ efficient will intellect := Aquinas.Prima.intellect_and_will_move_each_other_under_different_causes E intellect will presents moves exerciseAsEnd efficient comparison selection endRule activity

/-- II-II.162.3, ad 3. The reply refers back to the body. Aquinas there cites the Prima Pars for the unity of intellectual appetite. Pleasant and arduous goods considered under a single intelligible aspect yield the same faculty assigned by that aspect. -/
theorem the_broad_sense_of_the_irascible_does_not_require_a_second_intellectual_appetitive_power
    {E F : Type}
    (pleasant arduous : E)
    (commonGood : F)
    (aspect : E → F)
    (faculty : F → E)
    (pleasure : aspect pleasant = commonGood)
    (difficulty : aspect arduous = commonGood) :
    faculty (aspect pleasant) = faculty (aspect arduous) := Aquinas.Prima.distinct_sensory_aspects_share_one_rational_appetite E F pleasant arduous commonGood aspect faculty pleasure difficulty

/-- II-II.162.3, ad 4. Augustine supplies the priority of love among affections. Aquinas uses this to read Prosper’s expression causally. One can love excellence without already presuming superiority on every occasion. -/
theorem naming_a_presumption_by_its_origin_in_love_does_not_identify_the_love_with_the_resulting_act
    {A : Type}
    (lovesExcellence presumes : A → Prop)
    (moderate proud : A)
    (properLove : lovesExcellence moderate)
    (measured : ¬ presumes moderate)
    (movement : lovesExcellence proud ∧ presumes proud) :
    (∃ a, lovesExcellence a ∧ presumes a) ∧ ¬ (∀ a, lovesExcellence a → presumes a) := ⟨⟨proud,movement⟩,fun h => measured (h moderate properLove)⟩

/-- II-II.162.4, arg. 1. The objection assigns errors about God’s gifts to unbelief. The article’s earlier reading of Gregory distinguishes possession from the claim of self-origination. A further question concerns whether the claim is held universally or acted on in this particular case. -/
theorem claiming_a_gift_as_ones_own_can_misstate_its_origin_even_when_the_good_itself_is_real
    {G : Type}
    (possessed received claimsOwn : G → Prop)
    (gift : G)
    (real : possessed gift)
    (source : received gift)
    (selfCredit : claimsOwn gift) :
    ∃ g, possessed g ∧ received g ∧ claimsOwn g := Aquinas.PrideAndItsCausality.a_real_gift_can_be_misjudged_as_to_its_source possessed received claimsOwn gift real source selfCredit

/-- II-II.162.4, arg. 2. The objection forbids assigning one species to two genera. The earlier dispute on boasting gives the transfer premise required when one passes from the origin of a boast to what it directly opposes. -/
theorem assuming_one_classification_for_the_exterior_boast_and_its_interior_motive_would_exclude_a_second_formal_opposition
    {A V : Type}
    (opposed causeOpposed : A → V)
    (act : A)
    (humility truth : V)
    (motive : causeOpposed act = humility)
    (exclusivity : opposed act = causeOpposed act)
    (different : humility ≠ truth) :
    opposed act ≠ truth := Aquinas.ReputationTrueExcellenceAndTheMotiveOfABoastDisputed.the_argument_from_gregory_treats_the_vice_from_which_boasting_arises_as_its_sole_formal_opposition opposed causeOpposed act humility truth motive exclusivity different

/-- II-II.162.4, arg. 3. Ingratitude, self-excuse and presumption supply the apparent omissions. Someone who excuses an actual fault by claiming innocence claims an unpossessed good. This instance suffices to rebut the claim that all three labels lie outside the proposed classes. -/
theorem another_name_for_an_attitude_does_not_show_that_gregory_omitted_its_formal_ground
    {A : Type}
    (offersExcuse claimsMissing classified : A → Prop)
    (excuse : A)
    (exampleGiven : offersExcuse excuse)
    (innocence : claimsMissing excuse)
    (third : ∀ a, claimsMissing a → classified a) :
    ∃ a, offersExcuse a ∧ classified a := ⟨excuse,exampleGiven,third excuse innocence⟩

/-- II-II.162.4, arg. 4. The objection contrasts Gregory’s four species with will, word and deed and Bernard’s twelve degrees. Two actions with identical formal fault can differ by stage, so the criterion for the latter cannot be read directly as a criterion of species. -/
theorem species_of_a_vice_and_stages_of_expressing_it_need_not_be_counted_by_the_same_division
    {A S T : Type}
    (species : A → S)
    (stage : A → T)
    (inward expressed : A)
    (kind : species inward = species expressed)
    (progress : stage inward ≠ stage expressed) :
    ¬ (∀ a b, species a = species b → stage a = stage b) := fun h => progress (h inward expressed kind)

/-- II-II.162.4, ad 1. The reply distinguishes disbelieving the universal doctrine that goods come from God from taking personal credit in a particular choice. True general assent and a contrary personal estimate suffice to separate the two descriptions. -/
theorem a_false_particular_appraisal_can_coexist_with_assent_to_the_universal_teaching_about_gifts
    {P G : Type}
    (acknowledgesUniversal : P → Prop)
    (takesCredit received : P → G → Prop)
    (person : P)
    (gift : G)
    (belief : acknowledgesUniversal person)
    (boast : takesCredit person gift)
    (given : received person gift) :
    ¬ (∀ p g, takesCredit p g → received p g → ¬ acknowledgesUniversal p) := fun h => h person gift boast given belief

/-- II-II.162.4, ad 2. The reply classifies the outward claim in relation to lying and the interior arrogance under pride. The earlier question supplies a habitual false boast without this inward motive, so the two classifications have different conditions. -/
theorem exterior_falsehood_and_interior_arrogance_can_name_different_features_of_boasting
    {A : Type}
    (exteriorFalsehood movedByPride : A → Prop)
    (habitual : A)
    (falseReport : exteriorFalsehood habitual)
    (other : ¬ movedByPride habitual) :
    ¬ (∀ a, exteriorFalsehood a → movedByPride a) := Aquinas.ReputationTrueExcellenceAndTheMotiveOfABoastDisputed.a_habitual_boast_can_occur_without_pride_while_its_assertion_still_exceeds_the_truth exteriorFalsehood movedByPride habitual falseReport other

/-- II-II.162.4, ad 3. Aquinas explicitly connects self-excuse to Gregory’s third class. A known fault is incompatible with the innocence claimed. He also relates ingratitude to the two causal misattributions and presumption chiefly to comparative singularity. -/
theorem self_acquittal_about_a_real_fault_falls_under_claiming_an_innocence_one_lacks
    {A : Type}
    (guilty innocent claimsInnocent : A → Prop)
    (person : A)
    (fact : guilty person)
    (incompatible : ∀ a, guilty a → ¬ innocent a)
    (excuse : claimsInnocent person) :
    ∃ a, claimsInnocent a ∧ ¬ innocent a := ⟨person,excuse,incompatible person fact⟩

open Aquinas.BenedictsTwelveDegreesTheirReversalAndTheDifferentMeasuresOfHumilityDisputed

inductive PrideStage
  | curiosity | levity | foolishMirth | boasting | singularity | arrogance | presumption | defensiveness | feignedConfession | rebellion | license | habitualSin
  deriving DecidableEq

def bernard : List PrideStage :=
  [.curiosity, .levity, .foolishMirth, .boasting, .singularity, .arrogance, .presumption, .defensiveness, .feignedConfession, .rebellion, .license, .habitualSin]

def opposedGrade : PrideStage → Degree
  | .curiosity => .bearing
  | .levity => .measuredSpeech
  | .foolishMirth => .restrainedLaughter
  | .boasting => .waitingToSpeak
  | .singularity => .commonRule
  | .arrogance => .esteemOfOthers
  | .presumption => .lowEstimateOfOwnWork
  | .defensiveness => .confession
  | .feignedConfession => .patience
  | .rebellion => .obedience
  | .license => .settingAsideOwnWill
  | .habitualSin => .remembranceOfGod

theorem bernards_twelve_dispositions_pair_with_the_reversal_of_benedicts_named_grades :
    bernard.map opposedGrade = benedict.reverse := by
  have paired : bernard.map opposedGrade = aquinas := by decide
  exact paired.trans Aquinas.BenedictsTwelveDegreesTheirReversalAndTheDifferentMeasuresOfHumilityDisputed.the_twelve_named_degrees_in_aquinass_objection_reverse_benedicts_order_without_adding_or_losing_a_degree.1

end Aquinas.TheArduousGoodGregorysFourSpeciesAndBernardsTwelveDegreesDisputed
