import Scholasticism.Aquinas.SupplementKeys
import Scholasticism.Aquinas.SupplementMarriage
import Scholasticism.Aquinas.SupplementBond
import Scholasticism.Aquinas.SupplementResurrection
import Scholasticism.Aquinas.PetitionAndPrayer
import Scholasticism.Aquinas.MoralAttainment

namespace Aquinas.AssumptionsInTheSupplementPrologues

/-- Supplement 17 prologue. Binding and relaxation are considered with the keys because excommunication and indulgence are annexed to this power. The principal cause and the authority of the minister are distinct. Derivative acts may have their own conditions of exercise. -/
theorem annexing_an_act_to_the_keys_keeps_its_ministerial_exercise_under_the_principal_power {Act Agent Obstacle : Type}
    (christ minister : Agent)
    (obstacle : Obstacle)
    (act : Act)
    (empowers : Agent → Agent → Prop)
    (ministerial principal : Agent → Obstacle → Prop)
    (annexed eligible : Act → Prop)
    (mayExercise : Agent → Act → Prop)
    (passion : principal christ obstacle)
    (office : empowers christ minister)
    (application : ∀ x y f, principal x f → empowers x y → ministerial y f)
    (connection : annexed act)
    (limits : ∀ x a, mayExercise x a → eligible a)
    (outside : ¬ eligible act) :
    ministerial minister obstacle ∧ annexed act ∧ ¬ mayExercise minister act := by
  have key := Aquinas.Supplement.the_ministerial_key_depends_on_christs_principal_causality Agent Obstacle christ minister obstacle empowers ministerial principal passion office application
  exact ⟨key,connection,fun h => outside (limits _ _ h)⟩

/-- Supplement 43 prologue. The compiler calls consent the efficient cause and treats betrothal first. The contractual premise of 45.1 requires present mutual consent for the sacramental union. A promise without that consent witnesses the difference between preparation and the constituted bond. -/
theorem a_pledge_can_precede_the_mutual_consent_that_the_compiler_names_as_cause {Pair : Type}
    (pledge : Pair)
    (promised union contract consents : Pair → Prop)
    (engaged : promised pledge)
    (futureOnly : ¬ consents pledge)
    (sign : ∀ x, union x → contract x)
    (consentRule : ∀ x, contract x → consents x) :
    (promised pledge ∧ ¬ union pledge) ∧ ¬ (∀ x, promised x → union x) := by
  have no : ¬ union pledge := fun h => futureOnly (Aquinas.Supplement.the_contractual_sign_requires_mutual_consent Pair pledge union contract consents h sign consentRule)
  exact ⟨⟨engaged,no⟩,fun all => no (all _ engaged)⟩

/-- Supplement 59 prologue. The heading asserts an impediment from disparity of worship while posing the question of marriage between unbelievers. A pair fulfilling the natural office can be married without sacramental perfection. The obstacle considered at contracting does not dissolve every bond lacking that perfection. -/
theorem disparity_at_contract_and_unbelief_in_an_existing_natural_union_have_different_scope {Couple : Type}
    (pair : Couple)
    (office marriage perfection barredAtContract : Couple → Prop)
    (natural : office pair)
    (enough : ∀ x, office x → marriage x)
    (lacks : ¬ perfection pair)
    (bars : ∀ x, barredAtContract x → ¬ marriage x) :
    (marriage pair ∧ ¬ perfection pair) ∧ ¬ (∀ x, ¬ perfection x → barredAtContract x) := by
  have h := Aquinas.Supplement.natural_marriage_can_be_recognized_without_the_final_sacramental_perfection Couple pair office marriage perfection natural enough lacks
  exact ⟨h,fun all => bars _ (all _ h.2) h.1⟩

/-- Supplement 62 prologue. The compiler explicitly maintains the bond while an impediment supervenes upon the exercise of an existing consummated marriage. The distinction governs the later question about remaining unmarried after separation. -/
theorem the_impediment_to_marital_cohabitation_can_leave_the_exclusive_bond_in_force {Couple : Type}
    (pair : Couple)
    (separated bond free acts : Couple → Prop)
    (apart : separated pair)
    (remains : bond pair)
    (exclusive : ∀ x, bond x → ¬ free x)
    (suspends : ∀ x, separated x → ¬ acts x) :
    (bond pair ∧ ¬ acts pair) ∧ (separated pair ∧ ¬ free pair) := by
  have fixedBond := Aquinas.Supplement.continuing_marriage_excludes_a_new_union_despite_separation Couple pair separated bond free apart remains exclusive
  exact ⟨⟨remains,suspends _ apart⟩,fixedBond⟩

/-- Supplement 69 prologue. The compiler places resurrection after the sacraments by distinguishing death through guilt from bodily death as penalty. A person whose guilt is remitted yet whose mortal condition persists illustrates why the account of sacramental remission leaves room for this second inquiry. -/
theorem remission_of_fault_and_release_from_bodily_death_answer_different_defects {Person : Type}
    (penitent : Person)
    (freedFromGuilt mortal risen : Person → Prop)
    (remitted : freedFromGuilt penitent)
    (stillMortal : mortal penitent)
    (resurrection : ∀ x, risen x → ¬ mortal x) :
    (freedFromGuilt penitent ∧ ¬ risen penitent) ∧ ¬ (∀ x, freedFromGuilt x → risen x) := by
  have later : ¬ risen penitent := fun h => resurrection _ h stillMortal
  exact ⟨⟨remitted,later⟩,fun immediate => later (immediate _ remitted)⟩

/-- Supplement 72 prologue. The compiler explicitly refers to II–II.83 for whether the saints pray for us. Its account from perfected charity and the benefit of the living does not by itself fix which individual requests a saint knows. The new question asks about that knowledge, invocation and being heard. -/
theorem the_prior_proof_of_intercession_leaves_knowledge_of_a_particular_petition_to_be_explained {Person Petition : Type}
    (saint pilgrim : Person)
    (love canBenefit : Person → Prop)
    (willsGood intercedes : Person → Person → Prop)
    (request : Petition)
    (naturallyKnown : Petition → Person → Prop)
    (charity : love saint)
    (helped : canBenefit pilgrim)
    (willing : ∀ x y, love x → canBenefit y → willsGood x y)
    (expresses : ∀ x y, willsGood x y → canBenefit y → intercedes x y)
    (hiddenPetition : ¬ naturallyKnown request saint) :
    intercedes saint pilgrim ∧ ¬ (∀ x y q, intercedes x y → naturallyKnown q x) := by
  have prayer := Aquinas.PetitionAndPrayer.perfected_charity_can_ground_intercession_for_the_living love canBenefit willsGood intercedes saint pilgrim charity helped willing expresses
  exact ⟨prayer,fun all => hiddenPetition (all _ _ _ prayer)⟩

/-- Supplement 79 prologue. Numerical identity, integrity and qualities are investigated for both classes of risen persons. A common condition of identity applies to each restored subject while the distinction between their eventual conditions remains possible. -/
theorem personal_identity_at_resurrection_is_common_without_equating_the_conditions_of_the_risen {Risen : Type}
    (first second : Risen)
    (identical blessed originalPositions : Risen → Prop)
    (both : identical first ∧ identical second)
    (glory : blessed first)
    (different : ¬ blessed second)
    (rearranged : ¬ originalPositions second) :
    (identical first ∧ identical second) ∧ ¬ (∀ x, identical x → blessed x) ∧ ¬ (∀ x, identical x → originalPositions x) := by
  have variation := Aquinas.Supplement.personal_identity_and_the_actual_arrangement_of_parts_are_distinct_questions Risen second identical originalPositions both.2 rearranged
  exact ⟨both,fun all => different (all _ both.2),variation⟩

/-- Supplement 92 prologue. The compiler locates beatitude principally in the vision of the divine essence and calls special crowns ornaments. From I–II.3.8 a satisfied knower of the first cause cannot lack the vision while still seeking it. Distinct special honors can therefore accompany the same essential condition. -/
theorem the_principal_perfection_of_beatitude_has_priority_over_its_special_adornments {Person : Type}
    (first second : Person)
    (knows sees seeks satisfied crowned : Person → Prop)
    (known : knows first ∧ knows second)
    (wonder : ∀ x, knows x → ¬ sees x → seeks x)
    (rest : ∀ x, satisfied x → ¬ seeks x)
    (complete : satisfied first ∧ satisfied second)
    (distinction : crowned first ∧ ¬ crowned second) :
    (sees first ∧ sees second) ∧ ¬ (∀ x, sees x → crowned x) := by
  have h := Aquinas.MoralAttainment.first_cause_must_be_known_in_essence knows sees seeks satisfied first known.1 wonder rest complete.1
  have k := Aquinas.MoralAttainment.first_cause_must_be_known_in_essence knows sees seeks satisfied second known.2 wonder rest complete.2
  exact ⟨⟨h,k⟩,fun all => distinction.2 (all _ k)⟩

end Aquinas.AssumptionsInTheSupplementPrologues
