import Scholasticism.Lombard.ConsentAndFreeJudgmentArguments
import Scholasticism.Aquinas.MoralIdentityAndTheAccumulationOfLesserFaults

namespace Aquinas.TheCircumstanceThatSuppliesANewMoralObject

/-- I-II.88.5, arg. 1. In the sermon a long-retained anger and persistent drunkenness appear among the capital faults. The wording leaves open the mechanism by which the qualification matters. -/
theorem the_qualifications_for_anger_and_drunkenness_in_the_sermon_give_two_sufficient_cases_without_making_frequency_the_only_cause
    {A : Type}
    (resentment drink : A)
    (longAnger frequentDrink capital : A → Prop)
    (anger : longAnger resentment)
    (habit : frequentDrink drink)
    (sermonAnger : ∀ a, longAnger a → capital a)
    (sermonDrink : ∀ a, frequentDrink a → capital a) :
    (capital resentment ∧ capital drink) ∧ (∃ a, frequentDrink a ∧ capital a) := ⟨⟨sermonAnger _ anger,sermonDrink _ habit⟩,⟨_,habit,sermonDrink _ habit⟩⟩

/-- I-II.88.5, ad 1. Aquinas varies the object while holding the duration fixed. A grave intended injury with rational consent and a mild irritation with no further grave disorder differ. -/
theorem the_passage_of_time_alone_does_not_equalize_an_anger_consented_to_for_a_grave_wrong_and_an_anger_whose_object_remains_light
    {A : Type}
    (first second : A)
    (duration : A → Nat)
    (graveObject consent grave slightObject added : A → Prop)
    (sameTime : duration first = duration second)
    (choice : graveObject first ∧ consent first)
    (full : ∀ a, graveObject a → consent a → grave a)
    (small : slightObject second ∧ ¬ added second)
    (limit : ∀ a, slightObject a → grave a → added a) :
    (grave first ∧ ¬ grave second) ∧ ¬ (∀ a b, duration a = duration b → (grave a ↔ grave b)) := by
  have g := full _ choice.1 choice.2
  have n := fun h => small.2 (limit _ small.1 h)
  exact ⟨⟨g,n⟩,fun h => n ((h _ _ sameTime).mp g)⟩

/-- I-II.88.5, arg. 2. The objection draws on Lombard II.24. The two inward states can differ in gravity despite the absence of an outward decision in both. -/
theorem the_masters_distinction_between_retained_delight_and_a_sudden_movement_gives_different_verdicts_before_any_external_deed
    {A : Type}
    (indulged sudden : A)
    (dwells firstMovement plans grave : A → Prop)
    (retained : dwells indulged)
    (impulse : firstMovement sudden)
    (master : ∀ a, dwells a → grave a)
    (limit : ∀ a, firstMovement a → ¬ grave a)
    (inward : ¬ plans indulged ∧ ¬ plans sudden) :
    (grave indulged ∧ ¬ grave sudden) ∧ (¬ plans indulged ∧ ¬ plans sudden) := ⟨⟨master _ retained,limit _ impulse⟩,inward⟩

/-- I-II.88.5, ad 2. Apply Lombard’s distinction of retained and resisted thought with no exterior plan. Aquinas makes deliberative approval the relevant delay and limits the grave verdict to a grave object. -/
theorem for_a_grave_object_equal_elapsed_time_can_accompany_different_judgments_depending_on_rational_approval
    {A : Type}
    (retained resisted : A)
    (duration : A → Nat)
    (dwells plans grave approves graveObject : A → Prop)
    (inward : dwells retained)
    (noPlan : ¬ plans retained)
    (chosen : ∀ a, dwells a → grave a)
    (refuses : ¬ approves resisted)
    (accountable : ∀ a, grave a → approves a)
    (sameTime : duration retained = duration resisted)
    (noExterior : ¬ plans resisted)
    (object : graveObject retained ∧ graveObject resisted) :
    (graveObject retained ∧ graveObject resisted) ∧ (grave retained ∧ ¬ grave resisted) ∧ ¬ (∀ a b, duration a = duration b → (grave a ↔ grave b)) := by
  have h := Lombard.the_duration_of_an_unwanted_motion_and_the_choice_to_dwell_on_it_can_be_separated_while_outward_execution_is_absent retained resisted duration dwells plans grave approves inward noPlan chosen refuses accountable sameTime noExterior
  exact ⟨object,h.1,h.2.2⟩

/-- I-II.88.5, arg. 3. The material gift and the completed act have different predicates where the agent gives to display himself. -/
theorem a_generous_material_deed_can_be_vitiated_by_a_further_end_chosen_for_the_sake_of_vainglory
    {A : Type}
    (gift : A)
    (alms seeksDisplay completeGood : A → Prop)
    (material : alms gift)
    (purpose : seeksDisplay gift)
    (inordinate : ∀ a, seeksDisplay a → ¬ completeGood a) :
    (alms gift ∧ ¬ completeGood gift) ∧ ¬ (∀ a, alms a → completeGood a) := by
  have n := inordinate _ purpose
  exact ⟨⟨material,n⟩,fun h => n (h _ material)⟩

/-- I-II.88.5, ad 3. The preceding case depends on a further moral object given by the end sought. -/
theorem a_purpose_can_vitiate_a_materially_good_deed_by_supplying_a_specific_disorder_of_its_own
    {A : Type}
    (gift : A)
    (alms display specificDisorder merelyAccessory : A → Prop)
    (material : alms gift)
    (motive : display gift)
    (specification : ∀ a, display a → specificDisorder a)
    (distinction : ∀ a, merelyAccessory a → ¬ specificDisorder a) :
    (alms gift ∧ specificDisorder gift) ∧ ¬ merelyAccessory gift := by
  have d := specification _ motive
  exact ⟨⟨material,d⟩,fun h => distinction _ h d⟩

/-- I-II.88.5, s. c.. The counterargument preserves the qualification that the feature remains a circumstance of the original species. -/
theorem an_accidental_feature_restricted_to_the_grade_of_its_subject_cannot_on_its_own_exceed_that_grade
    {C : Type}
    (feature : C)
    (remainsWithin exceeds mere : C → Prop)
    (accident : mere feature)
    (limit : ∀ c, mere c → remainsWithin c)
    (disjoint : ∀ c, remainsWithin c → ¬ exceeds c) :
    remainsWithin feature ∧ ¬ exceeds feature := ⟨limit _ accident,disjoint _ (limit _ accident)⟩

/-- I-II.88.5, co.. In the example of adultery the existing opposition to chastity is joined by an opposition to justice. A feature which thus introduces a new specific disorder ceases to be merely accidental. -/
theorem a_feature_that_adds_a_distinct_wrong_against_justice_changes_the_moral_species_when_it_supplies_aversion
    {C : Type}
    (feature : C)
    (mere specific aversion violatesMaritalJustice : C → Prop)
    (wrong : violatesMaritalJustice feature)
    (gravity : ∀ c, violatesMaritalJustice c → aversion c)
    (object : ∀ c, aversion c → specific c)
    (difference : ∀ c, mere c → ¬ specific c) :
    (violatesMaritalJustice feature ∧ specific feature ∧ ¬ mere feature) ∧ ¬ (∀ c, violatesMaritalJustice c → mere c) := by
  have a := gravity _ wrong
  have n := Aquinas.MoralVenialMortal.a_species_changing_condition_exceeds_a_mere_circumstance mere specific aversion feature a object difference
  exact ⟨⟨wrong,object _ a,n⟩,fun h => n (h _ wrong)⟩

end Aquinas.TheCircumstanceThatSuppliesANewMoralObject
