import Scholasticism.Lombard.ResurrectionMemoryAndSuffragesArguments
import Scholasticism.Aquinas.TheChildOfClassicianusAndTheGiftToCommonNature

namespace Aquinas.TheLivingAtTheComingAndTheTwoBirths

/-- I-II.81.3, arg. 1. The objector takes 1 Thessalonians 4:15 to exclude intervening death for the living at the coming. It also treats an incurred penalty as incapable of remission. -/
theorem the_continuing_life_of_some_at_the_coming_would_exclude_their_inherited_liability_only_if_every_penalty_were_executed
    {P : Type}
    (living : P)
    (ordinaryLine dies liable : P → Prop)
    (reading : ordinaryLine living ∧ ¬ dies living)
    (execution : ∀ p, liable p → dies p) :
    (ordinaryLine living ∧ ¬ liable living) ∧ ¬ (∀ p, ordinaryLine p → liable p) := by
  have n := fun h => reading.2 (execution _ h)
  exact ⟨⟨reading.1,n⟩,fun all => n (all _ reading.1)⟩

/-- I-II.81.3, ad 1. Aquinas favors the brief death. On the other interpretation he retains the liability while allowing its remission. Jerome reports several interpreters and Lombard declines to determine their dispute. -/
theorem the_two_readings_of_the_living_at_the_coming_allow_either_a_brief_death_or_a_waived_execution_of_the_ordinary_liability
    {R : Type}
    (brief immediate : R)
    (immortal dies owesDeath waived : R → Prop)
    (through : immortal brief ∧ dies brief)
    (without : immortal immediate ∧ ¬ dies immediate)
    (debt : owesDeath immediate)
    (remits : ∀ r, owesDeath r → ¬ dies r → waived r) :
    (immortal brief ∧ immortal immediate) ∧ (owesDeath immediate ∧ waived immediate) ∧ ¬ (∀ r, immortal r → dies r) := by
  have p := Lombard.ambroses_momentary_death_and_jeromes_immediate_change_agree_on_immortality_while_disagreeing_about_the_interval brief immediate immortal dies through without
  exact ⟨p.1,⟨debt,remits _ debt without.2⟩,p.2.1⟩

/-- I-II.81.3, arg. 2. The objection applies the rule that a person cannot give what they lack to the baptized parent’s present state of liability. -/
theorem baptismal_remission_would_exclude_transmission_only_if_a_parent_transmitted_the_condition_in_the_same_respect_as_it_was_remitted
    {P : Type}
    (parent : P)
    (personallyLiable transmits : P → Prop)
    (baptism : ¬ personallyLiable parent)
    (sameRespect : ∀ p, transmits p → personallyLiable p) :
    ¬ transmits parent := fun h => baptism (sameRespect _ h)

/-- I-II.81.3, ad 2. The reply distinguishes renewal of the mind from a remaining fomes affecting the lower powers and body. Aquinas appeals to the latter respect in his account of generation. -/
theorem remission_of_parental_guilt_and_a_remaining_disorder_of_the_generative_nature_have_different_subjects_of_predication
    {P : Type}
    (parent : P)
    (regenerated liable retainsDisorder generatesInThatRespect : P → Prop)
    (baptism : regenerated parent)
    (remission : ∀ p, regenerated p → ¬ liable p)
    (remainder : retainsDisorder parent)
    (nature : ∀ p, retainsDisorder p → generatesInThatRespect p) :
    (regenerated parent ∧ ¬ liable parent ∧ generatesInThatRespect parent) ∧ ¬ (∀ p, generatesInThatRespect p → liable p) := by
  have n := remission _ baptism
  have g := nature _ remainder
  exact ⟨⟨baptism,n,g⟩,fun all => n (all _ g)⟩

/-- I-II.81.3, arg. 3. The objection moves from Romans 5’s comparison of the gift and the transgression to an inclusion of recipient sets. -/
theorem the_greater_value_of_christs_gift_would_restrict_the_scope_of_adams_injury_only_if_greater_value_entailed_coverage_of_every_person_reached_by_the_lesser
    {P : Type}
    (person : P)
    (receivesGift bearsInjury : P → Prop)
    (giftGreater : Prop)
    (romans : giftGreater)
    (nonrecipient : ¬ receivesGift person)
    (coverage : giftGreater → ∀ p, bearsInjury p → receivesGift p) :
    ¬ bearsInjury person := fun h => nonrecipient (coverage romans _ h)

/-- I-II.81.3, ad 3. Aquinas interprets Romans 5 through ordinary descent from Adam and spiritual birth through faith and baptism. The latter concerns also actual sins and entrance into glory. -/
theorem the_comparison_of_the_two_births_preserves_universality_in_each_domain_while_rebirth_in_christ_has_further_effects
    {P : Type}
    (reborn : P)
    (adamLine christianBirth inherited receivesGrace actualRemitted orderedToGlory : P → Prop)
    (origins : ∀ p, adamLine p → inherited p)
    (newBirth : ∀ p, christianBirth p → receivesGrace p)
    (person : christianBirth reborn)
    (reach : ∀ p, receivesGrace p → actualRemitted p ∧ orderedToGlory p) :
    (∀ p, adamLine p → inherited p) ∧ (∀ p, christianBirth p → receivesGrace p) ∧ (actualRemitted reborn ∧ orderedToGlory reborn) := ⟨origins,newBirth,reach _ (newBirth _ person)⟩

/-- I-II.81.3, s. c.. Aquinas cites Romans 5:12 in its Latin form about the one in whom all sinned, linking death and participation in Adam. The inference retains the stated scope of all. -/
theorem pauls_universal_statement_about_death_in_the_adamic_reading_gives_a_universal_consequence_over_the_corresponding_class
    {P : Type}
    (relevant deathPassed participated : P → Prop)
    (paul : ∀ p, relevant p → deathPassed p ∧ participated p) :
    (∀ p, relevant p → deathPassed p) ∧ (∀ p, relevant p → participated p) := ⟨fun p r => (paul p r).1,fun p r => (paul p r).2⟩

/-- I-II.81.3, co.. Aquinas states the Catholic premise with an express exception for Christ. The extension of the bodily-member analogy ranges over those moved by Adam in the specified mode of generation. -/
theorem the_domain_of_adamic_generation_explains_the_qualified_universality_of_inheritance_and_the_christological_exception
    {P : Type}
    (christ : P)
    (generative receivesNature inherits ordinary : P → Prop)
    (domain : ∀ p, generative p → receivesNature p)
    (transmitted : ∀ p, receivesNature p → inherits p)
    (others : ∀ p, ordinary p → generative p)
    (exempt : ¬ inherits christ) :
    (∀ p, ordinary p → inherits p) ∧ (¬ generative christ ∧ ¬ (∀ p, inherits p)) := by
  have r := Aquinas.MoralOriginalTransmission.transmission_extends_to_the_domain_of_generation generative receivesNature inherits domain transmitted
  exact ⟨fun p h => r p (others p h),fun h => exempt (r _ h),fun all => exempt (all _)⟩

end Aquinas.TheLivingAtTheComingAndTheTwoBirths
