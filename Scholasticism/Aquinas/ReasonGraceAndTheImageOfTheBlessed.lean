import Scholasticism.Lombard.ImageSoulAndParadiseArguments
import Scholasticism.Aquinas.TheSealOfLikenessTheRankOfIntellectAndTheTwoFires

namespace Aquinas.Prima

/-- ST I. 93.4, arg. 1 The wording of the objection and of Paul. -/
theorem pauls_ascription_of_glory_to_a_woman_does_not_of_itself_exclude_her_from_the_intellectual_image
    (Person : Type)
    (man woman : Person)
    (rational image : Person → Prop)
    (gloryOf : Person → Person → Prop)
    (paul : gloryOf woman man)
    (mind : rational woman)
    (scope : ∀ x, rational x → image x)
    : (gloryOf woman man ∧ image woman) ∧ ¬ (∀ x y, gloryOf x y → ¬ image x) := by
  have h := scope _ mind
  exact ⟨⟨paul,h⟩,fun each => each _ _ paul h⟩

/-- ST I. 93.4, arg. 2 The comparison in Romans. -/
theorem a_restriction_on_predestined_conformity_to_the_son_excludes_its_universality_without_excluding_the_natural_image
    (Person : Type)
    (subject : Person)
    (human destined conforms capable : Person → Prop)
    (case1 : human subject ∧ ¬ destined subject)
    (implication : ∀ x, conforms x → destined x)
    (nature : ∀ x, human x → capable x)
    : (capable subject ∧ ¬ conforms subject) ∧ ¬ (∀ x, human x → conforms x) := by
  have no : ¬ conforms subject := fun h => case1.2 (implication _ h)
  exact ⟨⟨nature _ case1.1,no⟩,fun all => no (all _ case1.1)⟩

/-- ST I. 93.4, arg. 3 Which likeness sin removes. -/
theorem a_loss_of_moral_likeness_does_not_show_that_a_sinner_has_lost_the_capacity_to_know_and_love_god
    (Person : Type)
    (sinner : Person)
    (sinful moral natural image : Person → Prop)
    (case1 : sinful sinner ∧ natural sinner)
    (loss : ∀ x, sinful x → ¬ moral x)
    (remnant : ∀ x, natural x → image x)
    : (¬ moral sinner ∧ image sinner) ∧ ¬ (∀ x, ¬ moral x → ¬ image x) := by
  have m := loss _ case1.1
  have i := remnant _ case1.2
  exact ⟨⟨m,i⟩,fun all => all _ m i⟩

/-- ST I. 93.4, s. c. What the psalm supplies on Augustine’s reading. -/
theorem the_man_who_walks_in_an_image_while_storing_up_wealth_can_still_possess_reason_while_misdirecting_its_use
    (Person : Type)
    (collector : Person)
    (human image storesVainly ordersWell : Person → Prop)
    (subjectCase : human collector ∧ storesVainly collector)
    (creation : ∀ x, human x → image x)
    (vain : ∀ x, storesVainly x → ¬ ordersWell x)
    : (image collector ∧ ¬ ordersWell collector) ∧ ¬ (∀ x, image x → ordersWell x) := by
  have i := creation _ subjectCase.1
  have o := vain _ subjectCase.2
  exact ⟨⟨i,o⟩,fun all => o (all _ i)⟩

/-- ST I. 93.4, co. The three grades. -/
theorem a_natural_capacity_common_to_every_human_does_not_make_everyone_a_subject_of_gracious_renewal_or_of_perfected_love
    (Person : Type)
    (sinner pilgrim : Person)
    (human capable natural just gracious complete glorious : Person → Prop)
    (capacity : ∀ x, human x → capable x)
    (creation : ∀ x, capable x → natural x)
    (perfection : ∀ x, glorious x → complete x)
    (graceCase : ∀ x, gracious x ↔ just x)
    (subjects : (human sinner ∧ ¬ just sinner) ∧ (human pilgrim ∧ just pilgrim ∧ ¬ complete pilgrim))
    : (∀ x, human x → natural x) ∧ (natural sinner ∧ ¬ gracious sinner) ∧ (gracious pilgrim ∧ ¬ glorious pilgrim) ∧ ¬ (∀ x, human x → glorious x) := by
  have h := the_natural_image_is_universal_while_glory_is_a_further_perfection Person human capable natural complete glorious capacity creation perfection ⟨pilgrim,subjects.2.1,subjects.2.2.2⟩
  exact ⟨h.1,⟨h.1 _ subjects.1.1,fun g => subjects.1.2 ((graceCase _).mp g)⟩,⟨(graceCase _).mpr subjects.2.2.1,fun g => subjects.2.2.2 (perfection _ g)⟩,h.2⟩

/-- ST I. 93.4, co. The gloss’s exemplar and the Summa’s perfected subject. -/
theorem the_same_trinitarian_exemplar_can_be_the_end_of_two_created_minds_even_when_only_one_has_attained_perfected_love
    (Person Model : Type)
    (pilgrim blessed : Person)
    (trinity : Model)
    (exemplar : Person → Model)
    (attained : Person → Prop)
    (common : exemplar pilgrim = trinity ∧ exemplar blessed = trinity)
    (stages : ¬ attained pilgrim ∧ attained blessed)
    : (exemplar pilgrim = exemplar blessed ∧ pilgrim ≠ blessed) ∧ ¬ (∀ x y, exemplar x = exemplar y → (attained x ↔ attained y)) := by
  have model := common.1.trans common.2.symm
  exact ⟨⟨model,fun e => stages.1 (e ▸ stages.2)⟩,fun all => stages.1 ((all _ _ model).mpr stages.2)⟩

/-- ST I. 93.4, co. The direction of the comparison in the gloss. -/
theorem the_exemplar_of_the_whole_trinity_and_the_attained_likeness_in_a_blessed_person_are_distinct_in_the_relation_of_portrayal
    (Subject : Type)
    (trinity likeness human : Subject)
    (created attained : Subject → Prop)
    (inMind madeTo : Subject → Subject → Prop)
    (uncreated : ¬ created trinity)
    (form : madeTo likeness trinity)
    (direction : ∀ x y, madeTo x y → created x)
    (internal : inMind likeness human)
    (glory : attained likeness)
    : (attained likeness ∧ created likeness ∧ likeness ≠ trinity) ∧ (madeTo likeness trinity ∧ ¬ madeTo trinity likeness) := by
  have h := Lombard.the_uncreated_exemplar_and_the_created_likeness_in_the_mind_stand_at_different_ends_of_the_relation_of_portrayal trinity likeness human created inMind madeTo uncreated form direction internal
  exact ⟨⟨glory,h.1.1,h.1.2.2⟩,h.2.1⟩

/-- ST I. 93.4, ad 1 The plural in Genesis and Paul’s explanation. -/
theorem the_plural_recipients_in_genesis_both_bear_the_principal_image_while_a_directed_relation_of_origin_does_not_reverse
    (Person : Type)
    (man woman : Person)
    (human rational image : Person → Prop)
    (fromFirst : Person → Person → Prop)
    (persons : human man ∧ human woman)
    (intellect : ∀ x, human x → rational x)
    (likeness : ∀ x, rational x → image x)
    (genesis : fromFirst woman man)
    (asymmetric : ∀ x y, fromFirst x y → ¬ fromFirst y x)
    : (image man ∧ image woman) ∧ (fromFirst woman man ∧ ¬ fromFirst man woman) ∧ ¬ (∀ x y, image x → image y → (fromFirst x y ↔ fromFirst y x)) := by
  have m := likeness _ (intellect _ persons.1)
  have w := likeness _ (intellect _ persons.2)
  have n := asymmetric _ _ genesis
  exact ⟨⟨m,w⟩,⟨genesis,n⟩,fun all => n ((all _ _ w m).mp genesis)⟩

/-- ST I. 93.4, ad 2 One reply to the second and third objections. -/
theorem the_negation_of_one_acquired_grade_cannot_be_used_to_deny_the_created_capacity_presupposed_by_both
    (Person : Type)
    (person : Person)
    (natural renewed blessed : Person → Prop)
    (survives : natural person)
    (lacks : ¬ renewed person ∧ ¬ blessed person)
    : (natural person ∧ ¬ renewed person ∧ ¬ blessed person) ∧ ¬ (∀ x, natural x → renewed x ∨ blessed x) := by
  exact ⟨⟨survives,lacks⟩,fun each => (each _ survives).elim lacks.1 lacks.2⟩

end Aquinas.Prima
