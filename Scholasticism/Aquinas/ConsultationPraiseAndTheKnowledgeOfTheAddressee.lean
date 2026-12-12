import Scholasticism.Aquinas.AnIlluminationAndARequestToLearn

namespace Aquinas.Prima

/-- ST I. 107.3, arg. 1 The limit imposed by omniscience. -/
theorem the_omniscience_of_the_addressee_excludes_giving_him_new_information_about_even_the_speakers_private_purpose
    (Being Truth : Type)
    (god : Being)
    (knows : Being → Truth → Prop)
    (informs : Being → Being → Truth → Prop)
    (omniscience : ∀ t, knows god t)
    (novelty : ∀ a b t, informs a b t → ¬ knows b t)
    : (∀ a t, ¬ informs a god t) ∧ ¬ (∃ a t, informs a god t) := by
  have h := fun a t i => novelty a god t i (omniscience t)
  exact ⟨h,fun x => x.elim (fun a w => w.elim (fun t i => h a t i))⟩

/-- ST I. 107.3, arg. 2 Must every address exclude every other?. -/
theorem always_ordering_ones_praise_to_god_is_compatible_with_also_addressing_a_fellow_angel_on_a_particular_occasion
    (Moment : Type)
    (encounter : Moment)
    (praises speaksToFellow : Moment → Prop)
    (constant : ∀ t, praises t)
    (meeting : speaksToFellow encounter)
    : (∃ t, praises t ∧ speaksToFellow t) ∧ ¬ (∀ t, praises t → ¬ speaksToFellow t) := by
  exact ⟨⟨encounter,constant _,meeting⟩,fun all => all _ (constant _) meeting⟩

/-- ST I. 107.3, s. c. The exchange concerning Jerusalem. -/
theorem the_angels_how_long_and_the_lords_words_of_comfort_form_an_exchange_without_the_angel_breaking_news_to_god
    (Being : Type)
    (angel lord interpreter : Being)
    (asks consoles addresses : Being → Being → Prop)
    (plea : asks angel lord)
    (comfort : consoles lord interpreter)
    (toward : ∀ a b, asks a b → addresses a b)
    (response : ∀ a b, consoles a b → addresses a b)
    : (addresses angel lord ∧ addresses lord interpreter) ∧ (∃ a, asks a lord ∧ addresses a lord) := by
  have h := toward _ _ plea
  exact ⟨⟨h,response _ _ comfort⟩,⟨angel,plea,h⟩⟩

/-- ST I. 107.3, s. c. A genitive and a dative in Zechariah’s citation. -/
theorem the_vocative_in_zechariah_identifies_the_addressee_even_where_the_variant_changes_the_grammatical_relation_of_the_angel_to_god
    (Reading Person : Type)
    (received variant : Reading)
    (lord : Person)
    (recipient : Reading → Person)
    (namesAffiliation : Reading → Prop)
    (vocatives : recipient received = lord ∧ recipient variant = lord)
    (difference : namesAffiliation received ∧ ¬ namesAffiliation variant)
    : recipient received = recipient variant ∧ received ≠ variant ∧ ¬ (∀ a b, recipient a = recipient b → (namesAffiliation a ↔ namesAffiliation b)) := by
  have same := vocatives.1.trans vocatives.2.symm
  exact ⟨same,fun e => difference.2 (e ▸ difference.1),fun all => difference.2 ((all _ _ same).mp difference.1)⟩

/-- ST I. 107.3, co. The pupil addressing the teacher. -/
theorem a_request_for_divine_instruction_can_put_the_addressee_in_the_role_of_teacher_while_the_angel_is_the_one_who_speaks
    (Being Matter : Type)
    (angel god : Being)
    (undertaking : Matter)
    (consults informs addresses : Being → Being → Matter → Prop)
    (knows : Being → Matter → Prop)
    (request : consults angel god undertaking)
    (directed : ∀ a b t, consults a b t → addresses a b t)
    (divine : knows god undertaking)
    (novelty : ∀ a b t, informs a b t → ¬ knows b t)
    : (addresses angel god undertaking ∧ ¬ informs angel god undertaking) ∧ ¬ (∀ a b t, addresses a b t → informs a b t) := by
  have h := address_to_god_can_seek_instruction_without_informing_him Being Matter angel god undertaking consults informs addresses knows request directed divine novelty
  exact ⟨h,fun all => h.2 (all _ _ _ h.1)⟩

/-- ST I. 107.3, co. The voice of wonder. -/
theorem gregorys_angels_praising_the_lamb_express_admiration_of_excellence_that_they_do_not_exhaustively_comprehend
    (Act : Type)
    (praise : Act)
    (beholds admires comprehends audible addresses : Act → Prop)
    (contemplation : beholds praise ∧ admires praise)
    (limitation : ¬ comprehends praise ∧ ¬ audible praise)
    (voice : ∀ a, beholds a → admires a → addresses a)
    : (addresses praise ∧ ¬ comprehends praise ∧ ¬ audible praise) ∧ ¬ (∀ a, addresses a → audible a) := by
  have h := voice _ contemplation.1 contemplation.2
  exact ⟨⟨h,limitation⟩,fun all => limitation.2 (all _ h)⟩

/-- ST I. 107.3, ad 1 Where the new knowledge arises. -/
theorem the_question_which_obtains_an_answer_makes_the_unknown_known_to_its_speaker
    (Person Time : Type)
    (pupil teacher : Person)
    (before after : Time)
    (knows : Person → Time → Prop)
    (pupilLearns : ¬ knows pupil before ∧ knows pupil after)
    (teacherKnows : knows teacher before ∧ knows teacher after)
    : (knows pupil after ∧ knows teacher after) ∧ pupil ≠ teacher ∧ before ≠ after := by
  exact ⟨⟨pupilLearns.2,teacherKnows.2⟩,fun e => pupilLearns.1 (e ▸ teacherKnows.1),fun e => pupilLearns.1 (e ▸ pupilLearns.2)⟩

/-- ST I. 107.3, ad 2 What is continual in angelic prayer?. -/
theorem continual_praise_and_a_consultation_occasioned_by_a_new_task_have_different_time_distributions
    (Time : Type)
    (earlier later : Time)
    (praises newTask consults : Time → Prop)
    (constant : ∀ t, praises t)
    (change : ¬ newTask earlier ∧ newTask later)
    (needsAdvice : ∀ t, consults t ↔ newTask t)
    : (praises earlier ∧ praises later) ∧ (¬ consults earlier ∧ consults later) ∧ ¬ (∀ t, praises t → consults t) := by
  have n := fun h => change.1 ((needsAdvice _).mp h)
  exact ⟨⟨constant _,constant _⟩,⟨n,(needsAdvice _).mpr change.2⟩,fun all => n (all _ (constant _))⟩

end Aquinas.Prima
