import Scholasticism.Aquinas.PrudenceAndItsCounterfeits

namespace Aquinas.PrudencePrecepts

/-- II-II.56.1, co.. The Decalogue can contain common precepts whose concrete observance calls for practical judgment even when no separate command about prudence stands among them. -/
theorem general_commands_can_depend_on_prudence_in_their_application
    {C : Type}
    (statedInDecalogue directsPrudence needsPrudence : C → Prop)
    (command : C)
    (law : statedInDecalogue command)
    (application : ∀ c, statedInDecalogue c → needsPrudence c)
    (otherMatter : ¬ directsPrudence command) :
    needsPrudence command ∧ ¬ directsPrudence command := ⟨application command law, otherMatter⟩

/-- II-II.56.2, co.. When deceitful conduct violates what is due to another, the prohibitory law can reach it under the description of injustice. -/
theorem the_injustice_of_deception_can_be_prohibited_in_its_execution
    {A : Type}
    (violatesDue prohibited : A → Prop)
    (executedFraud : A → Prop)
    (act : A)
    (conduct : executedFraud act)
    (injury : ∀ a, executedFraud a → violatesDue a)
    (law : ∀ a, violatesDue a → prohibited a) :
    prohibited act := law act (injury act conduct)

end Aquinas.PrudencePrecepts
