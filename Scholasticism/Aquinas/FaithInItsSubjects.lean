import Scholasticism.Aquinas.FaithAsVirtue

namespace Aquinas.FaithInItsSubjects

/-- II-II.5.1, co.. Aquinas distinguishes the more manifest knowledge of the first humans and angels from the beatific vision, leaving faith in some unrevealed-by-vision mystery possible. -/
theorem manifest_knowledge_in_one_order_leaves_room_for_an_unseen_mystery
    {C : Type}
    (manifest believed : C → Prop)
    (familiar mystery : C)
    (knowledge : manifest familiar)
    (faith : believed mystery)
    (unseen : ∀ c, believed c → ¬ manifest c) :
    familiar ≠ mystery ∧ ¬ manifest mystery := ⟨fun h => unseen mystery faith (h ▸ knowledge), unseen mystery faith⟩

/-- II-II.5.2, co.. Aquinas attributes assent through compelling signs to demons while withholding the willing adherence praised in the faithful. -/
theorem recognition_of_signs_differs_from_willing_faith
    {A : Type}
    (seesSigns assents lovesTruth praisedFaith : A → Prop)
    (demon : A)
    (evidence : seesSigns demon)
    (inference : ∀ x, seesSigns x → assents x)
    (aversion : ¬ lovesTruth demon)
    (will : ∀ x, praisedFaith x → lovesTruth x) :
    assents demon ∧ ¬ praisedFaith demon := ⟨inference demon evidence, fun h => aversion (will demon h)⟩

/-- II-II.5.3, co.. Deliberate refusal of an acknowledged article conflicts with readiness to follow the one authority on which theological faith rests. -/
theorem obstinate_rejection_of_an_article_breaks_adherence_to_the_common_rule
    {A C : Type}
    (habit : A → Prop)
    (acknowledged : C → Prop)
    (prepared : A → C → Prop)
    (a : A)
    (p : C)
    (article : acknowledged p)
    (rejection : ¬ prepared a p)
    (authority : ∀ x c, habit x → acknowledged c → prepared x c) :
    ¬ habit a := fun h => rejection (authority a p h article)

/-- II-II.5.4, co.. Believers sharing the same formal object can differ in their firmness of assent or readiness of will. -/
theorem one_ground_allows_unequal_firmness_of_participation
    {A G D : Type}
    (ground : A → G)
    (readiness : A → D)
    (a b : A)
    (oneObject : ground a = ground b)
    (degree : readiness a ≠ readiness b) :
    ¬ (∀ x y, ground x = ground y → readiness x = readiness y) := fun h => degree (h a b oneObject)

end Aquinas.FaithInItsSubjects
