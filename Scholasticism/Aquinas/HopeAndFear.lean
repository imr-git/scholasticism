import Scholasticism.Aquinas.HopeInItsSubjects

namespace Aquinas.HopeAndFear

/-- II-II.19.1, co.. The fear of separation from God presupposes the goodness of what one would lose and the evil of losing it. -/
theorem fearing_separation_can_presuppose_loving_the_good
    {G E : Type}
    (valued : G → Prop)
    (loses : E → G → Prop)
    (fearedAsLoss : E → Prop)
    (separation : E)
    (divineGood : G)
    (goodness : valued divineGood)
    (loss : loses separation divineGood)
    (danger : ∀ e g, loses e g → valued g → fearedAsLoss e) :
    fearedAsLoss separation := danger separation divineGood loss goodness


/-- Avoidance of punishment and avoidance of offending are separate features.
The first can persist alongside the second. -/
structure Fear where
  penalty : Prop
  offense : Prop

def Mixed (f : Fear) : Prop := f.penalty ∧ f.offense

/-- II-II.19.2, co. Fear that includes both punishment and fault has the mixed character Aquinas attributes here to beginners. -/
theorem fearing_both_penalty_and_offense_excludes_a_penalty_only_description
    (f : Fear) (mixed : Mixed f) : ¬ (f.penalty ∧ ¬ f.offense) :=
  fun penaltyOnly => penaltyOnly.2 mixed.2

/-- II-II.19.3, co.. The fault Aquinas calls worldly fear takes its character from love treating a temporal good as the final end. -/
theorem fear_of_losing_a_worldly_end_inherits_its_disorder
    {F G : Type}
    (finalWorldly : G → Prop)
    (arisesFromLoveOf : F → G → Prop)
    (disordered : F → Prop)
    (fear : F)
    (temporal : G)
    (ultimate : finalWorldly temporal)
    (loss : arisesFromLoveOf fear temporal)
    (root : ∀ f g, arisesFromLoveOf f g → finalWorldly g → disordered f) :
    disordered fear := root fear temporal loss ultimate

/-- II-II.19.4, co.. An agent who avoids punishment for the sake of a higher end supplies a counterexample to identifying all fear of penalty with servility. -/
theorem one_can_avoid_a_penalty_without_treating_it_as_the_chief_evil
    {A : Type}
    (fearsPenalty makesPenaltyChief : A → Prop)
    (person : A)
    (avoidance : fearsPenalty person)
    (subordination : ¬ makesPenaltyChief person) :
    ¬ (∀ x, fearsPenalty x → makesPenaltyChief x) := fun h => subordination (h person avoidance)

/-- II-II.19.5, co.. If the formal objects of servile and filial fear are respectively penalty and fault, distinguishing these evils distinguishes the kinds of fear. -/
theorem penalty_and_offense_distinguish_the_formal_objects_of_fear
    {F E : Type}
    (objectOf : F → E)
    (servile filial : F)
    (penalty fault : E)
    (one : objectOf servile = penalty)
    (other : objectOf filial = fault)
    (evils : penalty ≠ fault) :
    servile ≠ filial := fun h => evils (one.symm.trans ((congrArg objectOf h).trans other))

/-- II-II.19.6, co.. The fact that a person loves God above self excludes treating loss of private good as the greatest evil, even when that person avoids a penalty. -/
theorem a_penalty_can_be_feared_under_charity_as_a_subordinate_evil
    {A : Type}
    (inCharity fearsPenalty makesPenaltyChief : A → Prop)
    (person : A)
    (love : inCharity person)
    (avoidance : fearsPenalty person)
    (ordering : ∀ x, inCharity x → ¬ makesPenaltyChief x) :
    fearsPenalty person ∧ ¬ makesPenaltyChief person := ⟨avoidance, ordering person love⟩

/-- II-II.19.7, co.. Faith supplies intellectual principles of wisdom, while reverential fear initiates its direction of action. -/
theorem a_first_operation_and_a_first_principle_have_different_roles
    {R : Type}
    (suppliesArticles initiatesPractice : R → Prop)
    (faith fear : R)
    (firstPrinciples : suppliesArticles faith)
    (firstOperation : initiatesPractice fear)
    (distinctOffice : ¬ suppliesArticles fear) :
    faith ≠ fear ∧ initiatesPractice fear := ⟨fun h => distinctOffice (h ▸ firstPrinciples), firstOperation⟩

/-- II-II.19.8, co.. A beginning and mature state of filial fear can preserve the same formal object even when their degree of perfection differs. -/
theorem initial_and_perfect_filial_fear_can_differ_only_in_state
    {F E D : Type}
    (objectOf : F → E)
    (degree : F → D)
    (beginning mature : F)
    (filialObject : objectOf beginning = objectOf mature)
    (stages : degree beginning ≠ degree mature) :
    beginning ≠ mature ∧ objectOf beginning = objectOf mature := ⟨fun h => stages (congrArg degree h), filialObject⟩

/-- II-II.19.9, co.. Aquinas understands filial fear as removing the withdrawal that would obstruct an agent receptive to divine motion. -/
theorem reverence_disposes_one_to_be_moved_by_the_spirit
    {A : Type}
    (reveres withdraws disposed : A → Prop)
    (person : A)
    (filial : reveres person)
    (deference : ∀ x, reveres x → ¬ withdraws x)
    (openness : ∀ x, reveres x → ¬ withdraws x → disposed x) :
    disposed person := openness person filial (deference person filial)

/-- II-II.19.10, co.. The two motives can vary in opposite directions as love grows, since deeper adherence increases concern about offense and confidence about reward. -/
theorem greater_love_can_increase_fear_of_offense_while_lowering_fear_of_penalty
    {S : Type}
    (strongerLove greaterFilial lessPenal : S → S → Prop)
    (early late : S)
    (growth : strongerLove late early)
    (reverence : ∀ x y, strongerLove x y → greaterFilial x y)
    (confidence : ∀ x y, strongerLove x y → lessPenal x y) :
    greaterFilial late early ∧ lessPenal late early := ⟨reverence late early growth, confidence late early growth⟩

/-- II-II.19.11, co.. The security of beatitude excludes the anticipated danger on which fear of punishment depends and permits reverence to remain. -/
theorem secure_beatitude_excludes_anxiety_while_preserving_reverence
    {A : Type}
    (secure expectsPenalty reveres : A → Prop)
    (blessed : A)
    (enjoyment : secure blessed)
    (security : ∀ x, secure x → ¬ expectsPenalty x)
    (filial : reveres blessed) :
    reveres blessed ∧ ¬ expectsPenalty blessed := ⟨filial, security blessed enjoyment⟩

/-- II-II.19.12, co.. The reading of poverty of spirit as humility follows when reverence entails submission and submission excludes proud self-magnification. -/
theorem reverent_submission_can_displace_inflated_self_estimation
    {A : Type}
    (reveres submits inflatesSelf : A → Prop)
    (person : A)
    (fear : reveres person)
    (relation : ∀ x, reveres x → submits x)
    (humility : ∀ x, submits x → ¬ inflatesSelf x) :
    ¬ inflatesSelf person := humility person (relation person fear)

end Aquinas.HopeAndFear
