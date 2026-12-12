import Scholasticism.Aquinas.DressAndIntention

namespace Aquinas.PreceptsOfTemperance

/-- II-II.170.1, co.. Aquinas reads the selection in the Decalogue through the end of charity and the wrong done to a neighbor in adultery. -/
theorem an_offense_against_a_marital_bond_has_a_direct_relation_to_neighbor_love
    {A : Type}
    (violatesMaritalBond injuresNeighbor directlyConcernsCharity : A → Prop)
    (adultery : A)
    (bond : violatesMaritalBond adultery)
    (injury : ∀ a, violatesMaritalBond a → injuresNeighbor a)
    (precept : ∀ a, injuresNeighbor a → directlyConcernsCharity a) :
    directlyConcernsCharity adultery := precept adultery (injury adultery bond)

/-- II-II.170.2, co.. A prohibition of dishonoring parents can concern the effects of anger or pride even where their inner movements are not expressly named. -/
theorem a_precept_about_an_effect_can_indirectly_concern_an_inner_vice
    {A E : Type}
    (leadsTo : A → E → Prop)
    (prohibited : E → Prop)
    (indirectlyCovered : A → Prop)
    (vice : A)
    (dishonor : E)
    (consequence : leadsTo vice dishonor)
    (precept : prohibited dishonor)
    (relation : ∀ a e, leadsTo a e → prohibited e → indirectlyCovered a) :
    indirectlyCovered vice := relation vice dishonor consequence precept

end Aquinas.PreceptsOfTemperance
