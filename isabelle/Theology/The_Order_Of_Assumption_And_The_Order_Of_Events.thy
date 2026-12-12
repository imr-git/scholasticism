theory The_Order_Of_Assumption_And_The_Order_Of_Events
  imports Order_Of_Assumption
begin

lemma augustines_whole_man_includes_the_rational_principle_through_which_the_body_belongs_to_the_assumed_humanity:
  fixes soul body :: "'k"
    and taken :: "'k \<Rightarrow> bool"
    and through :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
    and wholeTaken :: "bool"
  assumes "taken soul"
    "through body soul"
    "\<forall> x y. through x y \<longrightarrow> taken y \<longrightarrow> taken x"
    "taken soul \<longrightarrow> taken body \<longrightarrow> wholeTaken"
  shows "(taken soul \<and> taken body) \<and> wholeTaken"
  using assms by (metis)

lemma taking_the_soul_as_a_middle_term_implies_earlier_assumption_only_if_the_order_of_mediation_is_temporal:
  fixes soul flesh :: "'k"
    and mediates earlier :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "mediates soul flesh"
    "\<forall> x y. mediates x y \<longrightarrow> earlier x y"
  shows "earlier soul flesh"
  using assms by (metis)

lemma the_name_christ_cannot_derive_from_a_hypothetical_prior_union_of_the_mind_if_that_union_begins_in_the_incarnation:
  fixes priorToIncarnation mindUnited namedForUnion :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. priorToIncarnation t \<longrightarrow> \<not> mindUnited t"
    "\<forall> t. namedForUnion t \<longrightarrow> mindUnited t"
  shows "\<not> (\<exists> t. priorToIncarnation t \<and> namedForUnion t)"
  using assms by (metis)

lemma a_soul_can_mediate_in_nature_while_sharing_the_fleshs_time_of_assumption:
  fixes soul flesh :: "'k"
    and atTime :: "'k \<Rightarrow> 't"
    and before :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and mediates :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "mediates soul flesh"
    "atTime soul = atTime flesh"
    "\<forall> t. \<not> before t t"
  shows "mediates soul flesh \<and> \<not> (\<forall> x y. mediates x y \<longrightarrow> before (atTime x) (atTime y))"
  using assms by (metis)

lemma the_same_first_instant_for_flesh_of_the_word_and_rationally_animated_flesh_excludes_either_priority:
  fixes wordFlesh animated incarnation :: "'t"
    and earlier :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "wordFlesh = incarnation"
    "animated = incarnation"
    "\<forall> t. \<not> earlier t t"
  shows "wordFlesh = animated \<and> \<not> earlier wordFlesh animated \<and> \<not> earlier animated wordFlesh"
  using assms by (metis)

lemma priority_of_parts_to_their_composite_reaches_the_end_of_assumption_only_if_the_two_unions_are_identified:
  fixes naturalUnion personalEnd :: "'u"
    and partsPresupposed :: "'u \<Rightarrow> bool"
  assumes "partsPresupposed naturalUnion"
    "naturalUnion = personalEnd"
  shows "partsPresupposed personalEnd"
  using assms by (metis)

lemma humanity_can_be_an_immediate_term_of_the_personal_union_while_soul_and_body_are_constituents_of_that_term:
  fixes soul flesh humanity deity :: "'k"
    and immediate :: "'k \<Rightarrow> bool"
    and constituent reachesThrough :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "immediate humanity \<and> immediate deity"
    "constituent soul humanity \<and> constituent flesh humanity"
    "\<forall> p w. constituent p w \<longrightarrow> immediate w \<longrightarrow> reachesThrough p w"
  shows "immediate deity \<and> reachesThrough soul humanity \<and> reachesThrough flesh humanity"
  using assms by (metis)

lemma distinguishing_the_union_of_parts_from_the_end_of_assumption_blocks_the_transfer_of_the_parts_priority:
  fixes partsUnion personalEnd :: "'u"
    and constitutesNature personal :: "'u \<Rightarrow> bool"
  assumes "constitutesNature partsUnion"
    "personal personalEnd"
    "\<forall> u. constitutesNature u \<longrightarrow> \<not> personal u"
  shows "partsUnion \<noteq> personalEnd \<and> \<not> (\<forall> u. constitutesNature u \<longrightarrow> personal u)"
  using assms by (metis)

lemma an_accidental_perfection_of_the_soul_cannot_formally_constitute_a_union_in_personal_subsistence:
  fixes grace :: "'g"
    and union :: "'u"
    and accidentalGift :: "'g \<Rightarrow> bool"
    and accidentalUnion personal :: "'u \<Rightarrow> bool"
    and formalMeans :: "'g \<Rightarrow> 'u \<Rightarrow> bool"
  assumes "accidentalGift grace"
    "personal union"
    "\<forall> u. personal u \<longrightarrow> \<not> accidentalUnion u"
    "\<forall> g u. accidentalGift g \<longrightarrow> formalMeans g u \<longrightarrow> accidentalUnion u"
  shows "\<not> formalMeans grace union"
  using assms by (metis)

end
