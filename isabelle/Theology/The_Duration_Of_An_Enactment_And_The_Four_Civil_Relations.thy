theory The_Duration_Of_An_Enactment_And_The_Four_Civil_Relations
  imports The_Two_Conditions_Of_Judicial_Law_And_The_Senses_Of_Exodus
begin

lemma wisdoms_predicate_of_justice_reaches_a_particular_statute_only_through_a_further_rule_transferring_permanence:
  fixes justice :: "'v"
    and statute :: "'p"
    and perpetual immortal :: "'v \<Rightarrow> bool"
    and executes :: "'p \<Rightarrow> 'v \<Rightarrow> bool"
    and alwaysBinding :: "'p \<Rightarrow> bool"
  assumes "perpetual justice \<and> immortal justice"
    "executes statute justice"
    "\<forall> p v. executes p v \<longrightarrow> perpetual v \<longrightarrow> alwaysBinding p"
  shows "immortal justice \<and> alwaysBinding statute"
  using assms by blast

lemma a_continuing_obligation_of_justice_is_compatible_with_a_changed_determination_for_a_new_condition:
  fixes before after :: "'s"
    and ordinance :: "'p"
    and owesJustice :: "'s \<Rightarrow> bool"
    and suited binding :: "'p \<Rightarrow> 's \<Rightarrow> bool"
  assumes "\<forall> s. owesJustice s"
    "suited ordinance before \<and> \<not> suited ordinance after"
    "binding ordinance before"
    "\<forall> p s. binding p s \<longrightarrow> suited p s"
  shows "(owesJustice before \<and> owesJustice after) \<and> (binding ordinance before \<and> \<not> binding ordinance after) \<and> \<not> (\<forall> p. binding p before \<longrightarrow> binding p after)"
  using assms by blast

lemma the_greater_stability_of_divine_institution_would_imply_perpetuity_if_the_comparison_started_from_an_unconditional_human_perpetuity:
  fixes human divine :: "'p"
    and moreStable :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and perpetual :: "'p \<Rightarrow> bool"
  assumes "moreStable divine human"
    "perpetual human"
    "\<forall> p q. moreStable p q \<longrightarrow> perpetual q \<longrightarrow> perpetual p"
  shows "perpetual divine"
  using assms by blast

lemma a_rule_suited_to_one_distribution_of_offices_need_not_suit_a_regime_with_a_different_governing_body:
  fixes democracy oligarchy :: "'s"
    and officeRule :: "'p"
    and peopleGovern :: "'s \<Rightarrow> bool"
    and fits :: "'p \<Rightarrow> 's \<Rightarrow> bool"
  assumes "peopleGovern democracy \<and> \<not> peopleGovern oligarchy"
    "fits officeRule democracy"
    "\<forall> s. fits officeRule s \<longrightarrow> peopleGovern s"
  shows "(fits officeRule democracy \<and> \<not> fits officeRule oligarchy) \<and> \<not> (\<forall> p. fits p democracy \<longrightarrow> fits p oligarchy)"
  using assms by blast

lemma efficacy_for_equitable_relations_and_inability_to_perfect_conscience_apply_to_different_legal_ends_in_the_objection_from_hebrews:
  fixes rite civilRule :: "'r"
    and conscience equity :: "'e"
    and achieves :: "'r \<Rightarrow> 'e \<Rightarrow> bool"
    and binding :: "'r \<Rightarrow> bool"
  assumes "\<not> achieves rite conscience"
    "achieves civilRule equity"
    "\<forall> r. achieves r equity \<longrightarrow> binding r"
  shows "(\<not> achieves rite conscience \<and> achieves civilRule equity) \<and> binding civilRule"
  using assms by blast

lemma a_rule_that_marked_off_one_people_could_have_served_equity_there_without_remaining_the_measure_of_membership_in_christ:
  fixes former inChrist :: "'s"
    and ordinance :: "'r"
    and distinctMembership :: "'s \<Rightarrow> bool"
    and ordersEquitably bindsAsFormer :: "'r \<Rightarrow> 's \<Rightarrow> bool"
  assumes "distinctMembership former \<and> ordersEquitably ordinance former"
    "\<not> distinctMembership inChrist"
    "\<forall> r s. bindsAsFormer r s \<longrightarrow> distinctMembership s"
  shows "ordersEquitably ordinance former \<and> \<not> bindsAsFormer ordinance inChrist \<and> former \<noteq> inChrist"
  using assms by metis

lemma the_transfer_from_aaron_to_christ_reaches_the_civil_rules_under_the_reading_of_hebrews_that_transfers_the_whole_law:
  fixes rule :: "'p"
    and officeTransferred wholeLawTransferred :: "bool"
    and belonged bindingAsBefore :: "'p \<Rightarrow> bool"
  assumes "officeTransferred"
    "officeTransferred \<longrightarrow> wholeLawTransferred"
    "belonged rule"
    "\<forall> p. wholeLawTransferred \<longrightarrow> belonged p \<longrightarrow> \<not> bindingAsBefore p"
  shows "wholeLawTransferred \<and> \<not> bindingAsBefore rule"
  using assms by blast

lemma a_new_enactment_can_bind_without_renewing_the_old_polity_while_an_assertion_of_mosaic_authority_presupposes_that_polity:
  fixes statute :: "'p"
    and currentMosaic enacted binds assertsOldOrder falselyProfesses :: "'p \<Rightarrow> bool"
    and earlierOrderEndures :: "bool"
  assumes "\<not> currentMosaic statute"
    "enacted statute"
    "\<forall> p. enacted p \<longrightarrow> binds p"
    "\<forall> p. assertsOldOrder p \<longrightarrow> (\<not> earlierOrderEndures \<longrightarrow> falselyProfesses p)"
    "\<not> earlierOrderEndures"
  shows "(binds statute \<and> \<not> currentMosaic statute) \<and> (assertsOldOrder statute \<longrightarrow> falselyProfesses statute) \<and> \<not> (\<forall> p. binds p \<longrightarrow> currentMosaic p)"
proof -
  note valid = particular_judicial_content_can_be_reenacted_under_new_authority[where currentlyMosaic=currentMosaic and newlyEnacted=enacted and currentlyBinding=binds and p=statute, OF assms(1-3)]
  from valid assms(4,5) show ?thesis by blast
qed

lemma a_classification_with_a_distinct_class_for_each_transaction_would_need_as_many_classes_as_there_are_transactions:
  fixes group :: "'c \<Rightarrow> 'k"
    and distinctClasses :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "\<forall> x y. x \<noteq> y \<longrightarrow> distinctClasses x y"
    "\<forall> x y. distinctClasses x y \<longrightarrow> group x \<noteq> group y"
  shows "\<forall> x y. group x = group y \<longrightarrow> x = y"
  using assms by metis

lemma classifying_each_judicial_determination_by_its_parent_command_would_force_the_same_division_only_if_no_second_basis_of_classification_were_allowed:
  fixes first second :: "'p"
    and parent :: "'p \<Rightarrow> 'c"
    and moralClass :: "'c \<Rightarrow> 'k"
    and judicialClass :: "'p \<Rightarrow> 'k"
  assumes "parent first = parent second"
    "\<forall> p. judicialClass p = moralClass (parent p)"
  shows "judicialClass first = judicialClass second"
  using assms by metis

lemma sharing_a_moral_end_does_not_force_two_instituted_rules_relating_different_parties_to_have_the_same_judicial_class:
  fixes civic household :: "'p"
    and parent :: "'p \<Rightarrow> 'c"
    and relation group :: "'p \<Rightarrow> 'r"
  assumes "parent civic = parent household"
    "relation civic \<noteq> relation household"
    "\<forall> p. group p = relation p"
  shows "(parent civic = parent household \<and> group civic \<noteq> group household) \<and> \<not> (\<forall> x y. parent x = parent y \<longrightarrow> group x = group y)"
  using assms by metis

lemma the_missing_names_of_civil_subclasses_would_exclude_a_division_only_if_a_division_required_express_titles:
  fixes civil ritual :: "'c"
    and hasTitles divisible :: "'c \<Rightarrow> bool"
  assumes "hasTitles ritual \<and> \<not> hasTitles civil"
    "\<forall> c. divisible c \<longrightarrow> hasTitles c"
  shows "hasTitles ritual \<and> \<not> divisible civil"
  using assms by blast

lemma the_purposes_of_selecting_officers_and_receiving_strangers_disclose_a_division_even_without_statutory_names_for_its_classes:
  fixes appointment hospitality :: "'p"
    and publicOffice guest :: "'k"
    and subject :: "'p \<Rightarrow> 'k"
    and titlesExplicit :: "bool"
  assumes "subject appointment = publicOffice \<and> subject hospitality = guest"
    "publicOffice \<noteq> guest"
    "\<not> titlesExplicit"
  shows "subject appointment \<noteq> subject hospitality \<and> \<not> (subject appointment \<noteq> subject hospitality \<longrightarrow> titlesExplicit)"
  using assms by metis

lemma the_practical_order_of_the_law_requires_at_least_one_distinction_between_the_positions_it_assigns:
  fixes ruler subject :: "'p"
    and precedes :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "precedes ruler subject"
    "\<forall> p. \<not> precedes p p"
  shows "ruler \<noteq> subject \<and> (\<exists> x y. x \<noteq> y \<and> precedes x y)"
  using assms by metis

datatype judicial_relation = PublicAuthority | FellowCitizen | ExternalRelation | HouseholdRelation
datatype civil_matter = AppointOffice | HonorOffice | Purchase | Adjudicate | ReceiveGuest | PublicDealingsAbroad | ParentalCare | MarriedLife
fun judicial_relation_of :: "civil_matter \<Rightarrow> judicial_relation" where
  "judicial_relation_of AppointOffice = PublicAuthority"
| "judicial_relation_of HonorOffice = PublicAuthority"
| "judicial_relation_of Purchase = FellowCitizen"
| "judicial_relation_of Adjudicate = FellowCitizen"
| "judicial_relation_of ReceiveGuest = ExternalRelation"
| "judicial_relation_of PublicDealingsAbroad = ExternalRelation"
| "judicial_relation_of ParentalCare = HouseholdRelation"
| "judicial_relation_of MarriedLife = HouseholdRelation"

lemma all_four_civil_relations_have_representatives_and_a_single_relation_can_order_distinct_enactments:
  "(\<forall> k. \<exists> m. judicial_relation_of m = k) \<and>
   (judicial_relation_of AppointOffice = judicial_relation_of HonorOffice \<and> AppointOffice \<noteq> HonorOffice) \<and>
   judicial_relation_of Purchase \<noteq> judicial_relation_of ReceiveGuest \<and>
   judicial_relation_of ReceiveGuest \<noteq> judicial_relation_of ParentalCare"
proof -
  have all: "\<forall> k. \<exists> m. judicial_relation_of m = k"
    by (metis judicial_relation.exhaust judicial_relation_of.simps(1,3,5,7))
  with all show ?thesis by simp
qed

lemma indefinitely_many_transactions_can_be_assigned_to_a_single_relation_without_exhausting_the_other_three:
  "(\<forall> i :: nat. \<exists> j :: nat. i < j \<and> (j, Purchase) \<noteq> (i, Purchase) \<and>
       judicial_relation_of (snd (j, Purchase)) = FellowCitizen) \<and>
    judicial_relation_of ReceiveGuest \<noteq> judicial_relation_of Purchase"
  proof -
  have unbounded: "\<forall> i :: nat. \<exists> j :: nat. i < j \<and> j \<noteq> i"
  proof
    fix i :: nat
    show "\<exists> j :: nat. i < j \<and> j \<noteq> i" by (rule exI[where x="Suc i"], simp)
  qed
  from unbounded show ?thesis by simp
qed

end
