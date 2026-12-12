theory Justice_And_Possession
  imports Justice_And_Bodily_Goods
begin

lemma power_to_use_a_created_thing_does_not_imply_power_over_its_nature:
  fixes humanUse humanGivesNature :: "'g \<Rightarrow> bool"
    and creature :: "'g"
  assumes "humanUse creature"
    "\<not> humanGivesNature creature"
  shows "\<not> (\<forall> g. humanUse g \<longrightarrow> humanGivesNature g)"
  using assms by blast

lemma private_administration_and_common_use_can_coexist:
  fixes privatelyManaged sharedInNeed :: "'g \<Rightarrow> bool"
    and good :: "'g"
  assumes "privatelyManaged good"
    "sharedInNeed good"
  shows "\<not> (\<forall> g. privatelyManaged g \<longrightarrow> \<not> sharedInNeed g)"
  using assms by blast

lemma receiving_anothers_good_with_authorization_excludes_unjust_appropriation:
  fixes possessesAnother authorized unjustAppropriation theft :: "'a \<Rightarrow> bool"
    and deposit :: "'a"
  assumes "possessesAnother deposit"
    "authorized deposit"
    "\<forall> a. authorized a \<longrightarrow> \<not> unjustAppropriation a"
    "\<forall> a. theft a \<longrightarrow> unjustAppropriation a"
  shows "possessesAnother deposit \<and> \<not> theft deposit"
  using assms by blast

lemma ignorance_and_compulsion_are_different_grounds_of_involuntariness:
  fixes reasonForInvoluntary :: "'a \<Rightarrow> 'g"
    and theft robbery :: "'a"
    and ignorance compulsion :: "'g"
  assumes "reasonForInvoluntary theft = ignorance"
    "reasonForInvoluntary robbery = compulsion"
    "ignorance \<noteq> compulsion"
  shows "theft \<noteq> robbery"
  using assms by metis

lemma unauthorized_appropriation_infringes_the_neighbors_due:
  fixes appropriates violatesDue :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and rightful :: "'a \<Rightarrow> bool"
    and act :: "'a"
    and owner :: "'p"
  assumes "appropriates act owner"
    "\<forall> a p. appropriates a p \<longrightarrow> violatesDue a p"
    "\<forall> a p. rightful a \<longrightarrow> \<not> violatesDue a p"
  shows "\<not> rightful act"
  using assms by blast

lemma injury_to_the_neighbor_conflicts_with_charitys_willing_the_neighbors_good:
  fixes theft harmsProperty :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and contraryToCharity :: "'a \<Rightarrow> bool"
    and act :: "'a"
    and person :: "'p"
  assumes "theft act person"
    "\<forall> a p. theft a p \<longrightarrow> harmsProperty a p"
    "\<forall> a p. harmsProperty a p \<longrightarrow> contraryToCharity a"
  shows "contraryToCharity act"
  using assms by blast

lemma private_title_does_not_cancel_a_duty_of_aid_in_extreme_need:
  fixes privateTitle surplus :: "'g \<Rightarrow> bool"
    and extremeNeed :: "'p \<Rightarrow> bool"
    and owedForRelief :: "'g \<Rightarrow> 'p \<Rightarrow> bool"
    and goods :: "'g"
    and neighbor :: "'p"
  assumes "privateTitle goods"
    "surplus goods"
    "extremeNeed neighbor"
    "\<forall> g p. surplus g \<longrightarrow> extremeNeed p \<longrightarrow> owedForRelief g p"
  shows "privateTitle goods \<and> owedForRelief goods neighbor"
  using assms by blast

lemma public_office_does_not_make_an_unjust_seizure_just:
  fixes officialTaking violatesDue owesReturn :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "officialTaking act"
    "violatesDue act"
    "\<forall> a. violatesDue a \<longrightarrow> owesReturn a"
  shows "\<exists> a. officialTaking a \<and> owesReturn a"
  using assms by blast

lemma an_added_injury_to_the_person_can_distinguish_two_losses_of_property:
  fixes losesProperty suffersPersonalInjury :: "'a \<Rightarrow> bool"
    and violentTaking :: "'a"
  assumes "losesProperty violentTaking"
    "suffersPersonalInjury violentTaking"
  shows "\<not> (\<forall> a. losesProperty a \<longrightarrow> \<not> suffersPersonalInjury a)"
  using assms by blast

end
