theory Faith_In_The_Institution_And_The_Mode_Of_Bodily_Presence
  imports Object_Of_Faith The_Difference_Between_Consecration_Participation_And_Its_Sign
begin

lemma a_denial_of_eating_under_the_visible_form_yields_a_denial_of_real_presence_only_if_the_visible_mode_is_required:
  fixes gift :: "'g"
    and eatenInOwnForm realGift :: "'g \<Rightarrow> bool"
  assumes "\<not> eatenInOwnForm gift"
    "\<forall> g. realGift g \<longrightarrow> eatenInOwnForm g"
  shows "\<not> realGift gift"
  using assms by blast

lemma the_reality_of_a_body_under_a_visible_sign_does_not_require_the_body_to_present_its_own_visible_form:
  fixes gift :: "'o"
    and species body :: "'r"
    and constitutes realIn :: "'r \<Rightarrow> 'o \<Rightarrow> bool"
    and seen :: "'r \<Rightarrow> bool"
  assumes "constitutes species gift \<and> constitutes body gift"
    "\<forall> r act. constitutes r act \<longrightarrow> realIn r act"
    "seen species \<and> \<not> seen body"
  shows "(realIn species gift \<and> realIn body gift) \<and> species \<noteq> body \<and> \<not> (\<forall> r. realIn r gift \<longrightarrow> seen r)"
  by (rule the_reality_of_the_eucharistic_body_under_a_visible_species_does_not_require_its_own_form_to_appear[where sacrifice=gift and species=species and body=body and constitutes=constitutes and realIn=realIn and seen=seen, OF assms(1-3)])

lemma the_possibility_of_one_local_presence_is_weaker_than_the_requirement_that_visible_presence_be_restricted_to_one_place:
  fixes localCase extendedCase :: "'w"
    and heaven altar :: "'l"
    and present :: "'w \<Rightarrow> 'l \<Rightarrow> bool"
  assumes "altar \<noteq> heaven"
    "present localCase heaven"
    "\<forall> p. present localCase p \<longrightarrow> p = heaven"
    "present extendedCase heaven \<and> present extendedCase altar"
  shows "(\<exists> w. present w heaven \<and> (\<forall> p. present w p \<longrightarrow> p = heaven)) \<and> \<not> (\<forall> w p. present w p \<longrightarrow> p = heaven)"
  using assms by blast

lemma locating_the_visible_human_form_in_heaven_does_not_make_sacramental_presence_at_an_altar_visibly_local:
  fixes heaven altar :: "'l"
    and visibleHuman sacramental :: "'l \<Rightarrow> bool"
  assumes "altar \<noteq> heaven"
    "\<forall> p. visibleHuman p \<longrightarrow> p = heaven"
    "sacramental altar"
  shows "\<not> visibleHuman altar \<and> \<not> (\<forall> p. sacramental p \<longrightarrow> visibleHuman p)"
  by (rule unique_visible_human_location_is_consistent_with_presence_under_another_appearance[where heaven=heaven and altar=altar and visibleHuman=visibleHuman and sacramental=sacramental, OF assms(1-3)])

lemma a_unique_dimensional_location_and_a_present_body_in_heaven_together_exclude_a_second_dimensional_location:
  fixes heaven altar :: "'p"
    and dimensional :: "'p \<Rightarrow> bool"
  assumes "dimensional heaven"
    "\<forall> x y. dimensional x \<longrightarrow> dimensional y \<longrightarrow> x = y"
    "heaven \<noteq> altar"
  shows "\<not> dimensional altar"
  using assms by blast

lemma several_altars_do_not_give_a_second_dimensionally_commensurate_place_to_the_same_body:
  fixes firstAltar secondAltar :: "'p"
    and sacramental dimensionallyLocated :: "'p \<Rightarrow> bool"
  assumes "firstAltar \<noteq> secondAltar"
    "sacramental firstAltar \<and> sacramental secondAltar"
    "\<forall> x y. dimensionallyLocated x \<longrightarrow> dimensionallyLocated y \<longrightarrow> x = y"
  shows "\<not> (\<forall> p. sacramental p \<longrightarrow> dimensionallyLocated p)"
  using assms by blast

lemma gregorys_rebuke_and_the_disciples_attachment_would_exclude_every_bodily_gift_only_if_it_required_visible_access:
  fixes gift :: "'m"
    and requiresVisibleAccess impedes rightful :: "'m \<Rightarrow> bool"
  assumes "requiresVisibleAccess gift"
    "\<forall> m. requiresVisibleAccess m \<longrightarrow> impedes m"
    "\<forall> m. rightful m \<longrightarrow> \<not> impedes m"
  shows "\<not> rightful gift"
  using assms by blast

lemma the_life_giving_word_can_remain_the_same_for_two_listeners_who_receive_it_differently:
  fixes spiritual carnal :: "'p"
    and teaching :: "'w"
    and lifeGiving :: "'w \<Rightarrow> bool"
    and understands benefits :: "'p \<Rightarrow> 'w \<Rightarrow> bool"
  assumes "lifeGiving teaching"
    "understands spiritual teaching"
    "\<not> understands carnal teaching"
    "\<forall> p w. lifeGiving w \<longrightarrow> (benefits p w \<longleftrightarrow> understands p w)"
  shows "lifeGiving teaching \<and> benefits spiritual teaching \<and> \<not> benefits carnal teaching"
  using assms by blast

lemma the_appeal_to_christs_own_declaration_links_faith_in_his_divine_identity_with_his_declaration_about_the_gift:
  fixes claim :: "'c"
    and declares trueOf :: "'c \<Rightarrow> bool"
  assumes "declares claim"
    "\<forall> c. declares c \<longrightarrow> trueOf c"
  shows "declares claim \<and> trueOf claim"
  using assms by blast

lemma the_truth_of_the_eucharistic_assertion_can_be_affirmed_from_divine_testimony_without_sensory_access_to_its_object:
  fixes claim :: "'c"
    and firstTruth :: "'g"
    and believed trueOf seen :: "'c \<Rightarrow> bool"
    and ground :: "'c \<Rightarrow> 'g"
  assumes "believed claim"
    "\<not> seen claim"
    "\<forall> c. believed c \<longrightarrow> ground c = firstTruth"
    "\<forall> c. ground c = firstTruth \<longrightarrow> trueOf c"
  shows "(trueOf claim \<and> \<not> seen claim) \<and> \<not> (\<forall> c. trueOf c \<longrightarrow> seen c)"
proof -
  have exclusion: "\<forall> p. \<not> trueOf p \<longrightarrow> \<not> believed p"
  proof (rule faith_excludes_false[where ground=ground and first_truth=firstTruth])
    show "\<And> p. believed p \<Longrightarrow> ground p = firstTruth" using assms(3) by blast
    show "\<And> p. ground p = firstTruth \<Longrightarrow> trueOf p" using assms(4) by blast
  qed
  from exclusion assms(1,2) show ?thesis by blast
qed

end
