theory The_Fruit_Of_The_Vine_And_The_Sign_Of_The_Joined_People
  imports Wheat_And_The_Two_Customs_Of_Bread
begin

lemma the_water_analogy_would_admit_fruit_drinks_if_every_analogically_named_wine_were_wine_in_the_same_sense:
  fixes fruitDrink :: "'d"
    and calledWine allowed :: "'d \<Rightarrow> bool"
  assumes "calledWine fruitDrink"
    "\<forall> d. calledWine d \<longrightarrow> allowed d"
  shows "allowed fruitDrink"
  using assms by blast

lemma the_name_wine_used_by_resemblance_does_not_extend_the_kind_required_by_the_institution:
  fixes fruitDrink :: "'d"
    and calledWine fromVine allowed :: "'d \<Rightarrow> bool"
  assumes "calledWine fruitDrink"
    "\<not> fromVine fruitDrink"
    "\<forall> d. allowed d \<longrightarrow> fromVine d"
  shows "(calledWine fruitDrink \<and> \<not> allowed fruitDrink) \<and> \<not> (\<forall> d. calledWine d \<longrightarrow> allowed d)"
proof -
  have boundary: "\<not> allowed fruitDrink" by (rule the_source_restricts_wine_in_the_proper_sense_to_the_product_of_the_vine[where drink=fruitDrink and fruitOfVine=fromVine and eucharisticWine=allowed, OF assms(2,3)])
  from boundary assms(1) show ?thesis by blast
qed

lemma vinegar_is_a_counterexample_to_an_origin_only_rule_if_descent_from_the_vine_is_enough:
  fixes vinegar :: "'d"
    and vineOrigin allowed :: "'d \<Rightarrow> bool"
  assumes "vineOrigin vinegar"
    "\<not> allowed vinegar"
  shows "\<not> (\<forall> d. vineOrigin d \<longrightarrow> allowed d)"
  using assms by blast

lemma wine_beginning_to_sour_and_vinegar_are_discriminated_by_the_same_retention_of_kind_argument_as_bread:
  fixes souring vinegar :: "'d"
    and wineKind allowed irreverent :: "'d \<Rightarrow> bool"
  assumes "wineKind souring"
    "irreverent souring"
    "\<not> wineKind vinegar"
    "\<forall> d. wineKind d \<longleftrightarrow> allowed d"
  shows "(allowed souring \<and> irreverent souring) \<and> \<not> allowed vinegar \<and> \<not> (\<forall> d. allowed d \<longrightarrow> \<not> irreverent d)"
  by (rule the_kind_can_remain_in_changed_bread_even_when_the_use_of_it_is_irreverent[where altered=souring and destroyed=vinegar and breadKind=wineKind and validMatter=allowed and usedIrreverently=irreverent, OF assms(1-4)])

lemma prohibiting_grapes_together_with_the_offering_reaches_all_must_only_if_the_prohibition_has_that_scope:
  fixes grapes must :: "'c"
    and prohibited :: "'c \<Rightarrow> bool"
  assumes "prohibited grapes"
    "prohibited grapes \<longrightarrow> prohibited must"
  shows "prohibited must"
  using assms by blast

lemma material_sufficiency_of_must_can_coexist_with_an_ordinary_restriction_on_its_presentation:
  fixes must unripe :: "'d"
    and wineKind allowed ordinarilyOffered canUseInNeed :: "'d \<Rightarrow> bool"
  assumes "wineKind must \<and> \<not> wineKind unripe"
    "\<forall> d. wineKind d \<longleftrightarrow> allowed d"
    "\<not> ordinarilyOffered must"
    "canUseInNeed must"
  shows "(allowed must \<and> \<not> ordinarilyOffered must \<and> canUseInNeed must) \<and> \<not> allowed unripe"
  using assms by blast

lemma johns_true_vine_and_the_earlier_wheat_analogy_support_parallel_signs:
  fixes grain vine :: "'i"
    and christCompared suited :: "'i \<Rightarrow> bool"
  assumes "christCompared grain \<and> christCompared vine"
    "\<forall> x. christCompared x \<longrightarrow> suited x"
  shows "suited grain \<and> suited vine"
  using assms by blast

lemma silence_about_water_in_melchizedeks_gift_excludes_water_only_if_one_figure_lists_every_required_detail:
  fixes water :: "'e"
    and recorded prescribed :: "'e \<Rightarrow> bool"
  assumes "\<not> recorded water"
    "\<forall> x. prescribed x \<longrightarrow> recorded x"
  shows "\<not> prescribed water"
  using assms by blast

lemma the_rock_of_the_desert_supplies_a_water_figure_missing_from_the_record_of_melchizedeks_gifts:
  fixes melchizedek rock :: "'f"
    and water :: "'m"
    and depicts :: "'f \<Rightarrow> 'm \<Rightarrow> bool"
  assumes "\<not> depicts melchizedek water"
    "depicts rock water"
  shows "(\<exists> f. depicts f water) \<and> \<not> (\<forall> m. (\<exists> f. depicts f m) \<longrightarrow> depicts melchizedek m)"
  using assms by blast

lemma distinguishing_sacraments_by_disjoint_material_lists_would_exclude_any_role_for_baptismal_water_in_the_cup:
  fixes baptism eucharist :: "'r"
    and water :: "'m"
    and used :: "'r \<Rightarrow> 'm \<Rightarrow> bool"
  assumes "used baptism water"
    "baptism \<noteq> eucharist"
    "\<forall> x y m. used x m \<longrightarrow> used y m \<longrightarrow> x = y"
  shows "\<not> used eucharist water"
  using assms by blast

lemma one_substance_can_enter_washing_and_refreshment_without_identifying_the_two_sacramental_uses:
  fixes baptism eucharist :: "'r"
    and wash refresh :: "'u"
    and waterUse :: "'r \<Rightarrow> 'u"
  assumes "waterUse baptism = wash"
    "waterUse eucharist = refresh"
    "wash \<noteq> refresh"
  shows "baptism \<noteq> eucharist"
  using assms by metis

lemma symmetry_of_the_two_signs_excludes_a_final_addition_only_if_preparation_must_follow_the_same_order:
  fixes bread cup :: "'m"
    and addedAtOffering :: "'m \<Rightarrow> bool"
  assumes "\<not> addedAtOffering bread"
    "addedAtOffering cup \<longrightarrow> addedAtOffering bread"
  shows "\<not> addedAtOffering cup"
  using assms by blast

lemma water_may_be_present_in_both_offerings_despite_different_times_of_addition:
  fixes bread cup :: "'m"
    and includesWater earlier later :: "'m \<Rightarrow> bool"
  assumes "earlier bread"
    "later cup"
    "\<forall> x. earlier x \<longrightarrow> includesWater x"
    "\<forall> x. later x \<longrightarrow> includesWater x"
  shows "includesWater bread \<and> includesWater cup"
  using assms by blast

lemma the_prescribed_mixed_offering_from_the_alexander_text_excludes_an_unmixed_offering_as_proper_observance:
  fixes plain :: "'c"
    and mixed properlyOffered :: "'c \<Rightarrow> bool"
  assumes "\<not> mixed plain"
    "\<forall> c. properlyOffered c \<longrightarrow> mixed c"
  shows "\<not> properlyOffered plain"
  using assms by blast

lemma the_sign_of_the_church_joined_to_christ_requires_a_different_relation_than_the_sign_of_his_blood:
  fixes plain mixedCup :: "'c"
    and wine water signsBlood signifiesUnion :: "'c \<Rightarrow> bool"
  assumes "wine plain"
    "\<not> water plain"
    "wine mixedCup \<and> water mixedCup"
    "\<forall> c. wine c \<longrightarrow> signsBlood c"
    "\<forall> c. signifiesUnion c \<longleftrightarrow> wine c \<and> water c"
  shows "(signsBlood plain \<and> \<not> signifiesUnion plain) \<and> signifiesUnion mixedCup"
  by (rule the_unmixed_wine_can_signify_the_blood_without_displaying_the_distinct_sign_of_the_people_joined_to_christ[where wineAlone=plain and mixedCup=mixedCup and wine=wine and water=water and signsBlood=signsBlood and signifiesPeopleJoined=signifiesUnion, OF assms(1-5)])

end
