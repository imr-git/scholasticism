theory The_Good_And_The_Person_Who_Helps
  imports Moral_Hope Moral_Passion_Order
begin

lemma loving_the_hoped_for_good_and_coming_to_love_the_helper_are_compatible:
  fixes hopesFor lovesGood :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and relies lovesHelper :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes prospect: "hopesFor p g" and aid: "expectsAid p helper g"
    and attraction: "\<forall>x y. hopesFor x y \<longrightarrow> lovesGood x y"
    and help_rule: "\<forall>x z y. hopesFor x y \<longrightarrow> expectsAid x z y \<longrightarrow> relies x z"
    and affection: "\<forall>x z. relies x z \<longrightarrow> lovesHelper x z"
  shows "(lovesGood p g \<and> lovesHelper p helper) \<and> (relies p helper \<and> hopesFor p g)"
  using loved_good_and_trusted_helper[OF prospect aid attraction help_rule affection] help_rule prospect aid by blast

lemma the_prior_love_in_the_objections_leaves_room_for_a_later_love:
  shows "(stage Love < stage Desire \<and> stage Desire < stage Joy) \<and>
    (\<exists>loveOfGood hopeForAid loveOfHelper :: nat. loveOfGood < hopeForAid \<and> hopeForAid < loveOfHelper \<and> \<not> loveOfHelper < hopeForAid)"
proof -
  have model: "(0 :: nat) < 1 \<and> (1 :: nat) < 2 \<and> \<not> (2 :: nat) < 1" by simp
  show ?thesis using love_desire_enjoyment model by blast
qed

lemma loving_two_people_need_not_give_equal_grounds_of_reliance_on_them:
  fixes loves takesAsReturning relies :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "loves seeker trusted \<and> loves seeker silent" "takesAsReturning seeker trusted"
    "\<And>h. takesAsReturning seeker h \<Longrightarrow> relies seeker h" "\<not> relies seeker silent"
  shows "(loves seeker trusted \<and> relies seeker trusted) \<and> (loves seeker silent \<and> \<not> relies seeker silent) \<and>
    \<not> (\<forall>h. loves seeker h \<longrightarrow> relies seeker h) \<and> trusted \<noteq> silent"
  using assms by blast

lemma the_interlinear_reading_transfers_two_links_of_the_genealogy_under_an_express_interpretation:
  fixes father :: "'p \<Rightarrow> 'p \<Rightarrow> bool" and denotes :: "'p \<Rightarrow> 'v" and prepares :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
  assumes "father abraham isaac" "father isaac jacob"
    "denotes abraham = faith \<and> denotes isaac = hope \<and> denotes jacob = charity"
    "\<And>p q. father p q \<Longrightarrow> prepares (denotes p) (denotes q)"
  shows "prepares faith hope \<and> prepares hope charity"
  using assms by blast

lemma the_two_steps_of_a_genealogy_do_not_identify_parenthood_with_every_ancestral_relation:
  shows "\<exists>immediate :: nat \<Rightarrow> nat \<Rightarrow> bool. immediate 0 1 \<and> immediate 1 2 \<and> \<not> immediate 0 2"
  by (rule exI[of _ "\<lambda>a b. b = Suc a"], simp)

end
