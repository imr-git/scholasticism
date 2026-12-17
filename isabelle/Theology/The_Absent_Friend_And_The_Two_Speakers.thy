theory The_Absent_Friend_And_The_Two_Speakers
  imports Moral_Love_Effects
begin

lemma love_of_the_absent_friend_can_seek_company_before_delight_in_company_is_possible:
  fixes loves bond away wants seeks enjoys :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes love: "loves p q" and apart: "away p q"
    and affection: "\<forall>x y. loves x y \<longrightarrow> bond x y"
    and desire: "\<forall>x y. bond x y \<longrightarrow> away x y \<longrightarrow> wants x y"
    and motion: "\<forall>x y. wants x y \<longrightarrow> seeks x y"
    and delight: "\<forall>x y. enjoys x y \<longrightarrow> \<not> away x y"
  shows "bond p q \<and> wants p q \<and> seeks p q \<and> \<not> enjoys p q"
  using affective_union_and_sought_presence[where loves=loves and affectivelyUnited=bond and
    absent=away and desiresPresence=wants and seeksPresence=seeks and p=p and q=q,
    OF love apart affection desire motion] apart desire delight by blast

lemma friends_can_share_a_form_and_have_a_ground_for_goodwill_before_they_live_together:
  fixes has :: "'p \<Rightarrow> 'f \<Rightarrow> bool" and similar goodwill company :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes share: "has p f \<and> has q f"
    and basis: "\<forall>x y z. has x z \<longrightarrow> has y z \<longrightarrow> similar x y"
    and inclines: "\<forall>x y. similar x y \<longrightarrow> goodwill x y" and apart: "\<not> company p q"
  shows "similar p q \<and> goodwill p q \<and> \<not> (\<forall>x y. similar x y \<longrightarrow> company x y)"
  using common_form_disposes_to_benevolence[where has=has and united=similar and
    disposedToGoodwill=goodwill and p=p and q=q and f=f, OF share basis inclines] assms by blast

lemma the_conversation_of_two_friends_cannot_preserve_both_speakers_as_one_individual:
  assumes "p \<noteq> q"
  shows "((who (after p) = p \<and> who (after q) = q) \<longrightarrow> after p \<noteq> after q) \<and>
    (after p = after q \<longrightarrow> who (after p) \<noteq> p \<or> who (after q) \<noteq> q)"
  using assms by metis

lemma one_likeness_shared_by_two_people_need_not_identify_the_person_whose_company_is_sought:
  assumes "imageOf friend = image" "imageOf other = image" "seeksCompany friend" "\<not> seeksCompany other"
  shows "imageOf friend = imageOf other \<and> friend \<noteq> other \<and> \<not> (\<forall>p. imageOf p = image \<longrightarrow> seeksCompany p)"
  using assms by auto

lemma to_will_a_good_exclusively_for_a_friend_preserves_both_objects_of_the_act:
  fixes will :: "'p \<Rightarrow> 'g \<Rightarrow> 'p \<Rightarrow> bool" and lovedGood :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and lovedFriend :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes wish: "will lover gift friend" and only: "\<forall>q. will lover gift q \<longrightarrow> q = friend"
    and distinct: "lover \<noteq> friend"
    and good: "\<forall>p g q. will p g q \<longrightarrow> lovedGood p g"
    and beneficiary: "\<forall>p g q. will p g q \<longrightarrow> lovedFriend p q"
  shows "(lovedGood lover gift \<and> lovedFriend lover friend) \<and> \<not> will lover gift lover"
  using willing_good_for_another_has_two_terms[where willsFor=will and asGood=lovedGood
    and asBeneficiary=lovedFriend and lover=lover and friend=friend and gift=gift,
    OF wish good beneficiary] only distinct by blast

end
