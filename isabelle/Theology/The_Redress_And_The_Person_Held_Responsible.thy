theory The_Redress_And_The_Person_Held_Responsible
  imports The_Passions_That_Meet_In_Anger Moral_Love Redress_And_Intention
begin

datatype object_regard = SimpleLiking | SimpleAversion | FriendlyRegard | HostileRegard | AngryRegard

fun explicit_aspects :: "object_regard \<Rightarrow> valence \<times> valence option" where
  "explicit_aspects SimpleLiking = (Good, None)"
| "explicit_aspects SimpleAversion = (Evil, None)"
| "explicit_aspects FriendlyRegard = (Good, Some Good)"
| "explicit_aspects HostileRegard = (Evil, Some Evil)"
| "explicit_aspects AngryRegard = (Good, Some Evil)"

lemma anger_combines_two_unlike_aspects_in_the_comparison_with_love_and_hatred:
  shows "(\<forall>r. explicit_aspects r = (Good, Some Evil) \<longleftrightarrow> r = AngryRegard) \<and>
    (explicit_aspects FriendlyRegard = (Good, Some Good) \<and> explicit_aspects HostileRegard = (Evil, Some Evil)) \<and>
    (snd (explicit_aspects SimpleLiking) = None \<and> snd (explicit_aspects SimpleAversion) = None)"
proof -
  have unique: "explicit_aspects r = (Good, Some Evil) \<longleftrightarrow> r = AngryRegard" for r by (cases r) simp_all
  show ?thesis using unique by simp
qed

lemma naming_the_good_alone_can_leave_the_person_for_whom_it_is_willed_undetermined:
  fixes wills :: "'p \<Rightarrow> 'g \<Rightarrow> 'p \<Rightarrow> bool" and asGood :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and asFriend :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes first: "wills lover gift one" and second: "wills lover gift other" and distinct: "one \<noteq> other"
    and desired: "\<forall>p g q. wills p g q \<longrightarrow> asGood p g" and personal: "\<forall>p g q. wills p g q \<longrightarrow> asFriend p q"
  shows "(asGood lover gift \<and> asFriend lover one \<and> asFriend lover other) \<and>
    \<not> (\<exists>recipient :: 'g \<Rightarrow> 'p. \<forall>q. wills lover gift q \<longrightarrow> recipient gift = q)"
proof -
  note firstTerms = willing_good_for_another_has_two_terms[where willsFor=wills and asGood=asGood and asBeneficiary=asFriend and friend=one and gift=gift and lover=lover, OF first desired personal]
  note secondTerms = willing_good_for_another_has_two_terms[where willsFor=wills and asGood=asGood and asBeneficiary=asFriend and friend=other and gift=gift and lover=lover, OF second desired personal]
  show ?thesis using firstTerms secondTerms distinct first second by blast
qed

lemma agreement_in_the_effect_sought_leaves_the_formal_reasons_of_anger_and_hatred_distinct:
  fixes aims :: "'a \<Rightarrow> 'e \<Rightarrow> bool" and asHarm asJust unconditional :: "'a \<Rightarrow> bool"
  assumes both: "aims anger outcome \<and> aims hatred outcome" and ill: "asHarm hatred" and redress: "asJust anger"
    and bare: "\<forall>a. asHarm a \<longrightarrow> unconditional a" and qualification0: "\<forall>a. asJust a \<longrightarrow> \<not> unconditional a"
  shows "anger \<noteq> hatred \<and> \<not> (\<forall>a b. aims a outcome \<longrightarrow> aims b outcome \<longrightarrow> (unconditional a \<longleftrightarrow> unconditional b))"
proof -
  note diff = hatred_and_anger_differ_in_formal_reason[where asEvil=asHarm and asJust=asJust and withoutQualification=unconditional and hatred=hatred and anger=anger, OF ill redress bare qualification0]
  have apart: "anger \<noteq> hatred" using diff by blast
  have counter: "\<not> (\<forall>a b. aims a outcome \<longrightarrow> aims b outcome \<longrightarrow> (unconditional a \<longleftrightarrow> unconditional b))" using both ill redress bare qualification0 by blast
  show ?thesis using apart counter by blast
qed

lemma the_harmful_impediment_does_not_make_all_that_the_angry_person_seeks_harmful_as_such:
  fixes soughtGood resented bareHarm :: "'o \<Rightarrow> bool"
  assumes remedy: "soughtGood answer" and injury: "resented opponent" and qualification: "\<forall>item. soughtGood item \<longrightarrow> \<not> bareHarm item"
  shows "(soughtGood answer \<and> resented opponent) \<and> \<not> (\<forall>item. (soughtGood item \<or> resented item) \<longrightarrow> bareHarm item)"
proof -
  note roles = anger_has_two_aspects_of_object[where soughtAsGood=soughtGood and resentedAsHarmful=resented and willedPurelyAsHarm=bareHarm and redress=answer and wrongdoer=opponent, OF remedy injury qualification]
  show ?thesis using roles remedy by blast
qed

lemma a_sorrowful_cause_and_a_pleasant_prospect_do_not_confine_anger_to_either_one_alone:
  fixes occurred pains hoped pleases attended :: "'o \<Rightarrow> bool"
  assumes injury: "occurred loss \<and> pains loss" and awaited: "hoped repair \<and> \<not> occurred repair"
    and anticipation: "\<forall>item. hoped item \<longrightarrow> pleases item" and concern: "attended loss \<and> attended repair"
  shows "(\<exists>x y. attended x \<and> attended y \<and> pains x \<and> pleases y \<and> x \<noteq> y) \<and> \<not> (\<forall>item. pleases item \<longrightarrow> occurred item)"
  using pain_over_an_injury_can_coexist_with_pleasure_in_a_prospect_of_redress[where realized=occurred and hurts=pains and hoped=hoped and pleasantToImagine=pleases and injury=loss and remedy=repair, OF injury awaited anticipation] concern by blast

lemma calling_a_response_just_can_coexist_with_an_end_opposed_to_charity:
  fixes claimedJust restsInIll opposed licit :: "'a \<Rightarrow> bool"
  assumes description: "claimedJust a" and end_: "restsInIll a" and charity: "\<forall>a. restsInIll a \<longrightarrow> opposed a" and duty: "\<forall>a. licit a \<longrightarrow> \<not> opposed a"
  shows "(claimedJust a \<and> opposed a \<and> \<not> licit a) \<and> \<not> (\<forall>a. claimedJust a \<longrightarrow> licit a)"
proof -
  note excluded = making_anothers_suffering_the_end_of_redress_conflicts_with_charity[where restsInAnothersSuffering=restsInIll and opposedToCharity=opposed and licit=licit and act=a, OF end_ charity duty]
  show ?thesis using excluded description charity end_ by blast
qed

end
