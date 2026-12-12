theory The_Real_Dove_And_The_Voice_Of_The_Father
  imports The_Opened_Heavens_And_The_Descent_Of_The_Visible_Sign
begin

lemma the_comparison_to_a_dove_excludes_a_real_bird_only_if_comparison_entails_a_merely_apparent_object:
  fixes sign :: "'s"
    and comparedToDove mereAppearance realBird :: "'s \<Rightarrow> bool"
  assumes "comparedToDove sign"
    "\<forall> s. comparedToDove s \<longrightarrow> mereAppearance s"
    "\<forall> s. mereAppearance s \<longrightarrow> \<not> realBird s"
  shows "\<not> realBird sign"
  using assms by blast

lemma the_bird_may_be_real_although_the_appearance_is_other_than_the_spirits_own_substance:
  fixes dove :: "'s"
    and realCreature ownSubstance :: "'s \<Rightarrow> bool"
  assumes "realCreature dove"
    "\<not> ownSubstance dove"
  shows "(realCreature dove \<and> \<not> ownSubstance dove) \<and> \<not> (\<forall> s. \<not> ownSubstance s \<longrightarrow> \<not> realCreature s)"
  using assms by blast

lemma the_argument_from_economy_requires_equivalence_of_every_intended_signification:
  fixes bird likeness :: "'s"
    and intended :: "'m \<Rightarrow> bool"
    and signifies :: "'s \<Rightarrow> 'm \<Rightarrow> bool"
    and dispensable :: "'s \<Rightarrow> bool"
  assumes "\<forall> x. intended x \<longrightarrow> signifies likeness x"
    "(\<forall> x. intended x \<longrightarrow> signifies likeness x) \<longrightarrow> dispensable bird"
    "\<not> dispensable bird"
  shows "False"
  using assms by blast

lemma a_real_bird_contributes_a_signification_that_a_mere_appearance_would_lack:
  fixes dove phantom :: "'s"
    and truth :: "'m"
    and intended :: "'m \<Rightarrow> bool"
    and denotes :: "'s \<Rightarrow> 'm \<Rightarrow> bool"
    and realCreature :: "'s \<Rightarrow> bool"
  assumes "intended truth"
    "realCreature dove"
    "\<not> realCreature phantom"
    "\<forall> s. denotes s truth \<longleftrightarrow> realCreature s"
  shows "(denotes dove truth \<and> \<not> denotes phantom truth) \<and> \<not> (\<forall> x. intended x \<longrightarrow> denotes phantom x)"
  using assms by blast

lemma the_natural_meaning_of_an_animals_properties_excludes_a_spiritual_meaning_only_if_their_reference_is_exclusive:
  fixes feature :: "'p"
    and indicatesBird signifiesGift :: "'p \<Rightarrow> bool"
  assumes "indicatesBird feature"
    "\<forall> p. indicatesBird p \<longrightarrow> \<not> signifiesGift p"
  shows "\<not> signifiesGift feature"
  using assms by blast

lemma a_natural_property_can_ground_the_transfer_of_a_sign_to_a_spiritual_effect:
  fixes feature :: "'p"
    and gift :: "'e"
    and disclosesBird :: "'p \<Rightarrow> bool"
    and resembles signifies :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "disclosesBird feature"
    "resembles feature gift"
    "\<forall> p e. disclosesBird p \<longrightarrow> resembles p e \<longrightarrow> signifies p e"
  shows "(disclosesBird feature \<and> signifies feature gift) \<and> \<not> (\<forall> p. disclosesBird p \<longrightarrow> \<not> signifies p gift)"
  using assms by blast

lemma augustines_affirmation_of_two_real_bodies_excludes_a_disparity_in_their_bodily_reality:
  fixes flesh dove :: "'s"
    and bodilyReal :: "'s \<Rightarrow> bool"
  assumes "bodilyReal flesh \<and> bodilyReal dove"
  shows "bodilyReal dove \<and> \<not> (bodilyReal flesh \<and> \<not> bodilyReal dove)"
  using assms by blast

lemma denial_of_mission_to_the_father_would_exclude_appearance_if_every_appearance_implied_mission:
  fixes father :: "'p"
    and appears sent :: "'p \<Rightarrow> bool"
  assumes "\<not> sent father"
    "\<forall> p. appears p \<longrightarrow> sent p"
  shows "\<not> appears father"
  using assms by blast

lemma the_fathers_manifestation_without_origin_from_another_excludes_the_identification_of_every_visible_appearance_with_mission:
  fixes father :: "'p"
    and appears fromAnother sent :: "'p \<Rightarrow> bool"
  assumes "appears father"
    "\<not> fromAnother father"
    "\<forall> p. sent p \<longrightarrow> fromAnother p"
  shows "(\<exists> p. appears p \<and> \<not> sent p) \<and> \<not> (\<forall> p. appears p \<longrightarrow> sent p)"
proof -
  have witness: "\<exists> p. appears p \<and> \<not> sent p"
    by (rule being_made_known_is_insufficient_to_call_the_father_sent[where father=father and fromAnother=fromAnother and known=appears and sent=sent, OF assms(1,2,3)])
  then show ?thesis by blast
qed

lemma the_voice_would_exclude_the_father_if_it_could_manifest_only_the_one_who_is_the_word:
  fixes father :: "'p"
    and isWord voiced :: "'p \<Rightarrow> bool"
  assumes "\<not> isWord father"
    "\<forall> p. voiced p \<longrightarrow> isWord p"
  shows "\<not> voiced father"
  using assms by blast

lemma joint_formation_of_the_voice_and_its_personal_reference_to_the_father_have_distinct_extensions:
  fixes father son spirit :: "'p"
    and voice :: "'s"
    and makes speaks :: "'p \<Rightarrow> 's \<Rightarrow> bool"
  assumes "makes father voice \<and> makes son voice \<and> makes spirit voice"
    "\<forall> p. speaks p voice \<longleftrightarrow> p = father"
    "son \<noteq> father"
  shows "(speaks father voice \<and> makes son voice \<and> \<not> speaks son voice) \<and> \<not> (\<forall> p. makes p voice \<longrightarrow> speaks p voice)"
  using assms by blast

lemma a_filiation_prior_to_baptism_demands_an_earlier_public_voice_only_under_a_rule_synchronizing_filiation_and_witness:
  fixes birth jordan :: "'t"
    and alreadySon publicTestimony :: "'t \<Rightarrow> bool"
  assumes "alreadySon birth"
    "jordan \<noteq> birth"
    "\<forall> t. alreadySon birth \<longrightarrow> publicTestimony t \<longrightarrow> t = birth"
  shows "\<not> publicTestimony jordan"
  using assms by blast

lemma the_voice_at_the_beginning_of_public_teaching_can_manifest_prior_sonship_and_supply_the_pattern_for_adopted_children:
  fixes son :: "'p"
    and naturalSon declared exemplar publicTeacher lendsCredence :: "'p \<Rightarrow> bool"
  assumes "naturalSon son"
    "declared son"
    "\<forall> p. naturalSon p \<longrightarrow> declared p \<longrightarrow> exemplar p"
    "publicTeacher son"
    "\<forall> p. declared p \<longrightarrow> publicTeacher p \<longrightarrow> lendsCredence p"
  shows "exemplar son \<and> lendsCredence son"
proof -
  have model: "exemplar son"
    by (rule an_exemplar_of_adoption_can_manifest_the_prior_natural_sonship[where son=son and naturalSon=naturalSon and declaredByFather=declared and exemplarOfAdoption=exemplar, OF assms(1,2,3)])
  with assms(2,4,5) show ?thesis by blast
qed

lemma matthews_voice_identifies_the_son_and_attests_the_fathers_love_and_pleasure:
  fixes christ :: "'p"
    and identifiedAsSon beloved pleasing :: "'p \<Rightarrow> bool"
  assumes "identifiedAsSon christ \<and> beloved christ \<and> pleasing christ"
  shows "\<exists> p. identifiedAsSon p \<and> beloved p \<and> pleasing p"
  using assms by blast

end
