theory Aquinas_PersonalNames
  imports Aquinas_Persons
begin

lemma the_father_is_a_principle_of_personal_origin:
  fixes father son :: "'e"
    and proceedsFrom :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and principle :: "'e \<Rightarrow> bool"
  assumes "proceedsFrom son father"
      "(\<forall> x. principle x \<longleftrightarrow> (\<exists> y. proceedsFrom y x))"
  shows "principle father"
  using assms by blast

lemma paternity_is_distinctive_of_the_father:
  fixes father son :: "'e"
    and begets :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and paternal :: "'e \<Rightarrow> bool"
  assumes "begets father son"
      "(\<forall> p. begets p son \<longrightarrow> p = father)"
      "(\<forall> p. paternal p \<longleftrightarrow> begets p son)"
  shows "(\<forall> p. paternal p \<longleftrightarrow> p = father)"
  using assms by blast

lemma priority_of_the_personal_sense_of_fatherhood:
  fixes son creature :: "'e"
    and fullLikeness participated :: "'e \<Rightarrow> bool"
    and primaryTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "fullLikeness son"
      "participated creature"
      "(\<forall> x y. fullLikeness x \<longrightarrow> participated y \<longrightarrow> primaryTo x y)"
  shows "primaryTo son creature"
  using assms by blast

lemma the_father_as_principle_without_a_principle:
  fixes father son :: "'e"
    and fromAnother :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and unbegotten :: "'e \<Rightarrow> bool"
  assumes "fromAnother son father"
      "(\<forall> p. \<not> fromAnother father p)"
      "(\<forall> x. unbegotten x \<longleftrightarrow> \<not> (\<exists> y. fromAnother x y))"
  shows "unbegotten father \<and> ((\<exists> p. fromAnother p father))"
  using assms by blast

lemma the_word_signifies_a_personal_origin:
  fixes word :: "'e"
    and conceptOf :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and mind :: "'f"
    and marksOrigin personalName :: "'e \<Rightarrow> bool"
  assumes "conceptOf word mind"
      "(\<forall> n m. conceptOf n m \<longrightarrow> marksOrigin n)"
      "(\<forall> n. marksOrigin n \<longrightarrow> personalName n)"
  shows "marksOrigin word \<and> personalName word"
  using assms by blast

lemma the_word_uniquely_names_the_son:
  fixes son :: "'e"
    and verbal intellectualOrigin generated :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. verbal x \<longleftrightarrow> intellectualOrigin x)"
      "(\<forall> x. intellectualOrigin x \<longrightarrow> generated x)"
      "(\<forall> x. generated x \<longrightarrow> x = son)"
      "intellectualOrigin son"
  shows "(\<forall> x. verbal x \<longleftrightarrow> x = son)"
  using assms by blast

lemma the_one_word_expresses_creatures:
  fixes word :: "'f"
    and father :: "'e"
    and creature knownMade :: "'e \<Rightarrow> bool"
    and expresses produces :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x. creature x \<longrightarrow> knownMade x)"
      "(\<forall> x. knownMade x \<longrightarrow> expresses word x)"
      "(\<forall> x. creature x \<longrightarrow> expresses word x \<longrightarrow> produces word x)"
      "expresses word father"
  shows "expresses word father \<and> ((\<forall> x. creature x \<longrightarrow> expresses word x \<and> produces word x))"
  using assms by blast

lemma an_image_requires_likeness_with_origin:
  fixes image resembles derived :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> a b. image a b \<longleftrightarrow> resembles a b \<and> derived a b)"
  shows "(\<forall> a b. resembles a b \<longrightarrow> \<not> derived a b \<longrightarrow> \<not> image a b)"
  using assms by blast

lemma the_son_as_image_by_his_mode_of_origin:
  fixes son spirit :: "'e"
    and likenessByOrigin image :: "'e \<Rightarrow> bool"
  assumes "likenessByOrigin son"
      "\<not> likenessByOrigin spirit"
      "(\<forall> p. image p \<longleftrightarrow> likenessByOrigin p)"
  shows "image son \<and> \<not> image spirit"
  using assms by blast

lemma spirit_and_holiness_fit_the_procession_of_love:
  fixes personOfLove :: "'e"
    and lovingOrigin impelsTowardGod spiritualMotion holyOrder :: "'e \<Rightarrow> bool"
  assumes "lovingOrigin personOfLove"
      "(\<forall> p. lovingOrigin p \<longrightarrow> spiritualMotion p)"
      "(\<forall> p. lovingOrigin p \<longrightarrow> impelsTowardGod p)"
      "(\<forall> p. impelsTowardGod p \<longrightarrow> holyOrder p)"
  shows "spiritualMotion personOfLove \<and> holyOrder personOfLove"
  using assms by blast

lemma the_latin_argument_for_procession_from_the_son:
  fixes son spirit :: "'e"
    and originates :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and opposed :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "son \<noteq> spirit"
      "(\<forall> a b. a \<noteq> b \<longrightarrow> opposed a b)"
      "(\<forall> a b. opposed a b \<longrightarrow> originates a b \<or> originates b a)"
      "\<not> originates spirit son"
  shows "originates son spirit"
  using assms by blast

lemma the_father_spirates_through_the_son:
  fixes father son spirit :: "'e"
    and communicates :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and spirates :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and actsThrough :: "'e \<Rightarrow> 'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "communicates father son"
      "spirates son spirit"
      "(\<forall> a b x. communicates a b \<longrightarrow> spirates b x \<longrightarrow> actsThrough a b x)"
  shows "actsThrough father son spirit"
  using assms by blast

lemma one_spirative_power_of_father_and_son:
  fixes father son :: "'e"
    and principleOf :: "'e \<Rightarrow> 'f"
    and opposedAsPrinciple :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> a b. principleOf a \<noteq> principleOf b \<longrightarrow> opposedAsPrinciple a b)"
      "\<not> opposedAsPrinciple father son"
  shows "principleOf father = principleOf son"
  using assms by blast

lemma love_as_essential_and_personal:
  fixes father son spirit :: "'e"
    and divine loves proceedsAsLove :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. divine p \<longrightarrow> loves p)"
      "divine father \<and> divine son \<and> divine spirit"
      "(\<forall> p. proceedsAsLove p \<longleftrightarrow> p = spirit)"
  shows "loves father \<and> loves son \<and> loves spirit \<and> proceedsAsLove spirit"
  using assms by blast

lemma denomination_by_the_term_of_spiration:
  fixes father son :: "'e"
    and spirit :: "'f"
    and spirates denominatedThrough :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "spirates father spirit"
      "spirates son spirit"
      "(\<forall> a f. spirates a f \<longrightarrow> denominatedThrough a f)"
  shows "denominatedThrough father spirit \<and> denominatedThrough son spirit"
  using assms by blast

lemma a_divine_person_can_be_given_to_a_rational_creature:
  fixes person :: "'f"
    and participates rational receivesFromAbove :: "'e \<Rightarrow> bool"
    and enjoys :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<exists> x. rational x \<and> participates x)"
      "(\<forall> x. participates x \<longrightarrow> enjoys x person)"
      "(\<forall> x. enjoys x person \<longrightarrow> receivesFromAbove x)"
  shows "(\<exists> x. rational x \<and> enjoys x person \<and> receivesFromAbove x)"
  using assms by blast

lemma love_is_first_in_the_order_of_gifts:
  fixes spirit :: "'e"
    and asLove firstGift :: "'e \<Rightarrow> bool"
    and gratuitous :: "'f \<Rightarrow> bool"
    and movedBy :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "asLove spirit"
      "(\<forall> p. asLove p \<longrightarrow> firstGift p)"
      "(\<forall> g p. gratuitous g \<longrightarrow> firstGift p \<longrightarrow> movedBy g p)"
  shows "firstGift spirit \<and> ((\<forall> g. gratuitous g \<longrightarrow> movedBy g spirit))"
  using assms by blast

end
