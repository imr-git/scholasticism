theory The_Two_Uses_Of_Hebrews_In_The_Account_Of_Living_Works
  imports The_Origin_Of_A_Work_And_The_Two_Readings_Of_Dead_Works
begin

lemma the_two_glosses_on_hebrews_and_the_case_of_an_uncharitable_almsdeed_supply_three_distinct_histories_of_a_dead_work:
  fixes good sin alms :: "'w"
    and goodSoil fromCharity aliveAtFirst interrupted revived killsSoul abolished :: "'w \<Rightarrow> bool"
  assumes "goodSoil good"
    "\<forall> w. goodSoil w \<longrightarrow> fromCharity w"
    "\<not> fromCharity sin"
    "\<forall> w. aliveAtFirst w \<longleftrightarrow> fromCharity w"
    "interrupted good"
    "\<forall> w. aliveAtFirst w \<longrightarrow> interrupted w \<longrightarrow> revived w"
    "\<forall> w. revived w \<longrightarrow> aliveAtFirst w"
    "killsSoul sin"
    "\<forall> w. killsSoul w \<longrightarrow> abolished w"
    "\<not> fromCharity alms"
    "\<not> killsSoul alms"
  shows "(revived good \<and> abolished sin \<and> \<not> revived sin) \<and> (\<not> revived alms \<and> good \<noteq> alms \<and> sin \<noteq> alms)"
proof -
  note shared = the_two_readings_of_dead_works_in_hebrews_concern_a_revived_good_and_an_abolished_sin_with_distinct_histories[where earlierGood=good and sin=sin and goodSoil=goodSoil and fromCharity=fromCharity and aliveAtFirst=aliveAtFirst and interrupted=interrupted and revived=revived and killsSoul=killsSoul and abolished=abolished, OF assms(1-9)]
  have different: "\<not> revived alms" using assms(4,7,10) by blast
  from shared different assms(11) show ?thesis by blast
qed

end
