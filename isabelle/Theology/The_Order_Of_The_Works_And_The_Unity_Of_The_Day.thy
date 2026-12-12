theory The_Order_Of_The_Works_And_The_Unity_Of_The_Day
  imports Aquinas_SixDays
begin

lemma the_correspondence_of_the_six_works_does_not_decide_whether_angelic_knowing_is_successive:
  fixes heavens waters land :: "'region"
    and light plants :: "'work"
    and distinguished furnished :: "'region \<Rightarrow> nat"
    and matching :: "nat \<Rightarrow> nat"
    and knownIn rank :: "'work \<Rightarrow> nat"
    and oneDay :: "nat"
  assumes pairing: "(\<forall> r. matching (distinguished r) = furnished r)"
    and d1: "distinguished heavens = 1"
    and d2: "distinguished waters = 2"
    and d3: "distinguished land = 3"
    and f4: "furnished heavens = 4"
    and f5: "furnished waters = 5"
    and f6: "furnished land = 6"
    and c1: "knownIn light = oneDay"
    and c2: "knownIn plants = oneDay"
    and order: "rank light \<noteq> rank plants"
  shows "(matching 1 = 4 \<and> matching 2 = 5 \<and> matching 3 = 6) \<and> ((knownIn light = knownIn plants \<and> light \<noteq> plants) \<and> \<not> ((\<forall> a b. knownIn a = knownIn b \<longrightarrow> rank a = rank b)))"
proof -
 have pairs: "matching 1 = 4 \<and> matching 2 = 5 \<and> matching 3 = 6"
  by (rule three_regions_pair_the_works_of_distinction_and_adornment[where heavens=heavens and waters=waters and land=land and distinguished=distinguished and furnished=furnished and matching=matching, OF pairing d1 d2 d3 f4 f5 f6])
 have day: "knownIn light = knownIn plants \<and> light \<noteq> plants"
  by (rule distinct_works_can_be_known_in_one_angelic_day[where knownIn=knownIn and placeInOrder=rank and light=light and plants=plants and oneDay=oneDay, OF c1 c2 order])
 show ?thesis using pairs day order by blast
qed

end
