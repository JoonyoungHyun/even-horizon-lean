import Extension.TableOdd
import Extension.TableEven
namespace Signed
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
lemma oddLen : tableOdd.length = 353 := by decide +kernel
lemma oddBox0 : 10^40 ≤ lower 0 0 550000000000000000 0 tableOdd := by decide +kernel
#print axioms oddBox0
lemma oddBox1 : 10^40 ≤ lower 0 550000000000000000 650000000000000000 0 tableOdd := by decide +kernel
#print axioms oddBox1
lemma oddBox2 : 10^40 ≤ lower 0 650000000000000000 680000000000000000 0 tableOdd := by decide +kernel
#print axioms oddBox2
lemma oddBox3 : 10^40 ≤ lower 0 680000000000000000 690000000000000000 0 tableOdd := by decide +kernel
#print axioms oddBox3
lemma oddBox4 : 10^40 ≤ lower 0 690000000000000000 700000000000000000 0 tableOdd := by decide +kernel
#print axioms oddBox4
lemma oddBox5 : 10^40 ≤ lower 2 700000000000000000 740000000000000000 0 tableOdd := by decide +kernel
#print axioms oddBox5
lemma oddBox6 : 10^40 ≤ lower 0 715911475785501279 715911475785501279 0 tableOdd := by decide +kernel
#print axioms oddBox6
lemma oddBox7 : 10^40 ≤ lower 1 715911475785501280 715911475785501280 0 tableOdd := by decide +kernel
#print axioms oddBox7
lemma evenLen : tableEven.length = 353 := by decide +kernel
lemma evenBox0 : 10^40 ≤ lower 0 0 1150000000000000000 0 tableEven := by decide +kernel
#print axioms evenBox0
lemma evenBox1 : 10^40 ≤ lower 2 1150000000000000000 1180000000000000000 0 tableEven := by decide +kernel
#print axioms evenBox1
lemma evenBox2 : 10^40 ≤ lower 0 1163688984814661234 1163688984814661234 0 tableEven := by decide +kernel
#print axioms evenBox2
lemma evenBox3 : 10^40 ≤ lower 1 1163688984814661235 1163688984814661235 0 tableEven := by decide +kernel
#print axioms evenBox3
end Signed
