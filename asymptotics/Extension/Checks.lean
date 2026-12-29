import Extension.Numerals
import Extension.Signs
namespace Signed
theorem oddBoxes {a : ℕ → ℝ} (fit : Fits a tableOdd) :
    Boxes a 0.7 0.74 0.715911475785501279 0.715911475785501280 := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,?_,?_⟩
  · intro w hw
    obtain ⟨h,k⟩ := hw
    by_cases h0 : w ≤ 0.55
    · apply valPos fit oddLen oddBox0 h.le <;> norm_num [D] <;> linarith
    by_cases h1 : w ≤ 0.65
    · apply valPos fit oddLen oddBox1 h.le <;> norm_num [D] <;> linarith
    by_cases h2 : w ≤ 0.68
    · apply valPos fit oddLen oddBox2 h.le <;> norm_num [D] <;> linarith
    by_cases h3 : w ≤ 0.69
    · apply valPos fit oddLen oddBox3 h.le <;> norm_num [D] <;> linarith
    apply valPos fit oddLen oddBox4 h.le <;> norm_num [D] <;> linarith
  · intro w hw
    obtain ⟨h,k⟩ := hw
    apply derNeg fit oddLen oddBox5 <;> norm_num [D] <;> linarith
  · apply valPos fit oddLen oddBox6 <;> norm_num [D]
  · apply valNeg fit oddLen oddBox7 <;> norm_num [D]
#print axioms oddBoxes
theorem evenBoxes {a : ℕ → ℝ} (fit : Fits a tableEven) :
    Boxes a 1.15 1.18 1.163688984814661234 1.163688984814661235 := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,?_,?_⟩
  · intro w hw
    obtain ⟨h,k⟩ := hw
    apply valPos fit evenLen evenBox0 h.le <;> norm_num [D] <;> linarith
  · intro w hw
    obtain ⟨h,k⟩ := hw
    apply derNeg fit evenLen evenBox1 <;> norm_num [D] <;> linarith
  · apply valPos fit evenLen evenBox2 <;> norm_num [D]
  · apply valNeg fit evenLen evenBox3 <;> norm_num [D]
#print axioms evenBoxes
end Signed
