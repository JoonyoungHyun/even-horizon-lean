import Extension.Gap
open Filter Topology Real
noncomputable section
namespace Signed
open Gap
lemma gapA : Gap (fun e m => da (prob e m)) 4 0 := by
  have r := (num 1).div ((num 1).sub probability).sq (by norm_num)
  norm_num at r
  simpa only [da,one_div] using r
lemma gapB : Gap (fun e m => db (prob e m)) 5 0 := by
  have r := ((num 5).sub ((num 8).div probability (by norm_num))).add ((num 4).div probability.sq (by norm_num))
  norm_num at r
  exact r
lemma gapR : Gap (fun e m => regular (prob e m) (m:ℝ)⁻¹) (-1/2) 0 := by
  have q := fixed (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  have p := probability
  have t := (num 1).sub p
  have a := (gapA.sub gapB).div (num 2) (by norm_num)
  have b := (((num 1).sub ((num 2).mul p)).mul q).div (((num 2).mul t).mul ((num 2).sub q)) (by norm_num)
  have c := (((num 6).mul t).mul q).div ((num 1).add ((num 2).mul q)) (by norm_num)
  have j := ((((num 4).mul (p.sq.mul p)).sub ((num 11).mul p.sq)).add ((num 11).mul p)).sub (num 3)
  have d := (j.mul q).div ((p.mul t).mul ((num 1).add q)) (by norm_num)
  have r := ((a.sub b).add c).sub d
  unfold regular bias
  simp only [pow_succ _ 2]
  norm_num at r ⊢
  exact r
#print axioms gapR
end Signed
