import SevenPartStep

noncomputable section

namespace HurwitzAllGenus

/-- The four-unit normalization uses a real coordinate weighted by w. -/
theorem fourUnits_weighted_real_sq {a b h p w : ℝ}
    (hu : a^2+b^2=1) (hp : h*p=w*b) :
    (w*a)^2 = w^2-(h*p)^2 := by
  rw [hp]
  calc
    (w*a)^2 = w^2*(a^2+b^2)-(w*b)^2 := by ring
    _ = w^2-(w*b)^2 := by rw [hu, mul_one]

/-- The common h²/w factor clears the normalizations of the two norms. -/
theorem fourUnits_cancel_h {h w U N D E : ℝ}
    (hh : h ≠ 0) (hw : w ≠ 0) (hD : D ≠ 0) (hE : E ≠ 0) :
    let s := h/w
    2*(h^2*U/w)/(s*D)+4*(h^2*N/w)/(s^2*E) =
      2*h*U/D+4*w*N/E := by
  dsimp
  field_simp

end HurwitzAllGenus

#print axioms HurwitzAllGenus.fourUnits_weighted_real_sq
#print axioms HurwitzAllGenus.fourUnits_cancel_h
