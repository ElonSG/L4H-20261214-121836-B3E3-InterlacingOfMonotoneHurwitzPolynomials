import SizeFifteenInterlacing

noncomputable section

namespace HurwitzAllGenus

open Polynomial CoulterDo422

theorem even_odd_gamma_of_order {n : ℕ} (hn : 0 < n)
    {A B : Polynomial ℝ} {r s : Fin n → ℝ}
    (hA : A.natDegree = n) (hB : B.natDegree = n)
    (ha : 0 < A.leadingCoeff) (hb : 0 < B.leadingCoeff)
    (mr : StrictMono r) (ms : StrictMono s) (pr : ∀ i, 0 < r i)
    (zr : ∀ i, A.eval (r i) = 0) (zs : ∀ i, B.eval (s i) = 0)
    (alt : ∀ i, r i < s i)
    (next : ∀ i j : Fin n, i.val+1=j.val → s i < r j) :
    interlaces (gammaTransform n A) ((1+X)*gammaTransform n B) := by
  have hna : A ≠ 0 := by intro e; simp [e] at ha
  have hnb : B ≠ 0 := by intro e; simp [e] at hb
  rw [gammaTransform_factor hna hA mr zr,gammaTransform_factor hnb hB ms zs]
  exact even_odd_reciprocal_interlacing hn ha.ne' hb.ne' pr
    (fun i => (pr i).trans (alt i)) mr ms alt next

/-- Equal-degree top rows from a signed chain are ordered
after the reciprocal substitution for an even-to-odd size step. -/
theorem even_odd_gamma_of_equal_degree_elimination
    {A B : Polynomial ℝ} {P : ℕ → Polynomial ℝ} {n : ℕ}
    (hn : 0 < n) (hA : A = P n) (hdeg : B.natDegree = n)
    (hlead : 0 < B.leadingCoeff) (hc : 0 < (-1 : ℝ)^n * B.eval 0)
    (hchain : SignedGammaChain P n)
    (hrem : SignedRemainder (fun x => B.eval x) (fun x => A.eval x)
      (fun x => (P (n-1)).eval x)) :
    interlaces (gammaTransform n A) ((1+X)*gammaTransform n B) := by
  subst A
  let m := n-1
  have hm : m+1=n := by unfold m; omega
  have hp : SignedGammaChain P (m+1) := hm.symm ▸ hchain
  obtain ⟨r,s,_,hs,ps,zr,zs,alt⟩ := roots_at_top_of_gamma_chain m hp
  have hdeg' : B.natDegree=m+1 := hdeg.trans hm.symm
  have hc' : 0 < (-1 : ℝ)^(m+1) * B.eval 0 := by simpa only [hm] using hc
  have hbrem : SignedRemainder (fun x => B.eval x) (fun x => (P (m+1)).eval x)
      (fun x => (P m).eval x) := by simpa only [hm] using hrem
  have alt' : ∀ i : Fin (m+1-1),
      s ⟨i.val,by omega⟩ < r (i.cast (by omega)) ∧
      r (i.cast (by omega)) < s ⟨i.val+1,by omega⟩ := by
    intro i
    let j : Fin m := i.cast (by omega)
    have hprev : j.castSucc = (⟨i.val, by omega⟩ : Fin (m+1)) := Fin.ext rfl
    have hnext : j.succ = (⟨i.val+1, by omega⟩ : Fin (m+1)) := Fin.ext rfl
    simpa only [hprev, hnext] using alt j
  obtain ⟨t,ht,zt,st,gap⟩ := roots_of_equal_degree_remainder
    (n:=m+1) (by omega) hlead hdeg' hc' hs ps zs alt'
    (hp.degree m (by omega)) (hp.leading m (by omega))
    (fun i => zr (i.cast (by omega))) hbrem
  have hnext (i j : Fin (m+1)) (e : i.val+1=j.val) : t i < s j := by
    let k : Fin (m+1-1) := ⟨i.val,by omega⟩
    have ei : (⟨k.val, by omega⟩ : Fin (m+1)) = i := Fin.ext rfl
    have ej : (⟨k.val+1, by omega⟩ : Fin (m+1)) = j := Fin.ext e
    simpa only [ei,ej] using gap k
  have out := even_odd_gamma_of_order (n:=m+1) (by omega)
    (hp.degree (m+1) (by omega)) hdeg' (hp.leading (m+1) (by omega))
    hlead hs ht (fun i => ps.trans_le (hs.monotone (Fin.zero_le i))) zs zt st hnext
  simpa only [hm] using out

end HurwitzAllGenus

#print axioms HurwitzAllGenus.even_odd_gamma_of_order
#print axioms HurwitzAllGenus.even_odd_gamma_of_equal_degree_elimination
