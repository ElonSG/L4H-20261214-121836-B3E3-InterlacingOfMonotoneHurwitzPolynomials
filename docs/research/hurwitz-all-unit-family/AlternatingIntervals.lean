import MobiusTransfer
import OrderedRealRoots

namespace HurwitzAllGenus

private theorem sign_interval_has_root {P : Polynomial ℝ} {l r : ℝ}
    (hl : l < r) (hs : P.eval l * P.eval r < 0) :
    ∃ x, l < x ∧ x < r ∧ P.eval x = 0 := by
  let edges : Fin 2 → ℝ := ![l,r]
  have hm : StrictMono edges := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    exact hl
  have he : ∀ i : Fin 1, P.eval (edges i.castSucc)*P.eval (edges i.succ)<0 := by
    intro i
    fin_cases i
    exact hs
  obtain ⟨roots, _, bound⟩ := roots_from_brackets P.continuous edges hm he
  exact ⟨roots 0, bound 0⟩

/-- Interleaved disjoint sign intervals give a root in each interval,
and the resulting lists interlace after the genus-zero root transfer. -/
theorem alternating_intervals_transfer {n : ℕ} {P Q : Polynomial ℝ}
    {lp rp : Fin n → ℝ} {lq rq : Fin (n+1) → ℝ}
    (ip : ∀ i, -1 ≤ lp i ∧ lp i < rp i ∧ rp i ≤ 1)
    (iq : ∀ i, -1 ≤ lq i ∧ lq i < rq i ∧ rq i ≤ 1)
    (hp : ∀ i, P.eval (lp i)*P.eval (rp i)<0)
    (hq : ∀ i, Q.eval (lq i)*Q.eval (rq i)<0)
    (alternates : ∀ i, rq i.castSucc ≤ lp i ∧ rp i ≤ lq i.succ)
    {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ a : Fin n → ℝ, ∃ b : Fin (n+1) → ℝ,
      StrictMono a ∧ StrictMono b ∧
      (∀ i, P.eval (a i)=0) ∧ (∀ i, Q.eval (b i)=0) ∧
      CoulterDo422.interlaces
        (CoulterDo422.realFactorization c (Fin.snoc (toHurwitzRoot ∘ a) 0))
        (CoulterDo422.realFactorization d (Fin.snoc (toHurwitzRoot ∘ b) 0)) := by
  choose a ha using fun i => sign_interval_has_root (ip i).2.1 (hp i)
  choose b hb using fun i => sign_interval_has_root (iq i).2.1 (hq i)
  have alt (i : Fin n) : b i.castSucc < a i ∧ a i < b i.succ := by
    exact ⟨(hb i.castSucc).2.1.trans_le ((alternates i).1.trans (ha i).1.le),
      (ha i).2.1.trans_le ((alternates i).2.trans (hb i.succ).1.le)⟩
  have ma : StrictMono a := by
    cases n with
    | zero => intro i; exact i.elim0
    | succ n =>
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      have hIdx : i.castSucc.succ = i.succ.castSucc := by ext; rfl
      have above := (alt i.castSucc).2
      rw [hIdx] at above
      exact above.trans (alt i.succ).1
  have mb : StrictMono b := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    exact (alt i).1.trans (alt i).2
  have ia (i : Fin n) : a i ∈ Set.Ioo (-1) 1 :=
    ⟨(ip i).1.trans_lt (ha i).1, (ha i).2.1.trans_le (ip i).2.2⟩
  have ib (i : Fin (n+1)) : b i ∈ Set.Ioo (-1) 1 :=
    ⟨(iq i).1.trans_lt (hb i).1, (hb i).2.1.trans_le (iq i).2.2⟩
  exact ⟨a,b,ma,mb,fun i => (ha i).2.2,fun i => (hb i).2.2,
    two_part_root_transfer ma mb ia ib alt hc hd⟩

end HurwitzAllGenus

#print axioms HurwitzAllGenus.alternating_intervals_transfer
