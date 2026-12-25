/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Count5

/-!
# good 集合计数 C3：$\varphi(r)\lfloor 2^n/r\rfloor \le |\mathrm{good}|$

用不交并（`Finset.card_biUnion`）把 $\varphi(r)$ 个类的元素数相加：
每个互素类承担 $\ge\lfloor 2^n/r\rfloor$ 个元素（C1），类两两不交（`disjoint_cls`），
并集含于 `goodSet`。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace Count

/-- good 集合：$k<2^n$ 落在某个互素类中。 -/
def goodSet (n r : Nat) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter (fun k => ∃ s, s < r ∧ Nat.Coprime s r ∧ k.val % r = s)

/-- **C3**：$\varphi(r)\lfloor 2^n/r\rfloor \le |\mathrm{good}|$。 -/
theorem card_goodSet_ge {n r : Nat} (hr : 0 < r) :
    r.totient * (2 ^ n / r) ≤ (goodSet n r).card := by
  classical
  set m := 2 ^ n / r with hm
  set A : Finset Nat := (Finset.range r).filter (fun s => Nat.Coprime s r) with hAdef
  have hAcard : A.card = r.totient := by
    rw [hAdef]
    exact card_coprime_eq_totient r
  -- 每类至少 m 个元素
  have hcls : ∀ s ∈ A, m ≤ (cls n r s).card := by
    intro s hs
    rw [hAdef] at hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs
    have h := card_class_ge (r := r) (s := s) (n := n) hr hs.1
    simpa [m, cls, hm] using h
  -- 类两两不交
  have hdisj : Set.PairwiseDisjoint (↑A) (cls n r) := by
    intro s hs s' hs' hne
    have hsA : s ∈ A := Finset.mem_coe.mp hs
    have hsA' : s' ∈ A := Finset.mem_coe.mp hs'
    rw [hAdef] at hsA hsA'
    simp only [Finset.mem_filter, Finset.mem_range] at hsA hsA'
    exact disjoint_cls hsA.1 hsA'.1 hne
  -- 并集含于 goodSet
  have hsub : A.biUnion (cls n r) ⊆ goodSet n r := by
    intro k hk
    rw [Finset.mem_biUnion] at hk
    obtain ⟨s, hs, hks⟩ := hk
    rw [hAdef] at hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs
    rw [goodSet, Finset.mem_filter]
    exact ⟨Finset.mem_univ k, s, hs.1, hs.2, by simpa [cls] using hks⟩
  -- 计数
  have hcard : (A.biUnion (cls n r)).card = ∑ s ∈ A, (cls n r s).card :=
    Finset.card_biUnion hdisj
  have hsum : A.card * m ≤ ∑ s ∈ A, (cls n r s).card := by
    have h1 : ∑ s ∈ A, m ≤ ∑ s ∈ A, (cls n r s).card :=
      Finset.sum_le_sum (fun s hs => hcls s hs)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  calc r.totient * (2 ^ n / r) = r.totient * m := by rw [hm]
    _ = A.card * m := by rw [hAcard]
    _ ≤ ∑ s ∈ A, (cls n r s).card := hsum
    _ = (A.biUnion (cls n r)).card := hcard.symm
    _ ≤ (goodSet n r).card := Finset.card_le_card hsub

end Count
end QC
