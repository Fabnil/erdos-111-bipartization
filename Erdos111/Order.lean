module

public import Erdos111.Original

/-!
# The order of the graph and exponent quantifiers

For a prescribed exponent, the 1981 upper bound holds at every positive
order. A single graph works for all exponents if the threshold may depend
on the exponent. Requiring that graph to work at all orders is impossible.
-/

@[expose] public section

open Filter SimpleGraph Set Cardinal Topology Asymptotics

namespace Erdos111

variable {V : Type} {G : SimpleGraph V}

/-- Even a common cutoff independent of the exponent cannot work. -/
theorem no_common_threshold (hG : ℵ_ 1 ≤ G.chromaticCardinal) (N : ℕ) :
    ∃ (n : ℕ), N ≤ n ∧ 0 < n ∧ ∃ ε : ℝ, 0 < ε ∧
      ∃ A : G.Subgraph, A.verts.Finite ∧ A.verts.ncard = n ∧
        ∀ E : Set (Sym2 V), E ⊆ A.edgeSet → E.Finite →
          (A.deleteEdges E).coe.IsBipartite → (n : ℝ) ^ (1 + ε) < E.ncard := by
  obtain ⟨n, hn, hp, A, hf, ha, he⟩ :=
    ((eventually_ge_atTop N).and (large_subgraph hG 2)).exists
  have hpos := Nat.cast_pos (α := ℝ) |>.mpr hp
  have ht : Tendsto (fun t : ℝ => (n : ℝ) ^ t) (𝓝 1) (𝓝 (n : ℝ)) := by
    simpa using (Real.continuousAt_const_rpow (b := 1) hpos.ne').tendsto
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 1, (n : ℝ) ^ t < 2 * n :=
    eventually_nhdsWithin_of_eventually_nhds
      (ht.eventually (gt_mem_nhds (by linarith : (n : ℝ) < 2 * n)))
  obtain ⟨t, ht', hlt⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t from self_mem_nhdsWithin).and hs).exists
  refine ⟨n, hn, hp, t - 1, sub_pos.mpr ht', A, hf, ha, ?_⟩
  intro E hE fin hb
  rw [show 1 + (t - 1) = t by ring]
  exact hlt.trans (he E hE fin hb)

/-- The strict bound with leading constant one, simultaneously in the
exponent, provided each exponent may have its own starting order. -/
theorem common_graph_eventually :
    ∃ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ A : G.Subgraph, A.verts.Finite → A.verts.ncard = n →
          ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧
            (E.ncard : ℝ) < (n : ℝ) ^ (1 + ε) ∧ (A.deleteEdges E).coe.IsBipartite := by
  obtain ⟨V, G, hc, h⟩ := slow_profile (fun k => 2 ^ k)
  have hu := uniform_bound G (fun k n hn =>
    (h k n hn).trans (Nat.mul_le_mul_left k (Nat.sub_le n 1)))
  refine ⟨V, G, hc, ?_⟩
  intro ε hε
  have hδ : 0 < ε / 2 := half_pos hε
  obtain ⟨c, _, hb⟩ := (hu _ hδ).exists_pos
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [hb.bound, ht.eventually (eventually_gt_atTop c),
    eventually_gt_atTop (0 : ℕ)] with n hn hcn hn'
  intro A ha he
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
  obtain ⟨E, he', hf, hle, hbi⟩ := exists_deletion A ha
  rw [he] at hle
  refine ⟨E, he', hf, (Nat.cast_le.mpr hle).trans_lt ?_, hbi⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg
    (Real.rpow_nonneg hpos.le _)] at hn
  apply hn.trans_lt
  calc
    _ < (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (1 + ε / 2) :=
      mul_lt_mul_of_pos_right hcn (Real.rpow_pos_of_pos hpos _)
    _ = (n : ℝ) ^ (1 + ε) := by rw [← Real.rpow_add hpos]; congr 1; ring

end Erdos111
