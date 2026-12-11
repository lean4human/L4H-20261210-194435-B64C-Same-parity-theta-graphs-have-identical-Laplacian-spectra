import Target

open Matrix

private def thetaColor (lengths : Fin 3 → ℕ) : ThetaVertex lengths → Bool
  | .inl u => decide (u = 1 ∧ lengths 0 % 2 = 1)
  | .inr ⟨_, j⟩ => decide ((j.val + 1) % 2 = 1)

private lemma unequal_parity_colors {a b : ℕ} (h : a % 2 ≠ b % 2) :
    decide (a % 2 = 1) ≠ decide (b % 2 = 1) := by
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1
  · exact (h (ha.trans hb.symm)).elim
  · simp [ha, hb]
  · simp [ha, hb]
  · exact (h (by omega)).elim

private lemma theta_color_adj (lengths : Fin 3 → ℕ) (hl : ∀ i, 2 ≤ lengths i)
    (hp : ∀ i, lengths i % 2 = lengths 0 % 2) {u v : ThetaVertex lengths}
    (h : (thetaGraph lengths).Adj u v) : thetaColor lengths u ≠ thetaColor lengths v := by
  unfold thetaGraph at h
  rw [SimpleGraph.fromRel_adj] at h
  let directed : ThetaVertex lengths → ThetaVertex lengths → Prop
    | .inl u, .inl v => u = 0 ∧ v = 1 ∧ ∃ i, lengths i = 1
    | .inl u, .inr ⟨_, j⟩ => u = 0 ∧ j.val = 0
    | .inr ⟨i, j⟩, .inl v => v = 1 ∧ j.val + 1 = lengths i - 1
    | .inr ⟨i, j⟩, .inr ⟨i', j'⟩ => i = i' ∧ j.val + 1 = j'.val
  have directed_color (w z : ThetaVertex lengths) (edge : directed w z) :
      thetaColor lengths w ≠ thetaColor lengths z := by
    cases w with
    | inl w =>
      cases z with
      | inl z =>
        obtain ⟨_, _, i, hi⟩ := edge
        have := hl i
        omega
      | inr z =>
        obtain ⟨i,j⟩ := z
        obtain ⟨rfl,hj⟩ := edge
        simp [thetaColor, hj]
    | inr w =>
      obtain ⟨i,j⟩ := w
      cases z with
      | inl z =>
        obtain ⟨rfl,hj⟩ := edge
        have ne : (j.val + 1) % 2 ≠ lengths 0 % 2 := by
          have hpi := hp i
          have hli := hl i
          omega
        simpa [thetaColor] using unequal_parity_colors ne
      | inr z =>
        obtain ⟨i',j'⟩ := z
        obtain ⟨_,hj⟩ := edge
        exact unequal_parity_colors (by omega : (j.val + 1) % 2 ≠ (j'.val + 1) % 2)
  change u ≠ v ∧ (directed u v ∨ directed v u) at h
  rcases h.2 with hforward | hbackward
  · exact directed_color u v hforward
  · exact Ne.symm (directed_color v u hbackward)

private lemma sign_conjugates {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (color : V → Bool) (hcolor : ∀ u v, G.Adj u v → color u ≠ color v) :
    let S := Matrix.diagonal (fun v => if color v then (-1 : ℝ) else 1)
    S * spectralMatrix G 1 * S = spectralMatrix G (-1) ∧ S * S = 1 := by
  classical
  dsimp only
  constructor
  · ext u v
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    unfold spectralMatrix SimpleGraph.degMatrix
    by_cases huv : u = v
    · subst v
      cases color u <;> simp [SimpleGraph.adjMatrix_apply]
    · by_cases ha : G.Adj u v
      · have hne := hcolor u v ha
        cases hu : color u <;> cases hv : color v <;>
          simp_all [Matrix.diagonal_apply_ne, SimpleGraph.adjMatrix_apply]
      · simp [Matrix.diagonal, huv, SimpleGraph.adjMatrix_apply, ha]
  · rw [Matrix.diagonal_mul_diagonal]
    ext u v
    by_cases huv : u = v
    · subst v
      cases h : color u <;> simp [h]
    · simp [Matrix.diagonal_apply_ne _ huv, Matrix.one_apply_ne huv]

private lemma spectral_comparison {V : Type} [Fintype V] [dec : DecidableEq V] (G : SimpleGraph V)
    (color : V → Bool) (hcolor : ∀ u v, G.Adj u v → color u ≠ color v) :
    let L := spectralMatrix G 1
    let Q := spectralMatrix G (-1)
    (∃ c : V → Bool, (∀ u v, G.Adj u v → c u ≠ c v) ∧
      let S := Matrix.diagonal (fun v => if c v then (-1 : ℝ) else 1)
      S * L * S = Q) ∧
    L.charpoly = Q.charpoly ∧
    (∀ x, eigenMultiplicity G 1 x = eigenMultiplicity G (-1) x) ∧
    (maxMultiplicity G 1 = metricDimension G ↔ maxMultiplicity G (-1) = metricDimension G) := by
  classical
  dsimp only
  let S := Matrix.diagonal (fun v => if color v then (-1 : ℝ) else 1)
  let L := spectralMatrix G 1
  let Q := spectralMatrix G (-1)
  have ⟨hconj, hsq⟩ := sign_conjugates G color hcolor
  change S * L * S = Q at hconj
  change S * S = 1 at hsq
  have hchar : L.charpoly = Q.charpoly := by
    rw [← hconj, Matrix.charpoly_mul_comm (S * L) S, ← Matrix.mul_assoc, hsq, one_mul]
  have hcharFor (d : DecidableEq V) :
      @Matrix.charpoly ℝ _ V d _ L = @Matrix.charpoly ℝ _ V d _ Q := by
    have hd : d = dec := Subsingleton.elim _ _
    subst d
    exact hchar
  have hm : eigenMultiplicity G 1 = eigenMultiplicity G (-1) := by
    funext x
    unfold eigenMultiplicity
    exact congrArg (fun p : Polynomial ℝ => p.rootMultiplicity x) (hcharFor _)
  have hmax : maxMultiplicity G 1 = maxMultiplicity G (-1) :=
    congrArg (fun m : ℝ → ℕ => sSup (Set.range m)) hm
  exact ⟨⟨color, hcolor, hconj⟩, hchar, congrFun hm,
    ⟨fun he => hmax.symm.trans he, fun he => hmax.trans he⟩⟩

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro a b c ha hab hbc habp hbcp
  let lengths := thetaLengths a b c
  have hl (i : Fin 3) : 2 ≤ lengths i := by
    fin_cases i <;> simp [lengths] <;> omega
  have hp (i : Fin 3) : lengths i % 2 = lengths 0 % 2 := by
    fin_cases i <;> simp [lengths] <;> omega
  exact spectral_comparison (thetaGraph lengths) (thetaColor lengths)
    (fun _ _ h => theta_color_adj lengths hl hp h)
