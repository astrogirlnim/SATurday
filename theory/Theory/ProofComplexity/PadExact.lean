import Theory.ProofComplexity.ReviewPadding
import Theory.ProofComplexity.CSExpansion

/-!
# Exact-size padding (referee follow-up 6, completed)

For every `n ≥ 288` the graph `padFam n` has exactly `n` vertices, maximum degree at most `4`, is
connected and has inverse expansion `2 * mggF2CubK = 328`.  Construction (pendant padding): take
`m = ⌊√(n/8)⌋`, so `N = 8 m^2 ≤ n < 2N`, the cubic expander `cubFam m` on the first `N` vertices, and
attach the new vertex `N + i` as a leaf to the old vertex `i` for `i < n - N`.

Expansion argument (`padGraph_expansion`): for `S` with `2|S| ≤ n` let `S0` be its old part and `B`
the set of cut pendant edges.  Every new vertex in `S` is either a leaf over `S0` or the far end of a
cut pendant edge, so `|S| ≤ 2|S0| + |B|`; the same holds for the complement, and `B` is the same set
for `S` and its complement.  The cut of `S` contains the cut of `S0` in the old graph and `B`
(disjointly).  If `2|S0| ≤ N` use `|S0| ≤ k|∂S0|`; otherwise use the old complement (smaller than
`N/2`) and `|S| ≤ |Sᶜ|`.  Either way `|S| ≤ 2k|∂S|`.

Then the headline Tseitin bounds are restated at exact size `n`: polynomial calculus degree,
tree-like and dag-like `Res(lin F_p)`, and Pang's dag-like `Res(lin F_p)` exponential bound (with
constant `4 cC` in place of `cC`), plus the explicit nonvacuous instance.
-/

namespace SATurday.ProofComplexity

open Finset Classical

/-- `FinEdge n` is finite (used only to write the pendant edge set as a filter). -/
noncomputable instance finEdgeFintype (n : ℕ) : Fintype (FinEdge n) := by
  unfold FinEdge; infer_instance

/-! ## The padded graph -/

/-- Embed an edge on `Fin N` into `Fin n` (`N ≤ n`), keeping the endpoint labels. -/
def padEmb {N n : ℕ} (h : N ≤ n) (e : FinEdge N) : FinEdge n :=
  ⟨(Fin.castLE h e.val.1, Fin.castLE h e.val.2), e.property⟩

theorem padEmb_injective {N n : ℕ} (h : N ≤ n) : Function.Injective (padEmb h) := by
  intro e e' he
  have h1 : (e.val.1 : ℕ) = e'.val.1 := congrArg (fun x : FinEdge n => (x.val.1 : ℕ)) he
  have h2 : (e.val.2 : ℕ) = e'.val.2 := congrArg (fun x : FinEdge n => (x.val.2 : ℕ)) he
  exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))

/-- Pendant edges `{v, v + N}` on `Fin n`. -/
noncomputable def padPend (N n : ℕ) : FinGraph n :=
  univ.filter fun e : FinEdge n => (e.val.2 : ℕ) = e.val.1 + N

/-- The padded graph: `G` on the first `N` vertices, plus the pendant edges `{i, N + i}`. -/
noncomputable def padGraph {N n : ℕ} (G : FinGraph N) (h : N ≤ n) : FinGraph n :=
  G.image (padEmb h) ∪ padPend N n

theorem mem_padPend {N n : ℕ} {e : FinEdge n} : e ∈ padPend N n ↔ (e.val.2 : ℕ) = e.val.1 + N := by
  simp [padPend]

theorem padPend_ext {N n : ℕ} {e e' : FinEdge n} (he : e ∈ padPend N n) (he' : e' ∈ padPend N n)
    (h : e.val.1 = e'.val.1 ∨ e.val.2 = e'.val.2) : e = e' := by
  rw [mem_padPend] at he he'
  have key : (e.val.1 : ℕ) = e'.val.1 ∧ (e.val.2 : ℕ) = e'.val.2 := by
    rcases h with h | h
    · have := congrArg Fin.val h; omega
    · have := congrArg Fin.val h; omega
  exact Subtype.ext (Prod.ext (Fin.ext key.1) (Fin.ext key.2))

theorem padPend_fst_lt {N n : ℕ} (hn : n ≤ 2 * N) {e : FinEdge n} (he : e ∈ padPend N n) :
    (e.val.1 : ℕ) < N := by
  have h1 := mem_padPend.1 he
  have h2 := e.val.2.isLt
  omega

theorem padPend_exists {N n : ℕ} (hn : n ≤ 2 * N) (v : Fin n) (hv : N ≤ (v : ℕ)) :
    ∃ e ∈ padPend N n, e.val.2 = v := by
  have hvn := v.isLt
  have hN : 0 < N := by omega
  refine ⟨⟨(⟨(v : ℕ) - N, by omega⟩, v), Fin.lt_def.2 (by simp; omega)⟩, ?_, rfl⟩
  rw [mem_padPend]
  simp only
  omega

theorem padEmb_disjoint {N n : ℕ} (h : N ≤ n) (G : FinGraph N) :
    Disjoint (G.image (padEmb h)) (padPend N n) := by
  rw [disjoint_left]
  intro e he he'
  obtain ⟨e', -, rfl⟩ := mem_image.1 he
  have h1 := mem_padPend.1 he'
  have h2 := e'.val.2.isLt
  simp only [padEmb, Fin.val_castLE] at h1
  omega

/-! ## Degree, connectivity, edge counts -/

theorem padGraph_degree_le {N n Δ : ℕ} {G : FinGraph N} (h : N ≤ n) (hn : n ≤ 2 * N)
    (hΔ : ∀ v, degree G v ≤ Δ) (v : Fin n) : degree (padGraph G h) v ≤ Δ + 1 := by
  unfold degree incident padGraph
  rw [filter_union]
  refine (card_union_le _ _).trans (add_le_add ?_ ?_)
  · by_cases hv : (v : ℕ) < N
    · refine (card_le_card (t := (incident G ⟨v, hv⟩).image (padEmb h)) ?_).trans
        (card_image_le.trans (hΔ _))
      intro e he
      simp only [mem_filter, mem_image] at he
      obtain ⟨⟨e', he', rfl⟩, hinc⟩ := he
      refine mem_image.2 ⟨e', mem_incident_iff.2 ⟨he', ?_⟩, rfl⟩
      rcases hinc with h1 | h1
      · left; apply Fin.ext; have := congrArg Fin.val h1; simpa [padEmb] using this
      · right; apply Fin.ext; have := congrArg Fin.val h1; simpa [padEmb] using this
    · have hE : (G.image (padEmb h)).filter (fun e => e.val.1 = v ∨ e.val.2 = v) = ∅ := by
        refine filter_eq_empty_iff.2 fun e he hinc => ?_
        obtain ⟨e', -, rfl⟩ := mem_image.1 he
        have a1 := e'.val.1.isLt
        have a2 := e'.val.2.isLt
        rcases hinc with h1 | h1
        · have := congrArg Fin.val h1; simp [padEmb] at this; omega
        · have := congrArg Fin.val h1; simp [padEmb] at this; omega
      rw [hE, card_empty]; exact Nat.zero_le _
  · refine card_le_one.2 fun a ha b hb => ?_
    obtain ⟨ha, hia⟩ := mem_filter.1 ha
    obtain ⟨hb, hib⟩ := mem_filter.1 hb
    have ha' := mem_padPend.1 ha
    have hb' := mem_padPend.1 hb
    have a2 := a.val.2.isLt
    have b2 := b.val.2.isLt
    have key : (a.val.1 : ℕ) = b.val.1 ∧ (a.val.2 : ℕ) = b.val.2 := by
      rcases hia with h1 | h1 <;> rcases hib with h2 | h2 <;>
        · have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
    exact Subtype.ext (Prod.ext (Fin.ext key.1) (Fin.ext key.2))

theorem padGraph_connected {N n : ℕ} {G : FinGraph N} (h : N ≤ n) (hn : n ≤ 2 * N)
    (hG : G.IsConnected) : (padGraph G h).IsConnected := by
  set G' := padGraph G h
  have hsymm : Symmetric G'.Adj := fun a b ⟨e, he, hab⟩ => ⟨e, he, hab.symm⟩
  have hlift : ∀ a b : Fin N, G.Reachable a b →
      G'.Reachable (Fin.castLE h a) (Fin.castLE h b) := by
    intro a b hab
    refine Relation.ReflTransGen.lift (Fin.castLE h) (fun x y hxy => ?_) hab
    obtain ⟨e, he, hxy⟩ := hxy
    refine ⟨padEmb h e, mem_union_left _ (mem_image_of_mem _ he), ?_⟩
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hroot : ∀ w : Fin n, ∃ a : Fin N, G'.Reachable (Fin.castLE h a) w := by
    intro w
    by_cases hw : (w : ℕ) < N
    · refine ⟨⟨w, hw⟩, ?_⟩
      have : Fin.castLE h ⟨w, hw⟩ = w := Fin.ext rfl
      rw [this]; exact Relation.ReflTransGen.refl
    · obtain ⟨e, he, he2⟩ := padPend_exists hn w (by omega)
      have h1 := padPend_fst_lt hn he
      exact ⟨⟨e.val.1, h1⟩, Relation.ReflTransGen.single
        ⟨e, mem_union_right _ he, Or.inl ⟨Fin.ext rfl, he2⟩⟩⟩
  intro u v
  obtain ⟨a, ha⟩ := hroot u
  obtain ⟨b, hb⟩ := hroot v
  exact (Relation.ReflTransGen.symmetric hsymm ha).trans ((hlift a b (hG a b)).trans hb)

/-- Handshake bound: `2 |E| ≤ Δ N` when all degrees are at most `Δ`. -/
theorem two_card_le_of_degree_le {N Δ : ℕ} {G : FinGraph N} (hΔ : ∀ v, degree G v ≤ Δ) :
    2 * G.card ≤ Δ * N := by
  have h := sum_degree_eq_two_internal_add_boundary G univ
  rw [edgeBoundary_univ, card_empty, add_zero] at h
  have hI : edgesInternal G univ = G := by
    ext e; simp [edgesInternal]
  rw [hI] at h
  rw [← h]
  calc ∑ v ∈ (univ : Finset (Fin N)), degree G v ≤ ∑ _v ∈ (univ : Finset (Fin N)), Δ :=
        sum_le_sum fun v _ => hΔ v
    _ = Δ * N := by simp [mul_comm]

theorem padPend_card {N n : ℕ} (h : N ≤ n) : N + (padPend N n).card ≤ n := by
  have hd : Disjoint ((univ : Finset (Fin N)).image (Fin.castLE h))
      ((padPend N n).image fun e => e.val.2) := by
    rw [disjoint_left]
    intro v h1 h2
    obtain ⟨u, -, rfl⟩ := mem_image.1 h1
    obtain ⟨e, he, he2⟩ := mem_image.1 h2
    have h3 := mem_padPend.1 he
    have h4 : (e.val.2 : ℕ) = u := by rw [he2]; rfl
    have := u.isLt
    omega
  have hinj : Set.InjOn (fun e : FinEdge n => e.val.2) (padPend N n : Set (FinEdge n)) :=
    fun a ha b hb hab => padPend_ext ha hb (Or.inr hab)
  have := card_le_univ (((univ : Finset (Fin N)).image (Fin.castLE h)) ∪
    ((padPend N n).image fun e => e.val.2))
  rw [card_union_of_disjoint hd, card_image_of_injective _ (Fin.castLE_injective h),
    card_image_of_injOn hinj, card_univ, Fintype.card_fin, Fintype.card_fin] at this
  exact this

theorem padGraph_card_ge {N n : ℕ} (G : FinGraph N) (h : N ≤ n) : G.card ≤ (padGraph G h).card := by
  rw [← card_image_of_injective G (padEmb_injective h)]
  exact card_le_card subset_union_left

theorem padGraph_card_le {N n : ℕ} (G : FinGraph N) (h : N ≤ n) :
    (padGraph G h).card ≤ G.card + (padPend N n).card :=
  (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)

/-! ## Expansion -/

/-- Old part of a vertex set. -/
noncomputable def padOld {N n : ℕ} (h : N ≤ n) (S : Finset (Fin n)) : Finset (Fin N) :=
  univ.filter fun u => Fin.castLE h u ∈ S

theorem padOld_compl {N n : ℕ} (h : N ≤ n) (S : Finset (Fin n)) :
    padOld h (univ \ S) = univ \ padOld h S := by
  ext u; simp [padOld]

theorem padGraph_card_le_old {N n : ℕ} (h : N ≤ n) (hn : n ≤ 2 * N) (S : Finset (Fin n)) :
    S.card ≤ 2 * (padOld h S).card + (edgeBoundary (padPend N n) S).card := by
  set P := padPend N n
  have hcov : S ⊆ ((S.filter fun v : Fin n => v.val < N) ∪
      (P.filter fun e => e.val.1 ∈ S).image (fun e => e.val.2)) ∪
      (edgeBoundary P S).image (fun e => e.val.2) := by
    intro v hv
    by_cases hvN : (v : ℕ) < N
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hv, hvN⟩))
    · obtain ⟨e, he, he2⟩ := padPend_exists hn v (by omega)
      by_cases h1 : e.val.1 ∈ S
      · exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨e, mem_filter.2 ⟨he, h1⟩, he2⟩))
      · refine mem_union_right _ (mem_image.2 ⟨e, mem_edgeBoundary_iff.2 ⟨he, Or.inr ⟨h1, ?_⟩⟩, he2⟩)
        rw [he2]; exact hv
  have hA : (S.filter fun v : Fin n => v.val < N).card ≤ (padOld h S).card := by
    refine (card_le_card (t := (padOld h S).image (Fin.castLE h)) ?_).trans card_image_le
    intro v hv
    obtain ⟨hvS, hvN⟩ := mem_filter.1 hv
    have e : Fin.castLE h ⟨v, hvN⟩ = v := Fin.ext rfl
    refine mem_image.2 ⟨⟨v, hvN⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, e⟩
    rw [e]; exact hvS
  have hinj1 : Set.InjOn (fun e : FinEdge n => e.val.1) ((P.filter fun e => e.val.1 ∈ S) : Set (FinEdge n)) :=
    fun a ha b hb hab => padPend_ext (mem_filter.1 ha).1 (mem_filter.1 hb).1 (Or.inl hab)
  have hB : (P.filter fun e => e.val.1 ∈ S).card ≤ (S.filter fun v : Fin n => v.val < N).card := by
    rw [← card_image_of_injOn hinj1]
    refine card_le_card fun v hv => ?_
    obtain ⟨e, he, rfl⟩ := mem_image.1 hv
    obtain ⟨heP, he1⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨he1, padPend_fst_lt hn heP⟩
  have hc := card_le_card hcov
  have u1 := card_union_le ((S.filter fun v : Fin n => v.val < N) ∪
      (P.filter fun e => e.val.1 ∈ S).image (fun e => e.val.2))
      ((edgeBoundary P S).image (fun e => e.val.2))
  have u2 := card_union_le (S.filter fun v : Fin n => v.val < N)
      ((P.filter fun e => e.val.1 ∈ S).image (fun e => e.val.2))
  have i1 : ((P.filter fun e => e.val.1 ∈ S).image (fun e => e.val.2)).card ≤
      (P.filter fun e => e.val.1 ∈ S).card := card_image_le
  have i2 : ((edgeBoundary P S).image (fun e => e.val.2)).card ≤ (edgeBoundary P S).card :=
    card_image_le
  omega

theorem padGraph_boundary {N n : ℕ} {G : FinGraph N} (h : N ≤ n) (S : Finset (Fin n)) :
    (edgeBoundary G (padOld h S)).card + (edgeBoundary (padPend N n) S).card ≤
      (edgeBoundary (padGraph G h) S).card := by
  have hdisj : Disjoint ((edgeBoundary G (padOld h S)).image (padEmb h))
      (edgeBoundary (padPend N n) S) :=
    disjoint_of_subset_left (image_subset_image (edgeBoundary_subset _ _))
      (disjoint_of_subset_right (edgeBoundary_subset _ _) (padEmb_disjoint h G))
  rw [← card_image_of_injective _ (padEmb_injective h), ← card_union_of_disjoint hdisj]
  refine card_le_card (union_subset ?_ ?_)
  · intro e he
    obtain ⟨e', he', rfl⟩ := mem_image.1 he
    obtain ⟨he'G, hcut⟩ := mem_edgeBoundary_iff.1 he'
    refine mem_edgeBoundary_iff.2 ⟨mem_union_left _ (mem_image_of_mem _ he'G), ?_⟩
    simpa [padOld, padEmb] using hcut
  · intro e he
    obtain ⟨heP, hcut⟩ := mem_edgeBoundary_iff.1 he
    exact mem_edgeBoundary_iff.2 ⟨mem_union_right _ heP, hcut⟩

/-- **Expansion survives pendant padding** (up to `n ≤ 2N` new size): inverse expansion `k`
becomes `2k`. -/
theorem padGraph_expansion {N n k : ℕ} {G : FinGraph N} (h : N ≤ n) (hn : n ≤ 2 * N)
    (hk : 1 ≤ k) (hG : HasExpansionInv G k) : HasExpansionInv (padGraph G h) (2 * k) := by
  intro S _ hhalf
  set P := padPend N n
  set S0 := padOld h S
  have hbd := padGraph_boundary (G := G) h S
  have key : ∃ X : Finset (Fin N), X.card ≤ k * (edgeBoundary G S0).card ∧
      S.card ≤ 2 * X.card + (edgeBoundary P S).card := by
    by_cases h0 : 2 * S0.card ≤ N
    · refine ⟨S0, ?_, padGraph_card_le_old h hn S⟩
      rcases S0.eq_empty_or_nonempty with he | hne
      · rw [he]; simp
      · exact hG S0 hne h0
    · refine ⟨univ \ S0, ?_, ?_⟩
      · rw [edgeBoundary_sdiff_univ G S0]
        rcases (univ \ S0).eq_empty_or_nonempty with he | hne
        · rw [he]; simp
        · refine hG _ hne ?_
          rw [card_univ_diff, Fintype.card_fin]; omega
      · have h1 : (univ \ S).card ≤ 2 * (univ \ S0).card + (edgeBoundary P S).card := by
          have := padGraph_card_le_old h hn (univ \ S)
          rwa [padOld_compl, ← edgeBoundary_sdiff_univ] at this
        have h2 : (univ \ S).card = n - S.card := by rw [card_univ_diff, Fintype.card_fin]
        omega
  obtain ⟨X, hX1, hX2⟩ := key
  have hb : (edgeBoundary P S).card ≤ 2 * k * (edgeBoundary P S).card :=
    Nat.le_mul_of_pos_left _ (by omega)
  calc S.card ≤ 2 * X.card + (edgeBoundary P S).card := hX2
    _ ≤ 2 * k * ((edgeBoundary G S0).card + (edgeBoundary P S).card) := by nlinarith
    _ ≤ 2 * k * (edgeBoundary (padGraph G h) S).card := Nat.mul_le_mul_left _ hbd

/-! ## The exact-size family -/

/-- Scale index: `m = ⌊√(n/8)⌋`. -/
def padM (n : ℕ) : ℕ := Nat.sqrt (n / 8)

theorem padM_le (n : ℕ) : padM n * padM n * 8 ≤ n := by
  have := Nat.sqrt_le' (n / 8)
  rw [pow_two] at this
  unfold padM; omega

theorem padM_spec {F n : ℕ} (hF : 3 ≤ F) (hn : 8 * (F * F) ≤ n) :
    F ≤ padM n ∧ n ≤ 2 * (padM n * padM n * 8) := by
  unfold padM
  have hge : F ≤ Nat.sqrt (n / 8) := by rw [Nat.le_sqrt', pow_two]; omega
  refine ⟨hge, ?_⟩
  have h1 : n / 8 < (Nat.sqrt (n / 8) + 1) * (Nat.sqrt (n / 8) + 1) := by
    have := Nat.lt_succ_sqrt' (n / 8)
    simpa [pow_two] using this
  have := cubFam_size_gap (le_trans hF hge)
  omega

/-- **The exact-size family**: `cubFam (padM n)` on the first `8 m^2` vertices with pendant
leaves `{i, 8 m^2 + i}` for the remaining `n - 8 m^2` vertices.  Exactly `n` vertices. -/
noncomputable def padFam (n : ℕ) : FinGraph n := padGraph (cubFam (padM n)) (padM_le n)

/-- **Exact-size bounded-degree expanders.**  For every `n ≥ 288`, `padFam n` (on exactly `n`
vertices) has maximum degree at most `4`, is connected, and has inverse expansion
`2 * mggF2CubK = 328`. -/
theorem padFam_expander {n : ℕ} (hn : 288 ≤ n) :
    (∀ v, degree (padFam n) v ≤ 4) ∧ (padFam n).IsConnected ∧
      HasExpansionInv (padFam n) (2 * mggF2CubK) := by
  obtain ⟨hF, h2⟩ := padM_spec (F := mggInformativeFloor) (n := n) (by decide)
    (by unfold mggInformativeFloor; omega)
  obtain ⟨hreg, hconn, hexp⟩ := cubFam_props hF
  refine ⟨padGraph_degree_le _ h2 (fun v => (hreg v).le), padGraph_connected _ h2 hconn,
    padGraph_expansion _ h2 (by decide) hexp⟩

/-- Edge counts of `padFam n`: `n ≤ 4 |E|` and `2 |E| ≤ 3 n`. -/
theorem padFam_card {n : ℕ} (hn : 288 ≤ n) :
    n ≤ 4 * (padFam n).card ∧ 2 * (padFam n).card ≤ 3 * n := by
  obtain ⟨hF, h2⟩ := padM_spec (F := mggInformativeFloor) (n := n) (by decide)
    (by unfold mggInformativeFloor; omega)
  obtain ⟨hreg, -, -⟩ := cubFam_props hF
  have a1 := TseitinPC.card_G_ge hreg
  have a2 := padGraph_card_ge (cubFam (padM n)) (padM_le n)
  have a3 := two_card_le_of_degree_le (fun v => (hreg v).le)
  have a4 := padGraph_card_le (cubFam (padM n)) (padM_le n)
  have a5 := padPend_card (padM_le n)
  unfold padFam
  omega

theorem padFam_edge {n : ℕ} (hn : 288 ≤ n) : ∃ e, e ∈ padFam n := by
  obtain ⟨hF, -⟩ := padM_spec (F := mggInformativeFloor) (n := n) (by decide)
    (by unfold mggInformativeFloor; omega)
  obtain ⟨hreg, -, -⟩ := cubFam_props hF
  have hm : 0 < padM n * padM n * 8 := by
    have : 0 < padM n := lt_of_lt_of_le (by decide) hF
    positivity
  have hdeg0 := hreg ⟨0, hm⟩
  obtain ⟨e0, he0⟩ : (incident (cubFam (padM n)) ⟨0, hm⟩).Nonempty := by
    rw [← card_pos]; unfold degree at hdeg0; omega
  exact ⟨padEmb (padM_le n) e0, mem_union_left _ (mem_image_of_mem _ (mem_incident_iff.1 he0).1)⟩

end SATurday.ProofComplexity

/-! ## Pang's parameter lemma with a looser variable count -/

open SATurday.ProofComplexity SATurday.ProofComplexity.PCL MvPolynomial

namespace Pang

noncomputable section
open Classical

variable {p : ℕ} [Fact p.Prime]

theorem six_le_sq_add_nine (x : ℕ) : 6 * x ≤ x * x + 9 := by
  rcases Nat.lt_or_ge 6 x with h | h
  · nlinarith
  · interval_cases x <;> omega

/-- `Pang.exp_of_degree` with `V.card ≤ 4 n q` in place of `V.card ≤ 3 n q` (same constant
`cC`); the slack in `D ≥ cDmin` absorbs the extra factor `4/3`. -/
theorem exp_of_degree4 {Φ : CNF} {V : Finset ℕ} (R : Refutation Φ V p) {q n : ℕ} (hq : 2 ≤ q)
    (hn : cN0 p q ≤ n) (h1n : n ≤ 2 * V.card) (h2n : V.card ≤ 4 * n * q)
    (hw : ∀ C ∈ Φ, C.card ≤ q + 3)
    (h1 : (1 : PP p) ∉ CD (cnfAx Φ) (((n - 2) / 1312 - q * (q + 3)) / (q - 1))) :
    2 ^ (n / cC p q) ≤ R.S := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set d := p - 1 with hd
  have hd1 : 1 ≤ d := by omega
  set X := (n - 2) / 1312 with hX
  set D := (X - q * (q + 3)) / (q - 1) with hDdef
  have hq1 : 0 < q - 1 := by omega
  have hXge : q * (q + 3) + (q - 1) * cDmin p q ≤ X := by
    rw [hX, Nat.le_div_iff_mul_le (by norm_num)]
    unfold cN0 at hn; omega
  have hDmin : cDmin p q ≤ D := by
    rw [hDdef, Nat.le_div_iff_mul_le hq1]
    have e : cDmin p q * (q - 1) = (q - 1) * cDmin p q := mul_comm _ _
    omega
  have hdd : 1 ≤ d * d := Nat.one_le_iff_ne_zero.2 (by positivity)
  -- n ≤ cA * D
  have hnX : n ≤ 1312 * X + 1313 := by
    have h1 := Nat.div_add_mod (n - 2) 1312
    have h2 := Nat.mod_lt (n - 2) (show 0 < 1312 by norm_num)
    rw [← hX] at h1
    omega
  have hXD : X < (q - 1) * (D + 1) + q * (q + 3) := by
    have h1 := Nat.div_add_mod (X - q * (q + 3)) (q - 1)
    have h2 := Nat.mod_lt (X - q * (q + 3)) hq1
    rw [← hDdef] at h1
    have hXq : q * (q + 3) ≤ X := by
      have : 0 ≤ (q - 1) * cDmin p q := Nat.zero_le _
      omega
    have e : (q - 1) * (D + 1) = (q - 1) * D + (q - 1) := by ring
    omega
  unfold cDmin at hDmin
  have hnD : n ≤ cA q * D := by
    unfold cA
    have e1 : (q - 1) * (D + 1) ≤ q * D + q := by
      have : (q - 1) * (D + 1) = (q - 1) * D + (q - 1) := by ring
      have h6 : (q - 1) * D ≤ q * D := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega
    have e2 : q * (q + 3) ≤ q * D := Nat.mul_le_mul_left _ (by omega)
    have e3 : q ≤ D := by omega
    have e4 : X ≤ (2 * q + 1) * D := by nlinarith [e1, e2, e3, hXD]
    have e5 : 1312 * X ≤ 1312 * ((2 * q + 1) * D) := Nat.mul_le_mul_left _ e4
    nlinarith [e5, hnX, hDmin]
  -- parameters
  set K := D / 4 with hK
  set t := D / (8 * (d * d)) with ht
  have hK4 : 4 * K ≤ D := Nat.mul_div_le D 4
  have hK4' : D ≤ 4 * K + 3 := by omega
  have ht8 : 8 * (d * d) * t ≤ D := Nat.mul_div_le D _
  have hT : 8 * (t * (d * d)) ≤ D := by nlinarith [ht8]
  have hT' : 8 * (t * ((p - 1) * (p - 1))) ≤ D := hT
  have ht1 : 1 ≤ t := Nat.div_pos (by nlinarith [hDmin]) (by omega)
  have hDX : D ≤ X := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hXn : 1312 * X ≤ n := by
    rw [hX]; exact (Nat.mul_div_le (n - 2) 1312).trans (Nat.sub_le _ _)
  have hKV : K ≤ V.card := by omega
  have hD6 : D ≤ 6 * (K - 2 * d) := by omega
  have hsq1 := six_le_sq_add_nine d
  have hsq2 := six_le_sq_add_nine (p - 1)
  have hD9 : 2 * D ≤ 9 * (K - 2 * d) := by omega
  have hlamb : V.card ≤ cLam q * (K - 2 * d) := by
    calc V.card ≤ 4 * n * q := h2n
      _ ≤ 4 * (cA q * D) * q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnD)
      _ = 2 * cA q * (2 * D) * q := by ring
      _ ≤ 2 * cA q * (9 * (K - 2 * d)) * q :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD9)
      _ = cLam q * (K - 2 * d) := by unfold cLam; ring
  have hsz := size_exp (Φ := Φ) (V := V) R (D := D) (K := K) (t := t) (w := q + 3) (lam := cLam q)
    (by omega) h1 ht1 hw (by omega) hKV (by omega) (by omega) (by omega) hlamb
  refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) hsz
  have e : cC p q = cA q * (8 * (d * d)) * cS p q := rfl
  rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  have h1' : n / cA q ≤ D := Nat.div_le_of_le_mul hnD
  have h2' : n / cA q / (8 * (d * d)) ≤ t := Nat.div_le_div_right h1'
  exact Nat.div_le_div_right h2'

end

end Pang

namespace SATurday.ProofComplexity

open Finset

/-! ## Tseitin bounds at exact size `n` -/

/-- Floor ingredients. -/
def padF (p q : ℕ) : ℕ :=
  tseitinFloor p q + 2624 * (q * (q + 4) + (q - 1) * (p - 1) * (q + 5)) + 10496 * q + 8

/-- Size threshold for the exact-size Tseitin theorems: `8 (padF p q)^2`. -/
def padFloor (p q : ℕ) : ℕ := 8 * (padF p q * padF p q)

/-- PC degree bound at exact size `n`, for max degree `4` and inverse expansion `328`. -/
def padDeg (q n : ℕ) : ℕ := ((n - 2) / 2624 - q * (q + 4)) / (q - 1)

/-- Width parameter for the dag-like `Res(lin F_p)` bound at exact size `n`. -/
def padW (p q n : ℕ) : ℕ := padDeg q n / (p - 1)

theorem padFloor_spec {p q n : ℕ} (hn : padFloor p q ≤ n) :
    288 ≤ n ∧ tseitinFloor p q ≤ padM n ∧ 2 * padF p q ≤ n := by
  have hF0 : 3 ≤ tseitinFloor p q := by
    unfold tseitinFloor; have : 0 < mggF2CubFloor := by decide
    omega
  have hF : 3 ≤ padF p q := by unfold padF; omega
  have hFF : 2 * padF p q ≤ 8 * (padF p q * padF p q) := by nlinarith
  obtain ⟨hm, -⟩ := padM_spec hF hn
  have h288 : 288 ≤ 8 * (padF p q * padF p q) := by
    have : 6 ≤ padF p q := by
      unfold padF; have : 0 < mggF2CubFloor := by decide
      unfold tseitinFloor; omega
    nlinarith
  refine ⟨by unfold padFloor at hn; omega, le_trans (by unfold padF; omega) hm, ?_⟩
  unfold padFloor at hn; omega

namespace TseitinPC

noncomputable section
open Classical

variable {q : ℕ} [NeZero q]

/-- `tcnf_clause_props` for maximum degree `q + 3` (instead of `3`-regular). -/
theorem tcnf_clause_props_deg {n : ℕ} {G : FinGraph n} {b : Fin n → ZMod q}
    (hdeg : ∀ v, degree G v ≤ q + 3) {C : Clause} (hC : C ∈ tcnf G q b) :
    C.image Literal.var ⊆ tVars G q ∧ C.card ≤ q + 3 := by
  rcases mem_tcnf hC with ⟨e, rfl⟩ | ⟨e, j, j', hj, hj', -, rfl⟩ | ⟨v, α, -, rfl⟩
  · refine ⟨fun i hi => ?_, ?_⟩
    · obtain ⟨l, hl, rfl⟩ := mem_image.1 hi
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hl
      exact mem_image.2 ⟨(e, j), mem_product.2 ⟨mem_univ _, hj⟩, rfl⟩
    · unfold aloC; exact card_image_le.trans (by simp)
  · refine ⟨fun i hi => ?_, ?_⟩
    · obtain ⟨l, hl, rfl⟩ := mem_image.1 hi
      simp only [amoC, mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact mem_image.2 ⟨(e, j), mem_product.2 ⟨mem_univ _, mem_range.2 hj⟩, rfl⟩
      · exact mem_image.2 ⟨(e, j'), mem_product.2 ⟨mem_univ _, mem_range.2 hj'⟩, rfl⟩
    · unfold amoC; exact (card_insert_le _ _).trans (by simp)
  · refine ⟨fun i hi => ?_, ?_⟩
    · obtain ⟨l, hl, rfl⟩ := mem_image.1 hi
      obtain ⟨e, -, rfl⟩ := mem_image.1 hl
      exact mem_image.2 ⟨(e, (α e).val), mem_product.2 ⟨mem_univ _, mem_range.2 (ZMod.val_lt _)⟩, rfl⟩
    · unfold vC
      exact card_image_le.trans ((card_incE_le v).trans (hdeg v))

theorem padFam_clause_props {n : ℕ} (hn : 288 ≤ n) (hq : 2 ≤ q) {b : Fin n → ZMod q} {C : Clause}
    (hC : C ∈ tcnf (padFam n) q b) :
    C.image Literal.var ⊆ tVars (padFam n) q ∧ C.card ≤ q + 3 :=
  tcnf_clause_props_deg (fun v => ((padFam_expander hn).1 v).trans (by omega)) hC

/-- No PC refutation over `ZMod p` of degree `d` for the one hot Tseitin mod `q` formula on
`padFam n`, as soon as `2624 ((q-1) d + q^2 + 4q) + 2 ≤ n`. -/
theorem padFam_no_pcd (p : ℕ) [Fact p.Prime] (hq : 2 ≤ q) (hpq : ¬ p ∣ q) {n : ℕ} (hn : 288 ≤ n)
    {d : ℕ} (hd : 2624 * ((q - 1) * d + q * q + q * 4) + 2 ≤ n) (b : Fin n → ZMod q) :
    ¬ PCD (cnfAx (F := ZMod p) (tcnf (padFam n) q b)) d 1 := by
  obtain ⟨hdeg, -, hexp⟩ := padFam_expander hn
  obtain ⟨e0, he0⟩ := padFam_edge hn
  haveI : NeZero ((q : ℕ) : ZMod p) := ⟨fun h => hpq ((ZMod.natCast_eq_zero_iff q p).1 h)⟩
  haveI : IsCyclotomicExtension {q} (ZMod p) (CyclotomicField q (ZMod p)) :=
    CyclotomicField.isCyclotomicExtension q (ZMod p)
  have hω := IsCyclotomicExtension.zeta_spec q (ZMod p) (CyclotomicField q (ZMod p))
  have hk : mggF2CubK = 164 := rfl
  refine tseitin_bool_degree (algebraMap (ZMod p) (CyclotomicField q (ZMod p))) hω hq (by omega)
    hexp b he0 (Δ := 4) hdeg ?_
  rw [hk]
  omega

end
end TseitinPC

open TseitinPC

theorem padDeg_arith {n q : ℕ} (h4 : 2624 * (q * (q + 4)) + 8 ≤ n) :
    2624 * ((q - 1) * padDeg q n + q * q + q * 4) + 2 ≤ n := by
  have hX : q * (q + 4) ≤ (n - 2) / 2624 :=
    (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
  have h1 : (q - 1) * padDeg q n ≤ (n - 2) / 2624 - q * (q + 4) := by
    unfold padDeg; rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have h2 : (n - 2) / 2624 * 2624 ≤ n - 2 := Nat.div_mul_le_self _ _
  have h3 : q * q + q * 4 = q * (q + 4) := by ring
  rw [add_assoc, h3]
  generalize (q - 1) * padDeg q n = A at h1 ⊢
  generalize q * (q + 4) = Q at h1 h4 hX ⊢
  generalize (n - 2) / 2624 = X at h1 h2 hX
  omega

theorem padP_arith {p q n : ℕ} (hcN : Pang.cN0 p q ≤ (n - 2624 * q) / 2) :
    2624 * ((q - 1) * (((((n - 2624 * q) / 2) - 2) / 1312 - q * (q + 3)) / (q - 1)) +
      q * q + q * 4) + 2 ≤ n := by
  have hY : (n - 2624 * q) / 2 * 2 ≤ n - 2624 * q := Nat.div_mul_le_self _ _
  generalize hYd : (n - 2624 * q) / 2 = Y at hcN hY ⊢
  unfold Pang.cN0 at hcN
  have hX : q * (q + 3) ≤ (Y - 2) / 1312 :=
    (Nat.le_div_iff_mul_le (by norm_num)).2 (by
      have : 0 ≤ (q - 1) * Pang.cDmin p q := Nat.zero_le _
      generalize q * (q + 3) = Q at hcN ⊢
      generalize (q - 1) * Pang.cDmin p q = B at hcN
      omega)
  have h1 : (q - 1) * (((Y - 2) / 1312 - q * (q + 3)) / (q - 1)) ≤ (Y - 2) / 1312 - q * (q + 3) := by
    rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have h2 : (Y - 2) / 1312 * 1312 ≤ Y - 2 := Nat.div_mul_le_self _ _
  have h3 : q * q + q * 4 = q * (q + 3) + q := by ring
  rw [add_assoc, h3]
  generalize (q - 1) * (((Y - 2) / 1312 - q * (q + 3)) / (q - 1)) = A at h1 ⊢
  generalize q * (q + 3) = Q at h1 hX ⊢
  generalize (Y - 2) / 1312 = X at h1 h2 hX
  omega

/-- **PC degree at exact size `n`.**  For every `n ≥ padFloor p q`, on `padFam n` (exactly `n`
vertices, max degree `≤ 4`, connected, inverse expansion `328`), for every charge, the one hot
Tseitin mod `q` CNF has no polynomial calculus refutation over `ZMod p` of degree
`padDeg q n = ((n - 2) / 2624 - q (q + 4)) / (q - 1)`. -/
theorem tseitin_bool_degree_Fp_exact (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hpq : ¬ p ∣ q) {n : ℕ} (hn : padFloor p q ≤ n) :
    (∀ v, degree (padFam n) v ≤ 4) ∧ (padFam n).IsConnected ∧
      HasExpansionInv (padFam n) (2 * mggF2CubK) ∧ ∀ b : Fin n → ZMod q,
        ¬ PCD (cnfAx (F := ZMod p) (tcnf (padFam n) q b)) (padDeg q n) 1 := by
  obtain ⟨h288, -, hF⟩ := padFloor_spec hn
  obtain ⟨hdeg, hconn, hexp⟩ := padFam_expander h288
  refine ⟨hdeg, hconn, hexp, fun b => padFam_no_pcd p hq hpq h288 (padDeg_arith ?_) b⟩
  unfold padF at hF; omega

/-- **Tree-like `Res(lin F_p)` at exact size `n`.** -/
theorem reslin_tseitin_size_exact (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hpq : ¬ p ∣ q) {n : ℕ} (hn : padFloor p q ≤ n) (b : Fin n → ZMod q) (w s : ℕ) :
    RLF.RLD (((fun C => (RLF.ofCl C : Finset (RLF.LEq (ZMod p)))) '' tcnf (padFam n) q b) ∪
        RLF.boolAx) w ∅ s →
      2 ^ ((padDeg q n - (q + 3) - p) / (p - 1)) ≤ 2 * s := by
  intro h
  obtain ⟨h288, -, -⟩ := padFloor_spec hn
  obtain ⟨-, -, -, hdeg⟩ := tseitin_bool_degree_Fp_exact p hq hpq hn
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hs1 : 1 ≤ s := RLF.rld_pos h
  set D := padDeg q n with hD
  set k := Nat.clog 2 s with hk
  have hlt : D < (q + 3) + (p - 1) * k + p := by
    by_contra hcon
    rw [not_lt] at hcon
    refine hdeg b (pcd_mono hcon (RLF.rld_cnf_size (by omega) (fun C hC => ?_) h))
    exact (padFam_clause_props h288 hq hC).2
  have h1 : (D - (q + 3) - p) / (p - 1) ≤ k := Nat.div_le_of_le_mul (by omega)
  refine le_trans (Nat.pow_le_pow_right (by norm_num) h1) ?_
  rcases Nat.lt_or_ge 1 s with hs | hs
  · have h2 : 2 ^ (k - 1) < s := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hs
    have hk1 : 1 ≤ k := Nat.clog_pos (by norm_num) hs
    have : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  · have : s = 1 := by omega
    subst this
    simp [hk]

/-- **Dag-like `Res(lin F_p)` (Khaniki's bound) at exact size `n`.** -/
theorem reslin_tseitin_dag_size_exact (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hpq : ¬ p ∣ q) {n : ℕ} (hn : padFloor p q ≤ n) :
    q + 5 ≤ padW p q n ∧
      ∀ b : Fin n → ZMod q, ∀ 𝓛 : Finset (Finset (RLF.LEq (ZMod p))),
        RLF.RLDag (((fun C => (RLF.ofCl C : Finset (RLF.LEq (ZMod p)))) '' tcnf (padFam n) q b) ∪
          RLF.boolAx) 𝓛 → (∅ : Finset (RLF.LEq (ZMod p))) ∈ 𝓛 →
        ((padW p q n - (q + 3)) * (padW p q n - (q + 3)) <
          72 * (q + 3) * 𝓛.card * (Nat.log 2 (3 * 𝓛.card) + 1)) ∧
        (padW p q n - (q + 3)) * (padW p q n - (q + 3)) /
          (72 * (q + 3) * (Nat.log 2 (3 * ((padW p q n - (q + 3)) *
            (padW p q n - (q + 3)))) + 1)) ≤ 𝓛.card := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨h288, -, hF⟩ := padFloor_spec hn
  obtain ⟨-, -, -, hdeg⟩ := tseitin_bool_degree_Fp_exact p hq hpq hn
  have hq1 : 0 < q - 1 := by omega
  have hp1 : 0 < p - 1 := by omega
  have hW : q + 5 ≤ padW p q n := by
    unfold padW
    rw [Nat.le_div_iff_mul_le hp1]
    have hDq : (p - 1) * (q + 5) ≤ padDeg q n := by
      unfold padDeg
      rw [Nat.le_div_iff_mul_le hq1]
      have h1 : q * (q + 4) + (q - 1) * (p - 1) * (q + 5) ≤ (n - 2) / 2624 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]
        unfold padF at hF
        omega
      have : (p - 1) * (q + 5) * (q - 1) = (q - 1) * (p - 1) * (q + 5) := by ring
      omega
    nlinarith
  refine ⟨hW, fun b 𝓛 h h0 => ?_⟩
  have hmain := RLF.reslin_dag_size_of_pc_degree p (Φ := tcnf (padFam n) q b) (w0 := q + 3)
    (fun C hC => (padFam_clause_props h288 hq hC).2) (D := padDeg q n)
    (by have : q + 5 ≤ padDeg q n / (p - 1) := hW; omega) (hdeg b) h h0
  have hmax : max (q + 3) 3 = q + 3 := max_eq_left (by omega)
  rw [hmax] at hmain
  exact ⟨hmain, RLF.lines_lower_bound _ _ _ (by omega) hmain⟩

/-- **Pang's exponential bound at exact size `n`.**  For every `n ≥ padFloor p q`, the graph
`padFam n` has exactly `n` vertices, max degree `≤ 4`, is connected with inverse expansion `328`,
and every `Pang.Refutation` of every one hot Tseitin mod `q` instance on it has at least
`2^(n / (4 cC))` nodes. -/
theorem tseitin_dag_exp_exact (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hpq : ¬ p ∣ q) {n : ℕ} (hn : padFloor p q ≤ n) :
    (∀ v, degree (padFam n) v ≤ 4) ∧ (padFam n).IsConnected ∧
      HasExpansionInv (padFam n) (2 * mggF2CubK) ∧ ∀ b : Fin n → ZMod q,
        ∀ R : Pang.Refutation (tcnf (padFam n) q b) (tVars (padFam n) q) p,
          2 ^ (n / (4 * Pang.cC p q)) ≤ R.S := by
  obtain ⟨h288, hmF, hF⟩ := padFloor_spec hn
  obtain ⟨hdeg, hconn, hexp⟩ := padFam_expander h288
  refine ⟨hdeg, hconn, hexp, fun b R => ?_⟩
  have hF' := hF
  unfold padF tseitinFloor at hF'
  have hcN : Pang.cN0 p q ≤ (n - 2624 * q) / 2 := by omega
  have hno := padFam_no_pcd p hq hpq h288 (padP_arith hcN) b
  have hn0 : 0 < n := by omega
  obtain ⟨c1, c2⟩ := padFam_card h288
  have v1 := card_tVars_ge (q := q) hn0 (padFam n)
  have v2 := Pang.card_tVars_le (q := q) (padFam n)
  have h1n : (n - 2624 * q) / 2 ≤ 2 * (tVars (padFam n) q).card := by omega
  have h2n : (tVars (padFam n) q).card ≤ 4 * ((n - 2624 * q) / 2) * q := by
    refine v2.trans ?_
    have : (padFam n).card ≤ 4 * ((n - 2624 * q) / 2) := by omega
    exact Nat.mul_le_mul_right _ this
  have hR := Pang.exp_of_degree4 R hq hcN h1n h2n
    (fun C hC => (padFam_clause_props h288 hq hC).2) (by
      intro h
      rcases h with h0 | hp
      · exact one_ne_zero h0
      · exact hno hp)
  refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) hR
  rw [← Nat.div_div_eq_div_mul]
  exact Nat.div_le_div_right (by omega)

/-- **Explicit, nonvacuous, exact size.**  For every `n ≥ padFloor p q`, the instance
`tcnf (padFam n) q (tseitinCharge1 n q)` (exactly `n` vertices) is unsatisfiable, has a
`Pang.Refutation`, and every `Pang.Refutation` of it has at least `2^(n / (4 cC))` nodes. -/
theorem tseitin_dag_exp_exact_nonvacuous (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hpq : ¬ p ∣ q) {n : ℕ} (hn : padFloor p q ≤ n) :
    (∀ v, degree (padFam n) v ≤ 4) ∧ (padFam n).IsConnected ∧
      HasExpansionInv (padFam n) (2 * mggF2CubK) ∧
      ∑ v, tseitinCharge1 n q v ≠ 0 ∧ ¬ Satisfiable (tcnf (padFam n) q (tseitinCharge1 n q)) ∧
      Nonempty (Pang.Refutation (tcnf (padFam n) q (tseitinCharge1 n q)) (tVars (padFam n) q) p) ∧
      ∀ R : Pang.Refutation (tcnf (padFam n) q (tseitinCharge1 n q)) (tVars (padFam n) q) p,
        2 ^ (n / (4 * Pang.cC p q)) ≤ R.S := by
  obtain ⟨h288, -, -⟩ := padFloor_spec hn
  obtain ⟨hdeg, hconn, hexp, hR⟩ := tseitin_dag_exp_exact p hq hpq hn
  have hn0 : 0 < n := by omega
  have hu := tcnf_charge1_unsat hn0 (padFam n) q hq
  refine ⟨hdeg, hconn, hexp, tseitinCharge1_sum hn0 q hq, hu, ?_, hR _⟩
  exact Pang.refutation_of_unsat
    (fun C hC l hl => (padFam_clause_props h288 hq hC).1 (Finset.mem_image.2 ⟨l, hl, rfl⟩)) hu

end SATurday.ProofComplexity
