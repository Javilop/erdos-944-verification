import Solution

/-!
Mira Leung's witnesses for Erdős problem 944. The two constructions have
vertex sets ZMod n with n positive. We retain this feature explicitly.
-/
open SimpleGraph Erdos944

namespace Review944

universe u

theorem catalogue :
    ∀ k ≥ 4, ∀ r ≥ 1, ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 k r :=
  Erdos944.erdos_944

/-- Keeping the entire chromatic number under each of the small deletions. -/
theorem deletion {V : Type*} (G : SimpleGraph V) (k r : ℕ) :
    G.IsErdos944 k r ↔
      (G.chromaticNumber = (k : ℕ∞) ∧ ∀ v, (⊤ : G.Subgraph).IsCriticalVertex v) ∧
        ∀ E : Set (Sym2 V), E.ncard ≤ r → (G.deleteEdges E).chromaticNumber = (k : ℕ∞) := by
  constructor
  · rintro ⟨hg, he⟩
    refine ⟨hg, fun E h => ?_⟩
    rw [← hg.1]
    exact le_antisymm (chromaticNumber_mono _ (G.deleteEdges_le E))
      (le_of_not_gt (fun hl => not_lt_of_ge h (he E hl)))
  · rintro ⟨hg, he⟩
    refine ⟨hg, ?_⟩
    intro E hE
    by_contra! hle
    exact hE.ne ((he E hle).trans hg.1.symm)

open WS42Common

theorem four (r : ℕ) (hr : 1 ≤ r) :
    ∃ n : ℕ, 0 < n ∧ ∃ G : SimpleGraph (ZMod n), G.IsErdos944 4 r := by
  obtain ⟨D⟩ := WS42K4Arith.exists_cyclicData r hr
  let : NeZero D.n := ⟨D.hn_pos.ne'⟩
  refine ⟨D.n, D.hn_pos, WS42K4Graph.cyclicGraph D, ?_⟩
  exact isErdos944Prop_of_punctured_and_badEdges (WS42K4Graph.cyclicGraph D) 4 r (by omega) hr
    (fun v => ⟨WS42K4Graph.puncturedColor D v, WS42K4Graph.puncturedColor_valid D v⟩)
    (fun c => WS42K4Graph.badEdges_gt_r D c)

open WS42KGe5

theorem higher (k r : ℕ) (hk : 5 ≤ k) (hr : 1 ≤ r) :
    ∃ G : SimpleGraph (ZMod (orderN k (mParam k r) (qParam r))), G.IsErdos944 k r := by
  have hm : 2 ≤ mParam k r := by unfold mParam; split_ifs <;> omega
  refine ⟨circGraph k (mParam k r) (qParam r) hk (by omega), ?_⟩
  apply isErdos944Prop_of_punctured_and_badEdges _ k r (by omega) hr
  · exact fun v => circGraph_punctured_colorable hk hm v
  · exact fun c => badEdges_gt_r hk hr c

theorem cyclic (k r : ℕ) (hk : 4 ≤ k) (hr : 1 ≤ r) :
    ∃ n : ℕ, 0 < n ∧ ∃ G : SimpleGraph (ZMod n), G.IsErdos944 k r := by
  by_cases h : k = 4
  · subst k
    exact four r hr
  · exact ⟨orderN k (mParam k r) (qParam r), by unfold orderN; omega,
      higher k r (by omega) hr⟩

theorem finite_stability (k r : ℕ) (hk : 4 ≤ k) (hr : 1 ≤ r) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.chromaticNumber = (k : ℕ∞) ∧
      (∀ v, (⊤ : G.Subgraph).IsCriticalVertex v) ∧
      ∀ E : Set (Sym2 V), E.ncard ≤ r → (G.deleteEdges E).chromaticNumber = (k : ℕ∞) := by
  obtain ⟨n, hn, G, hG⟩ := cyclic k r hk hr
  let : NeZero n := ⟨hn.ne'⟩
  have h := (deletion G k r).mp hG
  exact ⟨ZMod n, inferInstance, G, h.1.1, h.1.2, h.2⟩

/-- The Dirac instance. -/
theorem dirac : ∀ k ≥ 4, ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 k 1 :=
  fun k hk => catalogue k hk 1 (by decide)

end Review944

#print axioms WS42Common.isErdos944Prop_of_punctured_and_badEdges
#print axioms WS42Common.isErdos944Prop_ulift
#print axioms WS42K4Graph.puncturedColor_valid
#print axioms WS42K4Graph.badEdges_gt_r
#print axioms WS42K4Graph.erdos944_k4_of_cyclicData
#print axioms WS42K4Arith.exists_cyclicData
#print axioms WS42KGe5.circGraph_punctured_colorable
#print axioms WS42KGe5.badEdges_gt_r
#print axioms WS42KGe5.erdos944_k_ge_5
#print axioms Erdos944.erdos_944
#print axioms Review944.catalogue
#print axioms Review944.deletion
#print axioms Review944.four
#print axioms Review944.higher
#print axioms Review944.cyclic
#print axioms Review944.finite_stability
#print axioms Review944.dirac

-- Each changed type must itself elaborate.
open Review944
universe u
example : True := by
  let _target : Prop := ∀ k ≥ 3, ∀ r ≥ 1, ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 k r
  fail_if_success
    have _changed : _target := Review944.catalogue
  let _target : Prop := ∀ k ≥ 4, ∀ r ≥ 0, ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 k r
  fail_if_success
    have _changed : _target := Review944.catalogue
  let _target : Prop := ∀ k ≥ 4, ∀ r ≥ 1, ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 r k
  fail_if_success
    have _changed : _target := Review944.catalogue
  let _target : Prop := ∀ k ≥ 4, ∀ r ≥ 1, ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 k (r+1)
  fail_if_success
    have _changed : _target := Review944.catalogue
  let _target : Prop := ∀ k ≥ 4, ∀ r ≥ 1, ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 (k+1) r
  fail_if_success
    have _changed : _target := Review944.catalogue
  trivial

example (k r : ℕ) (_hk : 4 ≤ k) (_hr : 1 ≤ r) : True := by
  let _target : Prop := ∃ n : ℕ, 0 ≤ n ∧ ∃ G : SimpleGraph (ZMod n), G.IsErdos944 k r
  fail_if_success
    have _changed : _target := Review944.cyclic k r _hk _hr
  let _target : Prop := ∃ n : ℕ, 0 < n ∧ ∃ G : SimpleGraph (ZMod (n+1)), G.IsErdos944 k r
  fail_if_success
    have _changed : _target := Review944.cyclic k r _hk _hr
  let _target : Prop := ∃ n : ℕ, 0 < n ∧ ∃ G : SimpleGraph (ZMod n), G.IsErdos944 k (r+1)
  fail_if_success
    have _changed : _target := Review944.cyclic k r _hk _hr
  let _target : Prop := ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.chromaticNumber = (k : ℕ∞) ∧
      (∀ v, (⊤ : G.Subgraph).IsCriticalVertex v) ∧
      ∀ E : Set (Sym2 V), E.ncard ≤ r+1 → (G.deleteEdges E).chromaticNumber = (k : ℕ∞)
  fail_if_success
    have _changed : _target := Review944.finite_stability k r _hk _hr
  let _target : Prop := ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.chromaticNumber = (k : ℕ∞) ∧
      (∀ v, (⊤ : G.Subgraph).IsCriticalVertex v) ∧
      ∀ E : Set (Sym2 V), E.ncard < r → (G.deleteEdges E).chromaticNumber = (k : ℕ∞)
  fail_if_success
    have _changed : _target := Review944.finite_stability k r _hk _hr
  let _target : Prop := ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.chromaticNumber = (k : ℕ∞) ∧
      (∀ v, (⊤ : G.Subgraph).IsCriticalVertex v) ∧
      ∀ E : Set (Sym2 V), E.ncard ≤ r → (G.deleteEdges ∅).chromaticNumber = (k : ℕ∞)
  fail_if_success
    have _changed : _target := Review944.finite_stability k r _hk _hr
  let _target : Prop := ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.chromaticNumber = (k : ℕ∞) ∧
      (∀ v, (⊤ : G.Subgraph).IsCriticalVerts ({v}ᶜ : Set V)) ∧
      ∀ E : Set (Sym2 V), E.ncard ≤ r → (G.deleteEdges E).chromaticNumber = (k : ℕ∞)
  fail_if_success
    have _changed : _target := Review944.finite_stability k r _hk _hr
  let _target : Prop := ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.chromaticNumber ≤ (k : ℕ∞) ∧
      (∀ v, (⊤ : G.Subgraph).IsCriticalVertex v) ∧
      ∀ E : Set (Sym2 V), E.ncard ≤ r → (G.deleteEdges E).chromaticNumber = (k : ℕ∞)
  fail_if_success
    have _changed : _target := Review944.finite_stability k r _hk _hr
  trivial
