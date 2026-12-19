import Target
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic

namespace WiltonFreeProduct

variable {G : Type} [Group G]

theorem torsionFree_of_free_infinite_index [Infinite G]
    (hypothesis : ∀ H : Subgroup G, H.index = 0 → IsFreeGroup H) :
    IsMulTorsionFree G := by
  apply IsMulTorsionFree.of_not_isOfFinOrder
  intro g nontrivial finiteOrder
  let subgroup := Subgroup.zpowers g
  have : Finite subgroup := finiteOrder.finite_zpowers
  have infiniteIndex : subgroup.index = 0 := by
    have product : Nat.card subgroup * subgroup.index = 0 :=
      subgroup.card_mul_index.trans Nat.card_eq_zero_of_infinite
    exact (Nat.mul_eq_zero.mp product).resolve_left Nat.card_pos.ne'
  have : IsFreeGroup subgroup := hypothesis subgroup infiniteIndex
  let iso := (IsFreeGroup.basis subgroup).repr
  let gen : subgroup := ⟨g, Subgroup.mem_zpowers g⟩
  have genNe : iso gen ≠ 1 := fun h =>
    nontrivial (congrArg Subtype.val (iso.injective (h.trans (map_one iso).symm)))
  obtain ⟨n, positive, vanishes⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite gen)
  have finiteImage : IsOfFinOrder (iso gen) := by
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, positive, by rw [← map_pow, vanishes, map_one]⟩
  exact not_isOfFinOrder_of_isMulTorsionFree genNe finiteImage

private theorem factor_infinite_of_torsionFree {K : Type} [Group K] [Nontrivial K]
    [IsMulTorsionFree G] (incl : K →* G) (injective : Function.Injective incl) :
    Infinite K := by
  apply not_finite_iff_infinite.mp
  intro finite
  obtain ⟨x, distinct⟩ := exists_ne (1 : K)
  have hx : incl x ≠ 1 := fun same => distinct (injective (same.trans (map_one incl).symm))
  obtain ⟨n, positive, vanishes⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite x)
  exact not_isOfFinOrder_of_isMulTorsionFree hx
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, positive, by rw [← map_pow, vanishes, map_one]⟩)

/-- The infinite-index condition forces each factor of a nontrivial free-product
splitting to be free. The index set may be infinite. -/
theorem isFreeGroup_of_freeProduct_splitting [Infinite G] {ι : Type} [Nontrivial ι]
    (factors : ι → Type) [∀ i, Group (factors i)] [∀ i, Nontrivial (factors i)]
    (splitting : Monoid.CoprodI factors ≃* G)
    (hypothesis : ∀ H : Subgroup G, H.index = 0 → IsFreeGroup H) : IsFreeGroup G := by
  classical
  have : IsMulTorsionFree G := torsionFree_of_free_infinite_index hypothesis
  let incl (i : ι) : factors i →* G := splitting.toMonoidHom.comp Monoid.CoprodI.of
  have inclInj (i : ι) : Function.Injective (incl i) :=
    splitting.injective.comp (Monoid.CoprodI.of_injective i)
  have infiniteFactors (i : ι) : Infinite (factors i) :=
    factor_infinite_of_torsionFree (incl i) (inclInj i)
  have freeFactors (i : ι) : IsFreeGroup (factors i) := by
    obtain ⟨j, distinct⟩ := exists_ne i
    let retraction := Monoid.CoprodI.lift (Pi.mulSingle j (MonoidHom.id (factors j)))
    let π := retraction.comp splitting.symm.toMonoidHom
    have onto : Function.Surjective π := by
      intro x
      refine ⟨incl j x, ?_⟩
      simp [π, incl, retraction]
    let H := (incl i).range
    have contained : H ≤ π.ker := by
      rintro _ ⟨x, rfl⟩
      change π (incl i x) = 1
      simp [π, incl, retraction, Ne.symm distinct]
    have zero : π.ker.index = 0 := by
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr onto]
      rw [Nat.card_congr Subgroup.topEquiv.toEquiv]
      exact Nat.card_eq_zero_of_infinite
    have indexZero : H.index = 0 := by
      have divides := Subgroup.index_dvd_of_le contained
      rw [zero] at divides
      exact zero_dvd_iff.mp divides
    have : IsFreeGroup H := hypothesis H indexZero
    exact IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective (inclInj i)).symm
  exact IsFreeGroup.ofMulEquiv splitting

private def binaryFactors (A B : Type) (i : Bool) : Type := Bool.rec A B i

private instance (A B : Type) [Group A] [Group B] (i : Bool) :
    Group (binaryFactors A B i) := by
  cases i
  · exact inferInstanceAs (Group A)
  · exact inferInstanceAs (Group B)

private instance (A B : Type) [Nontrivial A] [Nontrivial B] (i : Bool) :
    Nontrivial (binaryFactors A B i) := by
  cases i
  · exact inferInstanceAs (Nontrivial A)
  · exact inferInstanceAs (Nontrivial B)

private def binaryEquiv (A B : Type) [Group A] [Group B] :
    Monoid.CoprodI (binaryFactors A B) ≃* Monoid.Coprod A B := by
  let inclusions (i : Bool) : binaryFactors A B i →* Monoid.Coprod A B := by
    cases i
    · exact Monoid.Coprod.inl
    · exact Monoid.Coprod.inr
  let backward : Monoid.Coprod A B →* Monoid.CoprodI (binaryFactors A B) :=
    Monoid.Coprod.lift (Monoid.CoprodI.of (M := binaryFactors A B) (i := false))
      (Monoid.CoprodI.of (M := binaryFactors A B) (i := true))
  refine MonoidHom.toMulEquiv (Monoid.CoprodI.lift inclusions) backward ?_ ?_
  · apply Monoid.CoprodI.ext_hom
    intro i
    cases i <;> ext x
    · change backward (Monoid.CoprodI.lift inclusions (Monoid.CoprodI.of (i := false) x)) = _
      rw [Monoid.CoprodI.lift_of]
      exact Monoid.Coprod.lift_apply_inl _ _ _
    · change backward (Monoid.CoprodI.lift inclusions (Monoid.CoprodI.of (i := true) x)) = _
      rw [Monoid.CoprodI.lift_of]
      exact Monoid.Coprod.lift_apply_inr _ _ _
  · ext x
    · change Monoid.CoprodI.lift inclusions (backward (Monoid.Coprod.inl x)) = Monoid.Coprod.inl x
      rw [show backward (Monoid.Coprod.inl x) = Monoid.CoprodI.of (i := false) x from
        Monoid.Coprod.lift_apply_inl _ _ _]
      exact Monoid.CoprodI.lift_of _ _
    · change Monoid.CoprodI.lift inclusions (backward (Monoid.Coprod.inr x)) = Monoid.Coprod.inr x
      rw [show backward (Monoid.Coprod.inr x) = Monoid.CoprodI.of (i := true) x from
        Monoid.Coprod.lift_apply_inr _ _ _]
      exact Monoid.CoprodI.lift_of _ _

theorem isFreeGroup_of_binary_splitting [Infinite G]
    {A B : Type} [Group A] [Group B] [Nontrivial A] [Nontrivial B]
    (splitting : Monoid.Coprod A B ≃* G)
    (hypothesis : ∀ H : Subgroup G, H.index = 0 → IsFreeGroup H) : IsFreeGroup G :=
  isFreeGroup_of_freeProduct_splitting (binaryFactors A B) ((binaryEquiv A B).trans splitting) hypothesis

end WiltonFreeProduct

#print axioms WiltonFreeProduct.torsionFree_of_free_infinite_index
#print axioms WiltonFreeProduct.isFreeGroup_of_freeProduct_splitting
#print axioms WiltonFreeProduct.isFreeGroup_of_binary_splitting
