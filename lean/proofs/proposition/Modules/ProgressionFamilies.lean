import Mathlib

/-
Szabó’s question on arithmetic progression intersections (1999, Section 6).
Independent formalization following Jensen Kohlmeyer and Liam Kruer,
Theorem 1.1 (2026). The final theorem proves the one-sided upper bound.
-/

/- Base -/
def AP272.progression (S : Finset ℕ) : Prop :=
  ∃ a d length : ℕ, 0 < d ∧ 0 < length ∧
    S = (Finset.range length).image (fun j => a + j * d)

def AP272.linearBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ n : ℕ, n₀ ≤ n →
      ∀ F : Finset (Finset ℕ),
        (∀ A ∈ F, A ⊆ Finset.Icc 1 n) →
        (∀ A ∈ F, ∀ B ∈ F, A ≠ B → AP272.progression (A ∩ B)) →
        (F.card : ℝ) ≤ (n : ℝ) ^ 2 / 2 + C * (n : ℝ)

namespace AP272
open Finset

abbrev AP := AP272.progression
abbrev Family := Finset (Finset ℕ)

def Good (n : ℕ) (F : Family) : Prop :=
  (∀ A ∈ F, A ⊆ Icc 1 n) ∧
  (∀ A ∈ F, ∀ B ∈ F, A ≠ B → AP (A ∩ B))

def Consecutive (S : Finset ℕ) (a b : ℕ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a < b ∧ ∀ x ∈ S, a < x → b ≤ x

end AP272

/- Private -/
namespace AP272
open Finset

private lemma grid {A : Finset ℕ} {a b : ℕ} (h : Consecutive A a b)
    (hap : AP A) :
    (∀ t ∈ A, t % (b-a) = a % (b-a)) ∧
    (∀ x ∈ A, ∀ y ∈ A, ∀ t, x ≤ t → t ≤ y → t % (b-a) = a % (b-a) → t ∈ A) := by
  obtain ⟨s,d,m,hd,_,rfl⟩ := hap
  obtain ⟨ha,hb,hab,hmin⟩ := h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  rw [mem_range] at hi hj
  have hij : i < j := by
    by_contra! h
    have := Nat.mul_le_mul_right d h
    omega
  have hs := hmin (s+(i+1)*d) (mem_image.mpr ⟨i+1,mem_range.mpr (by omega),rfl⟩)
    (by rw [add_mul,one_mul]; omega)
  rw [add_mul,one_mul] at hs
  have he := Nat.mul_le_mul_right d (show i+1 ≤ j by omega)
  rw [add_mul,one_mul] at he
  rw [show s+j*d-(s+i*d) = d by omega, Nat.add_mul_mod_self_right]
  constructor
  · intro t ht
    obtain ⟨k,_,rfl⟩ := mem_image.mp ht
    rw [Nat.add_mul_mod_self_right]
  intro x hx y hy t hxt hty ht
  obtain ⟨k,_,rfl⟩ := mem_image.mp hx
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
  rw [mem_range] at hl
  have hlower : s ≤ t := by omega
  have hm : s / d ≤ t / d := Nat.div_le_div_right hlower
  have heq : s + (t/d-s/d)*d = t := by
    rw [mul_comm, Nat.mul_sub]
    have h₁ := Nat.mod_add_div s d
    have h₂ := Nat.mod_add_div t d
    omega
  refine mem_image.mpr ⟨t/d-s/d,mem_range.mpr ?_,heq⟩
  by_contra! hle
  have hh := Nat.mul_lt_mul_of_pos_right (show l < t/d-s/d by omega) hd
  omega

theorem closed_ap {S : Finset ℕ} {a b : ℕ} (h : Consecutive S a b)
    (hc : ∀ x ∈ S, ∃ A ⊆ S, AP A ∧ a ∈ A ∧ b ∈ A ∧ x ∈ A) : AP S := by
  have hn : S.Nonempty := ⟨a,h.1⟩
  let l := S.min' hn
  let r := S.max' hn
  let d := b-a
  have hd : 0 < d := Nat.sub_pos_of_lt h.2.2.1
  have hleft : l ∈ S := min'_mem S hn
  have hright : r ∈ S := max'_mem S hn
  have low (x) (hx : x ∈ S) : l ≤ x := min'_le _ _ hx
  have high (x) (hx : x ∈ S) : x ≤ r := le_max' _ _ hx
  have step {A : Finset ℕ} (hA : A ⊆ S) (ha : a ∈ A) (hb : b ∈ A) :
      Consecutive A a b :=
    ⟨ha,hb,h.2.2.1,fun x hx => h.2.2.2 x (hA hx)⟩
  have hm (x) (hx : x ∈ S) : x % d = a % d := by
    obtain ⟨A,hA,hap,ha,hb,hx⟩ := hc x hx
    exact (grid (step hA ha hb) hap).1 x hx
  refine ⟨l,d,r/d-l/d+1,hd,by omega,?_⟩
  ext t
  constructor
  · intro ht
    have ht₀ : l ≤ t := low t ht
    have h₁ : l/d ≤ t/d := Nat.div_le_div_right (low t ht)
    have h₂ : t/d ≤ r/d := Nat.div_le_div_right (high t ht)
    refine mem_image.mpr ⟨t/d-l/d,mem_range.mpr (by omega),?_⟩
    rw [mul_comm, Nat.mul_sub]
    have := Nat.mod_add_div l d
    have := Nat.mod_add_div t d
    have := hm l hleft
    have := hm t ht
    omega
  intro ht
  obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
  rw [mem_range] at hk
  have hlo : l ≤ l+k*d := Nat.le_add_right _ _
  have hhi : l+k*d ≤ r := by
    have h₁ : l/d ≤ r/d := Nat.div_le_div_right (low _ hright)
    have h₂ := Nat.mul_le_mul_left d (show k+l/d ≤ r/d by omega)
    rw [mul_add,mul_comm d k] at h₂
    have := Nat.mod_add_div l d
    have := Nat.mod_add_div r d
    have := hm l hleft
    have := hm r hright
    omega
  have he : (l+k*d)%d = a%d := by rw [Nat.add_mul_mod_self_right,hm _ hleft]
  rcases le_total (l+k*d) a with hx|hx
  · obtain ⟨A,hA,hap,ha,hb,hl⟩ := hc _ hleft
    exact hA ((grid (step hA ha hb) hap).2 _ hl _ ha _ hlo hx he)
  · obtain ⟨A,hA,hap,ha,hb,hr⟩ := hc _ hright
    exact hA ((grid (step hA ha hb) hap).2 _ ha _ hr _ hx hhi he)

theorem fixed_pair {F : Family} {n a b : ℕ} (hg : Good n F)
    (hc : ∀ S ∈ F, ¬ AP S) (hp : ∀ S ∈ F, Consecutive S a b) :
    F.card ≤ n := by
  classical
  have priv (S : Finset ℕ) (hs : S ∈ F) :
      ∃ x ∈ S, ∀ T ∈ F, x ∈ T → S = T := by
    by_contra! h
    apply hc S hs
    apply closed_ap (hp S hs)
    intro x hx
    obtain ⟨T,ht,hxt,hne⟩ := h x hx
    exact ⟨S ∩ T,inter_subset_left,hg.2 S hs T ht hne,
      mem_inter.mpr ⟨(hp S hs).1,(hp T ht).1⟩,
      mem_inter.mpr ⟨(hp S hs).2.1,(hp T ht).2.1⟩, mem_inter.mpr ⟨hx,hxt⟩⟩
  choose! f hf huniq using priv
  have hs : F.image f ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hx
    exact hg.1 S hS (hf S hS)
  have hi : Set.InjOn f F := by
    intro S hS T hT he
    exact huniq S hS T hT (he.symm ▸ hf T hT)
  have hh := card_le_card hs
  rw [card_image_of_injOn hi,Nat.card_Icc] at hh
  omega

end AP272

/- ShortGaps -/
namespace AP272

open Finset
open scoped Classical

theorem short_gaps {S : Finset ℕ} {n : ℕ} (hn : 64 ≤ n) (hs : S ⊆ Icc 1 n)
    (hd : n < 16 * S.card) :
    n ≤ 64 * (((Icc 1 n) ×ˢ (Icc 1 32)).filter
      (fun p => Consecutive S p.1 (p.1 + p.2))).card := by
  let T := ((Icc 1 n) ×ˢ (Icc 1 32)).filter
    (fun p => Consecutive S p.1 (p.1 + p.2))
  let B := S \ T.image Prod.fst
  change n ≤ 64 * T.card
  have hsep (a b : ℕ) (ha : a ∈ B) (hb : b ∈ B) (hab : a < b) : a + 32 < b := by
    by_contra! hba
    obtain ⟨haS, haT⟩ := mem_sdiff.mp ha
    let U := S.filter (a < ·)
    have hbu : b ∈ U := mem_filter.mpr ⟨(mem_sdiff.mp hb).1, hab⟩
    have hu : U.Nonempty := ⟨b, hbu⟩
    let c := U.min' hu
    have hc : c ∈ S ∧ a < c := mem_filter.mp (U.min'_mem hu)
    have hcb : c ≤ b := U.min'_le _ hbu
    apply haT
    refine mem_image.mpr ⟨(a, c - a), mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact mem_product.mpr ⟨hs haS, mem_Icc.mpr (by dsimp; omega)⟩
    · change Consecutive S a (a + (c - a))
      rw [Nat.add_sub_of_le hc.2.le]
      exact ⟨haS, hc.1, hc.2, fun x hx hax => U.min'_le _ (mem_filter.mpr ⟨hx, hax⟩)⟩
  have hB : B.card ≤ n / 32 + 1 := by
    suffices B.card ≤ (range (n / 32 + 1)).card by simpa using this
    apply card_le_card_of_injOn (fun a => a / 32)
    · intro a ha
      have h := (mem_Icc.mp (hs (mem_sdiff.mp ha).1)).2
      exact mem_range.mpr (by dsimp; omega)
    · intro a ha b hb he
      change a / 32 = b / 32 at he
      rcases lt_trichotomy a b with hab | hab | hab
      · have := hsep a b ha hb hab
        omega
      · exact hab
      · have := hsep b a hb ha hab
        omega
  have hS : S.card ≤ B.card + T.card := by
    have hsub : S ⊆ B ∪ T.image Prod.fst := by
      intro a ha
      by_cases h : a ∈ T.image Prod.fst
      · exact mem_union.mpr (.inr h)
      · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨ha, h⟩))
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
  omega

end AP272

/- Dense -/
namespace AP272
open Finset
open scoped Classical

/-- Kohlmeyer and Kruer, A Linear Error Bound for Erdős Problem 272, Lemma 4.1. -/
theorem dense_bound {n : ℕ} {F : Family} (hn : 64 ≤ n) (hg : Good n F)
    (hc : ∀ S ∈ F, ¬ AP S) (hd : ∀ S ∈ F, n < 16*S.card) :
    F.card ≤ 2048*n := by
  let P := Icc 1 n ×ˢ Icc 1 (32 : ℕ)
  let R (S : Finset ℕ) (p : ℕ × ℕ) := Consecutive S p.1 (p.1+p.2)
  have bound (p : ℕ × ℕ) : (F.filter (fun S => R S p)).card ≤ n := by
    refine fixed_pair (a := p.1) (b := p.1+p.2) ⟨?_,?_⟩ ?_ ?_
    · exact fun S hS => hg.1 S (mem_filter.mp hS).1
    · exact fun S hS T hT => hg.2 S (mem_filter.mp hS).1 T (mem_filter.mp hT).1
    · exact fun S hS => hc S (mem_filter.mp hS).1
    · exact fun _ hS => (mem_filter.mp hS).2
  have he : (∑ S ∈ F, (P.filter (R S)).card) =
      ∑ p ∈ P, (F.filter (fun S => R S p)).card := by
    have counts {α : Type} (S : Finset α) : S.card = ∑ _ ∈ S, (1 : ℕ) := by simp
    simp only [counts, sum_filter]
    exact sum_comm
  have hu : (∑ S ∈ F, (P.filter (R S)).card) ≤ ∑ _ ∈ P, n := by
    rw [he]
    exact sum_le_sum (fun p _ => bound p)
  have hl : (∑ _ ∈ F, n) ≤ ∑ S ∈ F, 64 * (P.filter (R S)).card :=
    sum_le_sum (fun S hS => short_gaps hn (hg.1 S hS) (hd S hS))
  have hp : P.card = n*32 := by simp [P, card_product, Nat.card_Icc]
  rw [sum_const,smul_eq_mul, hp] at hu
  rw [sum_const,smul_eq_mul, ← mul_sum] at hl
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
  exact hl.trans ((Nat.mul_le_mul_left 64 hu).trans_eq (by ring))

end AP272

/- ByStep -/
namespace AP272

open Finset
open scoped Classical

def HasStep (S : Finset ℕ) (d : ℕ) : Prop :=
  ∃ a m : ℕ, 0 < m ∧ S = (range m).image (fun j => a+j*d)

theorem bounded_step {n : ℕ} (hn : 0 < n) {S : Finset ℕ}
    (hs : S ⊆ Icc 1 n) (hap : AP S) : ∃ d ∈ Icc 1 n, HasStep S d := by
  obtain ⟨a,d,m,hd,hm,rfl⟩ := hap
  by_cases he : m = 1
  · subst m
    exact ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩,a,1,by decide,by simp⟩
  have h₁ := hs (mem_image.mpr ⟨1,mem_range.mpr (show 1 < m by omega),rfl⟩)
  rw [mem_Icc,one_mul] at h₁
  exact ⟨d,mem_Icc.mpr ⟨hd,by omega⟩,a,m,hm,rfl⟩

theorem group_bound {n : ℕ} {F : Family} (hn : 0 < n)
    (hg : Good n F) (ha : ∀ S ∈ F, AP S)
    (bound : ∀ d ∈ Icc 1 n, ∀ G : Family, Good n G →
      (∀ S ∈ G, HasStep S d) → 4 * G.card ≤ (n/d+2)^2) :
    4 * F.card ≤ ∑ d ∈ Icc 1 n, (n/d+2)^2 := by
  choose! f hf hstep using fun (S : Finset ℕ) (hs : S ∈ F) =>
    bounded_step hn (hg.1 S hs) (ha S hs)
  have he : ∑ d ∈ Icc 1 n, (F.filter (fun S => f S = d)).card = F.card :=
    card_eq_sum_card_fiberwise (s := F) (t := Icc 1 n) (f := f) (fun S hS => hf S hS) |>.symm
  rw [← he,mul_sum]
  apply sum_le_sum
  intro d hd
  apply bound d hd
  · exact ⟨fun S hs => hg.1 S (mem_filter.mp hs).1,
      fun S hs T ht => hg.2 S (mem_filter.mp hs).1 T (mem_filter.mp ht).1⟩
  intro S hs
  obtain ⟨hS,rfl⟩ := mem_filter.mp hs
  exact hstep S hS

end AP272

/- Reduction -/
namespace AP272
open Finset
open scoped Classical

noncomputable def small (n : ℕ) (F : Family) :=
  F.filter (fun S => ¬ AP S ∧ 16*S.card ≤ n)

theorem restrict_good {n : ℕ} {F G : Family} (hg : Good n F) (hs : G ⊆ F) : Good n G :=
  ⟨fun S hS => hg.1 S (hs hS),fun S hS T hT => hg.2 S (hs hS) T (hs hT)⟩

theorem sparse_reduction {n : ℕ} {F : Family} (hg : Good n F)
    (hn : 1000000 ≤ n) (hl : n^2 ≤ 2*F.card)
    (hap : ∀ A : Family, Good n A → (∀ S ∈ A, AP S) →
      400*A.card ≤ 167*n^2 + 500000*n) :
    n^2 ≤ 14 * (small n F).card := by
  let A := F.filter AP
  let B := F.filter (fun S => ¬ AP S ∧ n < 16*S.card)
  have hA := hap A (restrict_good hg (filter_subset _ _)) (fun _ h => (mem_filter.mp h).2)
  have hB : B.card ≤ 2048*n :=
    dense_bound (by omega) (restrict_good hg (filter_subset _ _))
      (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
  have sub : F ⊆ A ∪ B ∪ small n F := by
    intro S hS
    by_cases h : AP S
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨hS,h⟩))))
    rcases lt_or_ge n (16*S.card) with hx|hx
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨hS,h,hx⟩))))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hS,h,hx⟩))
  have ht := (card_le_card sub).trans (card_union_le _ _)
  have hAB := card_union_le A B
  have hs : 1000000*n ≤ n^2 := by nlinarith
  omega

end AP272

/- Hit -/
namespace AP272
open Finset
open scoped Classical

theorem by_hits {F : Family} {T : Finset ℕ} {B : ℕ}
    (hh : ∀ S ∈ F, (S ∩ T).Nonempty)
    (hb : ∀ x ∈ T, (F.filter (fun S => x ∈ S)).card ≤ B) :
    F.card ≤ T.card * B := by
  have hs : F ⊆ T.biUnion (fun x => F.filter (fun S => x ∈ S)) := by
    intro S hS
    obtain ⟨x,hx⟩ := hh S hS
    exact mem_biUnion.mpr ⟨x,(mem_inter.mp hx).2,mem_filter.mpr ⟨hS,(mem_inter.mp hx).1⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  simpa using (sum_le_sum (s := T) (f := fun x => (F.filter (fun S => x ∈ S)).card)
    (g := fun _ => B) hb)

lemma hit_other {n : ℕ} {F : Family} (hg : Good n F) {S T : Finset ℕ} (hs : S ∈ F)
    (ht : T ∈ F) (hne : S ≠ T) : (S ∩ T).Nonempty := by
  obtain ⟨a,d,m,_,hm,h⟩ := hg.2 S hs T ht hne
  rw [h]
  exact ⟨_,mem_image.mpr ⟨0,mem_range.mpr hm,rfl⟩⟩

theorem no_centre {n K B : ℕ} {F : Family} (hg : Good n F)
    (hn : ∀ S ∈ F, S.Nonempty) (hs : ∀ S ∈ F, S.card ≤ K)
    (hnc : ∀ x, ∃ S ∈ F, x ∉ S)
    (htwo : ∀ x y : ℕ, x ≠ y → ∀ G : Family, G ⊆ F →
      (∀ S ∈ G, x ∈ S ∧ y ∈ S) → G.card ≤ B) :
    F.card ≤ K * (K*B) := by
  obtain ⟨T,hT,_⟩ := hnc 0
  refine le_trans (by_hits (T := T) ?_ ?_) (Nat.mul_le_mul_right _ (hs T hT))
  · intro S hS
    by_cases he : S = T
    · simpa [he] using hn T hT
    exact hit_other hg hS hT he
  intro x hx
  obtain ⟨U,hU,hu⟩ := hnc x
  refine le_trans (by_hits (T := U) ?_ ?_) (Nat.mul_le_mul_right _ (hs U hU))
  · intro S hS
    obtain ⟨hS,hxS⟩ := mem_filter.mp hS
    exact hit_other hg hS hU (by rintro rfl; exact hu hxS)
  intro y hy
  refine htwo x y (by rintro rfl; exact hu hy) _ ?_ ?_
  · exact fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  · exact fun _ h => ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩

end AP272

/- RightFrame -/
namespace AP272
open Finset

structure RightFrame (n c a b : ℕ) (F : Family) : Prop where
  c_mem : c ∈ Icc 1 n
  ca : c < a
  ab : a ≤ b
  bn : b ≤ n
  low : ∀ S ∈ F, (S ∩ Icc 1 b).Nonempty
  high : ∀ S ∈ F, (S ∩ Icc a n).Nonempty
  outside : ∀ S ∈ F, c ∉ S → (∃ x ∈ S, x ≤ a) ∧ (∃ y ∈ S, b ≤ y)
  left : ∃ Q ∈ F, c ∉ Q ∧ a ∈ Q ∧ ∀ x ∈ Q, a ≤ x
  right : ∃ Q ∈ F, c ∉ Q ∧ b ∈ Q ∧ ∀ x ∈ Q, x ≤ b

theorem right_frame {n c : ℕ} {F : Family} (hg : Good n F) (hc : c ∈ Icc 1 n)
    (hr : ∀ S ∈ F, ¬ AP S → c ∈ S)
    (hq : ∃ Q ∈ F, c ∉ Q ∧ ∀ x ∈ Q, c < x) :
    ∃ a b, RightFrame n c a b F := by
  let P := F.filter (fun S => c ∉ S)
  obtain ⟨Q, hQ, hcQ, hright⟩ := hq
  have hQP : Q ∈ P := mem_filter.mpr ⟨hQ, hcQ⟩
  have hp : P.Nonempty := ⟨Q, hQP⟩
  have sub : P ⊆ F := filter_subset _ _
  have ne (S : Finset ℕ) (hs : S ∈ P) : S.Nonempty := by
    have hap : AP S := by
      by_contra h
      exact (mem_filter.mp hs).2 (hr S (sub hs) h)
    obtain ⟨i, d, m, _, hm, he⟩ := hap
    rw [he]
    exact ⟨_, mem_image.mpr ⟨0, mem_range.mpr hm, rfl⟩⟩
  have both (S : Finset ℕ) (hs : S ∈ F) (T : Finset ℕ) (ht : T ∈ P) :
      (S ∩ T).Nonempty := by
    by_cases h : S = T
    · simpa [h] using ne T ht
    exact hit_other hg hs (sub ht) h
  have bounds (S : Finset ℕ) (hs : S ∈ P) :
      ∃ i j, i ∈ S ∧ j ∈ S ∧ (∀ x ∈ S, i ≤ x) ∧ (∀ x ∈ S, x ≤ j) :=
    ⟨S.min' (ne S hs), S.max' (ne S hs), min'_mem _ _, max'_mem _ _,
      fun _ hx => min'_le _ _ hx, fun _ hx => le_max' _ _ hx⟩
  choose! i j hi hj hlo hhi using bounds
  obtain ⟨U, hu, ha⟩ := exists_max_image P i hp
  obtain ⟨V, hv, hb⟩ := exists_min_image P j hp
  obtain ⟨x, hx⟩ := both U (sub hu) V hv
  obtain ⟨hxu, hxv⟩ := mem_inter.mp hx
  refine ⟨i U, j V, hc, (hright _ (hi Q hQP)).trans_le (ha Q hQP),
    (hlo U hu x hxu).trans (hhi V hv x hxv),
    (mem_Icc.mp (hg.1 V (sub hv) (hj V hv))).2, ?_, ?_, ?_,
    ⟨U, sub hu, (mem_filter.mp hu).2, hi U hu, hlo U hu⟩,
    ⟨V, sub hv, (mem_filter.mp hv).2, hj V hv, hhi V hv⟩⟩
  · intro S hs
    obtain ⟨y, hy⟩ := both S hs V hv
    obtain ⟨hys, hyv⟩ := mem_inter.mp hy
    exact ⟨y, mem_inter.mpr ⟨hys,
      mem_Icc.mpr ⟨(mem_Icc.mp (hg.1 S hs hys)).1, hhi V hv y hyv⟩⟩⟩
  · intro S hs
    obtain ⟨y, hy⟩ := both S hs U hu
    obtain ⟨hys, hyu⟩ := mem_inter.mp hy
    exact ⟨y, mem_inter.mpr ⟨hys,
      mem_Icc.mpr ⟨hlo U hu y hyu, (mem_Icc.mp (hg.1 S hs hys)).2⟩⟩⟩
  · intro S hs hcs
    have ht : S ∈ P := mem_filter.mpr ⟨hs, hcs⟩
    exact ⟨⟨i S, hi S ht, ha S ht⟩, ⟨j S, hj S ht, hb S ht⟩⟩

end AP272

/- CornerStep -/
namespace AP272
open Finset

theorem corner_step {n d a b : ℕ} {F : Family} (hg : Good n F) (hd : 0 < d)
    (hf : ∀ S ∈ F, HasStep S d)
    (hcorner : ∀ S ∈ F, (∃ x ∈ S, x ≤ a) ∧ (∃ y ∈ S, b ≤ y)) :
    F.card ≤ (a/d+1)*((n-b)/d+1) := by
  classical
  choose! start len hpos he using hf
  let last (S : Finset ℕ) := start S + (len S-1)*d
  let L (S : Finset ℕ) := start S / d
  let R (S : Finset ℕ) := (n-last S) / d
  have htop (S : Finset ℕ) (hS : S ∈ F) : last S ≤ n := by
    have hx : last S ∈ (range (len S)).image (fun j => start S+j*d) :=
      mem_image.mpr ⟨len S-1, mem_range.mpr (Nat.sub_lt (hpos S hS) (by decide)), rfl⟩
    rw [← he S hS] at hx
    exact (mem_Icc.mp (hg.1 S hS hx)).2
  -- The two quotients of a point determine its indices from the two ends.
  have idx (S : Finset ℕ) (hS : S ∈ F) (x : ℕ) (hx : x ∈ S) :
      ∃ i : ℕ, i < len S ∧ start S + i*d = x ∧ x/d = L S + i ∧
        (n-x)/d = R S + (len S-1-i) := by
    rw [he S hS] at hx
    obtain ⟨i,hi,hix⟩ := mem_image.mp hx
    rw [mem_range] at hi
    have hle := htop S hS
    have hmul := Nat.mul_le_mul_right d (show i ≤ len S-1 by omega)
    have hrev : n-x = (n-last S) + (len S-1-i)*d := by
      rw [Nat.sub_mul]
      unfold last at hle ⊢
      omega
    refine ⟨i,hi,hix,?_,?_⟩
    · rw [← hix, Nat.add_mul_div_right _ _ hd]
    · rw [hrev, Nat.add_mul_div_right _ _ hd]
  have hc : F.card ≤ ((range (a/d+1)) ×ˢ range ((n-b)/d+1)).card := by
    apply card_le_card_of_injOn (fun S => (L S,R S))
    · intro S hS
      obtain ⟨⟨x,hx,hxa⟩,y,hy,hby⟩ := hcorner S hS
      obtain ⟨i,_,_,h₁,_⟩ := idx S hS x hx
      obtain ⟨j,_,_,_,h₂⟩ := idx S hS y hy
      have hleft : x/d ≤ a/d := Nat.div_le_div_right hxa
      have hright : (n-y)/d ≤ (n-b)/d := Nat.div_le_div_right (by omega)
      change (L S,R S) ∈ range (a/d+1) ×ˢ range ((n-b)/d+1)
      exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
    · intro S hS T hT h
      have hl : L S = L T := congrArg Prod.fst h
      have hr : R S = R T := congrArg Prod.snd h
      by_contra hne
      obtain ⟨x,e,k,_,hk,hi⟩ := hg.2 S hS T hT hne
      have hx : x ∈ S ∩ T := by
        rw [hi]
        exact mem_image.mpr ⟨0,mem_range.mpr hk,by simp⟩
      obtain ⟨i,his,hsx,hl₁,hr₁⟩ := idx S hS x (mem_inter.mp hx).1
      obtain ⟨j,hjt,htx,hl₂,hr₂⟩ := idx T hT x (mem_inter.mp hx).2
      have hij : i = j := by omega
      have hlen : len S = len T := by omega
      rw [hij] at hsx
      have hstart := Nat.add_right_cancel (hsx.trans htx.symm)
      exact hne ((he S hS).trans (by rw [hstart,hlen]; exact (he T hT).symm))
  rwa [card_product,card_range,card_range] at hc

end AP272

/- CornerSum -/
namespace AP272
open Finset

private lemma corner_drop (a b d : ℕ) :
    (a / (d+1)) * (b / (d+1)) + 2*a*b / (2*(d+1)+1) ≤ 2*a*b / (2*d+1) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*d+1)).mpr
  apply le_of_mul_le_mul_right _ (by omega : 0 < 2*(d+1)+1)
  have hp := Nat.mul_le_mul (Nat.div_mul_le_self a (d+1)) (Nat.div_mul_le_self b (d+1))
  have hr := Nat.mul_le_mul_right (2*d+1)
    (Nat.div_mul_le_self (2*a*b) (2*(d+1)+1))
  linarith only [hp, hr, Nat.zero_le ((a / (d+1)) * (b / (d+1)))]

private lemma partial_corner (a b k : ℕ) :
    3 * (∑ d ∈ Icc 1 (k+1), (a/d)*(b/d)) +
      3 * (2*a*b / (2*(k+1)+1)) ≤ 5*a*b := by
  induction k with
  | zero =>
    rw [Icc_self, sum_singleton, Nat.div_one, Nat.div_one,
      Nat.mul_assoc 2 a b, Nat.mul_assoc 5 a b]
    omega
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k.succ + 1)]
    have := corner_drop a b (k+1)
    omega

private lemma corner_linear {a n : ℕ} (ha : a ≤ n) :
    (∑ d ∈ Icc 1 n, a/d) ≤ 2*n*n.sqrt := by
  have hcard : ((Icc 1 n).filter (fun d => d ≤ n.sqrt)).card ≤ n.sqrt := by
    have hsub : (Icc 1 n).filter (fun d => d ≤ n.sqrt) ⊆ Icc 1 n.sqrt := by
      intro d hd
      obtain ⟨hd, h⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨(mem_Icc.mp hd).1, h⟩
    simpa using card_le_card hsub
  calc
    _ ≤ ∑ d ∈ Icc 1 n, ((if d ≤ n.sqrt then n else 0) + n.sqrt) := by
      refine sum_le_sum fun d _ => ?_
      by_cases h : d ≤ n.sqrt
      · rw [ite_eq_left h]
        exact ((Nat.div_le_self a d).trans ha).trans (Nat.le_add_right _ _)
      rw [ite_eq_right h, zero_add]
      by_contra! h'
      have hsq : (n.sqrt+1)*(n.sqrt+1) ≤ n :=
        (Nat.mul_le_mul h' (show n.sqrt+1 ≤ d by omega)).trans
          ((Nat.div_mul_le_self a d).trans ha)
      have := Nat.le_sqrt.mpr hsq
      omega
    _ ≤ n.sqrt*n + n*n.sqrt := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul,
        smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right n hcard) _
    _ = _ := by ring

theorem corner_sum {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    1000 * (∑ d ∈ Icc 1 n, (a/d+1)*(b/d+1)) ≤ 1667*a*b + 4000*n*(n.sqrt+1) := by
  have hp : 3 * (∑ d ∈ Icc 1 n, (a/d)*(b/d)) ≤ 5*a*b := by
    cases n with
    | zero => simp
    | succ k => exact (Nat.le_add_right _ _).trans (partial_corner a b k)
  have ex (d : ℕ) :
      (a/d+1)*(b/d+1) = (a/d)*(b/d) + a/d + b/d + 1 := by ring
  simp_rw [ex, sum_add_distrib]
  rw [sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, Nat.mul_one]
  linarith only [hp, corner_linear ha, corner_linear hb, Nat.zero_le n, Nat.zero_le (a*b)]

end AP272

/- CornerTail -/
namespace AP272
open Finset

theorem corner_tail {n a b : ℕ} {F : Family}
    (hn : 2 ≤ n) (ha : a ≤ n) (hg : Good n F)
    (hs : ∀ S ∈ F, ∃ d, 2 ≤ d ∧ HasStep S d)
    (hcorner : ∀ S ∈ F, (∃ x ∈ S, x ≤ a) ∧ (∃ y ∈ S, b ≤ y)) :
    1000*F.card ≤ 667*a*(n-b) + 4000*n*(n.sqrt+1) := by
  classical
  have hw (S : Finset ℕ) (hS : S ∈ F) : ∃ d ∈ Icc 2 n, HasStep S d := by
    obtain ⟨d,hd,x,m,hm,he⟩ := hs S hS
    by_cases h : m = 1
    · subst m
      exact ⟨2,mem_Icc.mpr ⟨le_rfl,hn⟩,x,1,by decide,by simp [he]⟩
    have hx : x + 1*d ∈ S := by
      rw [he]
      exact mem_image.mpr ⟨1,mem_range.mpr (by omega),rfl⟩
    have htop := (mem_Icc.mp (hg.1 S hS hx)).2
    rw [one_mul] at htop
    exact ⟨d,mem_Icc.mpr ⟨hd,by omega⟩,x,m,hm,he⟩
  choose! f hf hstep using hw
  have htotal : F.card ≤ ∑ d ∈ Icc 2 n, (a/d+1)*((n-b)/d+1) := by
    rw [card_eq_sum_card_fiberwise (s := F) (t := Icc 2 n) (f := f) hf]
    refine sum_le_sum fun d hd => ?_
    have hd' := (mem_Icc.mp hd).1
    refine corner_step (d := d) (restrict_good hg (filter_subset _ _)) (by omega) ?_ ?_
    · intro S h
      obtain ⟨hS,rfl⟩ := mem_filter.mp h
      exact hstep S hS
    · exact fun S h => hcorner S (mem_filter.mp h).1
  have he : Icc 1 n = insert 1 (Icc 2 n) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  have hsum := corner_sum ha (Nat.sub_le n b)
  rw [he, sum_insert (by simp), Nat.div_one, Nat.div_one] at hsum
  linarith only [hsum, htotal, Nat.zero_le a, Nat.zero_le (n-b)]

end AP272

/- Corner -/
namespace AP272
open Finset
open scoped Classical

theorem corner {n a b : ℕ} {F : Family} (hn : 0 < n) (ha : a ≤ n) (hg : Good n F)
    (hap : ∀ S ∈ F, AP S)
    (hcorner : ∀ S ∈ F, (∃ x ∈ S, x ≤ a) ∧ (∃ y ∈ S, b ≤ y)) :
    1000*F.card ≤ 1667*a*(n-b)+4000*n*(n.sqrt+1) := by
  choose! d hd hstep using fun S (hS : S ∈ F) =>
    bounded_step hn (hg.1 S hS) (hap S hS)
  have eq : F.card = ∑ k ∈ Icc 1 n, (F.filter (fun S => d S = k)).card :=
    card_eq_sum_card_fiberwise (s := F) (t := Icc 1 n) (f := d) hd
  have h : F.card ≤ ∑ k ∈ Icc 1 n, (a/k+1)*((n-b)/k+1) := by
    rw [eq]
    refine sum_le_sum (fun k hk => ?_)
    let A := F.filter (fun S => d S = k)
    have sub : A ⊆ F := filter_subset _ _
    refine corner_step (restrict_good hg sub) (mem_Icc.mp hk).1 ?_
      (fun S hS => hcorner S (sub hS))
    intro S hS
    obtain ⟨hF,hdS⟩ := mem_filter.mp hS
    rw [← hdS]
    exact hstep S hF
  exact (Nat.mul_le_mul_left _ h).trans (corner_sum ha (Nat.sub_le n b))

end AP272

/- FixedEnd -/
namespace AP272
open Finset
open scoped Classical

theorem fixed_end {n m : ℕ} {A : Family} (hm : 0 < m) (hmn : m ≤ n)
    (hg : Good n A) (ha : ∀ S ∈ A, AP S)
    (hmax : ∀ S ∈ A, m ∈ S ∧ ∀ x ∈ S, x ≤ m) :
    A.card ≤ 4*n*(n.sqrt+1) := by
  have hgm : Good m A := by
    refine ⟨?_,hg.2⟩
    intro S hS x hx
    exact mem_Icc.mpr ⟨(mem_Icc.mp (hg.1 S hS hx)).1,(hmax S hS).2 x hx⟩
  have hc := corner (a := m) (b := m) hm le_rfl hgm ha (fun S hS =>
    ⟨⟨m,(hmax S hS).1,le_rfl⟩,⟨m,(hmax S hS).1,le_rfl⟩⟩)
  rw [Nat.sub_self,mul_zero,zero_add] at hc
  have hmul := Nat.mul_le_mul hmn (Nat.add_le_add_right (Nat.sqrt_le_sqrt hmn) 1)
  linarith only [hc,hmul]

theorem boundary_progressions {n a b c : ℕ} {F A : Family}
    (fr : RightFrame n c a b F) (hg : Good n F) (hsub : A ⊆ F)
    (ha : ∀ S ∈ A, AP S) (hbound : ∀ S ∈ A, ∀ x ∈ S, x ≤ b)
    (hmiss : ∀ S ∈ A, c ∉ S ∨ ∀ x ∈ S, x ≤ a) :
    A.card ≤ 8*n*(n.sqrt+1) := by
  let L := A.filter (fun S => c ∈ S)
  let R := A.filter (fun S => c ∉ S)
  have hl : L ⊆ A := filter_subset _ _
  have hr : R ⊆ A := filter_subset _ _
  have hpos : 0 < a := (Nat.zero_le c).trans_lt fr.ca
  have bl : L.card ≤ 4*n*(n.sqrt+1) := by
    refine fixed_end hpos (fr.ab.trans fr.bn) (restrict_good hg (hl.trans hsub))
      (fun S h => ha S (hl h)) ?_
    intro S hS
    have h := (hmiss S (hl hS)).resolve_left (not_not.mpr (mem_filter.mp hS).2)
    obtain ⟨x,hx⟩ := fr.high S (hsub (hl hS))
    obtain ⟨hxS,hi⟩ := mem_inter.mp hx
    exact ⟨(le_antisymm (h x hxS) (mem_Icc.mp hi).1) ▸ hxS,h⟩
  have br : R.card ≤ 4*n*(n.sqrt+1) := by
    refine fixed_end (hpos.trans_le fr.ab) fr.bn (restrict_good hg (hr.trans hsub))
      (fun S h => ha S (hr h)) ?_
    intro S hS
    obtain ⟨x,hx,hbx⟩ := (fr.outside S (hsub (hr hS)) (mem_filter.mp hS).2).2
    have h := hbound S (hr hS)
    exact ⟨(le_antisymm (h x hx) hbx) ▸ hx,h⟩
  have he : L.card+R.card=A.card := card_filter_add_card_filter_not _
  linarith only [bl,br,he]

end AP272

/- FrameParts -/
namespace AP272
open Finset
open scoped Classical

def Over (b : ℕ) (S : Finset ℕ) : Prop := ∃ x ∈ S, b < x

lemma over_iff {b : ℕ} {S : Finset ℕ} :
    ¬Over b S ↔ ∀ x ∈ S, x ≤ b := by simp [Over]

lemma first_le {n a b c : ℕ} {F : Family} (fr : RightFrame n c a b F)
    {S : Finset ℕ} (hS : S ∈ F) : ∃ x ∈ S, x ≤ a := by
  by_cases hc : c ∈ S
  · exact ⟨c,hc,fr.ca.le⟩
  exact (fr.outside S hS hc).1

lemma high_interval {n a b c : ℕ} {F : Family} (fr : RightFrame n c a b F)
    (hg : Good n F) {S : Finset ℕ} (hS : S ∈ F) (hi : HasStep S 1) (hh : Over b S) :
    ∃ i ∈ Icc 1 a, ∃ j ∈ Ioc b n, S = Icc i j := by
  obtain ⟨i,m,hm,he⟩ := hi
  let j := i+(m-1)
  have he' : S = Icc i j := by
    rw [he]
    ext t
    simp only [mem_Icc,mem_image,mem_range,mul_one,j]
    constructor
    · rintro ⟨k,hk,rfl⟩
      omega
    rintro ⟨hl,hu⟩
    exact ⟨t-i,by omega,by omega⟩
  obtain ⟨x,hx,hxa⟩ := first_le fr hS
  obtain ⟨y,hy,hby⟩ := hh
  rw [he',mem_Icc] at hx hy
  have hiS : i ∈ S := by rw [he']; exact mem_Icc.mpr ⟨le_rfl,by omega⟩
  have hjS : j ∈ S := by rw [he']; exact mem_Icc.mpr ⟨by omega,le_rfl⟩
  exact ⟨i,mem_Icc.mpr ⟨(mem_Icc.mp (hg.1 S hS hiS)).1,by omega⟩,
    j,mem_Ioc.mpr ⟨by omega,(mem_Icc.mp (hg.1 S hS hjS)).2⟩,he'⟩

theorem frame_parts {n a b c : ℕ} {F : Family} (fr : RightFrame n c a b F)
    (hn : 2 ≤ n) (hg : Good n F) :
    ∃ A I : Family, ∃ t z : ℕ,
      A ⊆ F ∧ I ⊆ F ∧ (F.filter AP).card = A.card+I.card+t+z ∧
      (∀ S ∈ A, AP S ∧ c ∈ S ∧ Over a S ∧ ∀ x ∈ S, x ≤ b) ∧
      (∀ S ∈ I, AP S ∧ ∃ i ∈ Icc 1 a, ∃ j ∈ Ioc b n, S = Icc i j) ∧
      1000*t ≤ 667*a*(n-b)+4000*n*(n.sqrt+1) ∧ z ≤ 8*n*(n.sqrt+1) := by
  let G := F.filter AP
  let U := G.filter (Over b)
  let V := G.filter (fun S => ¬Over b S)
  let I := U.filter (fun S => HasStep S 1)
  let T := U.filter (fun S => ¬HasStep S 1)
  let A := V.filter (fun S => c ∈ S ∧ Over a S)
  let Z := V.filter (fun S => ¬(c ∈ S ∧ Over a S))
  have hG : G ⊆ F := filter_subset _ _
  have hU : U ⊆ G := filter_subset _ _
  have hV : V ⊆ G := filter_subset _ _
  have hI : I ⊆ U := filter_subset _ _
  have hT : T ⊆ U := filter_subset _ _
  have hA : A ⊆ V := filter_subset _ _
  have hZ : Z ⊆ V := filter_subset _ _
  have su := hU.trans hG
  have sv := hV.trans hG
  have ht := hT.trans su
  have hw (S) (h : S ∈ G) : AP S := (mem_filter.mp h).2
  have low (S) (h : S ∈ V) := over_iff.mp (mem_filter.mp h).2
  refine ⟨A,I,T.card,Z.card,hA.trans sv,hI.trans su,?_,?_,?_,?_,?_⟩
  · have h₁ : U.card + V.card = G.card := card_filter_add_card_filter_not _
    have h₂ : I.card + T.card = U.card := card_filter_add_card_filter_not _
    have h₃ : A.card + Z.card = V.card := card_filter_add_card_filter_not _
    change G.card = _
    omega
  · intro S h
    obtain ⟨hs,hc,ho⟩ := mem_filter.mp h
    exact ⟨hw S (hV hs),hc,ho,low S hs⟩
  · intro S h
    obtain ⟨hs,hi⟩ := mem_filter.mp h
    exact ⟨hw S (hU hs),high_interval fr hg (su hs) hi (mem_filter.mp hs).2⟩
  · refine corner_tail hn (fr.ab.trans fr.bn) (restrict_good hg ht) ?_ ?_
    · intro S h
      obtain ⟨d,hd,hs⟩ := bounded_step (by omega : 0 < n) (hg.1 S (ht h)) (hw S (hU (hT h)))
      have hne : d ≠ 1 := fun he => (mem_filter.mp h).2 (he ▸ hs)
      have := (mem_Icc.mp hd).1
      exact ⟨d,by omega,hs⟩
    intro S h
    obtain ⟨y,hy,hby⟩ := (mem_filter.mp (hT h)).2
    exact ⟨first_le fr (ht h),y,hy,hby.le⟩
  refine boundary_progressions fr hg (hZ.trans sv)
    (fun S h => hw S (hV (hZ h))) (fun S h => low S (hZ h)) ?_
  intro S h
  by_cases hc : c ∈ S
  · exact Or.inr (over_iff.mp (fun hh => (mem_filter.mp h).2 ⟨hc,hh⟩))
  exact Or.inl hc

end AP272

/- Rows -/
namespace AP272
open Finset

variable {U : Finset ℕ} {H J : ℕ → ℕ} {X : ℕ}

-- The extra term y can be the J-value of the next active row.
private lemma rows_with_next
    (hH : ∀ i ∈ U, H i ≤ X) (hJ : ∀ i ∈ U, J i ≤ X)
    (hpair : ∀ i ∈ U, ∀ j ∈ U, i < j → 0 < J i → 0 < J j → H i + J j ≤ X+1)
    (y : ℕ) (hy : y ≤ X) (hn : ∀ i ∈ U, 0 < J i → H i + y ≤ X+1) :
    (∑ i ∈ U, (H i + J i)) + y ≤ U.card * (X+1) + X := by
  induction U using Finset.induction_on_max generalizing y with
  | empty => simpa using hy
  | insert a S hmax ih =>
    have ha : a ∉ S := fun h => lt_irrefl _ (hmax a h)
    have hin : a ∈ insert a S := mem_insert_self _ _
    have hsub : S ⊆ insert a S := subset_insert _ _
    have hprev := ih (fun i hi => hH i (hsub hi)) (fun i hi => hJ i (hsub hi))
      (fun i hi j hj => hpair i (hsub hi) j (hsub hj))
    rw [sum_insert ha, card_insert_of_notMem ha, Nat.succ_mul]
    by_cases h : 0 < J a
    · have hprefix := hprev (J a) (hJ a hin)
        (fun i hi hpos => hpair i (hsub hi) a hin (hmax i hi) hpos h)
      have hlast := hn a hin h
      omega
    · have hprefix := hprev y hy (fun i hi => hn i (hsub hi))
      have hlast := hH a hin
      omega

private theorem row_sum_pos
    (hH : ∀ i ∈ U, H i ≤ X) (hJ : ∀ i ∈ U, J i ≤ X)
    (hpair : ∀ i ∈ U, ∀ j ∈ U, i < j → 0 < J i → 0 < J j → H i + J j ≤ X+1) :
    (∑ i ∈ U, (H i + J i)) ≤ U.card * (X+1) + X := by
  exact rows_with_next hH hJ hpair 0 (Nat.zero_le X)
    (fun i hi _ => (hH i hi).trans (Nat.le_succ _))

theorem row_sum
    (hH : ∀ i ∈ U, H i ≤ X) (hJ : ∀ i ∈ U, J i ≤ X)
    (hpair : ∀ i ∈ U, ∀ j ∈ U, i < j → H i + J j ≤ X+1) :
    (∑ i ∈ U, (H i + J i)) ≤ U.card * (X+1) + X :=
  row_sum_pos hH hJ (fun i hi j hj hij _ _ => hpair i hi j hj hij)

theorem row_sum_active {V : Finset ℕ} (hsub : V ⊆ U)
    (hH : ∀ i ∈ U, H i ≤ X) (hJ : ∀ i ∈ U, J i ≤ X)
    (hpair : ∀ i ∈ V, ∀ j ∈ V, i < j → H i + J j ≤ X+1)
    (hrest : ∀ i ∈ U, i ∉ V → H i + J i ≤ X) :
    (∑ i ∈ U, (H i + J i)) ≤ U.card * (X+1) + X := by
  have hv := row_sum (fun i hi => hH i (hsub hi)) (fun i hi => hJ i (hsub hi)) hpair
  have hr : (∑ i ∈ U \ V, (H i + J i)) ≤ (U \ V).card * (X+1) := by
    calc
      _ ≤ ∑ _i ∈ U \ V, (X+1) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hu,hn⟩ := mem_sdiff.mp hi
        exact (hrest i hu hn).trans (Nat.le_succ _)
      _ = _ := by rw [sum_const, smul_eq_mul]
  have hc : (U \ V).card + V.card = U.card := by
    rw [card_sdiff_of_subset hsub, Nat.sub_add_cancel (card_le_card hsub)]
  rw [← sum_sdiff hsub, ← hc, Nat.add_mul]
  omega

end AP272

/- RowCapacity -/
namespace AP272
open Finset
open scoped Classical

theorem row_capacity {U : Finset ℕ} {H B A : ℕ → Finset ℕ} {b n : ℕ}
    (hrows : ∀ i ∈ U, H i ∪ B i ⊆ Ioc b n)
    (ha : ∀ i ∈ U, A i ⊆ Ioc b n)
    (hd : ∀ i ∈ U, Disjoint (H i) (B i))
    (hcrook : ∀ i ∈ U, ∀ p ∈ B i, ∀ q ∈ A i, q < p)
    (hpair : ∀ i ∈ U, ∀ j ∈ U, i < j → ∀ p ∈ H i, ∀ q ∈ A j, p ≤ q) :
    (∑ i ∈ U, ((H i).card + ((B i).card + (A i).card))) ≤
      U.card*(n-b+1)+(n-b) := by
  let V := U.filter (fun i => (A i).Nonempty)
  have sub : V ⊆ U := filter_subset _ _
  have inactive (i) (hi : i ∈ U) : (H i).card + (B i).card ≤ n-b := by
    have h := card_le_card (hrows i hi)
    rw [card_union_of_disjoint (hd i hi),Nat.card_Ioc] at h
    exact h
  have hba (i) (hi : i ∈ U) : Disjoint (B i) (A i) :=
    disjoint_left.mpr (fun x hx hy => (hcrook i hi x hx x hy).false)
  have bound (i) (hi : i ∈ U) :
      (B i).card + (A i).card ≤ n-b := by
    have h := card_le_card (union_subset (fun _ h => hrows i hi (mem_union.mpr (.inr h)))
      (ha i hi) : B i ∪ A i ⊆ Ioc b n)
    rwa [card_union_of_disjoint (hba i hi),Nat.card_Ioc] at h
  refine row_sum_active sub (fun i hi => (Nat.le_add_right _ _).trans (inactive i hi))
    bound ?_ ?_
  · intro i hi j hj hij
    obtain ⟨q,hq,hmin⟩ := exists_min_image (A j) id (mem_filter.mp hj).2
    obtain ⟨hql,hqu⟩ := mem_Ioc.mp (ha j (sub hj) hq)
    have hl : H i ⊆ Ioc b q := by
      intro p hp
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp (hrows i (sub hi) (mem_union.mpr (.inl hp)))).1,
        hpair i (sub hi) j (sub hj) hij p hp q hq⟩
    have hu : B j ∪ A j ⊆ Icc q n := by
      intro p hp
      rcases mem_union.mp hp with h|h
      · exact mem_Icc.mpr ⟨(hcrook j (sub hj) p h q hq).le,
          (mem_Ioc.mp (hrows j (sub hj) (mem_union.mpr (.inr h)))).2⟩
      exact mem_Icc.mpr ⟨hmin p h,(mem_Ioc.mp (ha j (sub hj) h)).2⟩
    have hh := card_le_card hl
    have hk := card_le_card hu
    rw [Nat.card_Ioc] at hh
    rw [card_union_of_disjoint (hba j (sub hj)),Nat.card_Icc] at hk
    omega
  intro i hi hn
  have he : A i = ∅ := not_nonempty_iff_eq_empty.mp fun h => hn (mem_filter.mpr ⟨hi,h⟩)
  simpa only [he,card_empty,add_zero] using inactive i hi

end AP272

/- CropRows -/
namespace AP272
open Finset

lemma ap_cut {x p : ℕ} {S : Finset ℕ} (hs : AP S)
    (hx : x ∈ S) (hp : p ∈ S) (hxp : x ≤ p) : AP (S ∩ Icc x p) := by
  obtain ⟨s,d,k,hd,_,rfl⟩ := hs
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  rw [mem_range] at hj
  have hij : i ≤ j := Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hxp) hd
  refine ⟨s+i*d,d,j-i+1,hd,Nat.succ_pos _,?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨h,hI⟩ := mem_inter.mp hy
    obtain ⟨r,_,rfl⟩ := mem_image.mp h
    obtain ⟨hl,hu⟩ := mem_Icc.mp hI
    have h₁ := Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hl) hd
    have h₂ := Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hu) hd
    exact mem_image.mpr ⟨r-i,mem_range.mpr (by omega),by
      rw [add_assoc,← add_mul,Nat.add_sub_of_le h₁]⟩
  intro hy
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hy
  rw [mem_range] at hr
  rw [add_assoc,← add_mul]
  have hle : i+r ≤ j := by omega
  exact mem_inter.mpr ⟨mem_image.mpr ⟨i+r,mem_range.mpr (by omega),rfl⟩,
    mem_Icc.mpr ⟨Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.le_add_right _ _)) _,
      Nat.add_le_add_left (Nat.mul_le_mul_right d hle) _⟩⟩

theorem crooked_after {n x p q : ℕ} {F : Family} {S : Finset ℕ}
    (hg : Good n F) (hs : S ∈ F) (hno : ¬AP S) (hi : Icc x q ∈ F)
    (hx : x ∈ S) (hp : p ∈ S) (hxp : x ≤ p)
    (hbad : ¬AP (S ∩ Icc x p)) : q < p := by
  by_contra! h
  have sub : Icc x p ⊆ Icc x q := Icc_subset_Icc le_rfl h
  have he : S ≠ Icc x q := by
    intro he
    apply hno
    refine ⟨x,1,q-x+1,by decide,Nat.succ_pos _,?_⟩
    rw [he]
    ext t
    simp only [mem_Icc,mem_image,mem_range,mul_one]
    constructor
    · rintro ⟨hl,hu⟩
      exact ⟨t-x,by omega,by omega⟩
    rintro ⟨j,hj,rfl⟩
    omega
  have hcut := ap_cut (hg.2 S hs _ hi he)
    (mem_inter.mpr ⟨hx,sub (mem_Icc.mpr ⟨le_rfl,hxp⟩)⟩)
    (mem_inter.mpr ⟨hp,sub (mem_Icc.mpr ⟨hxp,le_rfl⟩)⟩) hxp
  rw [inter_assoc,inter_eq_right.mpr sub] at hcut
  exact hbad hcut

theorem pair_before {n x j p q : ℕ} {F : Family} {S : Finset ℕ}
    (hg : Good n F) (hs : S ∈ F) (hi : Icc j q ∈ F)
    (hx : x ∈ S) (hxj : x < j) (hpair : S ∩ Icc x p = {x,p}) :
    p ≤ q := by
  by_contra! h
  have he : S ≠ Icc j q := by
    intro he
    rw [he,mem_Icc] at hx
    omega
  obtain ⟨y,hy⟩ := hit_other hg hs hi he
  obtain ⟨hyS,hyI⟩ := mem_inter.mp hy
  obtain ⟨hl,hu⟩ := mem_Icc.mp hyI
  have hy' : y ∈ S ∩ Icc x p := mem_inter.mpr ⟨hyS,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  rw [hpair,mem_insert,mem_singleton] at hy'
  omega

end AP272

/- Trace -/
namespace AP272
open Finset
open scoped Classical

variable {S : Finset ℕ} {c y z d : ℕ}

noncomputable def trace (S : Finset ℕ) (c y : ℕ) : Finset ℕ :=
  (S.powerset.filter (fun A => AP A ∧ c ∈ A ∧ y ∈ A)).biUnion
    (fun A => A ∩ Icc (min c y) (max c y))

noncomputable def incompatiblePartners (S : Finset ℕ) (c y : ℕ) : Finset ℕ :=
  S.filter fun z => z ≠ c ∧ z ≠ y ∧ ¬ ∃ A ⊆ S, AP A ∧ c ∈ A ∧ y ∈ A ∧ z ∈ A

theorem mem_trace : z ∈ trace S c y ↔
    (∃ A ⊆ S, AP A ∧ c ∈ A ∧ y ∈ A ∧ z ∈ A) ∧ min c y ≤ z ∧ z ≤ max c y := by
  simp only [trace, mem_biUnion, mem_filter, mem_powerset, mem_inter, mem_Icc]
  constructor
  · rintro ⟨A, ⟨hs, ha, hc, hy⟩, hz, hl, hu⟩
    exact ⟨⟨A, hs, ha, hc, hy, hz⟩, hl, hu⟩
  · rintro ⟨⟨A, hs, ha, hc, hy, hz⟩, hl, hu⟩
    exact ⟨A, ⟨hs, ha, hc, hy⟩, hz, hl, hu⟩

theorem trace_subset : trace S c y ⊆ S ∩ Icc (min c y) (max c y) := by
  intro z hz
  obtain ⟨⟨A, hs, _, _, _, hzA⟩, hl, hu⟩ := mem_trace.mp hz
  exact mem_inter.mpr ⟨hs hzA, mem_Icc.mpr ⟨hl, hu⟩⟩

theorem trace_ends (hc : c ∈ S) (hy : y ∈ S) (hne : c ≠ y) :
    c ∈ trace S c y ∧ y ∈ trace S c y := by
  have hpair : AP {c,y} := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨c,y-c,2,by omega,by omega,?_⟩
      simp [range_add_one, Nat.add_sub_of_le h.le, pair_comm]
    · refine ⟨y,c-y,2,by omega,by omega,?_⟩
      simp [range_add_one, Nat.add_sub_of_le h.le, pair_comm]
  have hsub : ({c,y} : Finset ℕ) ⊆ S := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact hc
    · rwa [mem_singleton.mp ht]
  constructor
  · exact mem_trace.mpr ⟨⟨_, hsub, hpair, by simp, by simp, by simp⟩,
      min_le_left _ _, le_max_left _ _⟩
  · exact mem_trace.mpr ⟨⟨_, hsub, hpair, by simp, by simp, by simp⟩,
      min_le_right _ _, le_max_right _ _⟩

theorem trace_missing (hc : c ∈ S) (hy : y ∈ S) (hne : c ≠ y) :
    (S ∩ Icc (min c y) (max c y)) \ trace S c y ⊆ incompatiblePartners S c y := by
  intro z hz
  obtain ⟨hzI, hout⟩ := mem_sdiff.mp hz
  obtain ⟨hzS, hi⟩ := mem_inter.mp hzI
  obtain ⟨hcV, hyV⟩ := trace_ends hc hy hne
  exact mem_filter.mpr ⟨hzS, fun h => hout (h.symm ▸ hcV), fun h => hout (h.symm ▸ hyV),
    fun h => hout (mem_trace.mpr ⟨h, mem_Icc.mp hi⟩)⟩

theorem trace_loss (hc : c ∈ S) (hy : y ∈ S) (hne : c ≠ y) :
    (S ∩ Icc (min c y) (max c y)).card ≤
      (trace S c y).card + (incompatiblePartners S c y).card := by
  have h := card_le_card (trace_missing hc hy hne)
  rw [card_sdiff_of_subset trace_subset] at h
  omega

theorem incompatible_ge_grid (hc : c ∈ S) (hy : y ∈ S) (hne : c ≠ y)
    (hgrid : ∀ A ⊆ S, AP A → c ∈ A → y ∈ A → ∀ z ∈ A, d ∣ Nat.dist c z) :
    S.filter (fun z => ¬d ∣ Nat.dist c z) ⊆ incompatiblePartners S c y := by
  intro z hz
  obtain ⟨hzS, hbad⟩ := mem_filter.mp hz
  have hdeny : ¬∃ A ⊆ S, AP A ∧ c ∈ A ∧ y ∈ A ∧ z ∈ A := by
    rintro ⟨A, hs, ha, hcA, hyA, hzA⟩
    exact hbad (hgrid A hs ha hcA hyA z hzA)
  obtain ⟨hcV, hyV⟩ := trace_ends hc hy hne
  exact mem_filter.mpr ⟨hzS, fun h => hdeny (mem_trace.mp (h.symm ▸ hcV)).1,
    fun h => hdeny (mem_trace.mp (h.symm ▸ hyV)).1, hdeny⟩

end AP272

/- Crop -/
namespace AP272
open Finset
open scoped Classical

private theorem ap_path {A : Finset ℕ} {u v x y : ℕ}
    (ha : AP A) (h : Consecutive A u v) (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≤ y) :
    ∃ k : ℕ, y = x + k*(v-u) ∧ ∀ j ≤ k, x + j*(v-u) ∈ A := by
  obtain ⟨s, d, m, hd, _, rfl⟩ := ha
  obtain ⟨hu, hv, huv, hmin⟩ := h
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hy
  simp only [mem_range] at hi hj hl hr
  have hij : i < j := by
    by_contra! hle
    have := Nat.mul_le_mul_right d hle
    omega
  have hnext := hmin (s + (i+1)*d)
    (mem_image.mpr ⟨i+1, mem_range.mpr (by omega), rfl⟩)
    (by rw [Nat.add_mul, one_mul]; omega)
  have he := Nat.mul_le_mul_right d (show i+1 ≤ j from hij)
  rw [Nat.add_mul, one_mul] at he hnext
  have hstep : s+j*d-(s+i*d) = d := by omega
  rw [hstep]
  have hlr : l ≤ r := by
    by_contra! hle
    have := Nat.mul_lt_mul_of_pos_right hle hd
    omega
  refine ⟨r-l, ?_, ?_⟩
  · rw [add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hlr]
  · intro k hk
    exact mem_image.mpr ⟨l+k, mem_range.mpr (by omega), by rw [Nat.add_mul, add_assoc]⟩

private theorem join_paths {S T A : Finset ℕ} {c x p u v : ℕ}
    (ht : AP T) (ha : AP A) (hTS : T ⊆ S) (hAS : A ⊆ S)
    (hT : Consecutive T u v) (hA : Consecutive A u v)
    (hc : c ∈ A) (hx : x ∈ T) (hp : p ∈ T) (hcx : c < x) (hxu : x ≤ u) (hup : u ≤ p) :
    ∃ B ⊆ S, AP B ∧ c ∈ B ∧ x ∈ B ∧ p ∈ B := by
  obtain ⟨l, hl, hleft⟩ := ap_path ha hA hc hA.1 (hcx.le.trans hxu)
  obtain ⟨m, hm, _⟩ := ap_path ht hT hx hT.1 hxu
  obtain ⟨r, hr, hright⟩ := ap_path ht hT hT.1 hp hup
  have hml : m ≤ l := by
    by_contra! hlt
    have := Nat.mul_le_mul_right (v-u) hlt.le
    omega
  let B := (range (l+r+1)).image (fun i => c+i*(v-u))
  have hB : B ⊆ S := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    rw [mem_range] at hi
    rcases le_total i l with h | h
    · exact hAS (hleft i h)
    · have hz := hright (i-l) (by omega)
      nth_rw 1 [hl] at hz
      rw [add_assoc, ← Nat.add_mul, Nat.add_sub_of_le h] at hz
      exact hTS hz
  refine ⟨B, hB, ⟨c, v-u, l+r+1, Nat.sub_pos_of_lt hT.2.2.1, by omega, rfl⟩, ?_, ?_, ?_⟩
  · exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
  · refine mem_image.mpr ⟨l-m, mem_range.mpr (by omega), ?_⟩
    have := Nat.mul_le_mul_right (v-u) hml
    rw [Nat.sub_mul]
    omega
  · refine mem_image.mpr ⟨l+r, mem_range.mpr (by omega), ?_⟩
    rw [Nat.add_mul, ← add_assoc, ← hl, ← hr]

theorem crop {S : Finset ℕ} {c x a b p : ℕ} (hcx : c < x) (hxa : x < a)
    (hab : a ≤ b) (hbp : b < p) (hx : x ∈ S) (hp : p ∈ S)
    (hbad : p ∈ incompatiblePartners S c x)
    (hshort : ∀ u ∈ S, ∀ v ∈ S, x ≤ u → u < a → b < v → v ≤ p → v-u < p-x →
      v ∉ incompatiblePartners S c u)
    (hgap : ∀ z ∈ S, z ∉ Icc a b) :
    (S ∩ Icc x p) = {x,p} ∨ ¬ AP (S ∩ Icc x p) := by
  have hxp : x ≤ p := by omega
  let L := S.filter (· < a)
  let R := S.filter (b < ·)
  have hxl : x ∈ L := mem_filter.mpr ⟨hx, hxa⟩
  have hpr : p ∈ R := mem_filter.mpr ⟨hp, hbp⟩
  have hL : L.Nonempty := ⟨x, hxl⟩
  have hR : R.Nonempty := ⟨p, hpr⟩
  let u := L.max' hL
  let v := R.min' hR
  have hu : u ∈ S ∧ u < a := mem_filter.mp (L.max'_mem hL)
  have hv : v ∈ S ∧ b < v := mem_filter.mp (R.min'_mem hR)
  have hxu : x ≤ u := le_max' _ _ hxl
  have hvp : v ≤ p := min'_le _ _ hpr
  have huv : u < v := by omega
  have hc (z : ℕ) (hz : z ∈ S) (huz : u < z) : v ≤ z := by
    have hza : a ≤ z := by
      by_contra! hz'
      exact (not_le.mpr huz) (le_max' _ _ (show z ∈ L from mem_filter.mpr ⟨hz,hz'⟩))
    have hbz : b < z := lt_of_not_ge (fun h => hgap z hz (mem_Icc.mpr ⟨hza,h⟩))
    exact min'_le _ _ (show z ∈ R from mem_filter.mpr ⟨hz,hbz⟩)
  have hxt : x ∈ S ∩ Icc x p := mem_inter.mpr ⟨hx, mem_Icc.mpr ⟨le_rfl, hxp⟩⟩
  have hpt : p ∈ S ∩ Icc x p := mem_inter.mpr ⟨hp, mem_Icc.mpr ⟨hxp, le_rfl⟩⟩
  by_cases hlen : v-u < p-x
  · right
    intro ht
    have hcomp := hshort u hu.1 v hv.1 hxu hu.2 hv.2 hvp hlen
    have hex : ∃ A ⊆ S, AP A ∧ c ∈ A ∧ u ∈ A ∧ v ∈ A := by
      by_contra hn
      exact hcomp (mem_filter.mpr ⟨hv.1, by omega, huv.ne', hn⟩)
    obtain ⟨A, hAS, ha, hca, hua, hva⟩ := hex
    have hA : Consecutive A u v := ⟨hua, hva, huv, fun z hz => hc z (hAS hz)⟩
    have hT : Consecutive (S ∩ Icc x p) u v :=
      ⟨mem_inter.mpr ⟨hu.1, mem_Icc.mpr (by omega)⟩,
        mem_inter.mpr ⟨hv.1, mem_Icc.mpr (by omega)⟩, huv, fun z hz => hc z (mem_inter.mp hz).1⟩
    exact (mem_filter.mp hbad).2.2.2
      (join_paths ht ha inter_subset_left hAS hT hA hca hxt hpt hcx hxu (by omega))
  · left
    ext z
    rw [mem_insert, mem_singleton]
    constructor
    · intro hz
      obtain ⟨hzS, hzt⟩ := mem_inter.mp hz
      rw [mem_Icc] at hzt
      by_cases h : u < z
      · have := hc z hzS h
        omega
      · omega
    · rintro (rfl | rfl)
      · exact hxt
      · exact hpt

end AP272

/- MarkedPairs -/
namespace AP272
open Finset
open scoped Classical

def SupportedAt (S : Finset ℕ) (c : ℕ) : Prop :=
  ∀ x ∈ S.erase c, (incompatiblePartners S c x).Nonempty

theorem private_marked {S Q : Finset ℕ} {c : ℕ}
    (hs : SupportedAt S c) (hq : c ∉ Q) (hh : (S ∩ Q).Nonempty) :
    ∃ p ⊆ S.erase c, p.card = 2 ∧ (p ∩ Q).Nonempty ∧
      ∀ T : Finset ℕ, c ∈ S → c ∈ T → p ⊆ T → ¬AP (S ∩ T) := by
  obtain ⟨x,hx⟩ := hh
  obtain ⟨hxS,hxQ⟩ := mem_inter.mp hx
  have hx' : x ∈ S.erase c := mem_erase.mpr ⟨fun h => hq (h ▸ hxQ),hxS⟩
  obtain ⟨y,hy⟩ := hs x hx'
  obtain ⟨hyS,hyc,hyx,hdeny⟩ := mem_filter.mp hy
  refine ⟨{x,y},?_,card_pair hyx.symm,⟨x,mem_inter.mpr ⟨by simp,hxQ⟩⟩,?_⟩
  · intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact hx'
    · rw [mem_singleton.mp ht]
      exact mem_erase.mpr ⟨hyc,hyS⟩
  intro T hc hT hp hap
  exact hdeny ⟨_,inter_subset_left,hap,mem_inter.mpr ⟨hc,hT⟩,
    mem_inter.mpr ⟨hxS,hp (by simp)⟩,mem_inter.mpr ⟨hyS,hp (by simp)⟩⟩

theorem marked_count {n c : ℕ} {F : Family} {Q : Finset ℕ} (hg : Good n F)
    (hq : c ∉ Q) (hQ : Q ⊆ Icc 1 n) (hr : ∀ S ∈ F, c ∈ S)
    (hf : ∀ S ∈ F, SupportedAt S c) (hh : ∀ S ∈ F, (S ∩ Q).Nonempty) :
    F.card + (n-Q.card).choose 2 ≤ n.choose 2 := by
  choose! p hp hsize hm hpriv using fun S (hS : S ∈ F) =>
    private_marked (hf S hS) hq (hh S hS)
  let U := Icc 1 n
  have inj : Set.InjOn p F := by
    intro S hS T hT he
    by_contra hne
    apply hpriv S hS T (hr S hS) (hr T hT) _ (hg.2 S hS T hT hne)
    rw [he]
    exact (hp T hT).trans (erase_subset _ _)
  have sub : F.image p ∪ (U \ Q).powersetCard 2 ⊆ U.powersetCard 2 := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨S,hS,rfl⟩ := mem_image.mp h
      exact mem_powersetCard.mpr ⟨(hp S hS).trans ((erase_subset _ _).trans
        (hg.1 S hS)),hsize S hS⟩
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨hs.trans sdiff_subset,hc⟩
  have hd : Disjoint (F.image p) ((U \ Q).powersetCard 2) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨S,hS,rfl⟩ := mem_image.mp ha
    obtain ⟨x,hx⟩ := hm S hS
    exact (mem_sdiff.mp ((mem_powersetCard.mp hb).1
      (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
  have h := card_le_card sub
  rw [card_union_of_disjoint hd,card_image_of_injOn inj,card_powersetCard,
    card_powersetCard,card_sdiff_of_subset hQ] at h
  simpa [U] using h

end AP272

/- Witness -/
namespace AP272
open Finset
open scoped Classical

def Witness (S : Finset ℕ) (c a b x p : ℕ) : Prop :=
  x < p ∧ x ≤ b ∧ a < p ∧ x ≠ a ∧ x ∈ S.erase c ∧
    p ∈ incompatiblePartners S c x ∧
    (c < x → x < a → b < p → S ∩ Icc x p = {x,p} ∨ ¬AP (S ∩ Icc x p))

lemma switch_partner {S : Finset ℕ} {c x y : ℕ} (hx : x ∈ S.erase c)
    (hy : y ∈ incompatiblePartners S c x) :
    y ∈ S.erase c ∧ x ∈ incompatiblePartners S c y := by
  obtain ⟨hx',hxS⟩ := mem_erase.mp hx
  obtain ⟨hyS,hyc,hyx,hdeny⟩ := mem_filter.mp hy
  refine ⟨mem_erase.mpr ⟨hyc,hyS⟩,mem_filter.mpr ⟨hxS,hx',hyx.symm,?_⟩⟩
  rintro ⟨A,hA,ha,hc,hy,hx⟩
  exact hdeny ⟨A,hA,ha,hc,hx,hy⟩

theorem witness_exists {S : Finset ℕ} {c a b : ℕ} (hca : c < a) (hab : a ≤ b)
    (ha : a ∉ S) (hs : SupportedAt S c)
    (hgap : S ∩ Icc a b = ∅ → ∃ x ∈ S.erase c, x<a ∧
      ∃ y ∈ S, b<y ∧ y ∈ incompatiblePartners S c x) :
    ∃ x p, Witness S c a b x p := by
  by_cases h : (S ∩ Icc a b).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨hxS,hxI⟩ := mem_inter.mp hx
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hxI
    have hxa : x ≠ a := fun he => ha (he ▸ hxS)
    have hx' : x ∈ S.erase c := mem_erase.mpr ⟨by omega,hxS⟩
    obtain ⟨p,hp⟩ := hs x hx'
    have hne := (mem_filter.mp hp).2.2.1
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · obtain ⟨hp',hx''⟩ := switch_partner hx' hp
      have hpa : p ≠ a := fun he => ha (he ▸ mem_of_mem_erase hp')
      exact ⟨p,x,hlt,by omega,by omega,hpa,hp',hx'',by intros; omega⟩
    exact ⟨x,p,hlt,h₂,by omega,hxa,hx',hp,by intros; omega⟩
  have hz := not_nonempty_iff_eq_empty.mp h
  obtain ⟨u,hu,hua,v,hv,hbv,hbad⟩ := hgap hz
  let P := ((S.erase c) ×ˢ S).filter fun t =>
    t.1 < a ∧ b < t.2 ∧ t.2 ∈ incompatiblePartners S c t.1
  have hn : P.Nonempty :=
    ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,hua,hbv,hbad⟩⟩
  obtain ⟨⟨x,p⟩,hh,hmin⟩ := exists_min_image P (fun t => t.2-t.1) hn
  obtain ⟨hm,hxa,hbp,hxp⟩ := mem_filter.mp hh
  obtain ⟨hx,hp⟩ := mem_product.mp hm
  change x < a at hxa
  change b < p at hbp
  refine ⟨x,p,by omega,by omega,by omega,hxa.ne,hx,hxp,?_⟩
  intro hcx _ _
  apply crop hcx hxa hab hbp (mem_of_mem_erase hx) hp hxp
  · intro i hi j hj hxi hia hbj _ hlt hij
    have hi' : i ∈ S.erase c := mem_erase.mpr ⟨by omega,hi⟩
    exact hlt.not_ge (hmin (i,j) (mem_filter.mpr
      ⟨mem_product.mpr ⟨hi',hj⟩,hia,hbj,hij⟩))
  intro z hzS hzI
  exact h ⟨z,mem_inter.mpr ⟨hzS,hzI⟩⟩

end AP272

/- RowData -/
namespace AP272
open Finset
open scoped Classical

noncomputable def PairRow (H : Family) (i : ℕ) (f g : Finset ℕ → ℕ) :=
  (H.filter (fun S => f S = i)).image g

theorem row_data {n a b c : ℕ} {F H : Family} {f g : Finset ℕ → ℕ}
    (hg : Good n F) (hsub : H ⊆ F) (hr : ∀ S ∈ H, c ∈ S ∧ ¬AP S)
    (hw : ∀ S ∈ H, Witness S c a b (f S) (g S))
    (hcorner : ∀ S ∈ H, c < f S ∧ f S < a ∧ b < g S)
    (A : ℕ → Finset ℕ)
    (ha : ∀ i ∈ Ioc c a, A i ⊆ Ioc b n) (hA : ∀ i ∈ Ioc c a, ∀ j ∈ A i, Icc i j ∈ F) :
    H.card + ∑ i ∈ Ioc c a, (A i).card ≤
      (Ioc c a).card*(n-b+1)+(n-b) := by
  let U := Ioc c a
  let pair (S : Finset ℕ) : Prop := S ∩ Icc (f S) (g S) = {f S,g S}
  let L := H.filter pair
  let R := H.filter (fun S => ¬pair S)
  let P (i) := PairRow L i f g
  let B (i) := PairRow R i f g
  have hl : L ⊆ H := filter_subset _ _
  have hR : R ⊆ H := filter_subset _ _
  have hx (S) (hS : S ∈ H) : f S ∈ S :=
    mem_of_mem_erase (hw S hS).2.2.2.2.1
  have hy (S) (hS : S ∈ H) : g S ∈ S :=
    (mem_filter.mp (hw S hS).2.2.2.2.2.1).1
  have uniq (S) (hS : S ∈ H) (T) (hT : T ∈ H) (he : f S = f T) (he' : g S = g T) :
      S = T := by
    by_contra hne
    exact (mem_filter.mp (hw S hS).2.2.2.2.2.1).2.2.2
      ⟨_,inter_subset_left,hg.2 S (hsub hS) T (hsub hT) hne,
       mem_inter.mpr ⟨(hr S hS).1,(hr T hT).1⟩,
       mem_inter.mpr ⟨hx S hS,he.symm ▸ hx T hT⟩,
       mem_inter.mpr ⟨hy S hS,he'.symm ▸ hy T hT⟩⟩
  have sum_eq (G : Family) (sub : G ⊆ H) :
      G.card = ∑ i ∈ U, (PairRow G i f g).card := by
    have hf : Set.MapsTo f G U := by
      intro S hS
      have h := hcorner S (sub hS)
      exact mem_Ioc.mpr ⟨h.1,h.2.1.le⟩
    refine (card_eq_sum_card_fiberwise hf).trans (sum_congr rfl ?_)
    intro i _
    unfold PairRow
    symm
    apply card_image_of_injOn
    intro S hS T hT he
    obtain ⟨hs,hi⟩ := mem_filter.mp hS
    obtain ⟨ht,hj⟩ := mem_filter.mp hT
    exact uniq S (sub hs) T (sub ht) (hi.trans hj.symm) he
  have subrow (G : Family) (sub : G ⊆ H) (i : ℕ) : PairRow G i f g ⊆ Ioc b n := by
    intro p hp
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hp
    have hs := sub (mem_filter.mp hS).1
    exact mem_Ioc.mpr ⟨(hcorner S hs).2.2,(mem_Icc.mp (hg.1 S (hsub hs) (hy S hs))).2⟩
  have bound : (∑ i ∈ U, ((P i).card + ((B i).card + (A i).card))) ≤
      U.card*(n-b+1)+(n-b) := by
    refine row_capacity (fun i _ => union_subset (subrow L hl i) (subrow R hR i)) ha ?_ ?_ ?_
    · intro i _
      apply disjoint_left.mpr
      intro p hp hq
      obtain ⟨S,hs,hp⟩ := mem_image.mp hp
      obtain ⟨T,ht,hq⟩ := mem_image.mp hq
      obtain ⟨hs,hi⟩ := mem_filter.mp hs
      obtain ⟨ht,hj⟩ := mem_filter.mp ht
      have he := uniq S (hl hs) T (hR ht) (hi.trans hj.symm) (hp.trans hq.symm)
      exact (mem_filter.mp ht).2 (he ▸ (mem_filter.mp hs).2)
    · intro i hi p hp q hq
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hp
      obtain ⟨hS,he⟩ := mem_filter.mp hS
      have hs := hR hS
      obtain ⟨h₁,h₂,h₃⟩ := hcorner S hs
      have hbad := ((hw S hs).2.2.2.2.2.2 h₁ h₂ h₃).resolve_left (mem_filter.mp hS).2
      have hint := hA i hi q hq
      rw [← he] at hint
      exact crooked_after hg (hsub hs) (hr S hs).2 hint (hx S hs) (hy S hs)
        (hw S hs).1.le hbad
    intro i _ j hj hij p hp q hq
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hp
    obtain ⟨hS,he⟩ := mem_filter.mp hS
    have hs := hl hS
    exact pair_before hg (hsub hs) (hA j hj q hq) (hx S hs)
      (he.trans_lt hij) (mem_filter.mp hS).2
  rw [sum_add_distrib,sum_add_distrib] at bound
  have hL' : L.card = ∑ i ∈ U, (P i).card := sum_eq L hl
  have hR' : R.card = ∑ i ∈ U, (B i).card := sum_eq R hR
  have hpart : L.card + R.card = H.card := card_filter_add_card_filter_not pair
  rw [← hL',← hR',← add_assoc,hpart] at bound
  exact bound

end AP272

/- WitnessCode -/
namespace AP272
open Finset
open scoped Classical

variable {S T : Finset ℕ} {n c a b x p : ℕ} {F H : Family}

theorem Witness.left_mem (w : Witness S c a b x p) : x ∈ S :=
  mem_of_mem_erase w.2.2.2.2.1

theorem Witness.right_mem (w : Witness S c a b x p) : p ∈ S :=
  (mem_filter.mp w.2.2.2.2.2.1).1

theorem Witness.unique (w : Witness S c a b x p) (hg : Good n F)
    (hs : S ∈ F) (ht : T ∈ F) (hc : c ∈ S) (hc' : c ∈ T)
    (hx : x ∈ T) (hp : p ∈ T) : S = T := by
  by_contra hne
  exact (mem_filter.mp w.2.2.2.2.2.1).2.2.2
    ⟨_,inter_subset_left,hg.2 S hs T ht hne,mem_inter.mpr ⟨hc,hc'⟩,
      mem_inter.mpr ⟨w.left_mem,hx⟩,mem_inter.mpr ⟨w.right_mem,hp⟩⟩

theorem witness_image {f g : Finset ℕ → ℕ}
    (hg : Good n F) (hsub : H ⊆ F)
    (hr : ∀ S ∈ H, c ∈ S ∧ ¬AP S)
    (hw : ∀ S ∈ H, Witness S c a b (f S) (g S)) :
    (H.image fun S => (f S,g S)).card = H.card ∧
    ∀ q ∈ H.image (fun S => (f S,g S)), ∀ T ∈ F, AP T → c ∈ T → q.1 ∈ T → q.2 ∉ T := by
  constructor
  · apply card_image_of_injOn
    intro S hS T hT he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    apply (hw S hS).unique hg (hsub hS) (hsub hT) (hr S hS).1 (hr T hT).1
    · rw [h₁]; exact (hw T hT).left_mem
    · rw [h₂]; exact (hw T hT).right_mem
  intro q hq T hT hap hc hx hp
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hq
  have he := (hw S hS).unique hg (hsub hS) hT (hr S hS).1 hc hx hp
  exact (hr S hS).2 (he.symm ▸ hap)

end AP272

/- OuterIntervals -/
namespace AP272
open Finset
open scoped Classical

theorem outer_intervals {n a b c : ℕ} {F A H : Family} {f g : Finset ℕ → ℕ}
    (hca : c ≤ a) (hab : a ≤ b) (hbn : b ≤ n)
    (hg : Good n F) (ha : A ⊆ F) (hh : H ⊆ F)
    (hi : ∀ S ∈ A, AP S ∧ ∃ i ∈ Icc 1 a, ∃ j ∈ Ioc b n, S = Icc i j)
    (hr : ∀ S ∈ H, c ∈ S ∧ ¬AP S)
    (hw : ∀ S ∈ H, Witness S c a b (f S) (g S))
    (ht : ∀ S ∈ H, b < g S) :
    A.card+H.card ≤ b*(n-b)+2*n := by
  let P := (Icc 1 c ×ˢ Ioc b n).filter (fun p => Icc p.1 p.2 ∈ A)
  let R (i : ℕ) := (Ioc b n).filter (fun j => Icc i j ∈ A)
  let J (i : ℕ) := (R i).image (fun j => Icc i j)
  have cover : A ⊆ P.image (fun p => Icc p.1 p.2) ∪ (Ioc c a).biUnion J := by
    intro S hS
    obtain ⟨i,h₁,j,h₂,he⟩ := (hi S hS).2
    have hA : Icc i j ∈ A := he ▸ hS
    obtain ⟨hil,hiu⟩ := mem_Icc.mp h₁
    by_cases h : i ≤ c
    · have hp : (i,j) ∈ P := mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hil,h⟩,h₂⟩,hA⟩
      exact mem_union.mpr (.inl (mem_image.mpr ⟨(i,j),hp,he.symm⟩))
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨i,mem_Ioc.mpr ⟨lt_of_not_ge h,hiu⟩,
      mem_image.mpr ⟨j,mem_filter.mpr ⟨h₂,hA⟩,he.symm⟩⟩))
  have bA : A.card ≤ P.card+∑ i ∈ Ioc c a, (R i).card := by
    refine ((card_le_card cover).trans (card_union_le _ _)).trans
      (Nat.add_le_add card_image_le (card_biUnion_le.trans ?_))
    exact sum_le_sum fun _ _ => card_image_le
  let K := H.filter (fun S => c < f S ∧ f S < a)
  let L := H.filter (fun S => ¬ (c < f S ∧ f S < a))
  have hk : K ⊆ H := filter_subset _ _
  have hl : L ⊆ H := filter_subset _ _
  have bK := row_data (f := f) (g := g) hg (hk.trans hh)
    (fun S h => hr S (hk h)) (fun S h => hw S (hk h))
    (fun S h => ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2,ht S (hk h)⟩)
    R (fun _ _ => filter_subset _ _) (fun _ _ _ h => ha (mem_filter.mp h).2)
  let V := L.image (fun S => (f S,g S))
  obtain ⟨hV,havoid⟩ := witness_image (f := f) (g := g) hg (hl.trans hh)
    (fun S h => hr S (hl h)) (fun S h => hw S (hl h))
  have hd : Disjoint V P := by
    apply disjoint_left.mpr
    intro p hp hP
    obtain ⟨hu,hA⟩ := mem_filter.mp hP
    obtain ⟨hx,hy⟩ := mem_product.mp hu
    have h₁ := (mem_Icc.mp hx).2
    have h₂ := (mem_Ioc.mp hy).1
    exact havoid p hp _ (ha hA) (hi _ hA).1 (mem_Icc.mpr ⟨h₁,by omega⟩)
      (mem_Icc.mpr ⟨le_rfl,by omega⟩) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
  have sub : V ∪ P ⊆ (Icc 1 c ∪ Ioc a b) ×ˢ Ioc b n := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨S,hS,rfl⟩ := mem_image.mp h
      have hs := hl hS
      have w := hw S hs
      have hxmin := (mem_Icc.mp (hg.1 S (hh hs) w.left_mem)).1
      have hymax := (mem_Icc.mp (hg.1 S (hh hs) w.right_mem)).2
      refine mem_product.mpr ⟨?_,mem_Ioc.mpr ⟨ht S hs,hymax⟩⟩
      have hno := (mem_filter.mp hS).2
      have hxa := w.2.2.2.1
      have hxb := w.2.1
      change f S ∈ Icc 1 c ∪ Ioc a b
      rw [mem_union,mem_Icc,mem_Ioc]
      omega
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp h).1
    exact mem_product.mpr ⟨mem_union.mpr (.inl hx),hy⟩
  have bL : L.card+P.card ≤ (c+(b-a))*(n-b) := by
    have h := card_le_card sub
    rw [card_union_of_disjoint hd,card_product] at h
    have he : V.card = L.card := hV
    rw [he,Nat.card_Ioc] at h
    have hmul := Nat.mul_le_mul_right (n-b) (card_union_le (Icc 1 c) (Ioc a b))
    rw [Nat.card_Icc,Nat.card_Ioc,Nat.add_sub_cancel] at hmul
    exact h.trans hmul
  have heq : K.card + L.card = H.card := card_filter_add_card_filter_not _
  rw [Nat.card_Ioc] at bK
  have htotal : (a-c)*(n-b+1)+(n-b)+(c+(b-a))*(n-b) ≤ b*(n-b)+2*n := by
    have h₁ : a-c + (c+(b-a)) = b := by omega
    rw [mul_add,mul_one]
    have h₂ := congrArg (fun i => i*(n-b)) h₁
    simp only [add_mul] at h₂
    rw [add_mul]
    omega
  omega

end AP272

/- Root -/
namespace AP272
open Finset

private lemma neighbor {S : Finset ℕ} {c : ℕ} (hc : c ∈ S) (hs : ¬ AP S) :
    ∃ y, Consecutive S c y ∨ Consecutive S y c := by
  by_cases hu : (S.filter (fun t => c < t)).Nonempty
  · refine ⟨_, Or.inl ⟨hc,(mem_filter.mp (min'_mem _ hu)).1,
      (mem_filter.mp (min'_mem _ hu)).2,?_⟩⟩
    exact fun x hx h => min'_le _ _ (mem_filter.mpr ⟨hx,h⟩)
  have hl : (S.filter (fun t => t < c)).Nonempty := by
    by_contra he
    have hsingle : S = {c} := by
      ext t
      rw [mem_singleton]
      constructor
      · intro ht
        have h₁ : ¬ c < t := fun h => hu ⟨t,mem_filter.mpr ⟨ht,h⟩⟩
        have h₂ : ¬ t < c := fun h => he ⟨t,mem_filter.mpr ⟨ht,h⟩⟩
        omega
      · rintro rfl
        exact hc
    exact hs ⟨c,1,1,by decide,by decide,by simp [hsingle]⟩
  refine ⟨_, Or.inr ⟨(mem_filter.mp (max'_mem _ hl)).1,hc,
    (mem_filter.mp (max'_mem _ hl)).2,?_⟩⟩
  intro t ht hy
  by_contra! h
  exact (not_le.mpr hy) (le_max' _ _ (mem_filter.mpr ⟨ht,h⟩))

theorem rooted_pair {n c : ℕ} {F : Family} (hg : Good n F)
    (hr : ∀ S ∈ F, c ∈ S) {S : Finset ℕ} (hS : S ∈ F) (hs : ¬ AP S) :
    ∃ p ⊆ S.erase c, p.card = 2 ∧ ∀ T ∈ F, p ⊆ T → S = T := by
  obtain ⟨y,hy⟩ := neighbor (hr S hS) hs
  have hyS : y ∈ S := hy.elim (fun h => h.2.1) (fun h => h.1)
  have hyc : y ≠ c := hy.elim (fun h => h.2.2.1.ne') (fun h => h.2.2.1.ne)
  by_contra! h
  have cov (x : ℕ) (hx : x ∈ S) : ∃ A ⊆ S, AP A ∧ c ∈ A ∧ y ∈ A ∧ x ∈ A := by
    by_cases he : x = c ∨ x = y
    · let A := ({c,y} : Finset ℕ)
      have hA : AP A := by
        rcases lt_or_gt_of_ne hyc with hlt|hlt
        · refine ⟨y,c-y,2,by omega,by omega,?_⟩
          simp [A,range_add_one, Nat.add_sub_of_le hlt.le,pair_comm]
        · refine ⟨c,y-c,2,by omega,by omega,?_⟩
          simp [A,range_add_one, Nat.add_sub_of_le hlt.le,pair_comm]
      refine ⟨A,?_,hA,by simp [A],by simp [A],by simpa [A] using he⟩
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact hr S hS
      · rwa [mem_singleton.mp ht]
    have hsub : {x,y} ⊆ S.erase c := by
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact mem_erase.mpr ⟨fun h' => he (.inl h'),hx⟩
      · rw [mem_singleton.mp ht]
        exact mem_erase.mpr ⟨hyc,hyS⟩
    obtain ⟨T,hT,hp,hne⟩ := h _ hsub (card_pair (fun h' => he (.inr h')))
    exact ⟨S ∩ T,inter_subset_left,hg.2 S hS T hT hne,
      mem_inter.mpr ⟨hr S hS,hr T hT⟩,mem_inter.mpr ⟨hyS,hp (by simp)⟩,
      mem_inter.mpr ⟨hx,hp (by simp)⟩⟩
  apply hs
  rcases hy with h₁|h₁
  · exact closed_ap h₁ cov
  refine closed_ap h₁ ?_
  intro x hx
  obtain ⟨A,hA,hap,hc,hy,hx⟩ := cov x hx
  exact ⟨A,hA,hap,hy,hc,hx⟩

end AP272

/- Shadow -/
namespace AP272
open Finset
open scoped Classical

noncomputable def shadow (c : ℕ) (A : Family) :=
  A.biUnion (fun T => (T.erase c).powersetCard 2)

theorem shadow_bound {n c : ℕ} {F A B : Family} (hg : Good n F)
    (hr : ∀ S ∈ F, c ∈ S) (ha : A ⊆ F) (hb : B ⊆ F) (hd : Disjoint A B)
    (hc : ∀ S ∈ B, ¬ AP S) :
    (shadow c A).card + B.card ≤ ((Icc 1 n).erase c).card.choose 2 := by
  let U := ((Icc 1 n).erase c).powersetCard 2
  have incl {S : Finset ℕ} (hs : S ∈ F) {p : Finset ℕ} (hp : p ⊆ S.erase c)
      (hsize : p.card = 2) : p ∈ U :=
    mem_powersetCard.mpr ⟨hp.trans (erase_subset_erase _ (hg.1 S hs)),hsize⟩
  have hs : shadow c A ⊆ U := by
    intro p hp
    obtain ⟨S,hS,hp⟩ := mem_biUnion.mp hp
    exact incl (ha hS) (mem_powersetCard.mp hp).1 (mem_powersetCard.mp hp).2
  choose! f hf h2 hprivate using fun S (hS : S ∈ B) =>
    rooted_pair hg hr (hb hS) (hc S hS)
  have hsub : B.image f ⊆ U := by
    intro p hp
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hp
    exact incl (hb hS) (hf S hS) (h2 S hS)
  have hi : Set.InjOn f B := by
    intro S hS T hT he
    apply hprivate S hS T (hb hT)
    rw [he]
    exact (hf T hT).trans (erase_subset _ _)
  have hdis : Disjoint (shadow c A) (B.image f) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hq
    obtain ⟨T,hT,hp⟩ := mem_biUnion.mp hp
    have he := hprivate S hS T (ha hT) ((mem_powersetCard.mp hp).1.trans (erase_subset _ _))
    exact disjoint_left.mp hd (he.symm ▸ hT) hS
  have hle := card_le_card (union_subset hs hsub)
  rw [card_union_of_disjoint hdis,card_image_of_injOn hi] at hle
  exact hle.trans_eq (card_powersetCard _ _)

end AP272

/- Codes -/
namespace AP272
open Finset

abbrev Offset := (Bool × Bool) × (ℕ × ℕ)

def place (c d : ℕ) (r : Bool) (i : ℕ) : ℕ :=
  if r then c+i*d else c-i*d

def Valid (c d : ℕ) (r : Bool) (i : ℕ) : Prop :=
  0 < i ∧ (r = false → i*d ≤ c)

def CodeOK (c d : ℕ) (x : Offset) : Prop :=
  0 < d ∧ Valid c d x.1.1 x.2.1 ∧ Valid c d x.1.2 x.2.2 ∧
  Nat.Coprime x.2.1 x.2.2 ∧ (x.1.1 = x.1.2 → x.2.1 ≠ x.2.2)

def ends (c d : ℕ) (x : Offset) : ℕ × ℕ :=
  (place c d x.1.1 x.2.1, place c d x.1.2 x.2.2)

private lemma abs_place {c d i : ℕ} {r : Bool} (h : Valid c d r i) :
    Nat.dist c (place c d r i) = i*d := by
  unfold Nat.dist place
  cases r
  · have := h.2 rfl
    simp only [Bool.false_eq_true,↓reduceIte]
    omega
  · simp

private lemma uniq {c d i j : ℕ} {r s : Bool} (hd : 0 < d)
    (hi : Valid c d r i) (hj : Valid c d s j)
    (he : place c d r i = place c d s j) : r = s ∧ i = j := by
  have h : i = j := Nat.mul_right_cancel hd
    ((abs_place hi).symm.trans ((congrArg (Nat.dist c) he).trans (abs_place hj)))
  refine ⟨?_,h⟩
  subst j
  have := Nat.mul_pos hi.1 hd
  cases r <;> cases s <;> simp [place] at he ⊢ <;> omega

lemma ends_ne {c d : ℕ} {x : Offset} (h : CodeOK c d x) :
    (ends c d x).1 ≠ (ends c d x).2 := by
  intro he
  obtain ⟨hs,hi⟩ := uniq h.1 h.2.1 h.2.2.1 he
  exact h.2.2.2.2 hs hi

lemma ends_inj {c d e : ℕ} {x y : Offset}
    (h : CodeOK c d x) (k : CodeOK c e y) (he : ends c d x = ends c e y) :
    d = e ∧ x = y := by
  have step {q : ℕ} {z : Offset} (hz : CodeOK c q z) :
      Nat.gcd (Nat.dist c (ends c q z).1) (Nat.dist c (ends c q z).2) = q := by
    change Nat.gcd (Nat.dist c (place _ _ _ _)) (Nat.dist c (place _ _ _ _)) = q
    rw [abs_place hz.2.1,abs_place hz.2.2.1,Nat.gcd_mul_right,hz.2.2.2.1.gcd_eq_one]
    simp
  have hde : d = e := by rw [← step h,he,step k]
  subst e
  obtain ⟨sa,ia⟩ := uniq h.1 h.2.1 k.2.1 (congrArg Prod.fst he)
  obtain ⟨sb,ib⟩ := uniq h.1 h.2.2.1 k.2.2.1 (congrArg Prod.snd he)
  exact ⟨rfl, Prod.ext (Prod.ext sa sb) (Prod.ext ia ib)⟩

def pack (p : ℕ × ℕ) : (Finset ℕ) × ℕ := ({p.1,p.2},p.1)

theorem pack_inj : Function.Injective pack := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [pack,Prod.mk.injEq] at h
  obtain ⟨he,rfl⟩ := h
  have h₁ : b = a ∨ b = d := by
    have hmem : b ∈ ({a,d} : Finset ℕ) := by rw [← he]; simp
    simpa using hmem
  have h₂ : d = a ∨ d = b := by
    have hmem : d ∈ ({a,b} : Finset ℕ) := by rw [he]; simp
    simpa using hmem
  congr 1
  omega

end AP272

/- Rectangles -/
namespace AP272
open Finset

def down (W : Finset (ℕ × ℕ)) :=
  W.biUnion (fun p => Icc 1 p.1 ×ˢ Icc 1 p.2)

theorem down_pos (W : Finset (ℕ × ℕ)) :
    ∀ x ∈ down W, 0 < x.1 ∧ 0 < x.2 := by
  intro x hx
  obtain ⟨p, _, hp⟩ := mem_biUnion.mp hx
  obtain ⟨h₁, h₂⟩ := mem_product.mp hp
  exact ⟨(mem_Icc.mp h₁).1, (mem_Icc.mp h₂).1⟩

theorem down_closed (W : Finset (ℕ × ℕ)) :
    ∀ x ∈ down W, ∀ y : ℕ × ℕ, 0 < y.1 → 0 < y.2 →
      y.1 ≤ x.1 → y.2 ≤ x.2 → y ∈ down W := by
  intro x hx y h₁ h₂ h₃ h₄
  obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp hx
  obtain ⟨h₅, h₆⟩ := mem_product.mp hxp
  exact mem_biUnion.mpr ⟨p, hp, mem_product.mpr
    ⟨mem_Icc.mpr ⟨h₁, h₃.trans (mem_Icc.mp h₅).2⟩,
     mem_Icc.mpr ⟨h₂, h₄.trans (mem_Icc.mp h₆).2⟩⟩⟩

theorem down_le (W : Finset (ℕ × ℕ)) :
    (down W).card ≤ W.sup Prod.fst * W.sup Prod.snd := by
  have h : down W ⊆ Icc 1 (W.sup Prod.fst) ×ˢ Icc 1 (W.sup Prod.snd) := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp hx
    obtain ⟨h₁, h₂⟩ := mem_product.mp hxp
    obtain ⟨ha, hb⟩ := mem_Icc.mp h₁
    obtain ⟨hc, hd⟩ := mem_Icc.mp h₂
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha, hb.trans (le_sup hp)⟩,
      mem_Icc.mpr ⟨hc, hd.trans (le_sup hp)⟩⟩
  simpa using card_le_card h

theorem down_count (W : Finset (ℕ × ℕ)) :
    W.card ≤ (down W).card + W.sup Prod.fst + W.sup Prod.snd + 1 := by
  let X := Icc 1 (W.sup Prod.fst) ×ˢ ({0} : Finset ℕ)
  let Y := ({0} : Finset ℕ) ×ˢ Icc 0 (W.sup Prod.snd)
  have h : W ⊆ down W ∪ X ∪ Y := by
    rintro ⟨a, b⟩ hp
    have ha : a ≤ W.sup Prod.fst := le_sup (f := Prod.fst) hp
    have hb : b ≤ W.sup Prod.snd := le_sup (f := Prod.snd) hp
    rw [mem_union, mem_union]
    by_cases h₁ : a = 0
    · exact Or.inr (mem_product.mpr ⟨mem_singleton.mpr h₁, mem_Icc.mpr ⟨Nat.zero_le _, hb⟩⟩)
    by_cases h₂ : b = 0
    · exact Or.inl (Or.inr (mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero h₁, ha⟩,
        mem_singleton.mpr h₂⟩))
    exact Or.inl (Or.inl (mem_biUnion.mpr ⟨(a,b), hp, mem_product.mpr
      ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero h₁, le_rfl⟩,
        mem_Icc.mpr ⟨Nat.pos_of_ne_zero h₂, le_rfl⟩⟩⟩))
  calc
    W.card ≤ (down W ∪ X ∪ Y).card := card_le_card h
    _ ≤ (down W ∪ X).card + Y.card := card_union_le _ _
    _ ≤ (down W).card + X.card + Y.card := Nat.add_le_add_right (card_union_le _ _) _
    _ = _ := by simp [X, Y, Nat.add_assoc]

end AP272

/- Windows -/
namespace AP272

open Finset

def win (c d l r : ℕ) : Finset ℕ :=
  ((Icc 0 l).image (fun i => c - i*d)) ∪ ((Icc 0 r).image (fun j => c + j*d))

theorem window {n c : ℕ} {S : Finset ℕ} (hn : 0 < n) (hs : S ⊆ Icc 1 n)
    (h : AP S) (hc : c ∈ S) :
    ∃ d ∈ Icc 1 n, ∃ l r : ℕ, l*d < c ∧ c+r*d ≤ n ∧ S = win c d l r := by
  obtain ⟨a, d, m, hd, hm, he⟩ := h
  subst S
  have hb (i : ℕ) (hi : i < m) : 1 ≤ a + i*d ∧ a + i*d ≤ n :=
    mem_Icc.mp (hs (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩))
  obtain ⟨l, hl, hcl⟩ := mem_image.mp hc
  have hlm := mem_range.mp hl
  have ha : 1 ≤ a := by simpa using (hb 0 hm).1
  by_cases hm1 : m = 1
  · have hl0 : l = 0 := by omega
    rw [hl0, zero_mul, add_zero] at hcl
    refine ⟨1, mem_Icc.mpr ⟨le_rfl, hn⟩, 0, 0, ?_, ?_, ?_⟩
    · omega
    · simpa [← hcl] using (hb 0 hm).2
    · simp [win, hm1, range_one, hcl]
  have hdn : d ≤ n := by
    have := (hb 1 (by omega)).2
    rw [one_mul] at this
    omega
  let r := m - 1 - l
  have hr : l + r = m - 1 := by unfold r; omega
  have left_eq (i : ℕ) (hi : i ≤ l) : c - i*d = a + (l-i)*d := by
    have hx : a + (l-i)*d + i*d = c := by
      rw [add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hi, hcl]
    omega
  have right_eq (j : ℕ) : c + j*d = a + (l+j)*d := by
    rw [Nat.add_mul, ← add_assoc, hcl]
  refine ⟨d, mem_Icc.mpr ⟨hd, hdn⟩, l, r, by omega, ?_, ?_⟩
  · rw [right_eq]
    exact (hb (l+r) (by omega)).2
  ext x
  rw [win, mem_union]
  constructor
  · intro hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    have hkm := mem_range.mp hk
    rcases le_total k l with hkl | hlk
    · left
      refine mem_image.mpr ⟨l-k, mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le _ _⟩, ?_⟩
      rw [left_eq _ (Nat.sub_le _ _), Nat.sub_sub_self hkl]
    · right
      refine mem_image.mpr ⟨k-l, mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, ?_⟩
      rw [right_eq, Nat.add_sub_of_le hlk]
  · rintro (hx | hx)
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨l-i, mem_range.mpr (by omega), (left_eq i (mem_Icc.mp hi).2).symm⟩
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      have hjr := (mem_Icc.mp hj).2
      exact mem_image.mpr ⟨l+j, mem_range.mpr (by omega), (right_eq j).symm⟩

end AP272

/- Primitive -/
namespace AP272
open Finset

private def divisiblePairs (D : Finset (ℕ × ℕ)) (k : ℕ) : Finset (ℕ × ℕ) :=
  D.filter (fun x => k ∣ x.1 ∧ k ∣ x.2)

private theorem gap_between_multiples {k a b : ℕ} (ha : k ∣ a) (hb : k ∣ b)
    (hab : a < b) : a + k ≤ b := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  have hij : i + 1 ≤ j := by
    by_contra! h
    exact hab.not_ge (Nat.mul_le_mul_left k (by omega))
  simpa only [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left k hij

private theorem block_unique {k a b i j : ℕ} (ha : k ∣ a) (hb : k ∣ b)
    (hpa : 0 < a) (hpb : 0 < b) (hi : i < k) (hj : j < k)
    (he : a - i = b - j) : a = b ∧ i = j := by
  have hka := Nat.le_of_dvd hpa ha
  have hkb := Nat.le_of_dvd hpb hb
  rcases lt_trichotomy a b with h | h | h
  · have := gap_between_multiples ha hb h
    omega
  · omega
  · have := gap_between_multiples hb ha h
    omega

private theorem divisible_count (D : Finset (ℕ × ℕ))
    (hp : ∀ x ∈ D, 0 < x.1 ∧ 0 < x.2)
    (hd : ∀ x ∈ D, ∀ y : ℕ × ℕ, 0 < y.1 → 0 < y.2 → y.1 ≤ x.1 → y.2 ≤ x.2 → y ∈ D)
    (k : ℕ) : (divisiblePairs D k).card * k^2 ≤ D.card := by
  let f : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ × ℕ :=
    fun p => (p.1.1 - p.2.1, p.1.2 - p.2.2)
  let B := divisiblePairs D k ×ˢ (range k ×ˢ range k)
  have hb : B.card ≤ D.card := by
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨⟨a,b⟩,i,j⟩ h
      change ((a,b),(i,j)) ∈ B at h
      simp only [B, mem_product, divisiblePairs, mem_filter, mem_range] at h
      obtain ⟨⟨hab, ha, hb⟩, hi, hj⟩ := h
      obtain ⟨hpa, hpb⟩ := hp (a,b) hab
      have hka : k ≤ a := Nat.le_of_dvd hpa ha
      have hkb : k ≤ b := Nat.le_of_dvd hpb hb
      exact hd (a,b) hab (a-i,b-j) (Nat.sub_pos_of_lt (hi.trans_le hka))
        (Nat.sub_pos_of_lt (hj.trans_le hkb)) (Nat.sub_le _ _) (Nat.sub_le _ _)
    · rintro ⟨⟨a,b⟩,i,j⟩ h ⟨⟨c,d⟩,u,v⟩ g he
      change ((a,b),(i,j)) ∈ B at h
      change ((c,d),(u,v)) ∈ B at g
      simp only [B, mem_product, divisiblePairs, mem_filter, mem_range] at h g
      obtain ⟨⟨hab, ha, hb⟩, hi, hj⟩ := h
      obtain ⟨⟨hcd, hc, hd'⟩, hu, hv⟩ := g
      obtain ⟨hpa, hpb⟩ := hp (a,b) hab
      obtain ⟨hpc, hpd⟩ := hp (c,d) hcd
      obtain ⟨hac, hiu⟩ := block_unique ha hc hpa hpc hi hu (congrArg Prod.fst he)
      obtain ⟨hbd, hjv⟩ := block_unique hb hd' hpb hpd hj hv (congrArg Prod.snd he)
      exact Prod.ext (Prod.ext hac hbd) (Prod.ext hiu hjv)
  simpa only [B, card_product, card_range, pow_two] using hb

private def oddTail (D : Finset (ℕ × ℕ)) (k : ℕ) :=
  (range k).biUnion fun i => divisiblePairs D (2*i+5)

-- 1/(2k+5)^2 ≤ 1/(4(k+2)(k+3)), with all denominators cleared.
private theorem odd_bound (D : Finset (ℕ × ℕ))
    (h : ∀ k, (divisiblePairs D k).card * k^2 ≤ D.card) (k : ℕ) :
    8 * (oddTail D k).card * (k+2) ≤ k * D.card := by
  induction k with
  | zero => simp [oddTail]
  | succ k ih =>
    have hsub : (oddTail D (k+1)).card ≤
        (divisiblePairs D (2*k+5)).card + (oddTail D k).card := by
      unfold oddTail
      rw [range_add_one, biUnion_insert]
      exact card_union_le _ _
    have hstep := Nat.mul_le_mul_right (k+3) ih
    have hdelta := h (2*k+5)
    have htotal := Nat.mul_le_mul_right (8*(k+2)*(k+3)) hsub
    apply le_of_mul_le_mul_right _ (by omega : 0 < k+2)
    linarith only [hstep, hdelta, htotal, Nat.zero_le (divisiblePairs D (2*k+5)).card]

theorem primitive_count (D : Finset (ℕ × ℕ))
    (hp : ∀ x ∈ D, 0 < x.1 ∧ 0 < x.2)
    (hd : ∀ x ∈ D, ∀ y : ℕ × ℕ, 0 < y.1 → 0 < y.2 → y.1 ≤ x.1 → y.2 ≤ x.2 → y ∈ D) :
    37*D.card ≤ 72*(D.filter (fun x => Nat.Coprime x.1 x.2)).card := by
  let k := D.sup Prod.fst
  have hsub : D.filter (fun x => ¬Nat.Coprime x.1 x.2) ⊆
      divisiblePairs D 2 ∪ (divisiblePairs D 3 ∪ oddTail D k) := by
    intro x hx
    obtain ⟨hD, hn⟩ := mem_filter.mp hx
    let g := Nat.gcd x.1 x.2
    have hxg : g ∣ x.1 := Nat.gcd_dvd_left _ _
    have hyg : g ∣ x.2 := Nat.gcd_dvd_right _ _
    have h1 : g ≠ 1 := hn
    have h0 : 0 < g := Nat.gcd_pos_of_pos_left _ (hp x hD).1
    have hgk : g ≤ k := (Nat.le_of_dvd (hp x hD).1 hxg).trans (le_sup hD)
    rw [mem_union, mem_union]
    by_cases he : 2 ∣ g
    · exact Or.inl (mem_filter.mpr ⟨hD, dvd_trans he hxg, dvd_trans he hyg⟩)
    right
    by_cases h3 : g = 3
    · exact Or.inl (mem_filter.mpr ⟨hD, h3 ▸ hxg, h3 ▸ hyg⟩)
    right
    have hi : 2*((g-5)/2)+5 = g := by omega
    refine mem_biUnion.mpr ⟨(g-5)/2, mem_range.mpr (by omega), ?_⟩
    rw [hi]
    exact mem_filter.mpr ⟨hD, hxg, hyg⟩
  have hdiv := divisible_count D hp hd
  have hodd : 8 * (oddTail D k).card ≤ D.card := by
    apply le_of_mul_le_mul_right _ (by omega : 0 < k+2)
    exact (odd_bound D hdiv k).trans (by nlinarith)
  have hbad := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have hpart := card_filter_add_card_filter_not (s := D)
    (fun x => Nat.Coprime x.1 x.2)
  linarith only [hbad, hodd, hpart, hdiv 2, hdiv 3]

end AP272

/- Supply -/
namespace AP272
open Finset
abbrev Windows := Finset (ℕ × ℕ)

def sameSide (L : ℕ) :=
  (Icc 1 L ×ˢ Icc 1 L).filter (fun p => Nat.Coprime p.1 p.2 ∧ p.1 ≠ p.2)

def crossing (W : Windows) :=
  (down W).filter (fun p => Nat.Coprime p.1 p.2)

def supply (W : Windows) : Finset Offset :=
  (({(false,false)} : Finset (Bool × Bool)) ×ˢ sameSide (W.sup Prod.fst)) ∪
  (({(true,true)} : Finset (Bool × Bool)) ×ˢ sameSide (W.sup Prod.snd)) ∪
  (({(false,true)} : Finset (Bool × Bool)) ×ˢ crossing W) ∪
  (({(true,false)} : Finset (Bool × Bool)) ×ˢ (crossing W).image Prod.swap)

def Realized (c d : ℕ) (A : Family) (W : Windows) : Prop :=
  ∀ p ∈ W, p.1*d < c ∧ win c d p.1 p.2 ∈ A

end AP272

/- Assembly -/
namespace AP272
open Finset

lemma shadow_capacity (c : ℕ) (A : Family) :
    ((shadow c A).biUnion (fun p => ({p} : Finset (Finset ℕ)) ×ˢ p)).card ≤
      2 * (shadow c A).card := by
  refine card_biUnion_le.trans ?_
  have he (p) (hp : p ∈ shadow c A) : (({p} : Finset (Finset ℕ)) ×ˢ p).card = 2 := by
    obtain ⟨S,_,hp⟩ := mem_biUnion.mp hp
    simpa using (mem_powersetCard.mp hp).2
  rw [sum_congr rfl he, sum_const, smul_eq_mul, mul_comm]

theorem total_supply {n c : ℕ} {A : Family} (W : ℕ → Windows)
    (hmem : ∀ d ∈ Icc 1 n, ∀ x ∈ supply (W d),
      CodeOK c d x ∧ (pack (ends c d x)).1 ∈ shadow c A) :
    (∑ d ∈ Icc 1 n, (supply (W d)).card) ≤ 2 * (shadow c A).card := by
  let U := (Icc 1 n).sigma (fun d => supply (W d))
  let f (p : Σ _ : ℕ, Offset) := pack (ends c p.1 p.2)
  have hi : Set.InjOn f U := by
    rintro ⟨d,x⟩ hx ⟨e,y⟩ hy he
    obtain ⟨hd,hx⟩ := mem_sigma.mp hx
    obtain ⟨he',hy⟩ := mem_sigma.mp hy
    have hs : ends c d x = ends c e y := pack_inj he
    obtain ⟨hde,hxy⟩ := ends_inj (hmem d hd x hx).1 (hmem e he' y hy).1 hs
    rw [hde,hxy]
  have sub : U.image f ⊆ (shadow c A).biUnion (fun p => ({p} : Finset (Finset ℕ)) ×ˢ p) := by
    intro q hq
    obtain ⟨⟨d,x⟩,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨hd,hx⟩ := mem_sigma.mp hp
    refine mem_biUnion.mpr ⟨_,(hmem d hd x hx).2,?_⟩
    simp [f,pack]
  have hs := (card_le_card sub).trans (shadow_capacity c A)
  rw [card_image_of_injOn hi,show U = _ from rfl,card_sigma] at hs
  exact hs

theorem windows_for {n c : ℕ} {A : Family} (hn : 0 < n)
    (hA : ∀ S ∈ A, S ⊆ Icc 1 n ∧ AP S ∧ c ∈ S) :
    ∃ W : ℕ → Windows, (∀ d ∈ Icc 1 n, Realized c d A (W d)) ∧
      A.card ≤ ∑ d ∈ Icc 1 n, (W d).card := by
  classical
  choose! step hd l r h₁ h₂ he using fun S (hS : S ∈ A) =>
    window hn (hA S hS).1 (hA S hS).2.1 (hA S hS).2.2
  let W (d : ℕ) := (A.filter (fun S => step S = d)).image (fun S => (l S,r S))
  refine ⟨W,?_,?_⟩
  · intro d _ p hp
    obtain ⟨S,hfiltered,rfl⟩ := mem_image.mp hp
    obtain ⟨hS,hsd⟩ := mem_filter.mp hfiltered
    subst d
    exact ⟨h₁ S hS, (he S hS) ▸ hS⟩
  · let U := (Icc 1 n).sigma W
    let g (p : Σ _ : ℕ, ℕ × ℕ) := win c p.1 p.2.1 p.2.2
    have sub : A ⊆ U.image g := by
      intro S hS
      refine mem_image.mpr ⟨⟨step S,(l S,r S)⟩,mem_sigma.mpr ⟨hd S hS,?_⟩,(he S hS).symm⟩
      exact mem_image.mpr ⟨S,mem_filter.mpr ⟨hS,rfl⟩,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans_eq (card_sigma _ _))

end AP272

/- MiddlePairs -/
namespace AP272
open Finset

def acrossMid (W : Windows) :=
  W.filter (fun p => 0 < p.1 ∧ Nat.Coprime p.1 p.2)

def rightMid (X e : ℕ) :=
  (Ioc X e ×ˢ Ioc X e).filter (fun p => p.1 < p.2 ∧ Nat.Coprime p.1 p.2)

def midPairs (X e : ℕ) (W : Windows) : Finset Offset :=
  (({(false,true)} : Finset (Bool × Bool)) ×ˢ acrossMid W) ∪
    (({(true,true)} : Finset (Bool × Bool)) ×ˢ rightMid X e)

theorem mid_pairs_card (X e : ℕ) (W : Windows) :
    (midPairs X e W).card = (acrossMid W).card + (rightMid X e).card := by
  unfold midPairs
  rw [card_union_of_disjoint]
  · simp
  apply disjoint_left.mpr
  intro p hp hq
  have h := (mem_singleton.mp (mem_product.mp hp).1).symm.trans
    (mem_singleton.mp (mem_product.mp hq).1)
  simp at h

theorem right_mid_card (X e : ℕ) :
    ((Ioc X e ×ˢ Ioc X e).filter (fun p => Nat.Coprime p.1 p.2)).card ≤
      2*(rightMid X e).card + (e-X) := by
  let R := rightMid X e
  let D := (Ioc X e).image (fun i => (i,i))
  have sub : ((Ioc X e ×ˢ Ioc X e).filter (fun p => Nat.Coprime p.1 p.2)) ⊆
      R ∪ R.image Prod.swap ∪ D := by
    rintro ⟨i,j⟩ hp
    obtain ⟨h,hd⟩ := mem_filter.mp hp
    obtain ⟨hi,hj⟩ := mem_product.mp h
    rcases lt_trichotomy i j with h|h|h
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl
        (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,h,hd⟩))))
    · subst j
      exact mem_union.mpr (.inr (mem_image.mpr ⟨i,hi,rfl⟩))
    exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image.mpr
      ⟨(j,i),mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,h,hd.symm⟩,rfl⟩))))
  have hu := (card_le_card sub).trans (card_union_le _ _)
  have hv := (card_union_le R (R.image Prod.swap)).trans (Nat.add_le_add_left card_image_le _)
  have hd : D.card ≤ e-X := card_image_le.trans_eq (Nat.card_Ioc _ _)
  rw [two_mul]
  exact hu.trans (Nat.add_le_add hv hd)

end AP272

/- MidOccupy -/
namespace AP272
open Finset

theorem mid_occupy {c d X e : ℕ} {W : Windows} {A : Family}
    (hd : 0 < d) (hr : Realized c d A W)
    (hw : ∀ p ∈ W, X < p.2 ∧ p.2 ≤ e)
    (he : X < e → ∃ p ∈ W, p.2 = e)
    (z : Offset) (hz : z ∈ midPairs X e W) :
    CodeOK c d z ∧ (ends c d z).1 < (ends c d z).2 ∧
    c+X*d < (ends c d z).2 ∧ (ends c d z).2 ≤ c+e*d ∧
    ∃ S ∈ A, (ends c d z).1 ∈ S ∧ (ends c d z).2 ∈ S := by
  obtain ⟨⟨r,s⟩,i,j⟩ := z
  rcases mem_union.mp hz with h|h
  · obtain ⟨ht,hp⟩ := mem_product.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_singleton.mp ht)
    obtain ⟨hW,hi,hcop⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := hw _ hW
    obtain ⟨hl,hm⟩ := hr _ hW
    change X < j at hlo
    change j ≤ e at hhi
    change i*d < c at hl
    change 0 < i at hi
    have hj : 0 < j := by omega
    have h₁ := Nat.mul_lt_mul_of_pos_right hlo hd
    have h₂ := Nat.mul_le_mul_right d hhi
    have h₃ := Nat.mul_pos hj hd
    have hc : CodeOK c d ((false,true),i,j) :=
      ⟨hd,⟨hi,fun _ => hl.le⟩,⟨hj,by simp⟩,hcop,by simp⟩
    refine ⟨hc,?_,?_,?_,win c d i j,hm,?_,?_⟩
    · simp [ends,place]; omega
    · simpa [ends,place] using h₁
    · simpa [ends,place] using h₂
    · apply mem_union.mpr
      exact .inl (mem_image.mpr ⟨i,mem_Icc.mpr ⟨Nat.zero_le _,le_rfl⟩,rfl⟩)
    apply mem_union.mpr
    exact .inr (mem_image.mpr ⟨j,mem_Icc.mpr ⟨Nat.zero_le _,le_rfl⟩,rfl⟩)
  obtain ⟨ht,hp⟩ := mem_product.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_singleton.mp ht)
  obtain ⟨hI,hij,hcop⟩ := mem_filter.mp hp
  obtain ⟨hi,hj⟩ := mem_product.mp hI
  obtain ⟨hi₁,hi₂⟩ := mem_Ioc.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_Ioc.mp hj
  change X < i at hi₁
  change X < j at hj₁
  change i ≤ e at hi₂
  change j ≤ e at hj₂
  change i < j at hij
  obtain ⟨⟨l,r⟩,hW,heq⟩ := he (hj₁.trans_le hj₂)
  change r = e at heq
  subst r
  have hc : CodeOK c d ((true,true),i,j) :=
    ⟨hd,⟨by change 0 < i; omega,by simp⟩,⟨by change 0 < j; omega,by simp⟩,hcop,fun _ => hij.ne⟩
  refine ⟨hc,?_,?_,?_,win c d l e,(hr _ hW).2,?_,?_⟩
  · simpa [ends,place] using Nat.mul_lt_mul_of_pos_right hij hd
  · simpa [ends,place] using Nat.mul_lt_mul_of_pos_right hj₁ hd
  · simpa [ends,place] using Nat.mul_le_mul_right d hj₂
  · apply mem_union.mpr
    exact .inr (mem_image.mpr ⟨i,mem_Icc.mpr ⟨Nat.zero_le _,hi₂⟩,rfl⟩)
  apply mem_union.mpr
  exact .inr (mem_image.mpr ⟨j,mem_Icc.mpr ⟨Nat.zero_le _,hj₂⟩,rfl⟩)

end AP272

/- MidPool -/
namespace AP272
open Finset

def midPool (a b : ℕ) := (Icc 1 b ×ˢ Icc 1 b).filter
  (fun p => p.1 < p.2 ∧ a < p.2)

lemma mem_midPool {a b x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) (ha : a < y)
    (hb : y ≤ b) : (x,y) ∈ midPool a b :=
  mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hx,hxy.le.trans hb⟩,
    mem_Icc.mpr ⟨hx.trans hxy.le,hb⟩⟩,hxy,ha⟩

theorem mid_pool_card {a b : ℕ} (hab : a ≤ b) :
    (midPool a b).card + a.choose 2 ≤ b.choose 2 := by
  let f (p : ℕ × ℕ) : Finset ℕ := {p.1,p.2}
  have inj : Set.InjOn f (midPool a b) := by
    rintro ⟨x,y⟩ hx ⟨u,v⟩ hu h
    have hxy : x < y := (mem_filter.mp hx).2.1
    have huv : u < v := (mem_filter.mp hu).2.1
    have h₁ : x ∈ f (u,v) := by rw [← h]; simp [f]
    have h₂ : y ∈ f (u,v) := by rw [← h]; simp [f]
    simp only [f,mem_insert,mem_singleton] at h₁ h₂
    exact Prod.ext (by change x = u; omega) (by change y = v; omega)
  have sub : (midPool a b).image f ∪ (Icc 1 a).powersetCard 2 ⊆
      (Icc 1 b).powersetCard 2 := by
    intro S hS
    rcases mem_union.mp hS with h|h
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨hi,hlt,_⟩ := mem_filter.mp hp
      obtain ⟨hx,hy⟩ := mem_product.mp hi
      exact mem_powersetCard.mpr ⟨insert_subset hx (singleton_subset_iff.mpr hy),card_pair hlt.ne⟩
    obtain ⟨hs,he⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨hs.trans (Icc_subset_Icc le_rfl hab),he⟩
  have hd : Disjoint ((midPool a b).image f) ((Icc 1 a).powersetCard 2) := by
    apply disjoint_left.mpr
    intro S hS h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hS
    have hh : p.2 ∈ Icc 1 a := (mem_powersetCard.mp h).1 (by simp [f])
    exact (mem_filter.mp hp).2.2.not_ge (mem_Icc.mp hh).2
  have h := card_le_card sub
  rw [card_union_of_disjoint hd,card_image_of_injOn inj,card_powersetCard,card_powersetCard] at h
  simpa using h

theorem place_past {a c d i : ℕ} {r : Bool} (hd : 0 < d)
    (h : c + (a-c)/d*d < place c d r i) : a < place c d r i := by
  cases r
  · simp only [place,Bool.false_eq_true,↓reduceIte] at h ⊢
    omega
  simp only [place,↓reduceIte] at h ⊢
  have hi : (a-c)/d < i := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left h)
  have := (Nat.div_lt_iff_lt_mul hd).mp hi
  omega

end AP272

/- OddSum -/
namespace AP272
open Finset

private theorem term_mul (A B d : ℕ) :
    A/d*(B/d)*d^2 ≤ A*B := by
  have h := Nat.mul_le_mul (Nat.div_mul_le_self A d) (Nat.div_mul_le_self B d)
  exact le_trans (le_of_eq (by ring : A/d*(B/d)*d^2 = A/d*d*(B/d*d))) h

private theorem odd_rest (A B k : ℕ) :
    8 * (∑ i ∈ range k, A/(2*i+5)*(B/(2*i+5))) * (k+2) ≤ k*(A*B) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    apply le_of_mul_le_mul_right _ (by omega : 0 < k+2)
    have h := Nat.mul_le_mul_right (k+3) ih
    have h' := term_mul A B (2*k+5)
    linarith only [h,h',Nat.zero_le (A/(2*k+5)*(B/(2*k+5)))]

theorem odd_sum (A B k : ℕ) :
    72 * (∑ i ∈ range k, A/(2*i+3)*(B/(2*i+3))) ≤ 17*(A*B) := by
  cases k with
  | zero => simp
  | succ k =>
    have hu : 8 * (∑ i ∈ range k, A/(2*i+5)*(B/(2*i+5))) ≤ A*B := by
      apply le_of_mul_le_mul_right _ (by omega : 0 < k+2)
      exact (odd_rest A B k).trans (by nlinarith)
    rw [sum_range_succ']
    simp only [mul_add,mul_one,mul_zero,zero_add,add_assoc,show (2:ℕ)+3=5 from rfl]
    linarith only [hu,term_mul A B 3]

end AP272

/- OddDivisors -/
namespace AP272
open Finset

def shiftRect (x y A B : ℕ) := Ioc x (x+A) ×ˢ Ioc y (y+B)

def divPairs (x y A B k : ℕ) :=
  (shiftRect x y A B).filter (fun p => k ∣ p.1 ∧ k ∣ p.2)

def oddPairs (x y A B k : ℕ) :=
  divPairs x y A B k \ divPairs x y A B (2*k)

private lemma shift_multiples (x A k : ℕ) (hk : 0 < k) :
    ((Ioc x (x+A)).filter (fun t => k ∣ t)).card = (x+A)/k - x/k := by
  have h : (Ioc x (x+A)).filter (fun t => k ∣ t) =
      (Ioc (x/k) ((x+A)/k)).image (fun i => i*k) := by
    ext t
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨ht, hd⟩
      obtain ⟨hl, hr⟩ := mem_Ioc.mp ht
      have he := Nat.div_mul_cancel hd
      refine ⟨t/k, mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hk).mpr ?_,
        Nat.div_le_div_right hr⟩, he⟩
      rwa [he]
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨hl, hr⟩ := mem_Ioc.mp hi
      exact ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hk).mp hl,
        (Nat.le_div_iff_mul_le hk).mp hr⟩, dvd_mul_left k i⟩
  have hi : Function.Injective (fun i : ℕ => i*k) := by
    intro i j he
    exact Nat.eq_of_mul_eq_mul_right hk he
  rw [h, card_image_of_injective _ hi, Nat.card_Ioc]

private lemma shift_count (x A k : ℕ) (hk : 0 < k) :
    A/k ≤ (x+A)/k - x/k ∧ (x+A)/k - x/k ≤ A/k + 1 := by
  have h₁ : x/k + A/k ≤ (x+A)/k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self x k) (Nat.div_mul_le_self A k)
  have h₂ : (x+A)/k < x/k + A/k + 2 := by
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    have hx := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (x/k))
    have ha := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (A/k))
    linarith only [hx,ha]
  constructor
  · exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact h₁)
  · apply Nat.sub_le_iff_le_add.mpr
    omega

private lemma div_pairs_card (x y A B k : ℕ) (hk : 0 < k) :
    (divPairs x y A B k).card = ((x+A)/k - x/k) * ((y+B)/k - y/k) := by
  have he : divPairs x y A B k =
      (Ioc x (x+A)).filter (fun t => k ∣ t) ×ˢ (Ioc y (y+B)).filter (fun t => k ∣ t) := by
    ext p
    simp only [divPairs, shiftRect, mem_filter, mem_product]
    tauto
  rw [he, card_product, shift_multiples _ _ _ hk, shift_multiples _ _ _ hk]

theorem div_pairs_upper (x y A B k : ℕ) (hk : 0 < k) :
    (divPairs x y A B k).card ≤ (A/k+1)*(B/k+1) := by
  rw [div_pairs_card _ _ _ _ _ hk]
  exact Nat.mul_le_mul (shift_count x A k hk).2 (shift_count y B k hk).2

theorem odd_pairs_bound (x y A B k : ℕ) (hk : 0 < k) :
    4 * (oddPairs x y A B k).card ≤ 3*(A/k)*(B/k) + 16*(A/k+B/k+1) := by
  have hs : divPairs x y A B (2*k) ⊆ divPairs x y A B k := by
    intro p hp
    obtain ⟨hp, ha, hb⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp, dvd_trans (dvd_mul_left k 2) ha, dvd_trans (dvd_mul_left k 2) hb⟩
  have he : (oddPairs x y A B k).card + (divPairs x y A B (2*k)).card =
      (divPairs x y A B k).card := by
    rw [oddPairs, card_sdiff_of_subset hs, Nat.sub_add_cancel (card_le_card hs)]
  have hk' : 0 < 2*k := by omega
  have hl : (A/k/2)*(B/k/2) ≤ (divPairs x y A B (2*k)).card := by
    rw [div_pairs_card _ _ _ _ _ hk', Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
      Nat.mul_comm k 2]
    exact Nat.mul_le_mul (shift_count x A _ hk').1 (shift_count y B _ hk').1
  have hab := Nat.mul_le_mul (show A/k ≤ 2*(A/k/2)+1 by omega)
    (show B/k ≤ 2*(B/k/2)+1 by omega)
  linarith only [he, hl, hab, div_pairs_upper x y A B k hk, Nat.zero_le (A/k),
    Nat.zero_le (B/k), show 2*(A/k/2) ≤ A/k by omega, show 2*(B/k/2) ≤ B/k by omega]

theorem even_pairs_bound (x y A B : ℕ) :
    4 * (divPairs x y A B 2).card ≤ A*B + 4*(A+B+1) := by
  have hab := Nat.mul_le_mul (show 2*(A/2+1) ≤ A+2 by omega)
    (show 2*(B/2+1) ≤ B+2 by omega)
  linarith only [hab, div_pairs_upper x y A B 2 (by decide), Nat.zero_le A, Nat.zero_le B]

end AP272

/- RectDensity -/
namespace AP272
open Finset

private theorem odd_linear {A n : ℕ} (ha : A ≤ n) :
    (∑ i ∈ range n, A/(2*i+3)) ≤ 2*n*n.sqrt := by
  have h (i : ℕ) : A/(2*i+3) ≤ (if i < n.sqrt then n else 0) + n.sqrt := by
    split
    · exact ((Nat.div_le_self _ _).trans ha).trans (Nat.le_add_right _ _)
    · rename_i hi
      rw [zero_add]
      by_contra! h
      have hsq : (n.sqrt+1)*(n.sqrt+1) ≤ n :=
        (Nat.mul_le_mul h (show n.sqrt+1 ≤ 2*i+3 by omega)).trans
          ((Nat.div_mul_le_self A _).trans ha)
      have := Nat.le_sqrt.mpr hsq
      omega
  have hb : (∑ i ∈ range n, A/(2*i+3)) ≤
      ∑ i ∈ range n, ((if i < n.sqrt then n else 0)+n.sqrt) := sum_le_sum (fun i _ => h i)
  have hsub : (range n).filter (fun i => i < n.sqrt) ⊆ range n.sqrt :=
    fun _ hi => mem_range.mpr (mem_filter.mp hi).2
  have hcard := card_le_card hsub
  rw [card_range] at hcard
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_range] at hb
  linarith only [hb,Nat.mul_le_mul_right n hcard]

private theorem bad_rect {x y A B n : ℕ} (h : x+A ≤ n) :
    (shiftRect x y A B).filter (fun p => ¬Nat.Coprime p.1 p.2) ⊆
      divPairs x y A B 2 ∪ (range n).biUnion (fun i => oddPairs x y A B (2*i+3)) := by
  intro p hp
  obtain ⟨hR,hbad⟩ := mem_filter.mp hp
  let g := Nat.gcd p.1 p.2
  have hx := mem_Ioc.mp (mem_product.mp hR).1
  have hp₁ : 0 < p.1 := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hp₁
  have hne : g ≠ 1 := hbad
  have h₁ : g ∣ p.1 := Nat.gcd_dvd_left _ _
  have h₂ : g ∣ p.2 := Nat.gcd_dvd_right _ _
  by_cases he : 2 ∣ g
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hR,dvd_trans he h₁,dvd_trans he h₂⟩))
  have hn : g ≤ n := (Nat.le_of_dvd hp₁ h₁).trans (by omega)
  have eq : 2*((g-3)/2)+3 = g := by omega
  apply mem_union.mpr
  right
  refine mem_biUnion.mpr ⟨(g-3)/2,mem_range.mpr (by omega),?_⟩
  rw [eq]
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hR,h₁,h₂⟩,?_⟩
  intro hdiv
  obtain ⟨_,ha,hb⟩ := mem_filter.mp hdiv
  have hd : 2*g ∣ g := Nat.dvd_gcd ha hb
  exact he (dvd_trans (dvd_mul_right _ _) hd)

theorem rect_density {x y A B n : ℕ} (h : x+A ≤ n) (hB : B ≤ n) :
    55*(A*B) ≤ 96*((shiftRect x y A B).filter (fun p => Nat.Coprime p.1 p.2)).card +
      2000*(n+1)*(n.sqrt+1) := by
  have hA : A ≤ n := by omega
  let odd (i : ℕ) := oddPairs x y A B (2*i+3)
  have hs : (∑ i ∈ range n, 4*(odd i).card) ≤
      ∑ i ∈ range n, (3*(A/(2*i+3))*(B/(2*i+3)) + 16*(A/(2*i+3)+B/(2*i+3)+1)) :=
    sum_le_sum (fun i _ => odd_pairs_bound x y A B (2*i+3) (by omega))
  simp only [mul_assoc, sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_range,mul_one] at hs
  have he := even_pairs_bound x y A B
  have hb := (card_le_card (bad_rect (y := y) (B := B) h)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have ht := card_filter_add_card_filter_not (s := shiftRect x y A B)
    (fun p => Nat.Coprime p.1 p.2)
  have hsize : (shiftRect x y A B).card = A*B := by simp [shiftRect]
  rw [hsize] at ht
  unfold odd at hs
  linarith only [hA,hB,ht,hb,he,hs,odd_linear hA,odd_linear hB,odd_sum A B n,
    Nat.zero_le n,Nat.zero_le n.sqrt,Nat.zero_le (n*n.sqrt)]

end AP272

/- MiddleCost -/
namespace AP272
open Finset

theorem middle_point {C Z P E : ℕ} (h : 14*P + 4*Z^2 ≤ 6*C*Z + E) :
    56*P ≤ 9*C^2 + 4*E := by
  zify at h ⊢
  linarith only [h, sq_nonneg (3*(C : ℤ) - 4*Z)]

theorem middle_point_div {C Z P E : ℕ} (h : 14*P + 4*Z^2 ≤ 6*C*Z + E) :
    14*P ≤ 9*C^2/4 + E := by
  have := middle_point h
  omega

-- The potential from StepSum.lean works for every upper limit n.
private theorem middle_drop (a d : ℕ) :
    (a/(d+1))^2 + 2*a^2/(2*(d+1)+1) ≤ 2*a^2/(2*d+1) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*d+1)).mpr
  apply le_of_mul_le_mul_right _ (by omega : 0 < 2*(d+1)+1)
  have hsq := Nat.pow_le_pow_left (Nat.div_mul_le_self a (d+1)) 2
  have hrest := Nat.mul_le_mul_right (2*d+1)
    (Nat.div_mul_le_self (2*a^2) (2*(d+1)+1))
  linarith only [hsq, hrest, Nat.zero_le ((a/(d+1))^2)]

theorem middle_square_sum (a n : ℕ) :
    3 * (∑ d ∈ Icc 1 n, (a/d)^2) ≤ 5*a^2 := by
  cases n with
  | zero => simp
  | succ k =>
    suffices 3 * (∑ d ∈ Icc 1 (k+1), (a/d)^2) +
        3 * (2*a^2/(2*(k+1)+1)) ≤ 5*a^2 from (Nat.le_add_right _ _).trans this
    induction k with
    | zero =>
      rw [Icc_self, sum_singleton, Nat.div_one]
      omega
    | succ k ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ k.succ + 1)]
      have hd := middle_drop a (k+1)
      omega

theorem middle_cost {a n : ℕ} (f err : ℕ → ℕ)
    (h : ∀ d ∈ Icc 1 n, 56*f d ≤ 9*(a/d)^2 + 4*err d) :
    56*(∑ d ∈ Icc 1 n, f d) ≤ 15*a^2 + 4*(∑ d ∈ Icc 1 n, err d) := by
  have hh := sum_le_sum h
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at hh
  have := middle_square_sum a n
  omega

end AP272

/- MidCount -/
namespace AP272
open Finset

private theorem across_count {C X e : ℕ} {W : Windows}
    (hw : ∀ p ∈ W, p.1 ≤ C ∧ X < p.2 ∧ p.2 ≤ e) :
    W.card + ((shiftRect 0 X C (e-X)).filter
      (fun p => Nat.Coprime p.1 p.2)).card ≤
      (acrossMid W).card + C*(e-X) + (e-X) := by
  let R := shiftRect 0 X C (e-X)
  let G := R.filter (fun p => Nat.Coprime p.1 p.2)
  let D := ({0} : Finset ℕ) ×ˢ Ioc X e
  have sub : W ⊆ (acrossMid W ∪ (R \ G)) ∪ D := by
    intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := hw p hp
    by_cases h : p.1 = 0
    · exact mem_union.mpr (.inr (mem_product.mpr ⟨mem_singleton.mpr h,mem_Ioc.mpr ⟨h₂,h₃⟩⟩))
    have hpos : 0 < p.1 := by omega
    apply mem_union.mpr
    left
    by_cases hc : Nat.Coprime p.1 p.2
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hp,hpos,hc⟩))
    have hR : p ∈ R := mem_product.mpr
      ⟨mem_Ioc.mpr ⟨hpos,by omega⟩,mem_Ioc.mpr ⟨h₂,by omega⟩⟩
    exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hR,fun hg => hc (mem_filter.mp hg).2⟩))
  have h := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le _ _) _)
  have hg : G ⊆ R := filter_subset _ _
  have hgr := card_le_card hg
  have hr : R.card = C*(e-X) := by simp [R,shiftRect]
  have hd : D.card = e-X := by simp [D]
  rw [card_sdiff_of_subset hg] at h
  change W.card + G.card ≤ _
  omega

theorem mid_count {N C X e : ℕ} {W : Windows}
    (hc : C ≤ N) (hx : X ≤ e) (he : e ≤ N)
    (hw : ∀ p ∈ W, p.1 ≤ C ∧ X < p.2 ∧ p.2 ≤ e) :
    56*W.card ≤ 56*(midPairs X e W).card + 9*C^2 + 4000*((N+1)*(N.sqrt+1)) := by
  have h₁ := across_count hw
  have h₂ := rect_density (x := 0) (y := X) (A := C) (B := e-X)
    (by omega : 0+C ≤ N) (by omega)
  have h₃ := rect_density (x := X) (y := X) (A := e-X) (B := e-X)
    (by omega : X+(e-X) ≤ N) (by omega)
  have hrect : shiftRect X X (e-X) (e-X) = Ioc X e ×ˢ Ioc X e := by
    unfold shiftRect
    rw [Nat.add_sub_of_le hx]
  rw [hrect] at h₃
  have h₄ := right_mid_card X e
  have hz : e-X ≤ (N+1)*(N.sqrt+1) :=
    (show e-X ≤ N+1 by omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hcost : 14*W.card+4*(e-X)^2 ≤ 6*C*(e-X) +
      (14*(midPairs X e W).card+1000*((N+1)*(N.sqrt+1))) := by
    rw [mid_pairs_card]
    linarith only [h₁,h₂,h₃,h₄,hz,Nat.zero_le (C*(e-X)),Nat.zero_le ((e-X)^2),
      Nat.zero_le ((N+1)*(N.sqrt+1))]
  have h := middle_point hcost
  exact h.trans_eq (by ring)

end AP272

/- DisjointSteps -/
namespace AP272
open Finset

theorem disjoint_steps {n c : ℕ} {U W : Finset (ℕ × ℕ)}
    (D : ℕ → Finset Offset) (hW : W ⊆ U)
    (hc : ∀ d ∈ Icc 1 n, ∀ x ∈ D d, CodeOK c d x ∧
      ends c d x ∈ U ∧ ends c d x ∉ W) :
    W.card + ∑ d ∈ Icc 1 n, (D d).card ≤ U.card := by
  let I := (Icc 1 n).sigma D
  let f (p : Σ _ : ℕ, Offset) := ends c p.1 p.2
  have hi : Set.InjOn f I := by
    rintro ⟨d,x⟩ hx ⟨e,y⟩ hy he
    obtain ⟨hd,hx⟩ := mem_sigma.mp hx
    obtain ⟨he',hy⟩ := mem_sigma.mp hy
    obtain ⟨hde,hxy⟩ := ends_inj (hc d hd x hx).1 (hc e he' y hy).1 he
    rw [hde,hxy]
  have sub : I.image f ⊆ U \ W := by
    intro p hp
    obtain ⟨⟨d,x⟩,h,rfl⟩ := mem_image.mp hp
    obtain ⟨hd,hx⟩ := mem_sigma.mp h
    exact mem_sdiff.mpr (hc d hd x hx).2
  have h := card_le_card sub
  rw [card_image_of_injOn hi,card_sdiff_of_subset hW] at h
  have hcard : I.card = ∑ d ∈ Icc 1 n, (D d).card := card_sigma _ _
  have := card_le_card hW
  omega

end AP272

/- ScaleError -/
namespace AP272
open Finset

def scaleError (m : ℕ) := (m+1)*(m.sqrt+1)

private lemma scale_split (m K : ℕ) (hk : 1 ≤ K) :
    K * scaleError m ≤ 4*m^2 + 4*K^4 := by
  unfold scaleError
  by_cases h : K ≤ m.sqrt
  · have hm := Nat.sqrt_le m
    have hm' : 1 ≤ m := (Nat.mul_pos (hk.trans h) (hk.trans h)).trans_le hm
    have b₁ : m+1 ≤ 2*m := by omega
    have b₂ : m.sqrt+1 ≤ 2*m.sqrt := by omega
    have hh := Nat.mul_le_mul h (Nat.mul_le_mul b₁ b₂)
    linarith only [hh,Nat.mul_le_mul_left m hm,Nat.zero_le (K^4)]
  have hm : m < K*K := lt_of_not_ge fun h' => h (Nat.le_sqrt.mpr h')
  have hh := Nat.mul_le_mul_left K (Nat.mul_le_mul
    (show m+1 ≤ K*K by omega) (show m.sqrt+1 ≤ K by omega))
  linarith only [hh,Nat.zero_le (K^4),Nat.zero_le (m^2)]

theorem scale_sum {n K : ℕ} (hk : 1 ≤ K) (hn : K^4 ≤ n) :
    K*(∑ d ∈ Icc 1 n, scaleError (n/d)) ≤ 11*n^2 := by
  have h := sum_le_sum (s := Icc 1 n) (fun d _ => scale_split (n/d) K hk)
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,Nat.card_Icc] at h
  rw [Nat.add_sub_cancel] at h
  linarith only [h,middle_square_sum n n,Nat.mul_le_mul_left n hn,Nat.zero_le (n^2)]

theorem scale_small (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, k*((∑ d ∈ Icc 1 n, scaleError (n/d)) + scaleError n) ≤ n^2 := by
  let K := 22*k+1
  refine ⟨K^4,?_⟩
  intro n hn
  have hk : 1 ≤ K := by unfold K; omega
  have hh := scale_sum hk hn
  have he := scale_split n K hk
  have hn' : K^4 ≤ n^2 := hn.trans (Nat.le_self_pow (by decide) n)
  have hle : 22*k ≤ K := by unfold K; omega
  have h := Nat.mul_le_mul_right
    ((∑ d ∈ Icc 1 n, scaleError (n/d)) + scaleError n) hle
  linarith only [h,hh,he,hn',Nat.zero_le (n^2)]

end AP272

/- MidRegion -/
namespace AP272
open Finset
open scoped Classical

private lemma window_right {c d a b l r : ℕ}
    (hca : c ≤ a) (h : ∃ x ∈ win c d l r, a < x)
    (hbound : ∀ x ∈ win c d l r, x ≤ b) :
    a < c+r*d ∧ c+r*d ≤ b := by
  have hr : c+r*d ∈ win c d l r :=
    mem_union.mpr (.inr (mem_image.mpr ⟨r,mem_Icc.mpr ⟨Nat.zero_le _,le_rfl⟩,rfl⟩))
  refine ⟨?_,hbound _ hr⟩
  obtain ⟨x,hx,hax⟩ := h
  rcases mem_union.mp hx with h|h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    omega
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact hax.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right d (mem_Icc.mp hj).2) _)

theorem mid_region {c a b n : ℕ} {A : Family} {P : Finset (ℕ × ℕ)}
    (hn : 0 < n) (hca : c ≤ a) (hab : a ≤ b) (hbn : b ≤ n)
    (ha : ∀ S ∈ A, S ⊆ Icc 1 n ∧ AP S ∧ c ∈ S)
    (hm : ∀ S ∈ A, (∃ x ∈ S, a < x) ∧ ∀ x ∈ S, x ≤ b)
    (hp : P ⊆ midPool a b)
    (hpriv : ∀ p ∈ P, ∀ S ∈ A, p.1 ∈ S → p.2 ∉ S) :
    56*(A.card + P.card + a.choose 2) ≤
      56*b.choose 2 + 15*a^2 + 4000*(∑ d ∈ Icc 1 n, scaleError (n/d)) := by
  obtain ⟨W,hw,hcard⟩ := windows_for hn ha
  let X (d : ℕ) := (a-c)/d
  let e (d : ℕ) := max (X d) ((W d).sup Prod.snd)
  let D (d : ℕ) := midPairs (X d) (e d) (W d)
  have bounds (d) (hd : d ∈ Icc 1 n) (p) (h : p ∈ W d) :
      p.1 ≤ a/d ∧ X d < p.2 ∧ p.2 ≤ e d ∧ c+p.2*d ≤ b := by
    obtain ⟨hl,hs⟩ := hw d hd p h
    have hpos := (mem_Icc.mp hd).1
    have hr := window_right hca (hm _ hs).1 (hm _ hs).2
    exact ⟨(Nat.le_div_iff_mul_le hpos).mpr (by omega),
      (Nat.div_lt_iff_lt_mul hpos).mpr (by omega),
      (le_sup (f := Prod.snd) h).trans (le_max_right _ _),hr.2⟩
  have att (d : ℕ) (h : X d < e d) : ∃ p ∈ W d, p.2 = e d := by
    have ne : (W d).Nonempty := by
      by_contra hn'
      simp [e,not_nonempty_iff_eq_empty.mp hn'] at h
    obtain ⟨p,hp,he⟩ := exists_mem_eq_sup (W d) ne Prod.snd
    change (W d).sup Prod.snd = p.2 at he
    refine ⟨p,hp,?_⟩
    unfold e at h ⊢
    omega
  have top (d) (hd : d ∈ Icc 1 n) : c+e d*d ≤ b := by
    by_cases h : X d < e d
    · obtain ⟨p,hp,he⟩ := att d h
      rw [← he]
      exact (bounds d hd p hp).2.2.2
    have hle := Nat.mul_le_mul_right d (le_of_not_gt h)
    have hdiv : X d*d ≤ a-c := Nat.div_mul_le_self _ _
    omega
  have hD : P.card + ∑ d ∈ Icc 1 n, (D d).card ≤ (midPool a b).card := by
    apply disjoint_steps (c := c) D hp
    intro d hd z hz
    have hd' := (mem_Icc.mp hd).1
    obtain ⟨hc,hlt,hlo,hhi,S,hS,hx,hy⟩ :=
      mid_occupy (X := X d) (e := e d) hd' (hw d hd)
        (fun p h => ⟨(bounds d hd p h).2.1,(bounds d hd p h).2.2.1⟩) (att d) z hz
    have hstart : 1 ≤ (ends c d z).1 := (mem_Icc.mp ((ha S hS).1 hx)).1
    have habove : a < (ends c d z).2 :=
      place_past (a := a) (c := c) (r := z.1.2) (i := z.2.2) hd' hlo
    exact ⟨hc,mem_midPool hstart hlt habove (hhi.trans (top d hd)),
      fun h => hpriv _ h S hS hx hy⟩
  have step (d) (hd : d ∈ Icc 1 n) :
      56*(W d).card ≤ 56*(D d).card + 9*(a/d)^2 + 4000*scaleError (n/d) := by
    have htop := top d hd
    have hle : e d ≤ n/d := (Nat.le_div_iff_mul_le (mem_Icc.mp hd).1).mpr (by omega)
    exact mid_count (Nat.div_le_div_right (hab.trans hbn)) (le_max_left _ _) hle
      (fun p h => ⟨(bounds d hd p h).1,(bounds d hd p h).2.1,(bounds d hd p h).2.2.1⟩)
  have hs := sum_le_sum step
  simp only [sum_add_distrib,← mul_sum] at hs
  have hsq := middle_square_sum a n
  have hcap := mid_pool_card hab
  omega

end AP272

/- Support -/
namespace AP272
open Finset
open scoped Classical

def shortSupport (K c x : ℕ) : Finset ℕ :=
  let D := range K ×ˢ range K
  D.image (fun p => c + p.2 * (Nat.dist c x / p.1)) ∪
    D.image (fun p => c - p.2 * (Nat.dist c x / p.1))

theorem shortSupport_card (K c x : ℕ) : (shortSupport K c x).card ≤ 2*K^2 := by
  unfold shortSupport
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [card_product, card_range]
  exact le_of_eq (by ring)

theorem mem_shortSupport {K c x z : ℕ} {S : Finset ℕ} (hc : c ∈ S) (hx : x ∈ S)
    (hne : c ≠ x) (hk : S.card ≤ K) (hz : z ∈ S) (h : z ∉ incompatiblePartners S c x) :
    z ∈ shortSupport K c x := by
  have hap : ∃ A ⊆ S, AP A ∧ c ∈ A ∧ x ∈ A ∧ z ∈ A := by
    obtain ⟨h₁, h₂⟩ := trace_ends hc hx hne
    by_contra hn
    exact h (mem_filter.mpr ⟨hz, fun he => hn (mem_trace.mp (he.symm ▸ h₁)).1,
      fun he => hn (mem_trace.mp (he.symm ▸ h₂)).1, hn⟩)
  obtain ⟨A, hA, ha, hca, hxa, hza⟩ := hap
  have hsize := (card_le_card hA).trans hk
  obtain ⟨a, d, m, hd, _, rfl⟩ := ha
  have hinj : Function.Injective (fun i : ℕ => a + i*d) := by
    intro i j he
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)
  rw [card_image_of_injective _ hinj, card_range] at hsize
  obtain ⟨i, hi, hic⟩ := mem_image.mp hca
  obtain ⟨j, hj, hjx⟩ := mem_image.mp hxa
  obtain ⟨k, hkm, hkz⟩ := mem_image.mp hza
  simp only [mem_range] at hi hj hkm
  have hp : 0 < Nat.dist i j := by
    have hij : i ≠ j := fun he => hne (by rw [← hic, ← hjx, he])
    unfold Nat.dist
    omega
  have hstep : Nat.dist c x / Nat.dist i j = d := by
    rw [← hic, ← hjx, Nat.dist_add_add_left, Nat.dist_mul_right, Nat.mul_div_cancel_left _ hp]
  have hdist : Nat.dist c z = Nat.dist i k * d := by
    rw [← hic, ← hkz, Nat.dist_add_add_left, Nat.dist_mul_right]
  have hpair : (Nat.dist i j, Nat.dist i k) ∈ range K ×ˢ range K := by
    simp only [mem_product, mem_range, Nat.dist]
    omega
  rw [shortSupport, mem_union]
  rcases le_total c z with hcz | hzc
  · refine Or.inl (mem_image.mpr ⟨_, hpair, ?_⟩)
    change c + Nat.dist i k * (Nat.dist c x / Nat.dist i j) = z
    rw [hstep, ← hdist, Nat.dist_eq_sub_of_le hcz, Nat.add_sub_of_le hcz]
  · refine Or.inr (mem_image.mpr ⟨_, hpair, ?_⟩)
    change c - Nat.dist i k * (Nat.dist c x / Nat.dist i j) = z
    rw [hstep, ← hdist, Nat.dist_eq_sub_of_le_right hzc, Nat.sub_sub_self hzc]

theorem unsupported {n K c : ℕ} {F : Family} (hg : Good n F)
    (hr : ∀ S ∈ F, c ∈ S) (hk : ∀ S ∈ F, S.card ≤ K) :
    (F.filter (fun S => ∃ x ∈ S.erase c, incompatiblePartners S c x = ∅)).card ≤
      n * 2^(2*K^2) := by
  let U (x : ℕ) := (shortSupport K c x).powerset
  have hsub : F.filter (fun S => ∃ x ∈ S.erase c, incompatiblePartners S c x = ∅) ⊆
      (Icc 1 n).biUnion U := by
    intro S hs
    obtain ⟨hs, x, hx, he⟩ := mem_filter.mp hs
    obtain ⟨hne, hx⟩ := mem_erase.mp hx
    refine mem_biUnion.mpr ⟨x, hg.1 S hs hx, mem_powerset.mpr ?_⟩
    intro z hz
    exact mem_shortSupport (hr S hs) hx hne.symm (hk S hs) hz (by simp [he])
  have hcard (x : ℕ) : (U x).card ≤ 2^(2*K^2) := by
    unfold U
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (shortSupport_card K c x)
  have ht : (∑ x ∈ Icc 1 n, (U x).card) ≤ ∑ _x ∈ Icc 1 n, 2^(2*K^2) :=
    sum_le_sum (fun x _ => hcard x)
  rw [sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at ht
  exact (card_le_card hsub).trans (card_biUnion_le.trans ht)

theorem unsupported_bound {n K c : ℕ} {F : Family} (hg : Good n F)
    (hr : ∀ S ∈ F, c ∈ S) (hk : ∀ S ∈ F, S.card ≤ K)
    (h : ∀ S ∈ F, ∃ x ∈ S.erase c, incompatiblePartners S c x = ∅) :
    F.card ≤ n * 2^(2*K^2) := by
  have ht := unsupported hg hr hk
  rw [filter_true_of_mem h] at ht
  exact ht

end AP272

/- GapExceptions -/
namespace AP272
open Finset
open scoped Classical

private theorem compatible_reverse {S : Finset ℕ} {c x y : ℕ}
    (hy : y ∈ S) (hne : y ≠ c) (h : y ∉ incompatiblePartners S c x) :
    x ∉ incompatiblePartners S c y := by
  intro hx
  obtain ⟨_,_,hxy,hno⟩ := mem_filter.mp hx
  apply h
  refine mem_filter.mpr ⟨hy,hne,hxy.symm,?_⟩
  rintro ⟨A,hA,ha,hc,hxA,hyA⟩
  exact hno ⟨A,hA,ha,hc,hyA,hxA⟩

theorem gap_exceptions {n K c a b : ℕ} {F H : Family}
    (fr : RightFrame n c a b F) (hg : Good n F) (hsub : H ⊆ F)
    (hroot : ∀ S ∈ H, c ∈ S) (hk : ∀ S ∈ H, S.card ≤ K)
    (hgap : ∀ S ∈ H, S ∩ Icc a b = ∅)
    (hgood : ∀ S ∈ H, ∀ x ∈ S.erase c, x < a →
      ∀ y ∈ S, b < y → y ∉ incompatiblePartners S c x) :
    H.card ≤ n*(2*K^2)*2^(4*K^2+1) := by
  let U (x y : ℕ) := ({c} ∪ shortSupport K c x ∪ shortSupport K c y).powerset
  let V (x : ℕ) := (shortSupport K c x).biUnion (U x)
  obtain ⟨T,hT,hcT,_,hupper⟩ := fr.right
  have hcover : H ⊆ (Icc 1 n).biUnion V := by
    intro S hS
    have hc := hroot S hS
    have hSF := hsub hS
    have outside (w : ℕ) (hw : w ∈ S) : w < a ∨ b < w := by
      by_contra! h
      have hmem : w ∈ S ∩ Icc a b := mem_inter.mpr ⟨hw,mem_Icc.mpr h⟩
      rw [hgap S hS] at hmem
      exact notMem_empty _ hmem
    obtain ⟨x,hx⟩ := hit_other hg hSF hT (fun he => hcT (he ▸ hc))
    obtain ⟨hxS,hxT⟩ := mem_inter.mp hx
    have hxc : x ≠ c := by rintro rfl; exact hcT hxT
    have hxa := (outside x hxS).resolve_right (not_lt.mpr (hupper x hxT))
    obtain ⟨y,hy⟩ := fr.high S hSF
    obtain ⟨hyS,hyI⟩ := mem_inter.mp hy
    have hby := (outside y hyS).resolve_left (not_lt.mpr (mem_Icc.mp hyI).1)
    have hcy := (fr.ca.trans_le fr.ab).trans hby
    have hxok := hgood S hS x (mem_erase.mpr ⟨hxc,hxS⟩) hxa
    have hym := mem_shortSupport hc hxS hxc.symm (hk S hS) hyS (hxok y hyS hby)
    refine mem_biUnion.mpr ⟨x,hg.1 S hSF hxS,mem_biUnion.mpr
      ⟨y,hym,mem_powerset.mpr ?_⟩⟩
    intro z hz
    rw [mem_union,mem_union,mem_singleton]
    by_cases hzc : z = c
    · exact Or.inl (Or.inl hzc)
    rcases outside z hz with hza | hbz
    · have hzok := hgood S hS z (mem_erase.mpr ⟨hzc,hz⟩) hza y hyS hby
      exact Or.inr (mem_shortSupport hc hyS hcy.ne (hk S hS) hz
        (compatible_reverse hyS hcy.ne' hzok))
    · exact Or.inl (Or.inr (mem_shortSupport hc hxS hxc.symm (hk S hS) hz
        (hxok z hz hbz)))
  have hu (x y : ℕ) : (U x y).card ≤ 2^(4*K^2+1) := by
    unfold U
    rw [card_powerset]
    apply Nat.pow_le_pow_right (by decide)
    refine (card_union_le _ _).trans ?_
    have hx := card_union_le ({c} : Finset ℕ) (shortSupport K c x)
    rw [card_singleton] at hx
    have hsx := shortSupport_card K c x
    have hsy := shortSupport_card K c y
    omega
  have hv (x : ℕ) : (V x).card ≤ (2*K^2)*2^(4*K^2+1) := by
    unfold V
    refine card_biUnion_le.trans ?_
    have ht : (∑ y ∈ shortSupport K c x, (U x y).card) ≤
        ∑ _y ∈ shortSupport K c x, 2^(4*K^2+1) := sum_le_sum (fun y _ => hu x y)
    rw [sum_const,smul_eq_mul] at ht
    exact ht.trans (Nat.mul_le_mul_right _ (shortSupport_card K c x))
  have htotal : (∑ x ∈ Icc 1 n, (V x).card) ≤
      ∑ _x ∈ Icc 1 n, (2*K^2)*2^(4*K^2+1) := sum_le_sum (fun x _ => hv x)
  rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,← mul_assoc] at htotal
  exact (card_le_card hcover).trans (card_biUnion_le.trans htotal)

end AP272

/- Conflicts -/
namespace AP272
open Finset
open scoped Classical

noncomputable def conflicts (S : Finset ℕ) (c : ℕ) :=
  ((S.erase c) ×ˢ S).filter (fun p => p.2 ∈ incompatiblePartners S c p.1)

theorem conflicts_disjoint {n c : ℕ} {F : Family} (hg : Good n F)
    (hr : ∀ S ∈ F, c ∈ S) :
    ∑ S ∈ F, (conflicts S c).card ≤ n^2 := by
  have hd : Set.PairwiseDisjoint (↑F : Set (Finset ℕ)) (fun S => conflicts S c) := by
    intro S hS T hT hne
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
    have hq₁ := (mem_filter.mp hq).1
    obtain ⟨hx,hy⟩ := mem_product.mp hp₁
    obtain ⟨hu,hv⟩ := mem_product.mp hq₁
    exact (mem_filter.mp hp₂).2.2.2 ⟨S ∩ T,inter_subset_left,hg.2 S hS T hT hne,
      mem_inter.mpr ⟨hr S hS,hr T hT⟩,mem_inter.mpr ⟨mem_of_mem_erase hx,mem_of_mem_erase hu⟩,
      mem_inter.mpr ⟨hy,hv⟩⟩
  have hs : F.biUnion (fun S => conflicts S c) ⊆ Icc 1 n ×ˢ Icc 1 n := by
    intro p hp
    obtain ⟨S,hS,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨hg.1 S hS (mem_of_mem_erase hx),hg.1 S hS hy⟩
  have h := card_le_card hs
  rw [card_biUnion hd,card_product] at h
  simpa [pow_two] using h

theorem many_conflicts {n K : ℕ} {F : Family} {A : Finset ℕ}
    (hg : Good n F) (hh : ∀ S ∈ F, ∃ c ∈ A ∩ S, K ≤ (conflicts S c).card) :
    F.card * K ≤ A.card * n^2 := by
  let G (c : ℕ) := F.filter (fun S => c ∈ S ∧ K ≤ (conflicts S c).card)
  have hsub : F ⊆ A.biUnion G := by
    intro S hS
    obtain ⟨c,hc,hs⟩ := hh S hS
    exact mem_biUnion.mpr ⟨c,(mem_inter.mp hc).1,mem_filter.mpr ⟨hS,(mem_inter.mp hc).2,hs⟩⟩
  have single (c : ℕ) : (G c).card * K ≤ n^2 := by
    have hi : G c ⊆ F := filter_subset _ _
    have hle : (∑ _S ∈ G c, K) ≤ ∑ S ∈ G c, (conflicts S c).card :=
      sum_le_sum (fun _ hs => (mem_filter.mp hs).2.2)
    rw [sum_const,smul_eq_mul] at hle
    exact hle.trans (conflicts_disjoint (restrict_good hg hi) (fun _ hs => (mem_filter.mp hs).2.1))
  have hu := Nat.mul_le_mul_right K ((card_le_card hsub).trans card_biUnion_le)
  rw [sum_mul] at hu
  have hl : (∑ c ∈ A, (G c).card * K) ≤ ∑ _c ∈ A, n^2 := sum_le_sum (fun c _ => single c)
  rw [sum_const,smul_eq_mul] at hl
  exact hu.trans hl

end AP272

/- Selection -/
namespace AP272
open Finset
open scoped Classical

noncomputable def exceptions (S : Finset ℕ) (c : ℕ) :=
  (S.erase c).filter (fun y => ¬ AP (trace S c y))

noncomputable def crowded (S : Finset ℕ) (c t : ℕ) :=
  (S.erase c).filter (fun y => t ≤ (incompatiblePartners S c y).card)

lemma crowded_bound (S : Finset ℕ) (c t : ℕ) :
    (crowded S c t).card * t ≤ (conflicts S c).card := by
  let X := crowded S c t
  let P (y : ℕ) := ({y} : Finset ℕ) ×ˢ incompatiblePartners S c y
  have sub : X.biUnion P ⊆ conflicts S c := by
    rintro ⟨y,z⟩ h
    obtain ⟨u,hu,hp⟩ := mem_biUnion.mp h
    obtain ⟨he,hz⟩ := mem_product.mp hp
    have h : y = u := mem_singleton.mp he
    subst u
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hz).1⟩,hz⟩
  have hd : Set.PairwiseDisjoint (↑X : Set ℕ) P := by
    intro u _ v _ hne
    apply disjoint_left.mpr
    intro p hp hq
    exact hne ((mem_singleton.mp (mem_product.mp hp).1).symm.trans
      (mem_singleton.mp (mem_product.mp hq).1))
  have hle := card_le_card sub
  rw [card_biUnion hd] at hle
  have hl : (∑ _ ∈ X, t) ≤ ∑ y ∈ X, (P y).card := by
    refine sum_le_sum (fun y hy => ?_)
    simpa [P] using (mem_filter.mp hy).2
  simpa using hl.trans hle

private lemma long_interval {S D : Finset ℕ} {c s : ℕ}
    (hs : s ≤ S.card) (hd : 2*D.card < s) :
    ∃ y ∈ S, y ∉ D ∧ s ≤ 4*(S ∩ Icc (min c y) (max c y)).card := by
  by_contra! h
  let L := (S \ D).filter (fun y => y ≤ c)
  let R := (S \ D).filter (fun y => c < y)
  have hl : 4*L.card < s := by
    by_cases hL : L.Nonempty
    · let y := L.min' hL
      have hy : y ∈ L := min'_mem _ _
      obtain ⟨hyS,hyc⟩ := mem_filter.mp hy
      obtain ⟨hyS',hyD⟩ := mem_sdiff.mp hyS
      have sub : L ⊆ S ∩ Icc (min c y) (max c y) := by
        intro z hz
        obtain ⟨hzS,hzc⟩ := mem_filter.mp hz
        have hle : y ≤ z := min'_le _ _ hz
        exact mem_inter.mpr ⟨(mem_sdiff.mp hzS).1,mem_Icc.mpr ⟨by omega,by omega⟩⟩
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 4 (card_le_card sub)) (h y hyS' hyD)
    rw [not_nonempty_iff_eq_empty.mp hL,card_empty]
    omega
  have hr : 4*R.card < s := by
    by_cases hR : R.Nonempty
    · let y := R.max' hR
      have hy : y ∈ R := max'_mem _ _
      obtain ⟨hyS,hyc⟩ := mem_filter.mp hy
      obtain ⟨hyS',hyD⟩ := mem_sdiff.mp hyS
      have sub : R ⊆ S ∩ Icc (min c y) (max c y) := by
        intro z hz
        obtain ⟨hzS,hzc⟩ := mem_filter.mp hz
        have hle : z ≤ y := le_max' _ _ hz
        exact mem_inter.mpr ⟨(mem_sdiff.mp hzS).1,mem_Icc.mpr ⟨by omega,by omega⟩⟩
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 4 (card_le_card sub)) (h y hyS' hyD)
    rw [not_nonempty_iff_eq_empty.mp hR,card_empty]
    omega
  have sub : S ⊆ L ∪ R ∪ D := by
    intro x hx
    by_cases hd' : x ∈ D
    · exact mem_union.mpr (.inr hd')
    have hx' := mem_sdiff.mpr ⟨hx,hd'⟩
    exact mem_union.mpr (.inl (mem_union.mpr ((le_or_gt x c).imp
      (fun h => mem_filter.mpr ⟨hx',h⟩) (fun h => mem_filter.mpr ⟨hx',h⟩))))
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le L R
  omega

theorem select_trace {S : Finset ℕ} {c s t : ℕ}
    (hc : c ∈ S) (hs : s ≤ S.card) (ht : 16*t ≤ s)
    (hbad : 8*(conflicts S c).card < s*t)
    (he : (exceptions S c).card < t) :
    ∃ y ∈ S, c ≠ y ∧ AP (trace S c y) ∧ (incompatiblePartners S c y).card < t ∧
      s ≤ 8*((trace S c y).card-1) := by
  let D := (crowded S c t ∪ exceptions S c) ∪ {c}
  have hu : 8*(crowded S c t).card < s := by
    apply Nat.lt_of_mul_lt_mul_right (a := t)
    rw [mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (crowded_bound S c t)) hbad
  have hd : 2*D.card < s := by
    have h₁ := card_union_le (crowded S c t) (exceptions S c)
    have h₂ := card_union_le (crowded S c t ∪ exceptions S c) {c}
    rw [card_singleton] at h₂
    unfold D
    omega
  obtain ⟨y,hy,hout,hsize⟩ := long_interval (c := c) hs hd
  simp only [D,mem_union,mem_singleton,not_or] at hout
  have hyc : y ∈ S.erase c := mem_erase.mpr ⟨hout.2,hy⟩
  have hA : AP (trace S c y) := by
    by_contra h
    exact hout.1.2 (mem_filter.mpr ⟨hyc,h⟩)
  have hP : (incompatiblePartners S c y).card < t :=
    lt_of_not_ge (fun h => hout.1.1 (mem_filter.mpr ⟨hyc,h⟩))
  have hne : c ≠ y := Ne.symm hout.2
  have := trace_loss hc hy hne
  exact ⟨y,hy,hne,hA,hP,by omega⟩

end AP272

/- TraceGrid -/
namespace AP272
open Finset

private theorem dist_grid {s i j e : ℕ} :
    e ∣ Nat.dist (s+i*e) (s+j*e) := by
  unfold Nat.dist
  have he : s+i*e-(s+j*e) + (s+j*e-(s+i*e)) = (i-j)*e + (j-i)*e := by
    rw [Nat.sub_mul, Nat.sub_mul]
    omega
  rw [he]
  exact Nat.dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)

private theorem traced_step_dvd {S : Finset ℕ} {c y d : ℕ} (hne : c ≠ y)
    (hgrid : trace S c y = (range (trace S c y).card).image (fun i => min c y + i*d))
    (A : Finset ℕ) (hs : A ⊆ S) (ha : AP A) (hc : c ∈ A) (hy : y ∈ A)
    (z : ℕ) (hz : z ∈ A) : d ∣ Nat.dist c z := by
  have hlo : min c y ∈ A := by
    rcases le_total c y with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have hhi : max c y ∈ A := by
    rcases le_total c y with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  obtain ⟨s,e,k,he,hk,hA⟩ := ha
  rw [hA] at hlo hhi hz
  obtain ⟨i, _, hi⟩ := mem_image.mp hlo
  obtain ⟨j, hj, hjy⟩ := mem_image.mp hhi
  have hij : i < j := by
    by_contra! h
    have := Nat.mul_le_mul_right e h
    omega
  rw [mem_range] at hj
  have hsl := Nat.mul_le_mul_right e (show i+1 ≤ j by omega)
  rw [Nat.add_mul, one_mul] at hsl
  have hnext : min c y + e ∈ A := by
    rw [hA]
    refine mem_image.mpr ⟨i+1, mem_range.mpr (by omega), ?_⟩
    rw [Nat.add_mul, one_mul]
    omega
  have htr : min c y + e ∈ trace S c y := by
    refine mem_trace.mpr ⟨⟨A,hs,⟨s,e,k,he,hk,hA⟩,hc,hy,hnext⟩, by omega, by omega⟩
  rw [hgrid] at htr
  obtain ⟨q, _, hq⟩ := mem_image.mp htr
  have hde : d ∣ e := by
    refine ⟨q, ?_⟩
    rw [mul_comm]
    exact (Nat.add_left_cancel hq).symm
  rw [hA] at hc
  obtain ⟨u, _, huc⟩ := mem_image.mp hc
  obtain ⟨v, _, hvz⟩ := mem_image.mp hz
  rw [← huc, ← hvz]
  exact dvd_trans hde dist_grid

theorem trace_grid {S : Finset ℕ} {c y : ℕ}
    (hc : c ∈ S) (hy : y ∈ S) (hne : c ≠ y) (hap : AP (trace S c y)) :
    ∃ d : ℕ, 0 < d ∧ Nat.dist c y = ((trace S c y).card - 1)*d ∧
      trace S c y = (range (trace S c y).card).image (fun i => min c y + i*d) ∧
      ∀ A ⊆ S, AP A → c ∈ A → y ∈ A → ∀ z ∈ A, d ∣ Nat.dist c z := by
  obtain ⟨hcV, hyV⟩ := trace_ends hc hy hne
  obtain ⟨a,d,k,hd,hk,hV⟩ := hap
  have hinj : Function.Injective (fun i : ℕ => a + i*d) := by
    intro i j he
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)
  have hcard : (trace S c y).card = k := by
    rw [hV, card_image_of_injective _ hinj, card_range]
  have hfirst : a ∈ trace S c y := by
    rw [hV]
    exact mem_image.mpr ⟨0, mem_range.mpr hk, by simp⟩
  have hlast : a+(k-1)*d ∈ trace S c y := by
    rw [hV]
    exact mem_image.mpr ⟨k-1, mem_range.mpr (by omega), rfl⟩
  have hlow := (mem_trace.mp hfirst).2.1
  have hhigh := (mem_trace.mp hlast).2.2
  have bounds (x : ℕ) (hx : x ∈ trace S c y) : a ≤ x ∧ x ≤ a+(k-1)*d := by
    rw [hV] at hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hi
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega)) _⟩
  have hbc := bounds c hcV
  have hby := bounds y hyV
  have hlo : a = min c y := by omega
  have hg : trace S c y = (range (trace S c y).card).image
      (fun i => min c y + i*d) := by
    rw [hcard, ← hlo]
    exact hV
  refine ⟨d, hd, ?_, hg, traced_step_dvd hne hg⟩
  rw [hcard]
  unfold Nat.dist
  omega

end AP272

/- OffGrid -/
namespace AP272
open Finset

variable {S : Finset ℕ} {c y z d j p : ℕ}

theorem trace_point_mem (hlen : Nat.dist c y = ((trace S c y).card-1)*d)
    (hgrid : trace S c y = (range (trace S c y).card).image (fun i => min c y+i*d))
    (hj : j ∈ Icc 1 ((trace S c y).card-1))
    (hp : p = if c ≤ y then c+j*d else c-j*d) :
    p ∈ trace S c y ∧ Nat.dist c p = j*d := by
  obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
  have hbound := Nat.mul_le_mul_right d hj₂
  unfold Nat.dist at hlen ⊢
  by_cases h : c ≤ y
  · rw [ite_eq_left h] at hp
    refine ⟨?_, by omega⟩
    rw [hgrid]
    exact mem_image.mpr ⟨j, mem_range.mpr (by omega), by rw [min_eq_left h, hp]⟩
  · rw [ite_eq_right h] at hp
    refine ⟨?_, by omega⟩
    rw [hgrid]
    refine mem_image.mpr ⟨(trace S c y).card-1-j, mem_range.mpr (by omega), ?_⟩
    rw [min_eq_right (by omega : y ≤ c), Nat.sub_mul]
    omega

-- Every point of the short trace is either off the grid or one of the
-- j+1 grid points, including both endpoints.
private theorem short_trace_card (hd : 0 < d) (hjp : Nat.dist c p = j*d) :
    (trace S c p).card ≤ (S.filter (fun u => ¬d ∣ Nat.dist c u)).card + (j+1) := by
  let P := (range (j+1)).image (fun i => if c ≤ p then c+i*d else c-i*d)
  have hsub : trace S c p ⊆ (S.filter (fun u => ¬d ∣ Nat.dist c u)) ∪ P := by
    intro x hx
    obtain ⟨hs, hi⟩ := mem_inter.mp (trace_subset hx)
    obtain ⟨hl, hu⟩ := mem_Icc.mp hi
    rw [mem_union]
    by_cases h : d ∣ Nat.dist c x
    · right
      obtain ⟨i, hi⟩ := h
      rw [mul_comm] at hi
      unfold Nat.dist at hi hjp
      have hle : i ≤ j := by
        by_contra! hgt
        have := Nat.mul_lt_mul_of_pos_right hgt hd
        omega
      refine mem_image.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
      split <;> omega
    · exact Or.inl (mem_filter.mpr ⟨hs, h⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans (card_range _).le) _))

theorem off_grid_incompatible
    (hc : c ∈ S) (hy : y ∈ S) (hne : c ≠ y) (hap : AP (trace S c y))
    (hd : 0 < d) (hlen : Nat.dist c y = ((trace S c y).card-1)*d)
    (hgrid : trace S c y = (range (trace S c y).card).image (fun i => min c y+i*d))
    (hz : z ∈ S) (hoff : ¬d ∣ Nat.dist c z)
    (hj : j ∈ Icc 1 ((trace S c y).card-1))
    (hloss : (S.filter (fun u => ¬d ∣ Nat.dist c u)).card < j)
    (hp : p = if c ≤ y then c+j*d else c-j*d) (hreg : AP (trace S c p)) :
    z ∈ incompatiblePartners S c p := by
  obtain ⟨hpV, hjp⟩ := trace_point_mem hlen hgrid hj hp
  have hpS := (mem_inter.mp (trace_subset hpV)).1
  have hcp : c ≠ p := by
    have hpos := Nat.mul_pos (show 0 < j from (mem_Icc.mp hj).1) hd
    unfold Nat.dist at hjp
    omega
  obtain ⟨f, hf, hlen', _, hcover⟩ := trace_grid hc hpS hcp hreg
  -- The full original trace covers c, p, and the first point at distance d.
  have hfd : f ∣ d := by
    let q := if c ≤ y then c+1*d else c-1*d
    have hj₁ : 1 ∈ Icc 1 ((trace S c y).card-1) :=
      mem_Icc.mpr ⟨le_rfl, (mem_Icc.mp hj).1.trans (mem_Icc.mp hj).2⟩
    obtain ⟨hq, hqdist⟩ := trace_point_mem hlen hgrid hj₁ (p := q) rfl
    have hsub : trace S c y ⊆ S := fun _ h => (mem_inter.mp (trace_subset h)).1
    have h := hcover _ hsub hap (trace_ends hc hy hne).1 hpV q hq
    rw [hqdist, one_mul] at h
    exact h
  have hfe : f = d := by
    by_contra hneq
    obtain ⟨k, hk⟩ := hfd
    have hk₂ : 2 ≤ k := by
      by_contra! h
      have hcases : k = 0 ∨ k = 1 := by omega
      rcases hcases with hzero | hone
      · rw [hzero, mul_zero] at hk
        omega
      · rw [hone, mul_one] at hk
        omega
    have hdouble : 2*f ≤ d := by
      rw [hk, mul_comm 2]
      exact Nat.mul_le_mul_left _ hk₂
    have hcard := short_trace_card (S := S) hd hjp
    have htoo : (trace S c p).card - 1 < j*2 := by omega
    have hlt := Nat.mul_lt_mul_of_pos_right htoo hf
    rw [Nat.mul_assoc] at hlt
    have hle := Nat.mul_le_mul_left j hdouble
    omega
  apply incompatible_ge_grid hc hpS hcp hcover
  exact mem_filter.mpr ⟨hz, hfe.symm ▸ hoff⟩

end AP272

/- GridSplit -/
namespace AP272
open Finset
open scoped Classical

def Aligned (S : Finset ℕ) (c M : ℕ) : Prop :=
  ∃ d ∈ Icc 1 M, (∀ z ∈ S, d ∣ Nat.dist c z) ∧ ∃ u ∈ S, Nat.dist c u = d

def HasPack (S : Finset ℕ) (c M L E z : ℕ) (r : Bool) : Prop :=
  ∃ d ∈ Icc 1 M, ∃ B : Finset ℕ, (Icc 1 L \ B).card ≤ E ∧
    ∀ j ∈ B, (if r then c+j*d else c-j*d, z) ∈ conflicts S c

theorem grid_split {n s t c : ℕ} {S : Finset ℕ} (hsub : S ⊆ Icc 1 n)
    (hc : c ∈ S) (hs : s ≤ S.card) (ht : 16*t ≤ s)
    (hbad : 8*(conflicts S c).card < s*t) (he : (exceptions S c).card < t) :
    Aligned S c (8*n/s) ∨ ∃ z ∈ Icc 1 n, ∃ r : Bool,
      HasPack S c (8*n/s) (s/8) (2*t) z r := by
  obtain ⟨y,hy,hne,hap,hfew,hsize⟩ := select_trace hc hs ht hbad he
  have ht₁ : 1 ≤ t := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) he)
  obtain ⟨d,hd,hlen,hgrid,hcover⟩ := trace_grid hc hy hne hap
  have hM : d ∈ Icc 1 (8*n/s) := by
    have hdist : Nat.dist c y ≤ n := by
      have := mem_Icc.mp (hsub hc)
      have := mem_Icc.mp (hsub hy)
      unfold Nat.dist
      omega
    apply mem_Icc.mpr
    refine ⟨hd,(Nat.le_div_iff_mul_le (by omega : 0 < s)).mpr ?_⟩
    rw [mul_comm]
    apply (Nat.mul_le_mul_right d hsize).trans
    rw [mul_assoc,← hlen]
    exact Nat.mul_le_mul_left _ hdist
  let p (j : ℕ) := if c ≤ y then c+j*d else c-j*d
  let I := Icc 1 (s/8)
  have hj' (j) (hj : j ∈ I) : j ∈ Icc 1 ((trace S c y).card-1) := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨h₁,by omega⟩
  have hpt (j) (hj : j ∈ I) : p j ∈ S.erase c ∧ Nat.dist c (p j) = j*d := by
    obtain ⟨hV,heq⟩ := trace_point_mem (p := p j) hlen hgrid (hj' _ hj) rfl
    have hpos := Nat.mul_pos (show 0 < j from (mem_Icc.mp hj).1) hd
    exact ⟨mem_erase.mpr ⟨by unfold Nat.dist at heq; omega,(mem_inter.mp (trace_subset hV)).1⟩,heq⟩
  by_cases hall : ∀ z ∈ S, d ∣ Nat.dist c z
  · have h := hpt 1 (mem_Icc.mpr ⟨le_rfl,by omega⟩)
    exact Or.inl ⟨d,hM,hall,p 1,mem_of_mem_erase h.1,by rw [h.2,one_mul]⟩
  push Not at hall
  obtain ⟨z,hz,hoff⟩ := hall
  let X := I.filter (fun j => ¬ AP (trace S c (p j)))
  have hX : X.card < t := by
    have hsub' : X.image p ⊆ exceptions S c := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨hj,hreg⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨(hpt j hj).1,hreg⟩
    have hinj : Set.InjOn p X := by
      intro i hi j hj heq
      have hi' := (hpt i (mem_filter.mp hi).1).2
      have hj' := (hpt j (mem_filter.mp hj).1).2
      rw [heq,hj'] at hi'
      exact Nat.mul_right_cancel hd hi'.symm
    have h := card_le_card hsub'
    rw [card_image_of_injOn hinj] at h
    exact lt_of_le_of_lt h he
  let B := I \ (Icc 1 t ∪ X)
  refine Or.inr ⟨z,hsub hz,decide (c ≤ y),d,hM,B,?_,?_⟩
  · have sub : I \ B ⊆ Icc 1 t ∪ X := by
      intro j hj
      obtain ⟨hi,hb⟩ := mem_sdiff.mp hj
      exact by_contra (fun h => hb (mem_sdiff.mpr ⟨hi,h⟩))
    have h := (card_le_card sub).trans (card_union_le _ _)
    rw [Nat.card_Icc] at h
    change (I \ B).card ≤ _
    omega
  intro j hj
  obtain ⟨hi,hout⟩ := mem_sdiff.mp hj
  have hreg : AP (trace S c (p j)) := by
    by_contra h
    exact hout (mem_union.mpr (.inr (mem_filter.mpr ⟨hi,h⟩)))
  have htj : t < j := lt_of_not_ge fun h =>
    hout (mem_union.mpr (.inl (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,h⟩)))
  have hloss := lt_trans (lt_of_le_of_lt
    (card_le_card (incompatible_ge_grid hc hy hne hcover)) hfew) htj
  have hconf := off_grid_incompatible hc hy hne hap hd hlen hgrid hz hoff (hj' j hi)
    hloss (p := p j) rfl hreg
  have hmem : (p j,z) ∈ conflicts S c :=
    mem_filter.mpr ⟨mem_product.mpr ⟨(hpt j hi).1,hz⟩,hconf⟩
  simpa only [p,decide_eq_true_eq] using hmem

end AP272

/- Packing -/
namespace AP272
open Finset
open scoped Classical

/-- Remove the largest divisor up to R². A remaining small common factor
would enlarge that divisor, unless the quotient is already small. -/
lemma bounded_cofactor {d M R : ℕ} (hr : 1 ≤ R) (hd : d ∈ Icc 1 M) :
    ∃ a q : ℕ, a ∈ Icc 1 (R^2) ∧ q ∈ Icc 1 M ∧ d = a*q ∧
      (q ≤ M/R ∨ ∀ j ∈ Icc 1 R, Nat.Coprime q j) := by
  obtain ⟨hpos,hmax⟩ := mem_Icc.mp hd
  let U := (Icc 1 (R^2)).filter (fun t => t ∣ d)
  have ne : U.Nonempty := by
    have hr' : 1 ≤ R^2 := Nat.one_le_pow 2 R hr
    exact ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hr'⟩,one_dvd d⟩⟩
  let a := U.max' ne
  have ha : a ∈ U := max'_mem U ne
  obtain ⟨haI,q,he⟩ := mem_filter.mp ha
  have hq : 0 < q := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at he; omega)
  have hqM : q ≤ M := (Nat.le_of_dvd hpos (show q ∣ d from ⟨a,he.trans (mul_comm _ _)⟩)).trans hmax
  refine ⟨a,q,haI,mem_Icc.mpr ⟨hq,hqM⟩,he,?_⟩
  rcases le_total R a with h|h
  · left
    apply (Nat.le_div_iff_mul_le hr).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right q h).trans (he.symm.le.trans hmax)
  right
  intro j hj
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  let g := q.gcd j
  have hga : 1 ≤ a := (mem_Icc.mp haI).1
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hq
  have hgj : g ≤ R := (Nat.le_of_dvd hj₁ (Nat.gcd_dvd_right q j)).trans hj₂
  have hag : a*g ∈ U := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hga hg,?_⟩,?_⟩
    · rw [sq]; exact Nat.mul_le_mul h hgj
    · rw [he]
      exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left q j)
  have hle : a*g ≤ a := le_max' U _ hag
  have hh : g ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using hle : a*g ≤ a*1) hga
  exact show g = 1 by omega

theorem pack_steps {α : Type} (F : Finset α) (d : α → ℕ) (B : α → Finset ℕ)
    {R M L E : ℕ} (hr : 1 ≤ R) (hl : (2*E+1) * R^2 ≤ L)
    (hd : ∀ i ∈ F, d i ∈ Icc 1 M)
    (hB : ∀ i ∈ F, (Icc 1 L \ B i).card ≤ E)
    (hsep : ∀ i ∈ F, ∀ j ∈ F, ∀ u ∈ B i, ∀ v ∈ B j, u*d i = v*d j → i = j) :
    F.card ≤ M/R + ((Icc 1 M).filter (fun q => ∀ j ∈ Icc 1 R, Nat.Coprime q j)).card := by
  classical
  choose! a q ha hq he hclass using fun i (hi : i ∈ F) => bounded_cofactor hr (hd i hi)
  let D := Icc 1 (2*E+1)
  let bad (i j : α) := D.filter (fun k => k * a j ∉ B i)
  have few (i) (hi : i ∈ F) (j) (hj : j ∈ F) : (bad i j).card ≤ E := by
    obtain ⟨hp,hu⟩ := mem_Icc.mp (ha j hj)
    have hsub : (bad i j).image (fun k => k * a j) ⊆ Icc 1 L \ B i := by
      intro x hx
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      obtain ⟨hk,hn⟩ := mem_filter.mp hk
      obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
      exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hk₁ hp,
        (Nat.mul_le_mul hk₂ hu).trans hl⟩,hn⟩
    have hh := (card_le_card hsub).trans (hB i hi)
    rwa [card_image_of_injective _ (fun _ _ h => Nat.mul_right_cancel hp h)] at hh
  have inj : Set.InjOn q F := by
    intro i hi j hj hij
    have hlt : (bad i j ∪ bad j i).card < D.card := by
      have hu := card_union_le (bad i j) (bad j i)
      have hD : D.card = 2*E+1 := by simp [D]
      have := few i hi j hj
      have := few j hj i hi
      omega
    obtain ⟨k,hk,hn⟩ := exists_mem_notMem_of_card_lt_card hlt
    have h₁ : k * a j ∈ B i := by
      by_contra h
      exact hn (mem_union.mpr (.inl (mem_filter.mpr ⟨hk,h⟩)))
    have h₂ : k * a i ∈ B j := by
      by_contra h
      exact hn (mem_union.mpr (.inr (mem_filter.mpr ⟨hk,h⟩)))
    apply hsep i hi j hj _ h₁ _ h₂
    rw [he i hi,he j hj,hij]
    ring
  let T := (Icc 1 M).filter (fun q => ∀ j ∈ Icc 1 R, Nat.Coprime q j)
  have sub : F.image q ⊆ Icc 1 (M/R) ∪ T := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rcases hclass i hi with h|h
    · exact mem_union.mpr (.inl (mem_Icc.mpr ⟨(mem_Icc.mp (hq i hi)).1,h⟩))
    · apply mem_union.mpr
      right
      simp only [T,mem_filter]
      exact ⟨hq i hi,h⟩
  have bound := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injOn inj, Nat.card_Icc] at bound
  simpa [T] using bound

end AP272

/- Rough -/
namespace AP272
open Finset
open scoped Classical

noncomputable def rough (H M : ℕ) :=
  (Icc 1 M).filter (fun q => ∀ j ∈ Icc 1 H, Nat.Coprime q j)

theorem mem_rough {H M q : ℕ} :
    q ∈ rough H M ↔ q ∈ Icc 1 M ∧ ∀ j ∈ Icc 1 H, Nat.Coprime q j := by
  simp only [rough, mem_filter]

private lemma rough_period (H q : ℕ) :
    (∀ j ∈ Icc 1 H, Nat.Coprime (q + H.factorial) j) ↔
      ∀ j ∈ Icc 1 H, Nat.Coprime q j := by
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  exact Nat.coprime_comm.trans <|
    (Nat.coprime_add_iff_left (Nat.dvd_factorial hj₁ hj₂)).trans Nat.coprime_comm

private lemma rough_add (H M : ℕ) :
    (rough H (M + H.factorial)).card =
      (rough H M).card + (rough H H.factorial).card := by
  let f := fun q : ℕ => q + H.factorial
  have he : rough H (M + H.factorial) = (rough H M).image f ∪ rough H H.factorial := by
    ext q
    simp only [rough, mem_filter, mem_union, mem_image, f]
    constructor
    · rintro ⟨hQ, hc⟩
      obtain ⟨hq, hq'⟩ := mem_Icc.mp hQ
      by_cases h : q ≤ H.factorial
      · exact Or.inr ⟨mem_Icc.mpr ⟨hq,h⟩,hc⟩
      have heq : q - H.factorial + H.factorial = q := by omega
      refine Or.inl ⟨q - H.factorial, ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, heq⟩
      apply (rough_period H (q - H.factorial)).mp
      rwa [heq]
    · rintro (⟨x, ⟨hx, hc⟩, rfl⟩ | ⟨hq,hc⟩)
      · rw [mem_Icc] at hx
        exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩, (rough_period _ _).mpr hc⟩
      rw [mem_Icc] at hq
      exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hc⟩
  have hd : Disjoint ((rough H M).image f) (rough H H.factorial) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have hy' := (mem_Icc.mp (mem_rough.mp hy).1).1
    have ht := (mem_Icc.mp (mem_rough.mp hx').1).2
    unfold f at ht
    omega
  rw [he, card_union_of_disjoint hd, card_image_of_injective]
  exact fun _ _ h => Nat.add_right_cancel h

private lemma rough_blocks (H k : ℕ) :
    (rough H (k * H.factorial)).card = k * (rough H H.factorial).card := by
  induction k with
  | zero => simp [rough]
  | succ k ih => rw [Nat.succ_mul, rough_add, ih, Nat.succ_mul]

-- Each doubling adds at least one term for every new multiplier.
private lemma dyadic_sum (s : ℕ) :
    s * 2^s ≤ 2 * ∑ j ∈ Icc 1 (2^s), 2^s / j := by
  induction s with
  | zero => simp
  | succ s ih =>
    let H : ℕ := 2^s
    have hH : 0 < H := by unfold H; positivity
    have he : Icc 1 (H*2) = Icc 1 H ∪ Icc (H+1) (H*2) := by
      ext i
      simp only [mem_Icc, mem_union]
      omega
    have hd : Disjoint (Icc 1 H) (Icc (H+1) (H*2)) := by
      simp only [disjoint_left, mem_Icc]
      omega
    have h₁ : 2 * (∑ j ∈ Icc 1 H, H / j) ≤ ∑ j ∈ Icc 1 H, H*2 / j := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      apply (Nat.le_div_iff_mul_le (mem_Icc.mp hj).1).mpr
      rw [Nat.mul_assoc, Nat.mul_comm H 2]
      exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self H j)
    have h₂ : H ≤ ∑ j ∈ Icc (H+1) (H*2), H*2 / j := by
      calc
        H = ∑ _j ∈ Icc (H+1) (H*2), 1 := by simp; omega
        _ ≤ _ := by
          refine sum_le_sum fun j hj => ?_
          obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
          exact (Nat.le_div_iff_mul_le (by omega : 0 < j)).mpr (by simpa using hj₂)
    rw [pow_succ, he, sum_union hd]
    change s * H ≤ 2 * ∑ j ∈ Icc 1 H, H / j at ih
    change (s+1) * (H*2) ≤ 2 * ((∑ j ∈ Icc 1 H, H*2 / j) +
      ∑ j ∈ Icc (H+1) (H*2), H*2 / j)
    linarith only [h₁, h₂, ih]

private lemma rough_products (H : ℕ) :
    (∑ j ∈ Icc 1 H, H / j) * (rough H H.factorial).card ≤ H * H.factorial := by
  let T (j : ℕ) := (rough H ((H/j) * H.factorial)).image (fun q => j*q)
  have hd : ((Icc 1 H : Finset ℕ) : Set ℕ).PairwiseDisjoint T := by
    intro i hi j hj hij
    change Disjoint (T i) (T j)
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,he⟩ := mem_image.mp hy
    have h₁ : i ∣ j := ((mem_rough.mp hq).2 i hi).symm.dvd_of_dvd_mul_right
      (show i ∣ j*q by rw [he]; exact dvd_mul_right _ _)
    have h₂ : j ∣ i := ((mem_rough.mp hp).2 j hj).symm.dvd_of_dvd_mul_right
      (show j ∣ i*p by rw [← he]; exact dvd_mul_right _ _)
    exact hij (Nat.dvd_antisymm h₁ h₂)
  have hsub : (Icc 1 H).biUnion T ⊆ Icc 1 (H * H.factorial) := by
    intro x hx
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp (mem_rough.mp hq).1
    refine mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp hj).1 hq₁, ?_⟩
    apply (Nat.mul_le_mul_left j hq₂).trans
    rw [← Nat.mul_assoc, Nat.mul_comm j (H/j)]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self H j)
  calc
    _ = ((Icc 1 H).biUnion T).card := by
      rw [card_biUnion hd, sum_mul]
      refine sum_congr rfl fun j hj => ?_
      have hinj : Function.Injective (fun q => j*q) :=
        fun _ _ h => Nat.eq_of_mul_eq_mul_left (mem_Icc.mp hj).1 h
      unfold T
      rw [card_image_of_injective _ hinj, rough_blocks]
    _ ≤ _ := by simpa using card_le_card hsub

theorem rough_count (s M : ℕ) (hs : 1 ≤ s) :
    s * (rough (2^s) M).card ≤ 2*M + s*(2^s).factorial := by
  let H : ℕ := 2^s
  have hu : s * (rough H H.factorial).card ≤ 2 * H.factorial := by
    have hp : 0 < H := by unfold H; positivity
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      _ = s * H * (rough H H.factorial).card := by ring
      _ ≤ (2 * ∑ j ∈ Icc 1 H, H / j) * (rough H H.factorial).card :=
        Nat.mul_le_mul_right _ (dyadic_sum s)
      _ = 2 * ((∑ j ∈ Icc 1 H, H / j) * (rough H H.factorial).card) := by ring
      _ ≤ 2 * (H * H.factorial) := Nat.mul_le_mul_left _ (rough_products H)
      _ = _ := by ring
  let k := M / H.factorial
  have hk : k * H.factorial ≤ M := Nat.div_mul_le_self _ _
  have ht : M ≤ (k+1) * H.factorial := by
    have hd := Nat.mod_add_div M H.factorial
    have hl := Nat.mod_lt M H.factorial_pos
    rw [Nat.add_mul, Nat.mul_comm k]
    unfold k
    omega
  have hsub : rough H M ⊆ rough H ((k+1)*H.factorial) := by
    intro q hq
    obtain ⟨hq,h⟩ := mem_rough.mp hq
    exact mem_rough.mpr ⟨mem_Icc.mpr
      ⟨(mem_Icc.mp hq).1, (mem_Icc.mp hq).2.trans ht⟩,h⟩
  apply (Nat.mul_le_mul_left s (card_le_card hsub)).trans
  rw [rough_blocks, Nat.succ_mul, Nat.mul_add, Nat.mul_left_comm s k]
  apply Nat.add_le_add
  · exact (Nat.mul_le_mul_left k hu).trans (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ hk)
  have hcard : (rough H H.factorial).card ≤ H.factorial := by
    simpa [rough] using (card_filter_le (Icc 1 H.factorial)
      (fun q => ∀ j ∈ Icc 1 H, Nat.Coprime q j))
  exact mul_le_mul_of_nonneg_left hcard (Nat.zero_le 1 |>.trans hs)

end AP272

/- PackFamily -/
namespace AP272
open Finset
open scoped Classical

theorem pack_family {n c M L E R : ℕ} {F : Family}
    (hg : Good n F) (hc : ∀ S ∈ F, c ∈ S)
    (hr : 1 ≤ R) (hl : (2*E+1)*R^2 ≤ L)
    (hp : ∀ S ∈ F, ∃ z ∈ Icc 1 n, ∃ r : Bool, HasPack S c M L E z r) :
    F.card ≤ 2*n*(M/R + (rough R M).card) := by
  let I := Icc 1 n ×ˢ (univ : Finset Bool)
  let G (p : ℕ × Bool) := F.filter (fun S => HasPack S c M L E p.1 p.2)
  have single (p : ℕ × Bool) : (G p).card ≤ M/R + (rough R M).card := by
    have cert (S) (hs : S ∈ G p) : HasPack S c M L E p.1 p.2 := (mem_filter.mp hs).2
    unfold HasPack at cert
    choose! d hd B hB hconf using cert
    apply pack_steps (G p) d B hr hl hd hB
    intro S hS T hT i hi j hj he
    by_contra h
    have ha := hconf S hS i hi
    have hb := hconf T hT j hj
    rw [he] at ha
    have hSa := (mem_filter.mp hS).1
    have hTa := (mem_filter.mp hT).1
    obtain ⟨hpS,hzS⟩ := mem_product.mp (mem_filter.mp ha).1
    obtain ⟨hpT,hzT⟩ := mem_product.mp (mem_filter.mp hb).1
    exact (mem_filter.mp (mem_filter.mp ha).2).2.2.2
      ⟨S ∩ T,inter_subset_left,hg.2 S hSa T hTa h,
        mem_inter.mpr ⟨hc S hSa,hc T hTa⟩,
        mem_inter.mpr ⟨mem_of_mem_erase hpS,mem_of_mem_erase hpT⟩,
        mem_inter.mpr ⟨hzS,hzT⟩⟩
  have hsub : F ⊆ I.biUnion G := by
    intro S hS
    obtain ⟨z,hz,r,h⟩ := hp S hS
    exact mem_biUnion.mpr ⟨(z,r),mem_product.mpr ⟨hz,mem_univ _⟩,mem_filter.mpr ⟨hS,h⟩⟩
  have hcard : I.card = 2*n := by simp [I,mul_comm]
  have bound : (∑ p ∈ I, (G p).card) ≤ ∑ _p ∈ I, (M/R + (rough R M).card) :=
    sum_le_sum (fun p _ => single p)
  rw [sum_const,smul_eq_mul,hcard] at bound
  exact (card_le_card hsub).trans (card_biUnion_le.trans bound)

end AP272

/- TraceCode -/
namespace AP272
open Finset
open scoped Classical

def stretch (a b d : ℕ) := (Icc a b).filter (fun x => d ∣ x-a)

variable {a b c y d z : ℕ} {S A : Finset ℕ}

private lemma stretch_ap (hab : a < b) (hd : d ∈ (b-a).divisors) :
    AP (stretch a b d) ∧ a ∈ stretch a b d ∧ b ∈ stretch a b d ∧ a+d ∈ stretch a b d := by
  have hp := Nat.pos_of_mem_divisors hd
  have hdiv := (Nat.mem_divisors.mp hd).1
  have hle := Nat.le_of_dvd (by omega : 0 < b-a) hdiv
  refine ⟨⟨a,d,(b-a)/d+1,hp,Nat.succ_pos _,?_⟩,?_,?_,?_⟩
  · ext x
    simp only [stretch,mem_filter,mem_Icc,mem_image,mem_range]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,i,hi⟩
      rw [mul_comm] at hi
      exact ⟨i,Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr (by omega)),by omega⟩
    · rintro ⟨i,hi,rfl⟩
      have := (Nat.le_div_iff_mul_le hp).mp (Nat.le_of_lt_succ hi)
      exact ⟨⟨by omega,by omega⟩,by simp⟩
  · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hab.le⟩,by simp⟩
  · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hab.le,le_rfl⟩,hdiv⟩
  · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by simp⟩

private lemma stretch_in_ap (hab : a < b) (ha : a ∈ A) (hb : b ∈ A) (hap : AP A) :
    ∃ d ∈ (b-a).divisors, stretch a b d ⊆ A ∧ ∀ x ∈ A, d ∣ x-a := by
  obtain ⟨u,d,k,hd,_,rfl⟩ := hap
  obtain ⟨i,_,hi⟩ := mem_image.mp ha
  obtain ⟨j,hj,hj'⟩ := mem_image.mp hb
  rw [mem_range] at hj
  have dvd (x) (hx : x ∈ (range k).image (fun t => u+t*d)) : d ∣ x-a := by
    obtain ⟨l,_,hl⟩ := mem_image.mp hx
    refine ⟨l-i,?_⟩
    rw [mul_comm,Nat.sub_mul]
    omega
  refine ⟨d,Nat.mem_divisors.mpr ⟨dvd b hb,by omega⟩,?_,dvd⟩
  intro x hx
  obtain ⟨hx,r,hr⟩ := mem_filter.mp hx
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
  rw [mul_comm] at hr
  refine mem_image.mpr ⟨i+r,mem_range.mpr ?_,by rw [add_mul]; omega⟩
  by_contra! h
  have := Nat.mul_lt_mul_of_pos_right (show j < i+r by omega) hd
  rw [add_mul] at this
  omega

noncomputable def stepsIn (S : Finset ℕ) (a b : ℕ) :=
  (b-a).divisors.filter (fun d => stretch a b d ⊆ S)

private lemma trace_union (hne : c ≠ y) (ha : a = min c y) (hb : b = max c y) :
    z ∈ trace S c y ↔ ∃ d ∈ stepsIn S a b, z ∈ stretch a b d := by
  have hab : a < b := by omega
  constructor
  · intro h
    obtain ⟨⟨A,hs,hap,hc,hy,hz⟩,hlo,hhi⟩ := mem_trace.mp h
    have h₁ : a ∈ A := by rcases show a = c ∨ a = y by omega with h|h <;> rwa [h]
    have h₂ : b ∈ A := by rcases show b = c ∨ b = y by omega with h|h <;> rwa [h]
    obtain ⟨d,hd,hsub,hdiv⟩ := stretch_in_ap hab h₁ h₂ hap
    exact ⟨d,mem_filter.mpr ⟨hd,Subset.trans hsub hs⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hdiv _ hz⟩⟩
  rintro ⟨d,hd,hz⟩
  obtain ⟨hd,hs⟩ := mem_filter.mp hd
  obtain ⟨hap,h₁,h₂,_⟩ := stretch_ap hab hd
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hz).1
  refine mem_trace.mpr ⟨⟨_,hs,hap,?_,?_,hz⟩,by omega,by omega⟩
  · rcases show c = a ∨ c = b by omega with h|h <;> rwa [h]
  · rcases show y = a ∨ y = b by omega with h|h <;> rwa [h]

theorem trace_code {n : ℕ} {F : Family} (hg : Good n F) (hs : S ∈ F)
    (hc : c ∈ S) (hy : y ∈ S) (hne : c ≠ y) (hbad : ¬ AP (trace S c y)) :
    ∃ p ∈ (Nat.dist c y).divisors ×ˢ (Nat.dist c y).divisors,
      min c y + p.1 ∈ S ∧ min c y + p.2 ∈ S ∧
      ∀ T ∈ F, c ∈ T → y ∈ T → min c y + p.1 ∈ T → min c y + p.2 ∈ T → S = T := by
  let a := min c y
  let b := max c y
  have hab : a < b := by unfold a b; omega
  have hdist : Nat.dist c y = b-a := by unfold Nat.dist a b; omega
  have hu (z : ℕ) := trace_union (S := S) (z := z) hne (show a = min c y from rfl)
    (show b = max c y from rfl)
  obtain ⟨v,hv,_⟩ := (hu c).mp (trace_ends hc hy hne).1
  have hn : (stepsIn S a b).Nonempty := ⟨v,hv⟩
  let d := (stepsIn S a b).min' hn
  have hd : d ∈ stepsIn S a b := min'_mem _ _
  obtain ⟨hdd,hds⟩ := mem_filter.mp hd
  have hex : ∃ e ∈ stepsIn S a b, ¬d ∣ e := by
    by_contra! hall
    have heq : trace S c y = stretch a b d := by
      ext z
      rw [hu]
      constructor
      · rintro ⟨e,he,hz⟩
        exact mem_filter.mpr ⟨(mem_filter.mp hz).1,dvd_trans (hall _ he) (mem_filter.mp hz).2⟩
      exact fun hz => ⟨d,hd,hz⟩
    exact hbad (heq.symm ▸ (stretch_ap hab hdd).1)
  obtain ⟨e,he,hne'⟩ := hex
  obtain ⟨hed,hes⟩ := mem_filter.mp he
  have hdS := hds (stretch_ap hab hdd).2.2.2
  have heS := hes (stretch_ap hab hed).2.2.2
  rw [hdist]
  refine ⟨(d,e),mem_product.mpr ⟨hdd,hed⟩,hdS,heS,?_⟩
  intro T ht hct hyt hdt het
  by_contra h
  have h₁ : a ∈ S ∩ T := by
    rcases show a = c ∨ a = y by unfold a; omega with h|h
    · rw [h]; exact mem_inter.mpr ⟨hc,hct⟩
    · rw [h]; exact mem_inter.mpr ⟨hy,hyt⟩
  have h₂ : b ∈ S ∩ T := by
    rcases show b = c ∨ b = y by unfold b; omega with h|h
    · rw [h]; exact mem_inter.mpr ⟨hc,hct⟩
    · rw [h]; exact mem_inter.mpr ⟨hy,hyt⟩
  obtain ⟨f,hf,hsub,hdiv⟩ := stretch_in_ap hab h₁ h₂ (hg.2 S hs T ht h)
  have hfd : f ∣ d := by simpa using hdiv (a+d) (mem_inter.mpr ⟨hdS,hdt⟩)
  have hfe : f ∣ e := by simpa using hdiv (a+e) (mem_inter.mpr ⟨heS,het⟩)
  have hdf : d ≤ f := min'_le _ _ (mem_filter.mpr ⟨hf,Subset.trans hsub inter_subset_left⟩)
  have hfeq := le_antisymm hdf (Nat.le_of_dvd (Nat.pos_of_mem_divisors hdd) hfd)
  exact hne' (hfeq.symm ▸ hfe)

end AP272

/- Incidences -/
namespace AP272
open Finset
open scoped Classical

theorem exception_sum {n c : ℕ} {F : Family} (hg : Good n F)
    (hr : ∀ S ∈ F, c ∈ S) :
    ∑ S ∈ F, (exceptions S c).card ≤
      ∑ y ∈ Icc 1 n, ((Nat.dist c y).divisors.card)^2 := by
  let G (y : ℕ) := F.filter (fun S => y ∈ exceptions S c)
  have single (y : ℕ) : (G y).card ≤ ((Nat.dist c y).divisors.card)^2 := by
    have key (S) (hS : S ∈ G y) := by
      obtain ⟨hs,hy⟩ := mem_filter.mp hS
      obtain ⟨hey,hbad⟩ := mem_filter.mp hy
      obtain ⟨hne,hys⟩ := mem_erase.mp hey
      exact trace_code hg hs (hr S hs) hys hne.symm hbad
    choose! f hf ha hb hu using key
    have inj : Set.InjOn f (G y) := by
      intro S hS T hT heq
      obtain ⟨ht,hy⟩ := mem_filter.mp hT
      apply hu S hS T ht (hr T ht) (mem_of_mem_erase (mem_filter.mp hy).1)
      · rw [heq]; exact ha T hT
      · rw [heq]; exact hb T hT
    have hsub : (G y).image f ⊆ (Nat.dist c y).divisors ×ˢ (Nat.dist c y).divisors := by
      intro p hp
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hp
      exact hf S hS
    have h := card_le_card hsub
    rw [card_image_of_injOn inj,card_product] at h
    simpa [sq] using h
  have eq (S) (hS : S ∈ F) :
      (exceptions S c).card = ∑ y ∈ Icc 1 n, if y ∈ exceptions S c then 1 else 0 := by
    have sub : exceptions S c ⊆ Icc 1 n :=
      fun _ hy => hg.1 S hS (mem_of_mem_erase (mem_filter.mp hy).1)
    have he : ((Icc 1 n).filter (fun y => y ∈ exceptions S c)) = exceptions S c :=
      filter_mem_eq_inter.trans (inter_eq_right.mpr sub)
    rw [← sum_filter,he]
    simp
  rw [sum_congr rfl eq,sum_comm]
  refine sum_le_sum (fun y _ => ?_)
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  exact single y

theorem many_exceptions {n c t : ℕ} {F : Family} (hg : Good n F)
    (hr : ∀ S ∈ F, c ∈ S) (he : ∀ S ∈ F, t ≤ (exceptions S c).card) :
    F.card * t ≤ ∑ y ∈ Icc 1 n, ((Nat.dist c y).divisors.card)^2 := by
  have h : (∑ _S ∈ F, t) ≤ ∑ S ∈ F, (exceptions S c).card := sum_le_sum he
  rw [sum_const,smul_eq_mul] at h
  exact h.trans (exception_sum hg hr)

end AP272

/- OnGrid -/
namespace AP272
open Finset

private theorem grid_witness {n c d u : ℕ} {F : Family} {S : Finset ℕ}
    (hg : Good n F) (hr : ∀ T ∈ F, c ∈ T) (hS : S ∈ F) (hc : ¬ AP S)
    (hd : 0 < d) (hgS : ∀ z ∈ S, d ∣ Nat.dist c z)
    (hu : u ∈ S) (hu' : Nat.dist c u = d) :
    ∃ z ∈ S, z ≠ c ∧ ∀ T ∈ F, u ∈ T → z ∈ T → S = T := by
  have hcu : u ≠ c := by unfold Nat.dist at hu'; omega
  have hmin (z : ℕ) (hz : z ∈ S) (hne : z ≠ c) : d ≤ Nat.dist c z :=
    Nat.le_of_dvd (by unfold Nat.dist; omega) (hgS z hz)
  by_contra! h
  apply hc
  have cov (z : ℕ) (hz : z ∈ S) :
      ∃ B ⊆ S, AP B ∧ c ∈ B ∧ u ∈ B ∧ z ∈ B := by
    have aux : ∃ T ∈ F, u ∈ T ∧ z ∈ T ∧ S ≠ T := by
      by_cases he : z = c
      · obtain ⟨T, ht, hut, _, hne⟩ := h u hu hcu
        exact ⟨T, ht, hut, he.symm ▸ hr T ht, hne⟩
      · exact h z hz he
    obtain ⟨T, ht, hut, hzt, hne⟩ := aux
    exact ⟨S ∩ T, inter_subset_left, hg.2 S hS T ht hne,
      mem_inter.mpr ⟨hr S hS, hr T ht⟩, mem_inter.mpr ⟨hu,hut⟩, mem_inter.mpr ⟨hz,hzt⟩⟩
  unfold Nat.dist at hu'
  rcases lt_or_gt_of_ne hcu with hlt | hgt
  · refine closed_ap (a := u) (b := c) ⟨hu, hr S hS, hlt, ?_⟩ ?_
    · intro z hz huz
      by_contra! hzc
      have hh := hmin z hz hzc.ne
      unfold Nat.dist at hh
      omega
    · intro z hz
      obtain ⟨B, hb, hap, hb1, hb2, hb3⟩ := cov z hz
      exact ⟨B, hb, hap, hb2, hb1, hb3⟩
  · refine closed_ap (a := c) (b := u) ⟨hr S hS, hu, hgt, ?_⟩ cov
    intro z hz hcz
    have hh := hmin z hz hcz.ne'
    unfold Nat.dist at hh
    omega

private def grid_pairs (n c d : ℕ) : Finset (ℕ × ℕ) :=
  let K := Icc 1 (n/d)
  ({c-d, c+d} : Finset ℕ) ×ˢ
    (K.image (fun i => c-i*d) ∪ K.image (fun i => c+i*d))

private theorem grid_pairs_card (n c d : ℕ) :
    (grid_pairs n c d).card ≤ 4 * (n/d) := by
  let K := Icc 1 (n/d)
  have hs : ({c-d, c+d} : Finset ℕ).card ≤ 2 := by
    by_cases he : c-d = c+d <;> simp [he]
  have ht : (K.image (fun i => c-i*d) ∪ K.image (fun i => c+i*d)).card ≤ K.card + K.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hk : K.card = n/d := by simp [K, Nat.card_Icc]
  unfold grid_pairs
  rw [card_product]
  exact (Nat.mul_le_mul hs ht).trans_eq (by rw [hk]; ring)

theorem on_grid {n c M : ℕ} {F : Family} (hg : Good n F)
    (hr : ∀ S ∈ F, c ∈ S) (hc : ∀ S ∈ F, ¬ AP S)
    (hgrid : ∀ S ∈ F, ∃ d ∈ Icc 1 M, (∀ z ∈ S, d ∣ Nat.dist c z) ∧
      ∃ u ∈ S, Nat.dist c u = d) :
    F.card ≤ 4 * ∑ d ∈ Icc 1 M, n / d := by
  classical
  let P := (Icc 1 M).biUnion (grid_pairs n c)
  have hp (S : Finset ℕ) (hs : S ∈ F) :
      ∃ p ∈ P, p.1 ∈ S ∧ p.2 ∈ S ∧ ∀ T ∈ F, p.1 ∈ T → p.2 ∈ T → S = T := by
    obtain ⟨d, hd, hdiv, u, hu, hu'⟩ := hgrid S hs
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    obtain ⟨z, hz, hne, hpriv⟩ := grid_witness hg hr hs (hc S hs) hd0 hdiv hu hu'
    refine ⟨(u,z), mem_biUnion.mpr ⟨d, hd, ?_⟩, hu, hz, hpriv⟩
    obtain ⟨i, hi⟩ := hdiv z hz
    have hcn := (mem_Icc.mp (hg.1 S hs (hr S hs))).2
    have hzn := (mem_Icc.mp (hg.1 S hs hz)).2
    rw [Nat.mul_comm] at hi
    unfold Nat.dist at hi hu'
    have hpos : 0 < i := by
      by_contra! hi0
      rw [Nat.eq_zero_of_le_zero hi0, zero_mul] at hi
      omega
    have hik : i ∈ Icc 1 (n/d) :=
      mem_Icc.mpr ⟨hpos, (Nat.le_div_iff_mul_le hd0).mpr (by omega)⟩
    refine mem_product.mpr ⟨?_, ?_⟩
    · change u ∈ ({c-d, c+d} : Finset ℕ)
      rw [mem_insert, mem_singleton]
      omega
    · rcases le_total z c with h | h
      · exact mem_union.mpr (.inl (mem_image.mpr ⟨i, hik, by dsimp; omega⟩))
      · exact mem_union.mpr (.inr (mem_image.mpr ⟨i, hik, by dsimp; omega⟩))
  choose! f hf hf1 hf2 huniq using hp
  have hinj : Set.InjOn f F := by
    intro S hS T hT he
    exact huniq S hS T hT (he.symm ▸ hf1 T hT) (he.symm ▸ hf2 T hT)
  have hle : F.card ≤ P.card := card_le_card_of_injOn f (fun S hS => hf S hS) hinj
  rw [mul_sum]
  exact hle.trans (card_biUnion_le.trans (sum_le_sum (fun d _ => grid_pairs_card n c d)))

end AP272

/- PackCost -/
namespace AP272

theorem pack_cost {n s M L : ℕ} (hL : 1 ≤ L) (hs : L * (2^L).factorial * s ≤ n)
    (hm : s*M ≤ 8*n) :
    L*s*(2*n*(M/(2^L) + (rough (2^L) M).card)) ≤ 50*n^2 := by
  have hpow (k : ℕ) : k + 1 ≤ 2^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  have hdiv : L * (M / 2^L) ≤ M := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.le_of_succ_le (hpow L))).trans
      (Nat.div_mul_le_self M _)
  have hcount : L*s*(M/(2^L) + (rough (2^L) M).card) ≤ 25*n := by
    linarith only [hs, hm, Nat.mul_le_mul_left s hdiv,
      Nat.mul_le_mul_left s (rough_count L M hL)]
  linarith only [Nat.mul_le_mul_left (2*n) hcount]

end AP272

/- GridCost -/
namespace AP272
open Finset

theorem grid_cost {n s M L : ℕ} (hL : 1 ≤ L) (hs : L^2*s ≤ n) (hm : s*M ≤ 8*n) :
    L*s*(∑ d ∈ Icc 1 M, n/d) ≤ 9*n^2 := by
  let U := (Icc 1 M).filter (fun d => d ≤ L)
  let V := (Icc 1 M).filter (fun d => ¬ d ≤ L)
  have hU : U.card ≤ L := by
    have hsub : U ⊆ Icc 1 L := by
      intro d hd
      obtain ⟨hi, hl⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, hl⟩
    have := card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  have hV : V.card ≤ M := by
    have hsub : V ⊆ Icc 1 M := filter_subset _ _
    simpa [Nat.card_Icc] using card_le_card hsub
  have hu : (∑ d ∈ U, n/d) ≤ L*n := by
    calc
      _ ≤ ∑ _d ∈ U, n := sum_le_sum (fun d _ => Nat.div_le_self n d)
      _ = U.card * n := by rw [sum_const, smul_eq_mul]
      _ ≤ L*n := Nat.mul_le_mul_right n hU
  have hv : L*(∑ d ∈ V, n/d) ≤ M*n := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _d ∈ V, n := by
        apply sum_le_sum
        intro d hd
        have hld := lt_of_not_ge (mem_filter.mp hd).2
        exact (Nat.mul_le_mul_right (n/d) hld.le).trans
          (by rw [mul_comm]; exact Nat.div_mul_le_self n d)
      _ = V.card * n := by rw [sum_const, smul_eq_mul]
      _ ≤ M*n := Nat.mul_le_mul_right n hV
  have he : (∑ d ∈ U, n/d) + (∑ d ∈ V, n/d) = ∑ d ∈ Icc 1 M, n/d :=
    sum_filter_add_sum_filter_not _ (fun d => d ≤ L) (fun d => n/d)
  rw [← he]
  linarith only [Nat.mul_le_mul_left (L*s) hu, Nat.mul_le_mul_left s hv,
    Nat.mul_le_mul_right n hs, Nat.mul_le_mul_right n hm]

end AP272

/- Tau -/
namespace AP272
open Finset

private def smallDivs (n r : ℕ) :=
  (Icc 1 n.sqrt).filter (fun d => d ∈ r.divisors)

private lemma tau_square {n r : ℕ} (hr : r ≤ n) :
    r.divisors.card ^ 2 ≤ 4 * n.sqrt * (smallDivs n r).card := by
  let S := smallDivs n r
  have hsub : r.divisors ⊆ S ∪ S.image (fun d => r / d) := by
    intro d hd
    obtain ⟨hdv, hr0⟩ := Nat.mem_divisors.mp hd
    obtain ⟨k, hk⟩ := hdv
    have hm : 0 < d * k := by omega
    have hdpos := Nat.pos_of_mul_pos_left hm
    have hkpos := Nat.pos_of_mul_pos_right hm
    by_cases h : d ≤ n.sqrt
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, h⟩, hd⟩))
    have hs : k ≤ n.sqrt := by
      by_contra! hs
      have h₁ : n < d * d := Nat.sqrt_lt.mp (by omega)
      have h₂ : n < k * k := Nat.sqrt_lt.mp hs
      rcases le_total k d with hkd | hdk
      · have := Nat.mul_le_mul_right k hkd
        omega
      · have := Nat.mul_le_mul_left d hdk
        omega
    have hk' : k ∈ r.divisors :=
      Nat.mem_divisors.mpr ⟨⟨d, hk.trans (Nat.mul_comm _ _)⟩, hr0⟩
    refine mem_union.mpr (Or.inr (mem_image.mpr
      ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hs⟩, hk'⟩, ?_⟩))
    rw [hk, Nat.mul_div_cancel _ (by omega)]
  have h₂ : r.divisors.card ≤ 2*S.card := by
    exact (card_le_card hsub).trans <| (card_union_le _ _).trans <|
      (Nat.add_le_add_left card_image_le _).trans (by omega)
  have hs : S.card ≤ n.sqrt := by
    simpa [S, smallDivs] using
      (card_filter_le (Icc 1 n.sqrt) (fun d => d ∈ r.divisors))
  calc
    _ = r.divisors.card * r.divisors.card := sq _
    _ ≤ (2 * n.sqrt) * (2 * S.card) := Nat.mul_le_mul (by omega) h₂
    _ = _ := by change _ = 4 * n.sqrt * S.card; ring

private lemma tau_fiber {n c d : ℕ} (hc : c ≤ n) (hd : 0 < d) :
    ((Icc 1 n).filter (fun y => d ∈ (Nat.dist c y).divisors)).card ≤ 2 * (n / d) := by
  let I := Icc 1 (n / d)
  have hsub : (Icc 1 n).filter (fun y => d ∈ (Nat.dist c y).divisors) ⊆
      I.image (fun k => c+d*k) ∪ I.image (fun k => c-d*k) := by
    intro y hy
    obtain ⟨hy, hdiv⟩ := mem_filter.mp hy
    have hy' := (mem_Icc.mp hy).2
    obtain ⟨⟨k,hk⟩, hne⟩ := Nat.mem_divisors.mp hdiv
    have hkpos : 0 < d*k := by omega
    have hk' : k ∈ I := by
      refine mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hkpos, (Nat.le_div_iff_mul_le hd).mpr ?_⟩
      rw [Nat.mul_comm, ← hk]
      unfold Nat.dist
      omega
    rcases le_total c y with h | h
    · rw [Nat.dist_eq_sub_of_le h] at hk
      exact mem_union.mpr (Or.inl (mem_image.mpr ⟨k,hk',by omega⟩))
    rw [Nat.dist_eq_sub_of_le_right h] at hk
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨k,hk',by omega⟩))
  have hi : I.card = n / d := by simp [I]
  exact (card_le_card hsub).trans <| (card_union_le _ _).trans <|
    (Nat.add_le_add card_image_le card_image_le).trans (by omega)

private lemma tau_split (n D : ℕ) (hD : 1 ≤ D) :
    (∑ d ∈ Icc 1 n.sqrt, n / d) ≤ D*n + n.sqrt * (n / D) := by
  let I := Icc 1 n.sqrt
  calc
    _ ≤ ∑ d ∈ I, ((if d ≤ D then n else 0) + n / D) := by
      refine sum_le_sum fun d _ => ?_
      by_cases h : d ≤ D
      · rw [ite_eq_left h]
        exact (Nat.div_le_self _ _).trans (Nat.le_add_right _ _)
      rw [ite_eq_right h, zero_add]
      exact (Nat.le_div_iff_mul_le hD).mpr
        ((Nat.mul_le_mul_left _ (show D ≤ d by omega)).trans (Nat.div_mul_le_self n d))
    _ ≤ _ := by
      have hcard : (I.filter (fun d => d ≤ D)).card ≤ D := by
        have hsub : I.filter (fun d => d ≤ D) ⊆ Icc 1 D := by
          intro d hd
          obtain ⟨hd, h⟩ := mem_filter.mp hd
          exact mem_Icc.mpr ⟨(mem_Icc.mp hd).1, h⟩
        simpa using card_le_card hsub
      have hi : I.card = n.sqrt := by simp [I]
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul,
        smul_eq_mul, hi]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right n hcard) _

theorem tau_bound {n c D : ℕ} (hD : 1 ≤ D) (hc : c ∈ Icc 1 n) :
    (∑ y ∈ Icc 1 n, (Nat.dist c y).divisors.card ^ 2) ≤
      8 * n.sqrt * (D*n + n.sqrt * (n / D)) := by
  have hc' := (mem_Icc.mp hc).2
  have hdouble : (∑ y ∈ Icc 1 n, (smallDivs n (Nat.dist c y)).card) =
      ∑ d ∈ Icc 1 n.sqrt, ((Icc 1 n).filter
        (fun y => d ∈ (Nat.dist c y).divisors)).card := by
    unfold smallDivs
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
  calc
    _ ≤ ∑ y ∈ Icc 1 n, 4 * n.sqrt * (smallDivs n (Nat.dist c y)).card := by
      refine sum_le_sum fun y hy => tau_square ?_
      have := (mem_Icc.mp hy).2
      unfold Nat.dist
      omega
    _ ≤ 4 * n.sqrt * (2 * (∑ d ∈ Icc 1 n.sqrt, n / d)) := by
      rw [← mul_sum, hdouble]
      apply Nat.mul_le_mul_left
      rw [mul_sum]
      exact sum_le_sum fun _ hd => tau_fiber hc' (mem_Icc.mp hd).1
    _ ≤ 4 * n.sqrt * (2 * (D*n + n.sqrt * (n / D))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (tau_split n D hD))
    _ = _ := by ring

end AP272

/- TauCost -/
namespace AP272
open Finset

theorem tau_cost {n c D : ℕ} (hD : 1 ≤ D) (hc : c ∈ Icc 1 n) (hn : D^4 ≤ n) :
    D * (∑ y ∈ Icc 1 n, (Nat.dist c y).divisors.card ^ 2) ≤ 16 * n^2 := by
  have hsq : D^2 ≤ n.sqrt := Nat.le_sqrt.mpr (by
    rw [show D^2 * D^2 = D^4 by ring]
    exact hn)
  have ha : D^2 * n.sqrt ≤ n :=
    (Nat.mul_le_mul_right _ hsq).trans (Nat.sqrt_le n)
  have hb : (n / D) * D ≤ n := Nat.div_mul_le_self n D
  apply (Nat.mul_le_mul_left D (tau_bound hD hc)).trans
  calc
    _ = 8 * ((D^2 * n.sqrt) * n + (n.sqrt * n.sqrt) * ((n / D) * D)) := by ring
    _ ≤ 8 * (n * n + n * n) := Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul (Nat.sqrt_le n) hb))
    _ = _ := by ring

end AP272

/- Threshold -/
namespace AP272

theorem threshold {R L s : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (hs : 128*R^2*L ≤ s) :
    ∃ t : ℕ, L ≤ t ∧ 16*t ≤ s ∧ s ≤ 256*R^2*t ∧ (2*(2*t)+1)*R^2 ≤ s/8 := by
  let t := s / (128*R^2)
  have hsq : 1 ≤ R^2 := by nlinarith
  have hpos : 0 < 128*R^2 := by omega
  have hlt : L ≤ t := (Nat.le_div_iff_mul_le hpos).mpr (by rwa [mul_comm])
  have ht := hL.trans hlt
  have hlow : 128*R^2*t ≤ s := by
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  have hbase : R^2 ≤ R^2*t := by simpa only [mul_one] using Nat.mul_le_mul_left (R^2) ht
  refine ⟨t, hlt, ?_, ?_, ?_⟩
  · have hscale := Nat.mul_le_mul_right t hsq
    linarith only [hlow, hscale, Nat.zero_le t]
  · have hrem := Nat.mod_lt s hpos
    have hsum : s % (128*R^2) + 128*R^2*t = s := Nat.mod_add_div _ _
    linarith only [hbase, hrem, hsum]
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
    linarith only [hbase, hlow, Nat.zero_le (R^2*t)]

end AP272

/- FixedRoot -/
namespace AP272
open Finset
open scoped Classical

theorem fixed_root {n c s L : ℕ} {F : Family} (hg : Good n F)
    (hc : c ∈ Icc 1 n) (hr : ∀ S ∈ F, c ∈ S)
    (hf : ∀ S ∈ F, ¬ AP S ∧ s ≤ S.card)
    (hL : 1 ≤ L) (hmin : 128*(2^L)^2*L ≤ s)
    (hsmall : L^2*s ≤ n) (hfac : L*(2^L).factorial*s ≤ n)
    (hn : (256*L*(2^L)^2)^4 ≤ n) :
    L*s*F.card ≤ 110*n^2 := by
  let R : ℕ := 2^L
  let D := 256*L*R^2
  let M := 8*n/s
  have hR : 1 ≤ R := Nat.one_le_pow _ _ (by decide)
  have hD : 1 ≤ D := by unfold D; exact Nat.mul_pos (Nat.mul_pos (by decide) hL) (pow_pos hR _)
  have hm : s*M ≤ 8*n := Nat.mul_div_le _ _
  obtain ⟨t,ht,hts,hst,hpack⟩ := threshold hR hL hmin
  let X := F.filter (fun S => s*t ≤ 8*(conflicts S c).card)
  let Y := F.filter (fun S => t ≤ (exceptions S c).card)
  let Z := F.filter (fun S => Aligned S c M)
  let W := F.filter (fun S => ∃ z ∈ Icc 1 n, ∃ r : Bool, HasPack S c M (s/8) (2*t) z r)
  have bx : L*s*X.card ≤ 8*n^2 := by
    have sub : X ⊆ F := filter_subset _ _
    have b := conflicts_disjoint (restrict_good hg sub) (fun S hS => hr S (sub hS))
    have h : (∑ _S ∈ X, s*t) ≤ ∑ S ∈ X, 8*(conflicts S c).card :=
      sum_le_sum (fun _ hS => (mem_filter.mp hS).2)
    rw [sum_const,smul_eq_mul,← mul_sum] at h
    calc
      _ ≤ t*s*X.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)
      _ = X.card*(s*t) := by ring
      _ ≤ _ := h.trans (Nat.mul_le_mul_left 8 b)
  have by' : L*s*Y.card ≤ 16*n^2 := by
    have sub : Y ⊆ F := filter_subset _ _
    have b := many_exceptions (t := t) (restrict_good hg sub) (fun S hS => hr S (sub hS))
      (fun _ hS => (mem_filter.mp hS).2)
    calc
      _ ≤ L*(256*R^2*t)*Y.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hst)
      _ = D*(Y.card*t) := by unfold D; ring
      _ ≤ _ := (Nat.mul_le_mul_left D b).trans (tau_cost hD hc hn)
  have bz : L*s*Z.card ≤ 36*n^2 := by
    have sub : Z ⊆ F := filter_subset _ _
    have b := on_grid (M := M) (restrict_good hg sub) (fun S hS => hr S (sub hS))
      (fun S hS => (hf S (sub hS)).1) (fun _ hS => (mem_filter.mp hS).2)
    calc
      _ ≤ L*s*(4*∑ d ∈ Icc 1 M, n/d) := Nat.mul_le_mul_left _ b
      _ = 4*(L*s*(∑ d ∈ Icc 1 M, n/d)) := by ring
      _ ≤ 4*(9*n^2) := Nat.mul_le_mul_left 4 (grid_cost hL hsmall hm)
      _ = _ := by ring
  have bw : L*s*W.card ≤ 50*n^2 := by
    have sub : W ⊆ F := filter_subset _ _
    have b := pack_family (M := M) (restrict_good hg sub) (fun S hS => hr S (sub hS))
      hR hpack (fun _ hS => (mem_filter.mp hS).2)
    exact (Nat.mul_le_mul_left (L*s) b).trans (pack_cost hL hfac hm)
  have sub : F ⊆ (X ∪ Y) ∪ (Z ∪ W) := by
    intro S hS
    by_cases hx : s*t ≤ 8*(conflicts S c).card
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨hS,hx⟩))))
    by_cases hy : t ≤ (exceptions S c).card
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨hS,hy⟩))))
    have h := grid_split (hg.1 S hS) (hr S hS) (hf S hS).2 hts
      (lt_of_not_ge hx) (lt_of_not_ge hy)
    exact mem_union.mpr (.inr (mem_union.mpr
      (h.imp (fun z => mem_filter.mpr ⟨hS,z⟩) (fun w => mem_filter.mpr ⟨hS,w⟩))))
  have b := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_union_le X Y) (card_union_le Z W))
  have h := Nat.mul_le_mul_left (L*s) b
  simp only [mul_add] at h
  omega

end AP272

/- Density -/
namespace AP272

open Finset
open scoped Classical

private theorem scaled_gaps {S : Finset ℕ} {n r : ℕ} (hr : 0 < r) (hn : (4*r) ≤ n) (hs : S ⊆ Icc 1 n)
    (hd : n < r * S.card) :
    n ≤ (4*r) * (((Icc 1 n) ×ˢ (Icc 1 (2*r))).filter
      (fun p => Consecutive S p.1 (p.1 + p.2))).card := by
  let T := ((Icc 1 n) ×ˢ (Icc 1 (2*r))).filter
    (fun p => Consecutive S p.1 (p.1 + p.2))
  let B := S \ T.image Prod.fst
  change n ≤ (4*r) * T.card
  have hsep (a b : ℕ) (ha : a ∈ B) (hb : b ∈ B) (hab : a < b) : a + (2*r) < b := by
    by_contra! hba
    obtain ⟨haS, haT⟩ := mem_sdiff.mp ha
    let U := S.filter (a < ·)
    have hbu : b ∈ U := mem_filter.mpr ⟨(mem_sdiff.mp hb).1, hab⟩
    have hu : U.Nonempty := ⟨b, hbu⟩
    let c := U.min' hu
    have hc : c ∈ S ∧ a < c := mem_filter.mp (U.min'_mem hu)
    have hcb : c ≤ b := U.min'_le _ hbu
    apply haT
    refine mem_image.mpr ⟨(a, c - a), mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact mem_product.mpr ⟨hs haS, mem_Icc.mpr (by dsimp; omega)⟩
    · change Consecutive S a (a + (c - a))
      rw [Nat.add_sub_of_le hc.2.le]
      exact ⟨haS, hc.1, hc.2, fun x hx hax => U.min'_le _ (mem_filter.mpr ⟨hx, hax⟩)⟩
  have hB : B.card ≤ n / (2*r) + 1 := by
    suffices B.card ≤ (range (n / (2*r) + 1)).card by simpa using this
    apply card_le_card_of_injOn (fun a => a / (2*r))
    · intro a ha
      have h := (mem_Icc.mp (hs (mem_sdiff.mp ha).1)).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h))
    · intro a ha b hb he
      change a / (2*r) = b / (2*r) at he
      have hpos : 0 < 2*r := by omega
      have h1 := Nat.mod_add_div a (2*r)
      have h2 := Nat.mod_add_div b (2*r)
      have h3 := Nat.mod_lt a hpos
      have h4 := Nat.mod_lt b hpos
      rw [he] at h1
      rcases lt_trichotomy a b with hab | hab | hab
      · have := hsep a b ha hb hab
        omega
      · exact hab
      · have := hsep b a hb ha hab
        omega
  have hS : S.card ≤ B.card + T.card := by
    have hsub : S ⊆ B ∪ T.image Prod.fst := by
      intro a ha
      by_cases h : a ∈ T.image Prod.fst
      · exact mem_union.mpr (.inr h)
      · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨ha, h⟩))
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
  linarith only [hd, hn, Nat.mul_le_mul_left r hS, Nat.mul_le_mul_left r hB,
    Nat.div_mul_le_self n (2*r)]

/-- Variable-density version of Kohlmeyer and Kruer, A Linear Error Bound for Erdős Problem 272, Lemma 4.1. -/
theorem density {n r : ℕ} {F : Family} (hr : 0 < r) (hn : (4*r) ≤ n) (hg : Good n F)
    (hc : ∀ S ∈ F, ¬ AP S) (hd : ∀ S ∈ F, n < r*S.card) :
    F.card ≤ 8*r^2*n := by
  let P := Icc 1 n ×ˢ Icc 1 ((2*r) : ℕ)
  let R (S : Finset ℕ) (p : ℕ × ℕ) := Consecutive S p.1 (p.1+p.2)
  have bound (p : ℕ × ℕ) : (F.filter (fun S => R S p)).card ≤ n := by
    refine fixed_pair (a := p.1) (b := p.1+p.2) ⟨?_,?_⟩ ?_ ?_
    · exact fun S hS => hg.1 S (mem_filter.mp hS).1
    · exact fun S hS T hT => hg.2 S (mem_filter.mp hS).1 T (mem_filter.mp hT).1
    · exact fun S hS => hc S (mem_filter.mp hS).1
    · exact fun _ hS => (mem_filter.mp hS).2
  have he : (∑ S ∈ F, (P.filter (R S)).card) =
      ∑ p ∈ P, (F.filter (fun S => R S p)).card := by
    have counts {α : Type} (S : Finset α) : S.card = ∑ _ ∈ S, (1 : ℕ) := by simp
    simp only [counts, sum_filter]
    exact sum_comm
  have hu : (∑ S ∈ F, (P.filter (R S)).card) ≤ ∑ _ ∈ P, n := by
    rw [he]
    exact sum_le_sum (fun p _ => bound p)
  have hl : (∑ _ ∈ F, n) ≤ ∑ S ∈ F, (4*r) * (P.filter (R S)).card :=
    sum_le_sum (fun S hS => scaled_gaps hr hn (hg.1 S hS) (hd S hS))
  have hp : P.card = n*(2*r) := by simp [P, card_product, Nat.card_Icc]
  rw [sum_const,smul_eq_mul, hp] at hu
  rw [sum_const,smul_eq_mul, ← mul_sum] at hl
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
  exact hl.trans ((Nat.mul_le_mul_left (4*r) hu).trans_eq (by ring))

end AP272

/- IntervalsAP -/
namespace AP272
open Finset

def Outsiders (n a b c : ℕ) (P : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ P, c < p.1 ∧ p.1 ≤ a ∧ n-b ≤ p.2 ∧ p.2 ≤ n

def interior (n c : ℕ) (P : Finset (ℕ × ℕ)) :=
  P.filter (fun p => c+1 < p.1 ∧ p.2 < n)

def fence (p : ℕ × ℕ) : Finset ℕ := {p.1-1,p.2+1}

def reserve (n b c : ℕ) (P : Finset (ℕ × ℕ)) : Family :=
  (interior n c P).image fence ∪ (Icc (n-b+1) n).powersetCard 2

variable {n a b c : ℕ} {P : Finset (ℕ × ℕ)}

lemma lost_intervals (h : Outsiders n a b c P) (hs : 100*(a+b) ≤ n) :
    P.card ≤ (interior n c P).card + 2*n+2 := by
  let X := ({c+1} : Finset ℕ) ×ˢ Icc 0 n
  let Y := Icc 0 n ×ˢ ({n} : Finset ℕ)
  have hX : X.card = n+1 := by simp [X]
  have hY : Y.card = n+1 := by simp [Y]
  have hsub : P ⊆ interior n c P ∪ X ∪ Y := by
    intro p hp
    obtain ⟨hc,ha,_,hn⟩ := h _ hp
    rw [mem_union,mem_union]
    by_cases hx : c+1 < p.1
    · by_cases hy : p.2 < n
      · exact .inl (.inl (mem_filter.mpr ⟨hp,hx,hy⟩))
      · exact .inr (mem_product.mpr ⟨mem_Icc.mpr (by omega),mem_singleton.mpr (by omega)⟩)
    · exact .inl (.inr (mem_product.mpr ⟨mem_singleton.mpr (by omega),
        mem_Icc.mpr (by omega)⟩))
  have h₁ := (card_le_card hsub).trans (card_union_le _ _)
  have h₂ := card_union_le (interior n c P) X
  omega

lemma reserve_size (h : Outsiders n a b c P) (hs : 100*(a+b) ≤ n) :
    (reserve n b c P).card = (interior n c P).card + b.choose 2 := by
  have hi : Set.InjOn fence (interior n c P) := by
    intro p hp q hq he
    obtain ⟨h₁,h₂,h₃,_⟩ := h _ (mem_filter.mp hp).1
    obtain ⟨h₄,h₅,h₆,_⟩ := h _ (mem_filter.mp hq).1
    have hleft : p.1-1 ∈ fence q := he ▸ (show p.1-1 ∈ fence p by simp [fence])
    have hright : p.2+1 ∈ fence q := he ▸ (show p.2+1 ∈ fence p by simp [fence])
    simp only [fence,mem_insert,mem_singleton] at hleft hright
    exact Prod.ext (by omega) (by omega)
  have hd : Disjoint ((interior n c P).image fence) ((Icc (n-b+1) n).powersetCard 2) := by
    apply disjoint_left.mpr
    intro p hp ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have hq' := (h _ (mem_filter.mp hq).1).2.1
    have hx := mem_Icc.mp ((mem_powersetCard.mp ht).1
      (show q.1-1 ∈ fence q by simp [fence]))
    omega
  rw [reserve,card_union_of_disjoint hd,card_image_of_injOn hi,card_powersetCard,
    Nat.card_Icc,show n+1-(n-b+1) = b by omega]

lemma reserve_endpoints {u v : ℕ} (h : Outsiders n a b c P)
    (hp : ({u,v} : Finset ℕ) ∈ reserve n b c P) :
    (u ≤ a ∨ n-b < u) ∧ (v ≤ a ∨ n-b < v) ∧ (n-b < u ∨ n-b < v) := by
  rcases mem_union.mp hp with he|he
  · obtain ⟨q,hq,hf⟩ := mem_image.mp he
    obtain ⟨_,h₁,h₂,_⟩ := h _ (mem_filter.mp hq).1
    have hu : u ∈ fence q := by rw [hf]; simp
    have hv : v ∈ fence q := by rw [hf]; simp
    have hr : q.2+1 ∈ ({u,v} : Finset ℕ) := by rw [← hf]; simp [fence]
    simp only [fence,mem_insert,mem_singleton] at hu hv hr
    omega
  · have hu := mem_Icc.mp ((mem_powersetCard.mp he).1 (show u ∈ ({u,v} : Finset ℕ) by simp))
    have hv := mem_Icc.mp ((mem_powersetCard.mp he).1 (show v ∈ ({u,v} : Finset ℕ) by simp))
    omega

end AP272

/- Frontier -/
namespace AP272
open Finset

def Meets (S : Finset ℕ) (P : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ P, ∃ x ∈ S, p.1 ≤ x ∧ x ≤ p.2

def Spans (c x y : ℕ) (S : Finset ℕ) : Prop :=
  ∃ A ⊆ S, AP A ∧ c ∈ A ∧ x ∈ A ∧ y ∈ A

def AllSpanned (S : Finset ℕ) (c : ℕ) (R : Family) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ c → y ≠ c → x ≠ y →
    ({x,y} : Finset ℕ) ∉ R → Spans c x y S

variable {n a b c t : ℕ} {S : Finset ℕ} {P : Finset (ℕ × ℕ)}

lemma crossing_span (hp : Outsiders n a b c P)
    (hmeet : Meets S P) (hleft : ∃ x ∈ S, c < x ∧ x ≤ n-b)
    (ht : t ∈ S) (hr : n-b < t)
    (hall : AllSpanned S c (reserve n b c P)) :
    ∃ z v : ℕ, c < z ∧ z < v ∧ n-b < v ∧ Spans c z v S := by
  let L := S.filter (fun x => c < x ∧ x ≤ n-b)
  let R := S.filter (fun x => n-b < x)
  obtain ⟨x,hx,h₁,h₂⟩ := hleft
  have hL : L.Nonempty := ⟨x,mem_filter.mpr ⟨hx,h₁,h₂⟩⟩
  have hR : R.Nonempty := ⟨t,mem_filter.mpr ⟨ht,hr⟩⟩
  let z := L.max' hL
  let v := R.min' hR
  have hz : z ∈ L := max'_mem L hL
  have hv : v ∈ R := min'_mem R hR
  obtain ⟨hzS,hcz,hzl⟩ := mem_filter.mp hz
  obtain ⟨hvS,hvr⟩ := mem_filter.mp hv
  refine ⟨z,v,hcz,by omega,hvr,hall z hzS v hvS (by omega) (by omega) (by omega) ?_⟩
  intro h
  rcases mem_union.mp h with hu|hu
  · obtain ⟨p,hp',he⟩ := mem_image.mp hu
    have hpp := (mem_filter.mp hp').1
    obtain ⟨hc,ha,hb,_⟩ := hp p hpp
    have hz' : z ∈ fence p := by rw [he]; simp
    have hv' : v ∈ fence p := by rw [he]; simp
    simp only [fence,mem_insert,mem_singleton] at hz' hv'
    obtain ⟨y,hy,hl,hr'⟩ := hmeet p hpp
    by_cases hyl : y ≤ n-b
    · have hzy : y ≤ z := le_max' L y (mem_filter.mpr ⟨hy,by omega,hyl⟩)
      omega
    · have hvy : v ≤ y := min'_le R y (mem_filter.mpr ⟨hy,by omega⟩)
      omega
  · have := mem_Icc.mp ((mem_powersetCard.mp hu).1 (show z ∈ ({z,v} : Finset ℕ) by simp))
    omega

end AP272

/- Middle -/
namespace AP272
open Finset

theorem middle {c z v : ℕ} {A : Finset ℕ} (ha : AP A) (hc : c ∈ A) (hz : z ∈ A)
    (hv : v ∈ A) (hcz : c < z) (hzv : z < v) :
    ∃ w ∈ A, v + 2*c ≤ 3*w ∧ 3*w ≤ 2*v + c := by
  obtain ⟨a, d, len, _, _, rfl⟩ := ha
  obtain ⟨i, _, rfl⟩ := mem_image.mp hc
  obtain ⟨j, _, rfl⟩ := mem_image.mp hz
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
  have hij : i < j := by
    by_contra! h
    have := Nat.mul_le_mul_right d h
    omega
  have hjk : j < k := by
    by_contra! h
    have := Nat.mul_le_mul_right d h
    omega
  rw [mem_range] at hk
  let q := (i+k)/2
  have hq : q < len := by unfold q; omega
  refine ⟨a + q*d, mem_image.mpr ⟨q, mem_range.mpr hq, rfl⟩, ?_, ?_⟩
  · have hlo : k + 2*i ≤ 3*q := by unfold q; omega
    linarith only [Nat.mul_le_mul_right d hlo]
  · have hhi : 3*q ≤ 2*k + i := by unfold q; omega
    linarith only [Nat.mul_le_mul_right d hhi]

end AP272

/- Neighbour -/
namespace AP272
open Finset

theorem nearest_private {c u : ℕ} {S : Finset ℕ}
    (hs : ¬ AP S) (hc : c ∈ S) (hu : u ∈ S) (hne : u ≠ c)
    (hmin : ∀ z ∈ S, z ≠ c → Nat.dist c u ≤ Nat.dist c z) :
    ∃ t ∈ S, t ≠ c ∧ t ≠ u ∧ ¬ ∃ A ⊆ S, AP A ∧ c ∈ A ∧ u ∈ A ∧ t ∈ A := by
  by_contra! h
  have hpair : AP {c,u} := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨u,c-u,2,by omega,by omega,?_⟩
      simp [range_add_one, Nat.add_sub_of_le hlt.le, pair_comm]
    · refine ⟨c,u-c,2,by omega,by omega,?_⟩
      simp [range_add_one, Nat.add_sub_of_le hlt.le, pair_comm]
  have cov : ∀ t ∈ S, ∃ A ⊆ S, AP A ∧ c ∈ A ∧ u ∈ A ∧ t ∈ A := by
    intro t ht
    by_cases he : t = c ∨ t = u
    · refine ⟨{c,u}, ?_, hpair, by simp, by simp, by simpa using he⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hc
      · rw [mem_singleton.mp hx]
        exact hu
    exact h t ht (fun e => he (.inl e)) (fun e => he (.inr e))
  apply hs
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hcon : Consecutive S u c := by
      refine ⟨hu, hc, hlt, ?_⟩
      intro z hz huz
      by_contra! hzc
      have hnear := hmin z hz hzc.ne
      unfold Nat.dist at hnear
      omega
    apply closed_ap hcon
    intro t ht
    obtain ⟨A,hA,hap,hcA,huA,htA⟩ := cov t ht
    exact ⟨A,hA,hap,huA,hcA,htA⟩
  · have hcon : Consecutive S c u := by
      refine ⟨hc, hu, hlt, ?_⟩
      intro z hz hcz
      have hnear := hmin z hz hcz.ne'
      unfold Nat.dist at hnear
      omega
    exact closed_ap hcon cov

end AP272

/- Spanned -/
namespace AP272
open Finset

private theorem spanned_step {A : Finset ℕ} (h : AP A) :
    ∃ d : ℕ, 0 < d ∧ ∀ x ∈ A, ∀ y ∈ A, x < y →
      x+d ≤ y ∧ x+d ∈ A ∧ y-d ∈ A ∧ d ∣ y-x := by
  obtain ⟨s,d,m,hd,_,rfl⟩ := h
  refine ⟨d, hd, ?_⟩
  intro x hx y hy hxy
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  rw [mem_range] at hj
  have hij : i < j := by
    by_contra! h
    have := Nat.mul_le_mul_right d h
    omega
  have hstep := Nat.mul_le_mul_right d (show i+1 ≤ j by omega)
  rw [Nat.add_mul, one_mul] at hstep
  refine ⟨by omega, ?_, ?_, ?_⟩
  · exact mem_image.mpr ⟨i+1, mem_range.mpr (by omega), by
      rw [Nat.add_mul, one_mul, add_assoc]⟩
  · refine mem_image.mpr ⟨j-1, mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_mul, one_mul]
    omega
  · refine ⟨j-i, ?_⟩
    rw [mul_comm d, Nat.sub_mul]
    omega

theorem spanned_dvd {n a b c u t w : ℕ} {S : Finset ℕ}
    (hs : S ⊆ Finset.Icc 1 n) (hc : c ∈ S) (hu : u ∈ S) (huc : u ≠ c)
    (hmin : ∀ z ∈ S, z ≠ c → Nat.dist c u ≤ Nat.dist c z)
    (huB : u ≤ n-b) (hw : w ∈ S) (hw₁ : c < w) (hwt : w < t) (ht : t ∈ S)
    (hsmall : 100*(a+b) ≤ n) (hca : c ≤ a)
    (hwtap : ∃ A ⊆ S, AP A ∧ c ∈ A ∧ w ∈ A ∧ t ∈ A)
    (hcover : ∀ z ∈ S, z ≠ c → z ≠ u → z ≤ n-b →
      ∃ A ⊆ S, AP A ∧ c ∈ A ∧ u ∈ A ∧ z ∈ A) :
    Nat.dist c u ∣ t-c := by
  obtain ⟨A, hAS, hA, hcA, hwA, htA⟩ := hwtap
  obtain ⟨d, hd, hstep⟩ := spanned_step hA
  obtain ⟨h₁, hnext, _, _⟩ := hstep c hcA w hwA hw₁
  have h₂ := (hstep w hwA t htA hwt).1
  have hfront : c+d ≤ n-b := by
    by_cases hle : c+d ≤ u
    · exact hle.trans huB
    have hcen := mem_Icc.mp (hs hc)
    have htop := mem_Icc.mp (hs ht)
    have hmid := mem_Icc.mp (hs hw)
    omega
  apply dvd_trans _ (hstep c hcA t htA (hw₁.trans hwt)).2.2.2
  by_cases he : c+d = u
  · exact dvd_of_eq (by unfold Nat.dist; omega)
  obtain ⟨B, hBS, hB, hcB, huB', hzB⟩ :=
    hcover (c+d) (hAS hnext) (by omega) he hfront
  obtain ⟨e, he', hbase⟩ := spanned_step hB
  have hedge : Nat.dist c u = e := by
    have hub := mem_Icc.mp (hs hu)
    rcases lt_or_gt_of_ne huc with hlu | hgu
    · obtain ⟨hle, _, hprev, _⟩ := hbase u huB' c hcB hlu
      have hlow := hmin (c-e) (hBS hprev) (by omega)
      unfold Nat.dist at hlow ⊢
      omega
    · obtain ⟨hle, hsucc, _, _⟩ := hbase c hcB u huB' hgu
      have hlow := hmin (c+e) (hBS hsucc) (by omega)
      unfold Nat.dist at hlow ⊢
      omega
  rw [hedge]
  simpa only [Nat.add_sub_cancel_left] using
    (hbase c hcB (c+d) hzB (by omega)).2.2.2

end AP272

/- Divisors -/
namespace AP272
open Finset

private theorem choices_per_tail {n c t : ℕ} (ht : c < t) (hn : t ≤ n) :
    ((Icc 1 n).filter (fun u => u ≠ c ∧ Nat.dist c u ∣ t-c)).card ≤ 4 * n.sqrt := by
  let S := Icc 1 n.sqrt
  let D := S ∪ S.image (fun k => (t-c) / k)
  have hd (d : ℕ) (h : d ∣ t-c) : d ∈ D := by
    obtain ⟨k, hk⟩ := h
    have hm : 0 < d * k := by omega
    have hpos := Nat.pos_of_mul_pos_right hm
    have hdpos := Nat.pos_of_mul_pos_left hm
    by_cases hs : d ≤ n.sqrt
    · exact mem_union.mpr (Or.inl (mem_Icc.mpr ⟨by omega, hs⟩))
    have hk' : k ≤ n.sqrt := by
      by_contra! h'
      have he : n < k * k := Nat.sqrt_lt.mp h'
      have hf : n < d * d := Nat.sqrt_lt.mp (by omega)
      rcases le_total k d with hkd | hdk
      · have := Nat.mul_le_mul_right k hkd
        omega
      · have := Nat.mul_le_mul_left d hdk
        omega
    refine mem_union.mpr (Or.inr (mem_image.mpr ⟨k, mem_Icc.mpr ⟨by omega, hk'⟩, ?_⟩))
    rw [hk, Nat.mul_div_cancel _ (by omega)]
  have hcard : D.card ≤ 2 * n.sqrt := by
    have hs : S.card = n.sqrt := by simp [S]
    exact (card_union_le _ _).trans <|
      (Nat.add_le_add_left card_image_le _).trans (by omega)
  have hsub : (Icc 1 n).filter (fun u => u ≠ c ∧ Nat.dist c u ∣ t-c) ⊆
      D.image (fun d => c+d) ∪ D.image (fun d => c-d) := by
    intro u hu
    have h := hd (Nat.dist c u) (mem_filter.mp hu).2.2
    rcases le_total c u with hcu | huc
    · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨_, h, by
        rw [Nat.dist_eq_sub_of_le hcu]; omega⟩))
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨_, h, by
      rw [Nat.dist_eq_sub_of_le_right huc]; omega⟩))
  exact (card_le_card hsub).trans <| (card_union_le _ _).trans <|
    (Nat.add_le_add card_image_le card_image_le).trans (by omega)

private theorem tail_estimate (b n : ℕ) : b * (4 * n.sqrt) ≤ b.choose 2 + 20*n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [Nat.choose_two_right]
  have hb : b * b ≤ b * (b-1) + b := by
    calc
      _ ≤ b * ((b-1)+1) := Nat.mul_le_mul_left b (by omega)
      _ = _ := by ring
  have hs : 8 * b * n.sqrt ≤ b * (b-1) + 40*n := by
    nlinarith [Nat.sqrt_le n, Nat.sqrt_le_self n,
      sq_nonneg ((b : ℤ) - 4 * n.sqrt - 1)]
  rw [show b * (4 * n.sqrt) = 4 * b * n.sqrt by ring]
  have hmul : 8 * b * n.sqrt = 2 * (4 * b * n.sqrt) := by ring
  omega

theorem bad_pairs {n b c : ℕ} (hc : c ≤ n-b) :
    ((Icc (n-b+1) n).biUnion (fun t =>
      ((Icc 1 n).filter (fun u => u ≠ c ∧ Nat.dist c u ∣ t-c)).image
        (fun u => (u,t)))).card ≤ b.choose 2 + 20*n := by
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (4 * n.sqrt) ?_).trans ?_)
  · intro t ht
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp ht
    exact card_image_le.trans (choices_per_tail (by omega) hhi)
  · rw [smul_eq_mul, Nat.card_Icc]
    exact (Nat.mul_le_mul_right _ (show n + 1 - (n - b + 1) ≤ b by omega)).trans
      (tail_estimate b n)

end AP272

/- Exceptional -/
namespace AP272
open Finset

variable {n a b c : ℕ} {P : Finset (ℕ × ℕ)}

theorem exceptional_code (hs : 100*(a+b) ≤ n) (hca : c ≤ a)
    (hp : Outsiders n a b c P) (hb : ∃ p ∈ P, p.2 = n-b)
    {S : Finset ℕ} (hS : S ⊆ Icc 1 n) (hc : c ∈ S) (hn : ¬ AP S)
    (hm : Meets S P) (hall : AllSpanned S c (reserve n b c P)) :
    ∃ u t : ℕ, u ∈ S ∧ t ∈ S ∧ u ≠ c ∧ n-b < t ∧ Nat.dist c u ∣ t-c ∧
      ¬ Spans c u t S := by
  obtain ⟨p,hpP,hpeq⟩ := hb
  obtain ⟨y,hy,hpy,hyp⟩ := hm p hpP
  have hcy : c < y := (hp _ hpP).1.trans_le hpy
  have hyb : y ≤ n-b := hyp.trans_eq hpeq
  have hne : (S.erase c).Nonempty := ⟨y,mem_erase.mpr ⟨hcy.ne',hy⟩⟩
  obtain ⟨u,hu,hmin⟩ := exists_min_image (S.erase c) (Nat.dist c) hne
  obtain ⟨huc,huS⟩ := mem_erase.mp hu
  have hlo (z) (hz : z ∈ S) (hzc : z ≠ c) : Nat.dist c u ≤ Nat.dist c z :=
    hmin z (mem_erase.mpr ⟨hzc,hz⟩)
  have hub : u ≤ n-b := by
    have hval := hlo y hy hcy.ne'
    unfold Nat.dist at hval
    omega
  obtain ⟨t,ht,htc,htu,hbad⟩ := nearest_private hn hc huS huc hlo
  have hres : ({u,t} : Finset ℕ) ∈ reserve n b c P := by
    by_contra h
    exact hbad (hall u huS t ht huc htc htu.symm h)
  have htb : n-b < t := by
    have := (reserve_endpoints hp hres).2.2
    omega
  refine ⟨u,t,huS,ht,huc,htb,?_,hbad⟩
  obtain ⟨z,v,hcz,hzv,hv,A,hA,ha,hcA,hzA,hvA⟩ :=
    crossing_span hp hm ⟨y,hy,hcy,hyb⟩ ht htb hall
  obtain ⟨w,hw,hwl,hwr⟩ := middle ha hcA hzA hvA hcz hzv
  have hvn := (mem_Icc.mp (hS (hA hvA))).2
  have hw₁ : c < w := by omega
  have hwt : w < t := by omega
  apply spanned_dvd hS hc huS huc hlo hub (hA hw) hw₁ hwt ht hs hca
  · apply hall w (hA hw) t ht hw₁.ne' htc hwt.ne
    intro h
    have := (reserve_endpoints hp h).1
    omega
  intro x hx hxc hxu hxb
  apply hall u huS x hx huc hxc hxu.symm
  intro h
  have := (reserve_endpoints hp h).2.2
  omega

theorem exceptional_bound {F : Family} (hg : Good n F)
    (hs : 100*(a+b) ≤ n) (hca : c ≤ a)
    (hp : Outsiders n a b c P) (hb : ∃ p ∈ P, p.2 = n-b)
    (hf : ∀ S ∈ F, c ∈ S ∧ ¬ AP S ∧ Meets S P ∧ AllSpanned S c (reserve n b c P)) :
    F.card ≤ b.choose 2 + 20*n := by
  classical
  choose! u t hu ht huc htb hd hbad using fun S (hS : S ∈ F) =>
    exceptional_code hs hca hp hb (hg.1 S hS) (hf S hS).1 (hf S hS).2.1
      (hf S hS).2.2.1 (hf S hS).2.2.2
  let f (S : Finset ℕ) := (u S,t S)
  have hi : Set.InjOn f F := by
    intro S hS T hT he
    by_contra hne
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    exact hbad S hS ⟨S ∩ T,inter_subset_left,hg.2 S hS T hT hne,
      mem_inter.mpr ⟨(hf S hS).1,(hf T hT).1⟩,
      mem_inter.mpr ⟨hu S hS,he₁.symm ▸ hu T hT⟩,
      mem_inter.mpr ⟨ht S hS,he₂.symm ▸ ht T hT⟩⟩
  rw [← card_image_of_injOn hi]
  refine le_trans (card_le_card ?_) (bad_pairs (show c ≤ n-b by omega))
  intro q hq
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hq
  have htS := (mem_Icc.mp (hg.1 S hS (ht S hS))).2
  exact mem_biUnion.mpr ⟨t S,mem_Icc.mpr ⟨htb S hS,htS⟩,mem_image.mpr
    ⟨u S,mem_filter.mpr ⟨hg.1 S hS (hu S hS), huc S hS, hd S hS⟩,rfl⟩⟩

end AP272

/- Available -/
namespace AP272
open Finset

theorem available {n c : ℕ} {F A B R : Family} (hg : Good n F)
    (hr : ∀ S ∈ F, c ∈ S) (ha : A ⊆ F) (hb : B ⊆ F) (hd : Disjoint A B)
    (hB : ∀ S ∈ B, ¬ AllSpanned S c R)
    (hR : R ⊆ ((Icc 1 n).erase c).powersetCard 2) :
    (shadow c A \ R).card + B.card + R.card ≤ n.choose 2 := by
  classical
  let U := ((Icc 1 n).erase c).powersetCard 2
  have incl {S : Finset ℕ} (hs : S ∈ F) {p : Finset ℕ} (h : p ⊆ S.erase c)
      (hsize : p.card = 2) : p ∈ U :=
    mem_powersetCard.mpr ⟨h.trans (erase_subset_erase _ (hg.1 S hs)),hsize⟩
  have priv (S : Finset ℕ) (hS : S ∈ B) :
      ∃ p ⊆ S.erase c, p.card = 2 ∧ p ∉ R ∧ ∀ T ∈ F, p ⊆ T → S = T := by
    have he := hB S hS
    unfold AllSpanned at he
    push Not at he
    obtain ⟨x,hx,y,hy,hxc,hyc,hxy,hnr,hns⟩ := he
    refine ⟨{x,y},?_,card_pair hxy,hnr,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact mem_erase.mpr ⟨hxc,hx⟩
      · rw [mem_singleton.mp hz]
        exact mem_erase.mpr ⟨hyc,hy⟩
    intro T hT hsub
    by_contra hne
    exact hns ⟨S ∩ T,inter_subset_left,hg.2 S (hb hS) T hT hne,
      mem_inter.mpr ⟨hr S (hb hS),hr T hT⟩,
      mem_inter.mpr ⟨hx,hsub (by simp)⟩,mem_inter.mpr ⟨hy,hsub (by simp)⟩⟩
  choose! f hf h2 hn hprivate using priv
  have hsub : B.image f ⊆ U \ R := by
    intro p hp
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hp
    exact mem_sdiff.mpr ⟨incl (hb hS) (hf S hS) (h2 S hS),hn S hS⟩
  have hi : Set.InjOn f B := by
    intro S hS T hT he
    apply hprivate S hS T (hb hT)
    rw [he]
    exact (hf T hT).trans (erase_subset _ _)
  have hdis : Disjoint (shadow c A \ R) (B.image f) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hq
    obtain ⟨T,hT,ht⟩ := mem_biUnion.mp (mem_sdiff.mp hp).1
    have he := hprivate S hS T (ha hT) ((mem_powersetCard.mp ht).1.trans (erase_subset _ _))
    exact disjoint_left.mp hd (he.symm ▸ hT) hS
  have hs : shadow c A \ R ⊆ U \ R := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    obtain ⟨T,hT,ht⟩ := mem_biUnion.mp h₁
    exact mem_sdiff.mpr ⟨incl (ha hT) (mem_powersetCard.mp ht).1
      (mem_powersetCard.mp ht).2,h₂⟩
  have hle := card_le_card (union_subset hs hsub)
  rw [card_union_of_disjoint hdis,card_image_of_injOn hi] at hle
  have he : (U \ R).card + R.card = U.card := card_sdiff_add_card_eq_card hR
  have hu : U.card ≤ n.choose 2 := by
    rw [show U = _ from rfl,card_powersetCard]
    exact Nat.choose_le_choose 2 ((card_le_card (erase_subset c (Icc 1 n))).trans
      (by simp [Nat.card_Icc]))
  omega

end AP272

/- SupplyMem -/
namespace AP272

open Finset

private def spanAt (b : Bool) (p : ℕ × ℕ) : ℕ := if b then p.2 else p.1

private theorem same_cover {W : Windows} (f : ℕ × ℕ → ℕ) {q : ℕ × ℕ}
    (hq : q ∈ sameSide (W.sup f)) :
    ∃ p ∈ W, q.1 ∈ Icc 1 (f p) ∧ q.2 ∈ Icc 1 (f p) ∧
      Nat.Coprime q.1 q.2 ∧ q.1 ≠ q.2 := by
  obtain ⟨hq, hcop⟩ := mem_filter.mp hq
  obtain ⟨hi, hj⟩ := mem_product.mp hq
  have hw : W.Nonempty := by
    rcases W.eq_empty_or_nonempty with he | hn
    · have hle := (mem_Icc.mp hi).1.trans (mem_Icc.mp hi).2
      simp [he] at hle
    · exact hn
  obtain ⟨p, hp, he⟩ := exists_mem_eq_sup W hw f
  rw [he] at hi hj
  exact ⟨p, hp, hi, hj, hcop⟩

private theorem cross_cover {W : Windows} {q : ℕ × ℕ} (hq : q ∈ crossing W) :
    ∃ p ∈ W, q.1 ∈ Icc 1 p.1 ∧ q.2 ∈ Icc 1 p.2 ∧ Nat.Coprime q.1 q.2 := by
  obtain ⟨hq, hcop⟩ := mem_filter.mp hq
  obtain ⟨p, hp, hm⟩ := mem_biUnion.mp hq
  exact ⟨p, hp, (mem_product.mp hm).1, (mem_product.mp hm).2, hcop⟩

private theorem supply_cover {W : Windows} {x : Offset} (hx : x ∈ supply W) :
    ∃ p ∈ W, x.2.1 ∈ Icc 1 (spanAt x.1.1 p) ∧ x.2.2 ∈ Icc 1 (spanAt x.1.2 p) ∧
      Nat.Coprime x.2.1 x.2.2 ∧ (x.1.1 = x.1.2 → x.2.1 ≠ x.2.2) := by
  rcases x with ⟨s, q⟩
  simp only [supply, mem_union, mem_product, mem_singleton] at hx
  rcases hx with (((⟨rfl, hq⟩ | ⟨rfl, hq⟩) | ⟨rfl, hq⟩) | ⟨rfl, hq⟩)
  · obtain ⟨p, hp, hi, hj, hcop, hne⟩ := same_cover Prod.fst hq
    exact ⟨p, hp, hi, hj, hcop, fun _ => hne⟩
  · obtain ⟨p, hp, hi, hj, hcop, hne⟩ := same_cover Prod.snd hq
    exact ⟨p, hp, hi, hj, hcop, fun _ => hne⟩
  · obtain ⟨p, hp, hi, hj, hcop⟩ := cross_cover hq
    exact ⟨p, hp, hi, hj, hcop, by simp⟩
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
    obtain ⟨p, hp, hi, hj, hcop⟩ := cross_cover hy
    exact ⟨p, hp, hj, hi, hcop.symm, by simp⟩

private theorem endpoint_mem {c d i : ℕ} {p : ℕ × ℕ} {b : Bool}
    (hd : 0 < d) (hp : p.1*d < c) (hi : i ∈ Icc 1 (spanAt b p)) :
    Valid c d b i ∧ place c d b i ∈ (win c d p.1 p.2).erase c := by
  obtain ⟨hip, hu⟩ := mem_Icc.mp hi
  have hpos := Nat.mul_pos hip hd
  cases b
  · change i ≤ p.1 at hu
    have hle := (Nat.mul_le_mul_right d hu).trans hp.le
    refine ⟨⟨hip, fun _ => hle⟩, mem_erase.mpr ⟨?_, mem_union.mpr (.inl ?_)⟩⟩
    · change c - i*d ≠ c
      omega
    · exact mem_image.mpr ⟨i, mem_Icc.mpr ⟨Nat.zero_le _, hu⟩, rfl⟩
  · change i ≤ p.2 at hu
    refine ⟨⟨hip, by simp⟩, mem_erase.mpr ⟨?_, mem_union.mpr (.inr ?_)⟩⟩
    · change c + i*d ≠ c
      omega
    · exact mem_image.mpr ⟨i, mem_Icc.mpr ⟨Nat.zero_le _, hu⟩, rfl⟩

theorem supply_mem {c d : ℕ} {A : Family} {W : Windows} (hd : 0 < d)
    (h : Realized c d A W) {x : Offset} (hx : x ∈ supply W) :
    CodeOK c d x ∧ (pack (ends c d x)).1 ∈ shadow c A := by
  obtain ⟨p, hp, hi, hj, hcop, hne⟩ := supply_cover hx
  obtain ⟨hlt, hw⟩ := h p hp
  obtain ⟨hvi, hmi⟩ := endpoint_mem hd hlt hi
  obtain ⟨hvj, hmj⟩ := endpoint_mem hd hlt hj
  have hok : CodeOK c d x := ⟨hd, hvi, hvj, hcop, hne⟩
  refine ⟨hok, mem_biUnion.mpr ⟨_, hw, mem_powersetCard.mpr ⟨?_, ?_⟩⟩⟩
  · intro y hy
    change y ∈ ({(ends c d x).1, (ends c d x).2} : Finset ℕ) at hy
    rw [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hmi
    · exact hmj
  · simp [pack, ends_ne hok]

end AP272

/- Exterior -/
namespace AP272
open Finset

def edge (n a b : ℕ) : Finset ℕ :=
  Icc 1 a ∪ Icc (n-b+1) n

def exterior (n a b c d : ℕ) (W : Windows) : Finset Offset :=
  (supply W).filter (fun x =>
    (ends c d x).1 ∈ edge n a b ∧ (ends c d x).2 ∈ edge n a b ∧
      (n-b < (ends c d x).1 ∨ n-b < (ends c d x).2))

private theorem exterior_on_grid {c d : ℕ} {A : Family} {W : Windows} (hd : 0 < d)
    (h : Realized c d A W) {x : Offset} (hx : x ∈ supply W)
    {y : ℕ} (hy : y ∈ (pack (ends c d x)).1) :
    y % d = c % d ∧ y ≤ c + W.sup Prod.snd * d := by
  let B := W.image (fun p => win c d p.1 p.2)
  have hb : Realized c d B W :=
    fun p hp => ⟨(h p hp).1, mem_image.mpr ⟨p, hp, rfl⟩⟩
  obtain ⟨T, ht, hpair⟩ := mem_biUnion.mp (supply_mem hd hb hx).2
  have hyt := (mem_erase.mp ((mem_powersetCard.mp hpair).1 hy)).2
  obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
  rcases mem_union.mp hyt with hl | hr
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hl
    have hle := (Nat.mul_le_mul_right d (mem_Icc.mp hi).2).trans (h p hp).1.le
    have he := Nat.add_mul_mod_self_right (c-i*d) i d
    rw [Nat.sub_add_cancel hle] at he
    exact ⟨he.symm, (Nat.sub_le _ _).trans (Nat.le_add_right _ _)⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
    have hle : i ≤ W.sup Prod.snd := (mem_Icc.mp hi).2.trans (le_sup (f := Prod.snd) hp)
    exact ⟨Nat.add_mul_mod_self_right _ _ _, Nat.add_le_add_left (Nat.mul_le_mul_right d hle) _⟩

private theorem block_card {u v d R : ℕ} (hd : 0 < d) (hu : u ≤ v)
    (hw : 20*v ≤ 20*u + R*d) : 20 * (Icc (u/d) (v/d)).card ≤ R + 40 := by
  have hq : u/d ≤ v/d := Nat.div_le_div_right hu
  have he : (Icc (u/d) (v/d)).card + u/d = v/d + 1 := by
    rw [Nat.card_Icc]
    omega
  have hlo : u < (u/d + 1)*d := by
    have hr := Nat.mod_lt u hd
    have hdiv := Nat.mod_add_div u d
    nlinarith only [hr, hdiv]
  have hhi := Nat.div_mul_le_self v d
  apply Nat.le_of_mul_le_mul_right _ hd
  have hmul : ((Icc (u/d) (v/d)).card + u/d)*d = (v/d + 1)*d :=
    congrArg (fun k : ℕ => k*d) he
  linarith only [hlo, hhi, hw, hmul, hd]

private theorem final_card (t R : ℕ) (ht : 10 * t ≤ R + 40) :
    72 * (t * t) ≤ R^2 + 10000 := by
  have hs := Nat.mul_le_mul ht ht
  zify at hs ⊢
  nlinarith only [hs, sq_nonneg (7 * (R : ℤ) - 720)]

theorem exterior_card {n a b c d : ℕ} {A : Family} {W : Windows}
    (hd : 0 < d) (hc : c ≤ a) (hsmall : 100 * (a + b) ≤ n)
    (h : Realized c d A W) :
    72 * (exterior n a b c d W).card ≤ (W.sup Prod.snd)^2 + 10000 := by
  let R := W.sup Prod.snd
  let E := exterior n a b c d W
  change 72 * E.card ≤ R^2 + 10000
  rcases E.eq_empty_or_nonempty with hem | ⟨x, hx⟩
  · simp [hem]
  have hreach : n-b < c + R*d := by
    obtain ⟨hx, _, _, hor⟩ := mem_filter.mp hx
    rcases hor with hl | hr
    · exact hl.trans_le (exterior_on_grid hd h hx (y := (ends c d x).1) (by simp [pack])).2
    · exact hr.trans_le (exterior_on_grid hd h hx (y := (ends c d x).2) (by simp [pack])).2
  let Y := (edge n a b).filter (fun y => y % d = c % d)
  have hY : 10 * Y.card ≤ R + 40 := by
    let Q := Icc (0/d) (a/d) ∪ Icc ((n-b)/d) (n/d)
    have hi : Y.card ≤ Q.card := by
      apply card_le_card_of_injOn (fun y => y / d)
      · intro y hy
        rcases mem_union.mp (mem_filter.mp hy).1 with hl | hr
        · exact mem_union.mpr (.inl (mem_Icc.mpr ⟨Nat.div_le_div_right (Nat.zero_le _),
            Nat.div_le_div_right (mem_Icc.mp hl).2⟩))
        · obtain ⟨hu, hv⟩ := mem_Icc.mp hr
          exact mem_union.mpr (.inr (mem_Icc.mpr ⟨Nat.div_le_div_right (by omega),
            Nat.div_le_div_right hv⟩))
      · intro y hy z hz he
        have hm := (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
        change y / d = z / d at he
        calc
          y = y%d + d*(y/d) := (Nat.mod_add_div _ _).symm
          _ = z%d + d*(z/d) := by rw [hm, he]
          _ = z := Nat.mod_add_div _ _
    have hsum := hi.trans (card_union_le _ _)
    have hl := block_card (R := R) hd (Nat.zero_le a) (by omega)
    have hr := block_card (R := R) hd (Nat.sub_le n b) (by omega)
    omega
  have hE : E.card ≤ (Y ×ˢ Y).card := by
    apply card_le_card_of_injOn (ends c d)
    · intro y hy
      obtain ⟨hy, hl, hr, _⟩ := mem_filter.mp hy
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hl,
        (exterior_on_grid hd h hy (y := (ends c d y).1) (by simp [pack])).1⟩,
        mem_filter.mpr ⟨hr, (exterior_on_grid hd h hy (y := (ends c d y).2) (by simp [pack])).1⟩⟩
    · intro y hy z hz he
      exact (ends_inj (supply_mem hd h (mem_filter.mp hy).1).1
        (supply_mem hd h (mem_filter.mp hz).1).1 he).2
  rw [card_product] at hE
  exact (Nat.mul_le_mul_left 72 hE).trans (final_card _ _ hY)

end AP272

/- SupplyCount -/
namespace AP272
open Finset

private theorem supply_card_formula (W : Windows) :
    (supply W).card = (sameSide (W.sup Prod.fst)).card +
      (sameSide (W.sup Prod.snd)).card + (crossing W).card + (crossing W).card := by
  have hs : Function.Injective (Prod.swap : ℕ × ℕ → ℕ × ℕ) := by
    intro a b h
    exact congrArg Prod.swap h
  unfold supply
  rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
  · simp only [card_product, card_singleton, one_mul, card_image_of_injective _ hs]
  all_goals
    simp only [disjoint_union_left, disjoint_product]
    simp

private theorem same_side_count (L : ℕ) :
    37*L^2 ≤ 72*((sameSide L).card + L) := by
  let D := Icc 1 L ×ˢ Icc 1 L
  have hp : ∀ x ∈ D, 0 < x.1 ∧ 0 < x.2 := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := mem_product.mp hx
    exact ⟨(mem_Icc.mp h₁).1, (mem_Icc.mp h₂).1⟩
  have hd : ∀ x ∈ D, ∀ y : ℕ × ℕ, 0 < y.1 → 0 < y.2 →
      y.1 ≤ x.1 → y.2 ≤ x.2 → y ∈ D := by
    intro x hx y h₁ h₂ h₃ h₄
    obtain ⟨h₅, h₆⟩ := mem_product.mp hx
    exact mem_product.mpr
      ⟨mem_Icc.mpr ⟨h₁, h₃.trans (mem_Icc.mp h₅).2⟩,
       mem_Icc.mpr ⟨h₂, h₄.trans (mem_Icc.mp h₆).2⟩⟩
  have hsubset : D.filter (fun p => Nat.Coprime p.1 p.2) ⊆
      sameSide L ∪ (Icc 1 L).image (fun i => (i,i)) := by
    rintro ⟨a,b⟩ h
    obtain ⟨hx, hc⟩ := mem_filter.mp h
    rw [mem_union]
    by_cases he : a = b
    · subst b
      exact Or.inr (mem_image.mpr ⟨a, (mem_product.mp hx).1, rfl⟩)
    · exact Or.inl (mem_filter.mpr ⟨hx, hc, he⟩)
  have hcard : D.card = L^2 := by simp [D, pow_two]
  rw [← hcard]
  refine (primitive_count D hp hd).trans (Nat.mul_le_mul_left _ ?_)
  refine (card_le_card hsubset).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  exact card_image_le.trans (by simp)

private theorem bound_from_sides (l r d a b c w : ℕ)
    (hl : 37*l^2 ≤ 72*(a+l)) (hr : 37*r^2 ≤ 72*(b+r))
    (hc : 37*d ≤ 72*c) (hd : d ≤ l*r) (hw : w ≤ d+l+r+1) :
    2*w ≤ a+b+c+c+1000 := by
  zify at *
  linarith only [hl, hr, hc, hd, hw, sq_nonneg ((l : ℤ) - r),
    sq_nonneg ((l : ℤ) - 54), sq_nonneg ((r : ℤ) - 54)]

theorem supply_count (W : Windows) : 2*W.card ≤ (supply W).card + 1000 := by
  rw [supply_card_formula]
  exact bound_from_sides _ _ _ _ _ _ _ (same_side_count _) (same_side_count _)
    (primitive_count (down W) (down_pos W) (down_closed W)) (down_le W) (down_count W)

theorem supply_surplus (W : Windows) :
    144 * W.card + (W.sup Prod.fst)^2 + (W.sup Prod.snd)^2 ≤
      72 * (supply W).card + 24000 := by
  rw [supply_card_formula]
  have hl := same_side_count (W.sup Prod.fst)
  have hr := same_side_count (W.sup Prod.snd)
  have hc : 37*(down W).card ≤ 72*(crossing W).card :=
    primitive_count (down W) (down_pos W) (down_closed W)
  have hd := down_le W
  have hw := down_count W
  zify at *
  linarith only [hl,hr,hc,hd,hw,
    sq_nonneg (((W.sup Prod.fst : ℕ) : ℤ) - ((W.sup Prod.snd : ℕ) : ℤ)),
    sq_nonneg (((W.sup Prod.fst : ℕ) : ℤ) - 108),
    sq_nonneg (((W.sup Prod.snd : ℕ) : ℤ) - 108)]

end AP272

/- Reserve -/
namespace AP272
open Finset

-- Bounds on the available pairs work for any excluded family R.
lemma selected_capacity {n c : ℕ} (P : Family) (X : ℕ → Finset Offset)
    (hsize : ∀ p ∈ P, p.card = 2)
    (hmem : ∀ d ∈ Icc 1 n, ∀ x ∈ X d,
      CodeOK c d x ∧ (pack (ends c d x)).1 ∈ P) :
    (∑ d ∈ Icc 1 n, (X d).card) ≤ 2 * P.card := by
  let U := (Icc 1 n).sigma X
  let f (p : Σ _ : ℕ, Offset) := pack (ends c p.1 p.2)
  have hi : Set.InjOn f U := by
    rintro ⟨d,x⟩ hx ⟨e,y⟩ hy he
    obtain ⟨hd,hx⟩ := mem_sigma.mp hx
    obtain ⟨he',hy⟩ := mem_sigma.mp hy
    have hs : ends c d x = ends c e y := pack_inj he
    obtain ⟨hde,hxy⟩ := ends_inj (hmem d hd x hx).1 (hmem e he' y hy).1 hs
    rw [hde,hxy]
  have sub : U.image f ⊆ P.biUnion (fun p => ({p} : Finset (Finset ℕ)) ×ˢ p) := by
    intro q hq
    obtain ⟨⟨d,x⟩,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨hd,hx⟩ := mem_sigma.mp hp
    refine mem_biUnion.mpr ⟨_,(hmem d hd x hx).2,?_⟩
    simp [f,pack]
  have hs := (card_le_card sub).trans card_biUnion_le
  have he (p) (hp : p ∈ P) : (({p} : Finset (Finset ℕ)) ×ˢ p).card = 2 := by
    simpa using hsize p hp
  rw [card_image_of_injOn hi,card_sigma,sum_congr rfl he,sum_const,smul_eq_mul,mul_comm] at hs
  exact hs

theorem after_reserve {n c : ℕ} {A : Family} (hn : 0 < n)
    (hA : ∀ S ∈ A, S ⊆ Icc 1 n ∧ AP S ∧ c ∈ S)
    (R : Family)
    (loss : ∀ d ∈ Icc 1 n, ∀ W : Windows, Realized c d A W →
      72 * ((supply W).filter (fun x => (pack (ends c d x)).1 ∈ R)).card ≤
        (W.sup Prod.snd)^2 + 10000) :
    A.card ≤ (shadow c A \ R).card + 250*n := by
  obtain ⟨W,hW,hw⟩ := windows_for hn hA
  let X (d : ℕ) := (supply (W d)).filter (fun x => (pack (ends c d x)).1 ∉ R)
  have hmem (d) (hd : d ∈ Icc 1 n) (x) (hx : x ∈ X d) :
      CodeOK c d x ∧ (pack (ends c d x)).1 ∈ shadow c A \ R := by
    obtain ⟨hp,hr⟩ := mem_filter.mp hx
    obtain ⟨hc,hs⟩ := supply_mem (mem_Icc.mp hd).1 (hW d hd) hp
    exact ⟨hc,mem_sdiff.mpr ⟨hs,hr⟩⟩
  have size (p) (hp : p ∈ shadow c A \ R) : p.card = 2 := by
    obtain ⟨S,_,hs⟩ := mem_biUnion.mp (mem_sdiff.mp hp).1
    exact (mem_powersetCard.mp hs).2
  have hcap := selected_capacity _ X size hmem
  have point (d) (hd : d ∈ Icc 1 n) : 2*(W d).card ≤ (X d).card + 500 := by
    have hl := loss d hd (W d) (hW d hd)
    have hs := supply_surplus (W d)
    have hh : ((supply (W d)).filter (fun x => (pack (ends c d x)).1 ∈ R)).card +
        (X d).card = (supply (W d)).card :=
      card_filter_add_card_filter_not (fun x => (pack (ends c d x)).1 ∈ R)
    omega
  have hl := sum_le_sum point
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Icc] at hl
  omega

end AP272

/- InteriorAP -/
namespace AP272
open Finset

theorem reserve_subset {n a b c : ℕ} {P : Finset (ℕ × ℕ)}
    (hc : c ≤ a) (hs : 100*(a+b) ≤ n) (hp : Outsiders n a b c P) (hc0 : 0 < c) :
    reserve n b c P ⊆ ((Icc 1 n).erase c).powersetCard 2 := by
  intro T ht
  rcases mem_union.mp ht with hf | hr
  · obtain ⟨p, hpi, rfl⟩ := mem_image.mp hf
    obtain ⟨hP, hl, hu⟩ := mem_filter.mp hpi
    obtain ⟨_, ha, hb, _⟩ := hp p hP
    have hne : p.1 - 1 ≠ p.2 + 1 := by omega
    refine mem_powersetCard.mpr ⟨?_, by simp [fence, hne]⟩
    intro y hy
    simp only [fence, mem_insert, mem_singleton] at hy
    rw [mem_erase, mem_Icc]
    omega
  · obtain ⟨ht, hcard⟩ := mem_powersetCard.mp hr
    refine mem_powersetCard.mpr ⟨?_, hcard⟩
    intro y hy
    have := mem_Icc.mp (ht hy)
    rw [mem_erase, mem_Icc]
    omega

theorem after_intervals {n a b c : ℕ} {A : Family} {P : Finset (ℕ × ℕ)} (hn : 0 < n)
    (hA : ∀ S ∈ A, S ⊆ Icc 1 n ∧ AP S ∧ c ∈ S) (hc : c ≤ a)
    (hs : 100*(a+b) ≤ n) (hp : Outsiders n a b c P) :
    A.card ≤ (shadow c A \ reserve n b c P).card + 250*n := by
  refine after_reserve hn hA _ ?_
  intro d hd W hw
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  refine le_trans (Nat.mul_le_mul_left 72 (card_le_card ?_)) (exterior_card hd0 hc hs hw)
  intro x hx
  obtain ⟨hx, hr⟩ := mem_filter.mp hx
  obtain ⟨T, ht, hpair⟩ := mem_biUnion.mp (supply_mem hd0 hw hx).2
  have hsub := (mem_powersetCard.mp hpair).1.trans ((erase_subset _ _).trans (hA T ht).1)
  have hem (y : ℕ) (hy : y ∈ (pack (ends c d x)).1) (he : y ≤ a ∨ n-b < y) :
      y ∈ edge n a b := by
    have := mem_Icc.mp (hsub hy)
    rw [edge, mem_union, mem_Icc, mem_Icc]
    omega
  obtain ⟨hl, hu, hor⟩ := reserve_endpoints hp
    (u := (ends c d x).1) (v := (ends c d x).2) hr
  exact mem_filter.mpr ⟨hx, hem _ (by simp [pack]) hl, hem _ (by simp [pack]) hu, hor⟩

end AP272

/- LongCore -/
namespace AP272
open Finset
open scoped Classical

/-- Star members plus all outsider intervals, with the shortest right endpoint attained. -/
theorem long_core {n a b c : ℕ} {P : Finset (ℕ × ℕ)} {F : Family}
    (hg : Good n F) (hc : 0 < c) (hca : c ≤ a) (hs : 100*(a+b) ≤ n)
    (hp : Outsiders n a b c P) (hb : ∃ p ∈ P, p.2 = n-b)
    (hr : ∀ S ∈ F, c ∈ S) (hm : ∀ S ∈ F, Meets S P) :
    F.card + P.card ≤ n.choose 2 + 274*n := by
  let A := F.filter AP
  let B := F.filter (fun S => ¬ AP S)
  let R := reserve n b c P
  let E := B.filter (fun S => AllSpanned S c R)
  let U := B.filter (fun S => ¬ AllSpanned S c R)
  have ha : A ⊆ F := filter_subset _ _
  have hB : B ⊆ F := filter_subset _ _
  have hE : E ⊆ F := (filter_subset _ _).trans hB
  have hU : U ⊆ F := (filter_subset _ _).trans hB
  have hdis : Disjoint A U := by
    exact disjoint_left.mpr (fun _ h₁ h₂ =>
      (mem_filter.mp (mem_filter.mp h₂).1).2 (mem_filter.mp h₁).2)
  have he : E.card ≤ b.choose 2 + 20*n := by
    apply exceptional_bound (restrict_good hg hE) hs hca hp hb
    intro S hS
    exact ⟨hr S (hE hS),(mem_filter.mp (mem_filter.mp hS).1).2,hm S (hE hS),
      (mem_filter.mp hS).2⟩
  have hav := available hg hr ha hU hdis
    (fun _ h => (mem_filter.mp h).2) (reserve_subset hca hs hp hc)
  have hn : 0 < n := by omega
  have hap := after_intervals (A := A) hn
    (fun S hS => ⟨hg.1 S (ha hS),(mem_filter.mp hS).2,hr S (ha hS)⟩) hca hs hp
  have h₁ : A.card + B.card = F.card := card_filter_add_card_filter_not AP
  have h₂ : E.card + U.card = B.card :=
    card_filter_add_card_filter_not (fun S => AllSpanned S c R)
  have h₃ := reserve_size hp hs
  have h₄ := lost_intervals hp hs
  unfold R at hav
  omega

end AP272

/- OneStep -/
namespace AP272

open Finset

private theorem four_mul_bound (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b)]

theorem one_step {n d : ℕ} {F : Family} (hg : Good n F) (hd : 0 < d)
    (hf : ∀ S ∈ F, ∃ a m : ℕ, 0 < m ∧ S = (range m).image (fun j => a + j*d)) :
    4 * F.card ≤ (n / d + 2)^2 := by
  classical
  rcases F.eq_empty_or_nonempty with h | hF
  · simp [h]
  choose! a m hm he using hf
  let L (S : Finset ℕ) := a S / d
  let R (S : Finset ℕ) := L S + (m S - 1)
  have hcommon (S : Finset ℕ) (hS : S ∈ F) (T : Finset ℕ) (hT : T ∈ F) :
      ∃ i j : ℕ, i < m S ∧ j < m T ∧ a S + i*d = a T + j*d := by
    by_cases hst : S = T
    · subst T
      exact ⟨0, 0, hm S hS, hm S hS, rfl⟩
    obtain ⟨x, e, k, _, hk, h⟩ := hg.2 S hS T hT hst
    have hx : x ∈ S ∩ T := by
      rw [h]
      exact mem_image.mpr ⟨0, mem_range.mpr hk, by simp⟩
    obtain ⟨hs, ht⟩ := mem_inter.mp hx
    rw [he S hS] at hs
    rw [he T hT] at ht
    obtain ⟨i, hi, hix⟩ := mem_image.mp hs
    obtain ⟨j, hj, hjx⟩ := mem_image.mp ht
    exact ⟨i, j, mem_range.mp hi, mem_range.mp hj, hix.trans hjx.symm⟩
  have hgrid (S T : Finset ℕ) (i j : ℕ) (h : a S + i*d = a T + j*d) :
      L S + i = L T + j := by
    have hq := congrArg (fun k : ℕ => k / d) h
    simpa only [Nat.add_mul_div_right _ _ hd] using hq
  have hR (S : Finset ℕ) (hS : S ∈ F) : R S ≤ n / d := by
    have hx : a S + (m S - 1)*d ∈ S := by
      have hi : m S - 1 < m S := Nat.sub_lt (hm S hS) (by decide)
      have hlast : a S + (m S - 1)*d ∈ (range (m S)).image (fun j => a S + j*d) :=
        mem_image.mpr ⟨m S - 1, mem_range.mpr hi, rfl⟩
      rw [← he S hS] at hlast
      exact hlast
    have hx' : (a S + (m S - 1)*d) / d ≤ n / d :=
      Nat.div_le_div_right (mem_Icc.mp (hg.1 S hS hx)).2
    rwa [Nat.add_mul_div_right _ _ hd] at hx'
  obtain ⟨U, hU, hmax⟩ := exists_max_image F L hF
  have hmid (S : Finset ℕ) (hS : S ∈ F) : L U ≤ R S := by
    obtain ⟨i, j, hi, _, h⟩ := hcommon S hS U hU
    have := hgrid S U i j h
    unfold R
    omega
  have hc : F.card ≤ ((range (L U + 1)) ×ˢ Icc (L U) (n / d)).card := by
    apply card_le_card_of_injOn (fun S => (L S, R S))
    · intro S hS
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hmax S hS)),
        mem_Icc.mpr ⟨hmid S hS, hR S hS⟩⟩
    · intro S hS T hT h
      have hl : L S = L T := congrArg Prod.fst h
      have hr : R S = R T := congrArg Prod.snd h
      obtain ⟨i, j, _, _, hij⟩ := hcommon S hS T hT
      have hidx := hgrid S T i j hij
      have heq : i = j := by omega
      rw [heq] at hij
      have ha := Nat.add_right_cancel hij
      have hlen : m S = m T := by
        have := hm S hS
        have := hm T hT
        unfold R at hr
        omega
      exact (he S hS).trans (by rw [ha, hlen]; exact (he T hT).symm)
  rw [card_product, card_range, Nat.card_Icc] at hc
  have hle := (hmid U hU).trans (hR U hU)
  have hsum : L U + 1 + (n / d + 1 - L U) = n / d + 2 := by omega
  exact (Nat.mul_le_mul_left 4 hc).trans
    ((four_mul_bound _ _).trans (by rw [hsum]))

end AP272

/- StepSum -/
namespace AP272
open Finset

-- The potential at d is floor(2n²/(2d+1)). Its drop pays for the next square.
private theorem step_drop (n d : ℕ) :
    (n / (d + 1))^2 + 2*n^2 / (2*(d+1)+1) ≤ 2*n^2 / (2*d+1) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*d+1)).mpr
  apply le_of_mul_le_mul_right _ (by omega : 0 < 2*(d+1)+1)
  have hsq := Nat.pow_le_pow_left (Nat.div_mul_le_self n (d+1)) 2
  have hrest := Nat.mul_le_mul_right (2*d+1)
    (Nat.div_mul_le_self (2*n^2) (2*(d+1)+1))
  linarith only [hsq, hrest, Nat.zero_le ((n / (d+1))^2)]

private theorem partial_square_sum (n k : ℕ) :
    3 * (∑ d ∈ Icc 1 (k+1), (n / d)^2) + 3 * (2*n^2 / (2*(k+1)+1)) ≤ 5*n^2 := by
  induction k with
  | zero =>
    rw [Finset.Icc_self, sum_singleton, Nat.div_one]
    omega
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k.succ + 1)]
    have hd := step_drop n (k+1)
    omega

theorem step_sum (n : ℕ) :
    100 * (∑ d ∈ Finset.Icc 1 n, (n / d + 2)^2) ≤ 167*n^2 + 500000*n := by
  have hs : 3 * (∑ d ∈ Icc 1 n, (n / d)^2) ≤ 5*n^2 := by
    cases n with
    | zero => simp
    | succ k => exact (Nat.le_add_right _ _).trans (partial_square_sum (k+1) k)
  have term (x : ℕ) : 500 * (x+2)^2 ≤ 501*x^2 + 1002000 := by
    zify
    nlinarith [sq_nonneg ((x : ℤ) - 1000)]
  have ht := Finset.sum_le_sum (s := Icc 1 n) (fun d _ => term (n / d))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Nat.card_Icc, smul_eq_mul] at ht
  omega

end AP272

/- Sparse -/
namespace AP272

theorem progression_bound {n : ℕ} {F : Family} (hn : 0 < n)
    (hg : Good n F) (ha : ∀ S ∈ F, AP S) :
    400*F.card ≤ 167*n^2 + 500000*n := by
  have hb := group_bound hn hg ha (fun _ hd _ hG hstep =>
    one_step hG (Finset.mem_Icc.mp hd).1 hstep)
  have hs := step_sum n
  omega

theorem many_small {n : ℕ} {F : Family} (hg : Good n F)
    (hn : 1000000 ≤ n) (hl : n^2 ≤ 2*F.card) :
    n^2 ≤ 14 * (small n F).card :=
  sparse_reduction hg hn hl (fun _ hG ha => progression_bound (by omega) hG ha)

end AP272

/- Common -/
namespace AP272
open Finset
open scoped Classical

theorem progression_shadow {n c : ℕ} {A : Family} (hn : 0 < n)
    (hA : ∀ S ∈ A, S ⊆ Icc 1 n ∧ AP S ∧ c ∈ S) :
    A.card ≤ (shadow c A).card + 500*n := by
  obtain ⟨W,hW,hle⟩ := windows_for hn hA
  have hu := total_supply (n := n) (c := c) (A := A) W
    (fun d hd _ hx => supply_mem (Finset.mem_Icc.mp hd).1 (hW d hd) hx)
  have hl : (∑ d ∈ Icc 1 n, 2 * (W d).card) ≤
      ∑ d ∈ Icc 1 n, ((supply (W d)).card + 1000) :=
    sum_le_sum (fun d _ => supply_count (W d))
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Icc] at hl
  omega

theorem common_bound {n c : ℕ} {F : Family} (hn : 0 < n) (hg : Good n F)
    (hr : ∀ S ∈ F, c ∈ S) :
    F.card ≤ n.choose 2 + 500*n := by
  let A := F.filter AP
  let B := F.filter (fun S => ¬ AP S)
  have ha : A ⊆ F := filter_subset _ _
  have hb : B ⊆ F := filter_subset _ _
  have hd : Disjoint A B := disjoint_left.mpr (fun _ h₁ h₂ =>
    (mem_filter.mp h₂).2 (mem_filter.mp h₁).2)
  have hs := shadow_bound hg hr ha hb hd (fun _ h => (mem_filter.mp h).2)
  have hi : ((Icc 1 n).erase c).card ≤ n :=
    (card_le_card (erase_subset c (Icc 1 n))).trans (by simp [Nat.card_Icc])
  have hupper := hs.trans (Nat.choose_le_choose 2 hi)
  have hlow := progression_shadow (c := c) (A := A) hn
    (fun S hS => ⟨hg.1 S (ha hS),(mem_filter.mp hS).2,hr S (ha hS)⟩)
  have he : A.card + B.card = F.card := card_filter_add_card_filter_not AP
  omega

end AP272

/- TargetReduction -/
namespace AP272
open Finset
open scoped Classical

def SparseRoot (n : ℕ) : Prop :=
  ∀ G : Family, Good n G → (∀ S ∈ G, ¬ AP S ∧ 16*S.card ≤ n) →
    n^2 ≤ 14*G.card → ∃ c ∈ Icc 1 n, ∀ S ∈ G, c ∈ S

def EndShape (n : ℕ) (G : Family) : Prop :=
  (∃ c : ℕ, ∀ S ∈ G, c ∈ S) ∨
    ∃ (a b c : ℕ) (P : Finset (ℕ × ℕ)),
      0 < c ∧ c ≤ a ∧ 100*(a+b) ≤ n ∧ Outsiders n a b c P ∧
      (∃ p ∈ P, p.2 = n-b) ∧
      (∀ p ∈ P, Icc p.1 p.2 ∈ G) ∧
      (∀ S ∈ G, c ∉ S → ∃ p ∈ P, S = Icc p.1 p.2)

def Endpoints (n : ℕ) : Prop :=
  ∀ G : Family, Good n G → n^2 ≤ 2 * (G.card + 2048*n) →
    (∃ c ∈ Icc 1 n, ∀ S ∈ G, ¬ AP S → c ∈ S) →
    ∃ H : Family, Good n H ∧ H.card = G.card ∧ EndShape n H

theorem end_shape_bound {n : ℕ} {G : Family} (hg : Good n G) (hn : 0 < n)
    (hs : EndShape n G) : G.card ≤ n.choose 2 + 500*n := by
  rcases hs with ⟨c,hr⟩ | ⟨a,b,c,P,hc,hca,hs,hp,hb,hi,hout⟩
  · exact common_bound hn hg hr
  let F := G.filter (fun S => c ∈ S)
  have hsub : F ⊆ G := filter_subset _ _
  have hr (S) (hS : S ∈ F) : c ∈ S := (mem_filter.mp hS).2
  have hm (S) (hS : S ∈ F) : Meets S P := by
    intro p hP
    have hne : S ≠ Icc p.1 p.2 := by
      intro he
      have h₁ := hr S hS
      rw [he,mem_Icc] at h₁
      exact (not_le.mpr (hp p hP).1) h₁.1
    obtain ⟨x,hx⟩ := hit_other hg (hsub hS) (hi p hP) hne
    exact ⟨x,(mem_inter.mp hx).1,mem_Icc.mp (mem_inter.mp hx).2⟩
  have hcount := long_core (restrict_good hg hsub) hc hca hs hp hb hr hm
  let f := fun p : ℕ × ℕ => Icc p.1 p.2
  have sub : G ⊆ F ∪ P.image f := by
    intro S hS
    by_cases h : c ∈ S
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hS,h⟩))
    obtain ⟨p,hP,he⟩ := hout S hS h
    exact mem_union.mpr (.inr (mem_image.mpr ⟨p,hP,he.symm⟩))
  have ht := (card_le_card sub).trans (card_union_le _ _)
  have hu : (P.image f).card ≤ P.card := card_image_le
  omega

theorem reduce_structural {n : ℕ} (hn : 1000000 ≤ n) (hr : SparseRoot n)
    (he : Endpoints n) {F : Family} (hg : Good n F) (hf : n^2 ≤ 2*F.card) :
    F.card ≤ n.choose 2 + 2548*n := by
  have hsmall : small n F ⊆ F := filter_subset _ _
  obtain ⟨c,hc,hall⟩ := hr _ (restrict_good hg hsmall)
    (fun _ h => (mem_filter.mp h).2) (many_small hg hn hf)
  let G := F.filter (fun S => AP S ∨ 16*S.card ≤ n)
  let D := F.filter (fun S => ¬ (AP S ∨ 16*S.card ≤ n))
  have hD : D.card ≤ 2048*n := by
    apply dense_bound (by omega) (restrict_good hg (filter_subset _ _))
    · intro S hS hap
      exact (mem_filter.mp hS).2 (.inl hap)
    · intro S hS
      exact lt_of_not_ge (fun h => (mem_filter.mp hS).2 (.inr h))
  have hcG (S) (hS : S ∈ G) (hx : ¬ AP S) : c ∈ S := by
    obtain ⟨hs,h⟩ := mem_filter.mp hS
    exact hall S (mem_filter.mpr ⟨hs,hx,h.resolve_left hx⟩)
  have hcard : G.card + D.card = F.card :=
    card_filter_add_card_filter_not (fun S => AP S ∨ 16*S.card ≤ n)
  obtain ⟨H,hH,hHG,hshape⟩ := he G (restrict_good hg (filter_subset _ _))
    (by omega) ⟨c,hc,hcG⟩
  have := end_shape_bound hH (by omega) hshape
  omega

theorem from_structural (h : ∃ N : ℕ, ∀ n ≥ N, SparseRoot n ∧ Endpoints n) :
    AP272.linearBound := by
  obtain ⟨N,hN⟩ := h
  refine ⟨2548,by norm_num,max N 1000000,by omega,?_⟩
  intro n hn F hsub hint
  have hb : 2*F.card ≤ n^2 + 5096*n := by
    by_cases hf : n^2 ≤ 2*F.card
    · obtain ⟨hr,he⟩ := hN n (by omega)
      have hh := reduce_structural (F := F) (by omega) hr he ⟨hsub,hint⟩ hf
      have hc := Nat.choose_two_right n
      have hle : n*(n-1) ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    · omega
  have hb' : (2:ℝ)*F.card ≤ (n:ℝ)^2 + 5096*n := by exact_mod_cast hb
  linarith

end AP272

/- TwoPoint -/
namespace AP272
open Finset

-- The first coordinate is the index gap from x to y; the second is the
-- unsigned index gap from x to a third point of the progression.
private def support (K x y : ℕ) : Finset ℕ :=
  let D := (range K) ×ˢ (range K)
  D.image (fun p => x + p.2 * ((y-x) / p.1)) ∪
    D.image (fun p => x - p.2 * ((y-x) / p.1))

private theorem support_card (K x y : ℕ) : (support K x y).card ≤ 2*K^2 := by
  unfold support
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [card_product, card_range]
  exact le_of_eq (by ring)

private theorem ap_support {x y K : ℕ} {S : Finset ℕ} (h : AP S)
    (hxy : x < y) (hx : x ∈ S) (hy : y ∈ S) (hK : S.card ≤ K) :
    S ⊆ support K x y := by
  obtain ⟨a, d, l, hd, _, rfl⟩ := h
  have hinj : Function.Injective (fun i : ℕ => a+i*d) := by
    intro i j he
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)
  rw [card_image_of_injective _ hinj, card_range] at hK
  obtain ⟨i, hi, hix⟩ := mem_image.mp hx
  obtain ⟨j, hj, hjy⟩ := mem_image.mp hy
  have hij : i < j := by
    by_contra! hji
    have := Nat.mul_le_mul_right d hji
    omega
  have hd' : (y-x)/(j-i) = d := by
    have he : y-x = (j-i)*d := by rw [Nat.sub_mul]; omega
    rw [he, Nat.mul_div_cancel_left _ (by omega)]
  intro z hz
  obtain ⟨k, hk, hkz⟩ := mem_image.mp hz
  simp only [mem_range] at hi hj hk
  rw [support, mem_union]
  rcases le_total i k with hik | hki
  · left
    refine mem_image.mpr ⟨(j-i, k-i), mem_product.mpr
      ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, ?_⟩
    change x + (k-i)*((y-x)/(j-i)) = z
    rw [hd', Nat.sub_mul]
    have := Nat.mul_le_mul_right d hik
    omega
  · right
    refine mem_image.mpr ⟨(j-i, i-k), mem_product.mpr
      ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, ?_⟩
    change x - (i-k)*((y-x)/(j-i)) = z
    rw [hd', Nat.sub_mul]
    have := Nat.mul_le_mul_right d hki
    omega

private theorem two_point_lt {n K x y : ℕ} {F : Family} (hg : Good n F)
    (hxy : x < y) (hF : ∀ S ∈ F, x ∈ S ∧ y ∈ S ∧ S.card ≤ K) :
    F.card ≤ n + 2^(2*K^2) := by
  let U := support K x y
  let E := F.filter fun S => ¬S ⊆ U
  have hex : ∀ S ∈ E, ∃ z ∈ S, z ∉ U :=
    fun _ hS => Finset.not_subset.mp (mem_filter.mp hS).2
  choose! f hf using hex
  have he : E.card ≤ (Icc 1 n).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro S hS
      exact hg.1 S (mem_filter.mp hS).1 (hf S hS).1
    · intro S hS T hT heq
      by_contra hne
      have hs := (mem_filter.mp hS).1
      have ht := (mem_filter.mp hT).1
      obtain ⟨hxs, hys, hks⟩ := hF S hs
      obtain ⟨hxt, hyt, _⟩ := hF T ht
      have hsub := ap_support (hg.2 S hs T ht hne) hxy
        (mem_inter.mpr ⟨hxs, hxt⟩) (mem_inter.mpr ⟨hys, hyt⟩)
        ((card_le_card inter_subset_left).trans hks)
      apply (hf S hS).2
      exact hsub (mem_inter.mpr ⟨(hf S hS).1, heq.symm ▸ (hf T hT).1⟩)
  have hsub : F ⊆ E ∪ U.powerset := by
    intro S hS
    rw [mem_union, mem_powerset]
    by_cases h : S ⊆ U
    · exact Or.inr h
    · exact Or.inl (mem_filter.mpr ⟨hS, h⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · rw [Nat.card_Icc] at he
    omega
  · rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (support_card K x y)

theorem two_point {n K x y : ℕ} {F : Family} (hg : Good n F) (hxy : x ≠ y)
    (hF : ∀ S ∈ F, x ∈ S ∧ y ∈ S ∧ S.card ≤ K) :
    F.card ≤ n + 2^(2*K^2) := by
  rcases lt_or_gt_of_ne hxy with h | h
  · exact two_point_lt hg h hF
  · apply two_point_lt hg h
    intro S hS
    obtain ⟨hx, hy, hk⟩ := hF S hS
    exact ⟨hy, hx, hk⟩

end AP272

/- Bounded -/
namespace AP272
open Finset
open scoped Classical

theorem bounded_no_centre {n K : ℕ} {F : Family} (hg : Good n F)
    (hn : ∀ S ∈ F, S.Nonempty) (hs : ∀ S ∈ F, S.card ≤ K)
    (hnc : ∀ x, ∃ S ∈ F, x ∉ S) :
    F.card ≤ K^2 * (n + 2^(2*K^2)) := by
  nth_rw 1 [sq]
  rw [mul_assoc]
  apply no_centre hg hn hs hnc
  exact fun x y hxy G hsub hG => two_point (restrict_good hg hsub) hxy
    (fun S hS => ⟨(hG S hS).1,(hG S hS).2,hs S (hsub hS)⟩)

theorem bounded_in_sparse {n K : ℕ} {F : Family} (hg : Good n F)
    (hn : ∀ S ∈ F, S.Nonempty) (hs : ∀ S ∈ F, 16*S.card ≤ n)
    (hnc : ∀ x, ∃ S ∈ F, x ∉ S) :
    (F.filter (fun S => S.card ≤ K)).card ≤
      max (K^2) (n/16) * (n + 2^(2*K^2)) := by
  let G := F.filter (fun S => S.card ≤ K)
  have hGF : G ⊆ F := filter_subset _ _
  have hK (S) (hS : S ∈ G) : S.card ≤ K := (mem_filter.mp hS).2
  by_cases h : ∀ x, ∃ S ∈ G, x ∉ S
  · exact (bounded_no_centre (restrict_good hg hGF) (fun S hS => hn S (hGF hS)) hK h).trans
      (Nat.mul_le_mul_right _ (le_max_left _ _))
  push Not at h
  obtain ⟨x,hx⟩ := h
  obtain ⟨T,hT,hxT⟩ := hnc x
  have ht : T.card ≤ max (K^2) (n/16) :=
    le_trans (by have := hs T hT; omega : T.card ≤ n/16) (le_max_right _ _)
  change G.card ≤ _
  refine le_trans (by_hits (T := T) ?_ ?_) (Nat.mul_le_mul_right _ ht)
  · intro S hS
    exact hit_other hg (hGF hS) hT (by rintro rfl; exact hxT (hx _ hS))
  intro y hy
  have sub : G.filter (fun S => y ∈ S) ⊆ F := (filter_subset _ _).trans hGF
  refine two_point (restrict_good hg sub) (show x ≠ y by rintro rfl; exact hxT hy) ?_
  intro S hS
  obtain ⟨hSG,hyS⟩ := mem_filter.mp hS
  exact ⟨hx S hSG,hyS,hK S hSG⟩

end AP272

/- MediumReduction -/
namespace AP272
open Finset
open scoped Classical

def MediumEstimate (K n : ℕ) : Prop :=
  ∀ G : Family, Good n G → (∀ S ∈ G, ¬ AP S ∧ K < S.card ∧ 16*S.card ≤ n) →
    128*G.card ≤ n^2

theorem medium_to_sparse {n K : ℕ} (hn : 64 * 2^(2*K^2) ≤ n)
    (hk : 16*K^2 ≤ n) (h : MediumEstimate K n) : SparseRoot n := by
  intro G hg hG hsize
  have hn64 : 64 ≤ n := by
    have hpow : 0 < (2:ℕ)^(2*K^2) := by positivity
    omega
  have hgt : 1 < G.card := by nlinarith
  have ne (S) (hS : S ∈ G) : S.Nonempty := by
    have hpos : 0 < (G.erase S).card := by rw [card_erase_of_mem hS]; omega
    obtain ⟨T,hT⟩ := card_pos.mp hpos
    obtain ⟨hne,hT⟩ := mem_erase.mp hT
    exact (hit_other hg hS hT hne.symm).mono inter_subset_left
  by_contra! hno
  have hnc (x : ℕ) : ∃ S ∈ G, x ∉ S := by
    by_cases hx : x ∈ Icc 1 n
    · exact hno x hx
    obtain ⟨S,hS⟩ := card_pos.mp (show 0 < G.card by omega)
    exact ⟨S,hS,fun h => hx (hg.1 S hS h)⟩
  have hb := bounded_in_sparse (K := K) hg ne (fun S hS => (hG S hS).2) hnc
  let L := G.filter (fun S => S.card ≤ K)
  let M := G.filter (fun S => ¬ S.card ≤ K)
  have hm : 128*M.card ≤ n^2 := by
    refine h M (restrict_good hg (filter_subset _ _)) ?_
    intro S hS
    obtain ⟨hS',hK⟩ := mem_filter.mp hS
    exact ⟨(hG S hS').1,lt_of_not_ge hK,(hG S hS').2⟩
  have hl : 1024 * L.card ≤ 65 * n^2 := by
    have hx : 16 * max (K^2) (n/16) ≤ n := by omega
    have hy : 64 * (n + 2^(2*K^2)) ≤ 65*n := by omega
    change L.card ≤ _ at hb
    nlinarith only [hb,Nat.mul_le_mul hx hy]
  have he : L.card + M.card = G.card :=
    card_filter_add_card_filter_not (fun S : Finset ℕ => S.card ≤ K)
  have hnpos : 0 < n^2 := pow_pos (by omega) _
  omega

end AP272

/- Uniform -/
namespace AP272
open Finset
open scoped Classical

theorem small_uniform {n L r : ℕ} {F : Family} (hg : Good n F)
    (hL : 1 ≤ L) (hr : L^2 ≤ r) (hf : L*(2^L).factorial ≤ r)
    (hn : (256*L*(2^L)^2)^4 ≤ n)
    (hF : ∀ S ∈ F, ¬ AP S ∧ 128*(2^L)^2*L < S.card ∧ r*S.card ≤ n) :
    L*F.card ≤ 110*n^2 := by
  by_cases hne : F.Nonempty
  · obtain ⟨A,hA,hmin⟩ := exists_min_image F Finset.card hne
    have hm := (hF A hA).2
    have ha : A.Nonempty := card_pos.mp (Nat.zero_le _ |>.trans_lt hm.1)
    let G (c : ℕ) := F.filter (fun S => c ∈ S)
    have sub : F ⊆ A.biUnion G := by
      intro S hS
      have hh : (S ∩ A).Nonempty := by
        by_cases h : S = A
        · simpa [h] using ha
        exact hit_other hg hS hA h
      obtain ⟨c,hc⟩ := hh
      exact mem_biUnion.mpr ⟨c,(mem_inter.mp hc).2,mem_filter.mpr ⟨hS,(mem_inter.mp hc).1⟩⟩
    have b (c) (hc : c ∈ A) : L*A.card*(G c).card ≤ 110*n^2 := by
      have hsub : G c ⊆ F := filter_subset _ _
      exact fixed_root (restrict_good hg hsub) (hg.1 A hA hc) (fun _ h => (mem_filter.mp h).2)
        (fun S h => ⟨(hF S (hsub h)).1,hmin S (hsub h)⟩) hL hm.1.le
        ((Nat.mul_le_mul_right _ hr).trans hm.2) ((Nat.mul_le_mul_right _ hf).trans hm.2) hn
    have h := Nat.mul_le_mul_left (L*A.card) ((card_le_card sub).trans card_biUnion_le)
    rw [mul_sum] at h
    have bb : (∑ c ∈ A, L*A.card*(G c).card) ≤ ∑ _c ∈ A, 110*n^2 := sum_le_sum b
    rw [sum_const,smul_eq_mul] at bb
    apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr ha)
    rw [← mul_assoc,mul_comm A.card L]
    exact h.trans bb
  rw [not_nonempty_iff_eq_empty.mp hne,card_empty,mul_zero]
  exact Nat.zero_le _

theorem uniform {n L r : ℕ} {F : Family} (hg : Good n F)
    (hL : 1 ≤ L) (hr : L^2 ≤ r) (hf : L*(2^L).factorial ≤ r)
    (hn : (256*L*(2^L)^2)^4 ≤ n) (hnr : 4*r ≤ n) (hbig : L*8*r^2 ≤ n)
    (hF : ∀ S ∈ F, ¬ AP S ∧ 128*(2^L)^2*L < S.card) :
    L*F.card ≤ 111*n^2 := by
  let G := F.filter (fun S => r*S.card ≤ n)
  let H := F.filter (fun S => ¬ r*S.card ≤ n)
  have hg' : G ⊆ F := filter_subset _ _
  have hh : H ⊆ F := filter_subset _ _
  have b := small_uniform (restrict_good hg hg') hL hr hf hn (fun S h =>
    ⟨(hF S (hg' h)).1,(hF S (hg' h)).2,(mem_filter.mp h).2⟩)
  have hp : 0 < r := (pow_pos hL 2).trans_le hr
  have hd := density hp hnr (restrict_good hg hh) (fun S h => (hF S (hh h)).1)
    (fun _ h => lt_of_not_ge (mem_filter.mp h).2)
  have b' : L*H.card ≤ n^2 := calc
    _ ≤ L*(8*r^2*n) := Nat.mul_le_mul_left _ hd
    _ = (L*8*r^2)*n := by ring
    _ ≤ n*n := Nat.mul_le_mul_right _ hbig
    _ = _ := (sq n).symm
  have eq : G.card + H.card = F.card := card_filter_add_card_filter_not _
  rw [← eq,mul_add]
  omega

theorem large_nonprogressions (k : ℕ) :
    ∃ K N : ℕ, ∀ n ≥ N, ∀ F : Family, Good n F →
      (∀ S ∈ F, ¬ AP S ∧ K < S.card) → k*F.card ≤ n^2 := by
  suffices ∀ L : ℕ, 1 ≤ L → 111*k ≤ L → ∃ K N : ℕ, ∀ n ≥ N, ∀ F : Family, Good n F →
      (∀ S ∈ F, ¬ AP S ∧ K < S.card) → k*F.card ≤ n^2 from this (111*k+1) (by omega) (by omega)
  intro L hL hk
  let r := max (L^2) (L*(2^L).factorial)
  refine ⟨128*(2^L)^2*L,max ((256*L*(2^L)^2)^4) (max (4*r) (L*8*r^2)),?_⟩
  intro n hn F hg hf
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp h₂
  have h := uniform hg hL (le_max_left _ _) (le_max_right _ _) h₁ h₂ h₃ hf
  have hh := (Nat.mul_le_mul_right F.card hk).trans h
  rw [mul_assoc] at hh
  exact Nat.le_of_mul_le_mul_left hh (by decide)

theorem sparse_eventually : ∃ N : ℕ, ∀ n ≥ N, SparseRoot n := by
  obtain ⟨K,N,h⟩ := large_nonprogressions 128
  refine ⟨max N (max (64*2^(2*K^2)) (16*K^2)),?_⟩
  intro n hn
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp h₂
  exact medium_to_sparse h₂ h₃ (fun F hg hf =>
    h n h₁ F hg (fun S hS => ⟨(hf S hS).1,(hf S hS).2.1⟩))

end AP272

/- WitnessLoss -/
namespace AP272
open Finset
open scoped Classical

theorem witness_loss {n K a b c : ℕ} {F H : Family}
    (fr : RightFrame n c a b F) (hg : Good n F) (hsub : H ⊆ F)
    (hr : ∀ S ∈ H, c ∈ S) (hk : ∀ S ∈ H, S.card ≤ K)
    (hno : ∀ S ∈ H, ¬∃ x p, Witness S c a b x p) :
    H.card ≤ n + 2^(2*K^2) + n*2^(2*K^2) + n*(2*K^2)*2^(4*K^2+1) := by
  let A := H.filter (fun S => a ∈ S)
  let B := H.filter (fun S => ¬ SupportedAt S c)
  let C := H.filter (fun S => a ∉ S ∧ SupportedAt S c)
  have ha : A ⊆ H := filter_subset _ _
  have hb : B ⊆ H := filter_subset _ _
  have hc : C ⊆ H := filter_subset _ _
  have bA := two_point (K := K) (restrict_good hg (ha.trans hsub)) fr.ca.ne
    (fun S hS => ⟨hr S (ha hS),(mem_filter.mp hS).2,hk S (ha hS)⟩)
  have bB : B.card ≤ n*2^(2*K^2) := by
    apply unsupported_bound (restrict_good hg (hb.trans hsub)) (fun S hS => hr S (hb hS))
      (fun S hS => hk S (hb hS))
    intro S hS
    have hn := (mem_filter.mp hS).2
    by_contra! h
    exact hn h
  have bad (S) (hS : S ∈ C) :
      S ∩ Icc a b = ∅ ∧ ∀ x ∈ S.erase c, x < a →
        ∀ y ∈ S, b < y → y ∉ incompatiblePartners S c x := by
    obtain ⟨hs,hna,hsup⟩ := mem_filter.mp hS
    have h := mt (witness_exists fr.ca fr.ab hna hsup) (hno S hs)
    have he : S ∩ Icc a b = ∅ := by
      by_contra hn
      exact h (fun he => (hn he).elim)
    exact ⟨he,fun x hx hxa y hy hby hbad => h (fun _ => ⟨x,hx,hxa,y,hy,hby,hbad⟩)⟩
  have bC := gap_exceptions fr hg (hc.trans hsub) (fun S hS => hr S (hc hS))
    (fun S hS => hk S (hc hS)) (fun S hS => (bad S hS).1) (fun S hS => (bad S hS).2)
  have sub : H ⊆ A ∪ B ∪ C := by
    intro S hS
    simp only [A,B,C,mem_union,mem_filter]
    tauto
  have h := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le A B) _)
  omega

theorem witness_approx (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ c a b : ℕ, ∀ F H : Family,
      RightFrame n c a b F → Good n F → H ⊆ F →
      (∀ S ∈ H, c ∈ S ∧ ¬AP S ∧ ¬∃ x p, Witness S c a b x p) → k*H.card ≤ n^2 := by
  obtain ⟨K,N,h⟩ := large_nonprogressions (2*k)
  let D := 1 + 2*2^(2*K^2) + (2*K^2)*2^(4*K^2+1)
  refine ⟨max N (2*k*D+1),?_⟩
  intro n hn c a b F H fr hg hsub hf
  obtain ⟨hn,hd⟩ := max_le_iff.mp hn
  let A := H.filter (fun S => S.card ≤ K)
  let B := H.filter (fun S => ¬ S.card ≤ K)
  have ha : A ⊆ H := filter_subset _ _
  have hb : B ⊆ H := filter_subset _ _
  have hA := witness_loss fr hg (ha.trans hsub) (fun S hS => (hf S (ha hS)).1)
    (K := K) (fun _ hS => (mem_filter.mp hS).2) (fun S hS => (hf S (ha hS)).2.2)
  have hB := h n hn B (restrict_good hg (hb.trans hsub))
    (fun S hS => ⟨(hf S (hb hS)).2.1,lt_of_not_ge (mem_filter.mp hS).2⟩)
  have hD : A.card ≤ D*n := by
    have hpow := Nat.mul_le_mul_right (2^(2*K^2)) (show 1 ≤ n by omega)
    unfold D
    linarith only [hA,hpow]
  have hA' : 2*k*A.card ≤ n^2 := calc
    _ ≤ 2*k*(D*n) := Nat.mul_le_mul_left _ hD
    _ = 2*k*D*n := by ring
    _ ≤ n*n := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (sq n).symm
  have eq : A.card+B.card = H.card := card_filter_add_card_filter_not _
  rw [← eq,mul_add]
  rw [mul_assoc] at hA' hB
  omega

end AP272

/- Deficit -/
namespace AP272

-- The 667/1000 coefficient includes the rounding allowance in the step tail.
theorem deficit {a b x n M E : ℕ} (hn : b+x=n)
    (h : 28000*M + 6500*a^2 ≤ 14000*b^2 + 28000*b*x + 18676*a*x + 28000*E) :
    400*M + (a+x)^2 ≤ 200*n^2+400*E := by
  subst n
  zify at h ⊢
  linarith only [h,sq_nonneg (15*(a : ℤ)-22*x),sq_nonneg (a : ℤ),
    sq_nonneg (x : ℤ),mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg x)]

theorem endpoints_of_deficit {a b n M E : ℕ} (hb : b ≤ n)
    (hl : n^2 ≤ 2*(M+2048*n))
    (he : 4000000*(E+2048*n) ≤ n^2)
    (h : 28000*M + 6500*a^2 ≤ 14000*b^2 + 28000*b*(n-b) +
      18676*a*(n-b) + 28000*E) :
    100*(a+(n-b)) ≤ n := by
  have hh := deficit (Nat.add_sub_of_le hb) h
  by_contra! hn
  have hsq := Nat.pow_lt_pow_left hn (by decide : (2 : ℕ) ≠ 0)
  rw [mul_pow] at hsq
  omega

end AP272

/- TotalCost -/
namespace AP272
open Finset

theorem total_cost {n a b M m o t z u s : ℕ} (hab : a ≤ b) (hb : b ≤ n)
    (hsize : n^2 ≤ 2*(M+2048*n))
    (hsplit : M ≤ m+o+t+z+u)
    (hm : 56*(m+a.choose 2) ≤ 56*b.choose 2+15*a^2+4000*s)
    (ho : o ≤ b*(n-b)+2*n)
    (ht : 1000*t ≤ 667*a*(n-b)+4000*n*(n.sqrt+1))
    (hz : z ≤ 8*n*(n.sqrt+1))
    (hu : 8000000*u ≤ n^2)
    (he : 17600000000*(s+scaleError n) ≤ n^2) :
    100*(a+(n-b)) ≤ n := by
  let E := u+100*(s+scaleError n)
  have en : n ≤ scaleError n := by
    exact (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have en' : n*(n.sqrt+1) ≤ scaleError n := Nat.mul_le_mul_right _ (Nat.le_succ n)
  have err : 4000000*(E+2048*n) ≤ n^2 := by
    unfold E
    omega
  refine endpoints_of_deficit hb hsize err ?_
  have hma : 56*m+13*a^2 ≤ 28*b^2+28*a+28+4000*s := by
    rw [Nat.choose_two_right,Nat.choose_two_right] at hm
    have h₁ : 56*m+28*(a*(a-1)) ≤ 28*(b*(b-1))+15*a^2+4000*s+28 := by omega
    have h₂ := Nat.mul_le_mul_left a (show a ≤ a-1+1 by omega)
    have h₃ := Nat.mul_le_mul_left b (Nat.sub_le b 1)
    linarith only [h₁,h₂,h₃]
  have ep : 1 ≤ scaleError n := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  unfold E
  linarith only [hma,ho,ht,hz,hsplit,hab,hb,en,en',ep,Nat.zero_le s,
    Nat.zero_le (scaleError n),Nat.zero_le n]

end AP272

/- CenterIntervals -/
namespace AP272
open Finset

private theorem step_one_interval {S : Finset ℕ} {n c : ℕ}
    (h : HasStep S 1) (hc : c ∈ S) (hs : S ⊆ Icc 1 n) :
    ∃ i j : ℕ, i ∈ Icc 1 c ∧ j ∈ Icc c n ∧ S = Icc i j := by
  obtain ⟨i, m, hm, he⟩ := h
  have hint : S = Icc i (i + m - 1) := by
    rw [he]
    ext x
    simp only [mem_image, mem_range, mul_one, mem_Icc]
    constructor
    · rintro ⟨k, hk, rfl⟩
      omega
    · intro hx
      exact ⟨x - i, by omega, by omega⟩
  rw [hint, mem_Icc] at hc
  rw [hint] at hs
  have hlo := (mem_Icc.mp (hs (mem_Icc.mpr ⟨le_rfl, hc.1.trans hc.2⟩))).1
  have hhi := (mem_Icc.mp (hs (mem_Icc.mpr ⟨hc.1.trans hc.2, le_rfl⟩))).2
  exact ⟨i, i + m - 1, mem_Icc.mpr ⟨hlo, hc.1⟩, mem_Icc.mpr ⟨hc.2, hhi⟩, hint⟩

theorem center_intervals {n c : ℕ} {A : Family} (hc : c ∈ Icc 1 n)
    (ha : ∀ S ∈ A, HasStep S 1 ∧ c ∈ S ∧ S ⊆ Icc 1 n) :
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ c ∧ c ≤ b ∧ b ≤ n ∧
      (∀ S ∈ A, ∃ i ∈ Icc a c, ∃ j ∈ Icc c b, S = Icc i j) ∧
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≠ c → y ≠ c →
        (x < c ∧ y < c ∨ c < x ∧ c < y) → ∃ S ∈ A, x ∈ S ∧ y ∈ S) := by
  rcases A.eq_empty_or_nonempty with he | hne
  · refine ⟨c, c, (mem_Icc.mp hc).1, le_rfl, le_rfl, (mem_Icc.mp hc).2,
      by simp [he], ?_⟩
    intro x hx _ _ hxc
    exact (hxc (le_antisymm (mem_Icc.mp hx).2 (mem_Icc.mp hx).1)).elim
  choose! i j hi hj he using fun S (hs : S ∈ A) =>
    step_one_interval (ha S hs).1 (ha S hs).2.1 (ha S hs).2.2
  obtain ⟨L, hl, hmin⟩ := exists_min_image A i hne
  obtain ⟨R, hr, hmax⟩ := exists_max_image A j hne
  obtain ⟨h1, hal⟩ := mem_Icc.mp (hi L hl)
  obtain ⟨hbr, hn⟩ := mem_Icc.mp (hj R hr)
  refine ⟨i L, j R, h1, hal, hbr, hn, ?_, ?_⟩
  · intro S hs
    exact ⟨i S, mem_Icc.mpr ⟨hmin S hs, (mem_Icc.mp (hi S hs)).2⟩,
      j S, mem_Icc.mpr ⟨(mem_Icc.mp (hj S hs)).1, hmax S hs⟩, he S hs⟩
  · intro x hx y hy _ _ hxy
    rcases hxy with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · have hcl := (mem_Icc.mp (hj L hl)).1
      refine ⟨L, hl, ?_⟩
      rw [he L hl]
      exact ⟨mem_Icc.mpr ⟨(mem_Icc.mp hx).1, hx'.le.trans hcl⟩,
        mem_Icc.mpr ⟨(mem_Icc.mp hy).1, hy'.le.trans hcl⟩⟩
    · have hcr := (mem_Icc.mp (hi R hr)).2
      refine ⟨R, hr, ?_⟩
      rw [he R hr]
      exact ⟨mem_Icc.mpr ⟨hcr.trans hx'.le, (mem_Icc.mp hx).2⟩,
        mem_Icc.mpr ⟨hcr.trans hy'.le, (mem_Icc.mp hy).2⟩⟩

end AP272

/- Spaced -/
namespace AP272
open Finset

-- Translate a block of k consecutive integers to each point of the progression.
theorem spaced_interval {Q : Finset ℕ} {d k : ℕ} (hs : HasStep Q d)
    (hk : 1 ≤ k) (hkd : k ≤ d) (a b : ℕ) :
    k * (Q ∩ Icc a b).card ≤ (Icc a b).card + (k-1) := by
  have hgap (x y : ℕ) (hx : x ∈ Q) (hy : y ∈ Q) (hlt : x < y) :
      x + k ≤ y := by
    obtain ⟨t, m, _, he⟩ := hs
    rw [he] at hx hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    have hij : i < j := by
      by_contra! h
      have := Nat.mul_le_mul_right d h
      omega
    have h := Nat.mul_le_mul_right d (show i + 1 ≤ j from hij)
    rw [Nat.succ_mul] at h
    omega
  have hcount : (range k ×ˢ (Q ∩ Icc a b)).card ≤ (Icc a (b + (k-1))).card := by
    apply card_le_card_of_injOn (fun p => p.1 + p.2)
    · rintro ⟨i, x⟩ hp
      obtain ⟨hi, hx⟩ := mem_product.mp hp
      have hi' : i < k := mem_range.mp hi
      obtain ⟨ha, hb⟩ := mem_Icc.mp (mem_inter.mp hx).2
      change i + x ∈ Icc a (b + (k-1))
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · rintro ⟨i,x⟩ hp ⟨j,y⟩ hq he
      obtain ⟨hi, hx⟩ := mem_product.mp hp
      obtain ⟨hj, hy⟩ := mem_product.mp hq
      have hi' : i < k := mem_range.mp hi
      have hj' : j < k := mem_range.mp hj
      change i + x = j + y at he
      rcases lt_trichotomy x y with h | h | h
      · have := hgap x y (mem_inter.mp hx).1 (mem_inter.mp hy).1 h
        omega
      · subst y
        exact Prod.ext (Nat.add_right_cancel he) rfl
      · have := hgap y x (mem_inter.mp hy).1 (mem_inter.mp hx).1 h
        omega
  rw [card_product, card_range, Nat.card_Icc] at hcount
  rw [Nat.card_Icc]
  omega

theorem spaced_inter {Q : Finset ℕ} {d : ℕ} (hs : HasStep Q d) (hd : 3 ≤ d) (a b : ℕ) :
    3 * (Q ∩ Icc a b).card ≤ (Icc a b).card + 2 :=
  spaced_interval hs (by decide : 1 ≤ 3) hd a b

theorem spaced_sdiff {Q : Finset ℕ} {d n a b : ℕ} (hs : HasStep Q d) (hd : 3 ≤ d)
    (hQ : Q ⊆ Icc 1 n) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ n) :
    3 * (Q \ Icc a b).card ≤ n - (Icc a b).card + 4 := by
  have hsub : Q \ Icc a b ⊆ (Q ∩ Icc 1 (a-1)) ∪ (Q ∩ Icc (b+1) n) := by
    intro x hx
    obtain ⟨h, h'⟩ := mem_sdiff.mp hx
    have := mem_Icc.mp (hQ h)
    rw [mem_Icc] at h'
    rcases lt_or_ge x a with hxa | hxa
    · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨h, mem_Icc.mpr ⟨by omega, by omega⟩⟩))
    exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨h, mem_Icc.mpr ⟨by omega, by omega⟩⟩))
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hl := spaced_inter hs hd 1 (a-1)
  have hr := spaced_inter hs hd (b+1) n
  rw [Nat.card_Icc] at hl hr ⊢
  omega

theorem spaced_card {Q : Finset ℕ} {d n : ℕ} (hs : HasStep Q d) (hd : 3 ≤ d)
    (hQ : Q ⊆ Icc 1 n) : 3 * Q.card ≤ n + 2 := by
  simpa [inter_eq_left.mpr hQ] using spaced_inter hs hd 1 n

end AP272

/- ExternalPairs -/
namespace AP272
open Finset
open scoped Classical

theorem external_pairs {n c a b : ℕ} {F A B : Family} {Q : Finset ℕ}
    (hg : Good n F) (ha : A ⊆ F) (hb : B ⊆ F) (hd : Disjoint A B)
    (ha₁ : 1 ≤ a) (hbn : b ≤ n)
    (hI : ∀ S ∈ A, ∃ i ∈ Icc a c, ∃ j ∈ Icc c b, S = Icc i j)
    (hcover : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≠ c → y ≠ c →
      (x < c ∧ y < c ∨ c < x ∧ c < y) → ∃ S ∈ A, x ∈ S ∧ y ∈ S)
    (hq : c ∉ Q) (hr : ∀ S ∈ B, c ∈ S)
    (hf : ∀ S ∈ B, SupportedAt S c) (hh : ∀ S ∈ B, (S ∩ Q).Nonempty) :
    A.card+B.card ≤ (Icc a c).card*(Icc c b).card +
      (Q \ Icc a b).card*n + (Q ∩ Icc a b).card*(n-(Icc a b).card) := by
  let T := Icc a b
  let U := Icc 1 n
  let V := Icc a c ×ˢ Icc c b
  let W := V ∪ ((Q \ T) ×ˢ U) ∪ ((Q ∩ T) ×ˢ (U \ T))
  have center (S) (hs : S ∈ A) : c ∈ S := by
    obtain ⟨i,hi,j,hj,rfl⟩ := hI S hs
    exact mem_Icc.mpr ⟨(mem_Icc.mp hi).2,(mem_Icc.mp hj).1⟩
  have cert (S) (hs : S ∈ B) :
      ∃ p ∈ W, p.1 ∈ S ∧ p.2 ∈ S ∧
        ∀ R ∈ A ∪ B, p.1 ∈ R → p.2 ∈ R → S = R := by
    obtain ⟨x,hx⟩ := hh S hs
    obtain ⟨hxS,hxQ⟩ := mem_inter.mp hx
    have hxc : x ≠ c := fun h => hq (h ▸ hxQ)
    obtain ⟨y,hy⟩ := hf S hs x (mem_erase.mpr ⟨hxc,hxS⟩)
    obtain ⟨hyS,hyc,_,hdeny⟩ := mem_filter.mp hy
    have uniq (R) (hR : R ∈ A ∪ B) (hxR : x ∈ R) (hyR : y ∈ R) : S = R := by
      have hcR : c ∈ R := (mem_union.mp hR).elim (center R) (hr R)
      by_contra hne
      exact hdeny ⟨_,inter_subset_left,hg.2 S (hb hs) R (union_subset ha hb hR) hne,
        mem_inter.mpr ⟨hr S hs,hcR⟩,mem_inter.mpr ⟨hxS,hxR⟩,mem_inter.mpr ⟨hyS,hyR⟩⟩
    have hyU : y ∈ U := hg.1 S (hb hs) hyS
    by_cases hxt : x ∈ T
    · by_cases hyt : y ∈ T
      · have hn : ¬(x < c ∧ y < c ∨ c < x ∧ c < y) := by
          intro h
          obtain ⟨R,hR,hxR,hyR⟩ := hcover x hxt y hyt hxc hyc h
          have he := uniq R (mem_union.mpr (.inl hR)) hxR hyR
          exact disjoint_left.mp hd (he.symm ▸ hR) hs
        obtain ⟨hx₁,hx₂⟩ := mem_Icc.mp hxt
        obtain ⟨hy₁,hy₂⟩ := mem_Icc.mp hyt
        by_cases h : x < c
        · have hp : (x,y) ∈ V := mem_product.mpr ⟨mem_Icc.mpr ⟨hx₁,h.le⟩,
            mem_Icc.mpr ⟨by omega,hy₂⟩⟩
          exact ⟨(x,y),mem_union.mpr (.inl (mem_union.mpr (.inl hp))),hxS,hyS,uniq⟩
        have hp : (y,x) ∈ V := mem_product.mpr ⟨mem_Icc.mpr ⟨hy₁,by omega⟩,
          mem_Icc.mpr ⟨by omega,hx₂⟩⟩
        exact ⟨(y,x),mem_union.mpr (.inl (mem_union.mpr (.inl hp))),hyS,hxS,
          fun R hR hyR hxR => uniq R hR hxR hyR⟩
      exact ⟨(x,y),mem_union.mpr (.inr (mem_product.mpr
        ⟨mem_inter.mpr ⟨hxQ,hxt⟩,mem_sdiff.mpr ⟨hyU,hyt⟩⟩)),hxS,hyS,uniq⟩
    exact ⟨(x,y),mem_union.mpr (.inl (mem_union.mpr (.inr (mem_product.mpr
      ⟨mem_sdiff.mpr ⟨hxQ,hxt⟩,hyU⟩)))),hxS,hyS,uniq⟩
  choose! p hp hx hy hu using cert
  choose! i hi j hj he using hI
  let q (S : Finset ℕ) := (i S,j S)
  have injA : Set.InjOn q A := by
    intro S hS R hR h
    have heq := Prod.mk.inj h
    rw [he S hS,he R hR,heq.1,heq.2]
  have injB : Set.InjOn p B := by
    intro S hS R hR h
    apply hu S hS R (mem_union.mpr (.inr hR))
    · rw [h]; exact hx R hR
    · rw [h]; exact hy R hR
  have ds : Disjoint (A.image q) (B.image p) := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hv
    obtain ⟨S,hS,h⟩ := mem_image.mp hw
    have hle := (mem_Icc.mp (hi R hR)).2.trans (mem_Icc.mp (hj R hR)).1
    have eq : S = R := by
      apply hu S hS R (mem_union.mpr (.inl hR))
      · rw [h]; change i R ∈ R
        exact (congrArg (fun U => i R ∈ U) (he R hR)).mpr (mem_Icc.mpr ⟨le_rfl,hle⟩)
      · rw [h]; change j R ∈ R
        exact (congrArg (fun U => j R ∈ U) (he R hR)).mpr (mem_Icc.mpr ⟨hle,le_rfl⟩)
    exact disjoint_left.mp hd (eq.symm ▸ hR) hS
  have sub : A.image q ∪ B.image p ⊆ W := by
    intro v hv
    rcases mem_union.mp hv with h|h
    · obtain ⟨S,hS,rfl⟩ := mem_image.mp h
      exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_product.mpr ⟨hi S hS,hj S hS⟩))))
    obtain ⟨S,hS,rfl⟩ := mem_image.mp h
    exact hp S hS
  have h := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have ht : T ⊆ U := Icc_subset_Icc ha₁ hbn
  have hn : U.card = n := by simp [U]
  unfold V at h
  rw [card_union_of_disjoint ds,card_image_of_injOn injA,card_image_of_injOn injB,
    card_product,card_product,card_product,card_sdiff_of_subset ht,hn] at h
  exact h

end AP272

/- WideCost -/
namespace AP272

private lemma pair_square (k : ℕ) :
    2 * k.choose 2 ≤ k^2 ∧ k^2 ≤ 2 * k.choose 2 + k + 1 := by
  have h₁ := Nat.mul_le_mul_left k (Nat.sub_le k 1)
  have h₂ := Nat.mul_le_mul_left k (show k ≤ k-1+1 by omega)
  rw [Nat.mul_add, Nat.mul_one] at h₂
  rw [Nat.choose_two_right, sq]
  omega

theorem wide_cost {n t l r q u v A B : ℕ} (ht : t ≤ n) (hs : l+r=t+1)
    (hq : 3*q ≤ n+2) (hu : 3*u ≤ n-t+4) (hv : 3*v ≤ t+2) (ha : A ≤ l*r)
    (hb : B + (n-q).choose 2 ≤ n.choose 2)
    (he : A+B ≤ l*r + u*n + v*(n-t)) :
    1000*(A+B) ≤ 325*n^2 + 10000*n + 10000 := by
  have hlr : 4*(l*r) ≤ (t+1)^2 := by
    rw [← hs]
    zify
    nlinarith [sq_nonneg ((l : ℤ) - r)]
  by_cases h : 3*t ≤ n
  · have hleft : 4*n^2 ≤ 9*(n-q)^2 + 12*n + 4 := by
      have hx : 2*n ≤ 3*(n-q)+2 := by omega
      linarith only [Nat.pow_le_pow_left hx 2, Nat.sub_le n q]
    have hB : 18*B ≤ 5*n^2 + 21*n + 13 := by
      linarith only [hleft, hb, (pair_square (n-q)).2, (pair_square n).1, Nat.sub_le n q]
    linarith only [hlr, ha, hB, Nat.pow_le_pow_left h 2, ht, Nat.zero_le n, Nat.zero_le (n^2)]
  · have hsum : 3*(u*n + v*(n-t)) + t^2 ≤ n^2 + 6*n := by
      have h₁ := congrArg (fun x : ℕ => x*n) (Nat.sub_add_cancel ht)
      have h₂ := congrArg (fun x : ℕ => x*t) (Nat.sub_add_cancel ht)
      linarith only [Nat.mul_le_mul_right n hu, Nat.mul_le_mul_right (n-t) hv,
        h₁, h₂, Nat.sub_le n t]
    have ht' : n^2 ≤ (3*t)^2 := Nat.pow_le_pow_left (by omega) 2
    linarith only [hlr, he, hsum, ht', ht, Nat.zero_le n, Nat.zero_le (n^2)]

end AP272

/- Wide -/
namespace AP272
open Finset
open scoped Classical

theorem wide {n c d : ℕ} {F A B : Family} {Q : Finset ℕ}
    (hg : Good n F) (ha : A ⊆ F) (hb : B ⊆ F) (hd : Disjoint A B)
    (hc : c ∈ Icc 1 n) (hI : ∀ S ∈ A, HasStep S 1 ∧ c ∈ S)
    (hq : c ∉ Q) (hQ : Q ⊆ Icc 1 n) (hs : HasStep Q d) (hstep : 3 ≤ d)
    (hr : ∀ S ∈ B, c ∈ S)
    (hf : ∀ S ∈ B, SupportedAt S c) (hh : ∀ S ∈ B, (S ∩ Q).Nonempty) :
    1000*(A.card+B.card) ≤ 325*n^2+10000*n+10000 := by
  obtain ⟨a,b,ha₁,hac,hcb,hbn,hi,hcover⟩ := center_intervals (A := A) hc
    (fun S hS => ⟨(hI S hS).1,(hI S hS).2,hg.1 S (ha hS)⟩)
  have he := external_pairs hg ha hb hd ha₁ hbn hi hcover hq hr hf hh
  have hA : A.card ≤ (Icc a c).card*(Icc c b).card := by
    let I := Icc a c ×ˢ Icc c b
    have sub : A ⊆ I.image (fun p => Icc p.1 p.2) := by
      intro S hS
      obtain ⟨i,h₁,j,h₂,h₃⟩ := hi S hS
      exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨h₁,h₂⟩,h₃.symm⟩
    simpa [I] using (card_le_card sub).trans card_image_le
  have hB := marked_count (restrict_good hg hb) hq hQ hr hf hh
  have ht : (Icc a b).card ≤ n := by rw [Nat.card_Icc]; omega
  have hl : (Icc a c).card + (Icc c b).card = (Icc a b).card + 1 := by
    simp only [Nat.card_Icc]
    omega
  exact wide_cost ht hl (spaced_card hs hstep hQ)
    (spaced_sdiff hs hstep hQ ha₁ (hac.trans hcb) hbn) (spaced_inter hs hstep a b)
    hA hB he

end AP272

/- Unsupported -/
namespace AP272
open Finset
open scoped Classical

theorem unsupported_small (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ c : ℕ, ∀ F : Family, Good n F →
      (∀ S ∈ F, c ∈ S ∧ ¬AP S ∧ ¬ SupportedAt S c) → k*F.card ≤ n^2 := by
  obtain ⟨K,N,h⟩ := large_nonprogressions (2*k)
  refine ⟨max N (2*k*2^(2*K^2)),?_⟩
  intro n hn c F hg hf
  obtain ⟨hn,hc⟩ := max_le_iff.mp hn
  let A := F.filter (fun S => S.card ≤ K)
  let B := F.filter (fun S => ¬S.card ≤ K)
  have ha : A ⊆ F := filter_subset _ _
  have hb : B ⊆ F := filter_subset _ _
  have hA : A.card ≤ n*2^(2*K^2) := by
    apply unsupported_bound (restrict_good hg ha) (fun S hS => (hf S (ha hS)).1)
      (fun _ hS => (mem_filter.mp hS).2)
    intro S hS
    have hbad := (hf S (ha hS)).2.2
    unfold SupportedAt at hbad
    by_contra! hno
    exact hbad hno
  have hB := h n hn B (restrict_good hg hb) (fun S hS =>
    ⟨(hf S (hb hS)).2.1,lt_of_not_ge (mem_filter.mp hS).2⟩)
  have hA' : 2*k*A.card ≤ n^2 := calc
    _ ≤ 2*k*(n*2^(2*K^2)) := Nat.mul_le_mul_left _ hA
    _ = 2*k*2^(2*K^2)*n := by ring
    _ ≤ n*n := Nat.mul_le_mul_right _ hc
    _ = _ := (sq n).symm
  have eq : A.card+B.card = F.card := card_filter_add_card_filter_not _
  rw [← eq,mul_add]
  rw [mul_assoc] at hA' hB
  omega

theorem marked_approx (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ c : ℕ, ∀ Q : Finset ℕ, c ∉ Q → Q ⊆ Icc 1 n →
      ∀ F : Family, Good n F → (∀ S ∈ F, c ∈ S ∧ ¬AP S ∧ (S ∩ Q).Nonempty) →
      k*(F.card + (n-Q.card).choose 2) ≤ k*n.choose 2 + n^2 := by
  obtain ⟨N,h⟩ := unsupported_small k
  refine ⟨N,?_⟩
  intro n hn c Q hc hQ F hg hf
  let A := F.filter (fun S => SupportedAt S c)
  let B := F.filter (fun S => ¬SupportedAt S c)
  have ha : A ⊆ F := filter_subset _ _
  have hb : B ⊆ F := filter_subset _ _
  have hA := marked_count (restrict_good hg ha) hc hQ (fun S hS => (hf S (ha hS)).1)
    (fun _ hS => (mem_filter.mp hS).2) (fun S hS => (hf S (ha hS)).2.2)
  have hB := h n hn c B (restrict_good hg hb) (fun S hS =>
    ⟨(hf S (hb hS)).1,(hf S (hb hS)).2.1,(mem_filter.mp hS).2⟩)
  have eq : A.card+B.card = F.card := card_filter_add_card_filter_not _
  rw [← eq,add_right_comm,mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hA) hB

end AP272

/- StepTail -/
namespace AP272
open Finset

private theorem tail_steps {n : ℕ} {G : Family} (hn : 2 ≤ n) (hg : Good n G)
    (hs : ∀ S ∈ G, ∃ d, 2 ≤ d ∧ HasStep S d) :
    4 * G.card ≤ ∑ d ∈ Icc 2 n, (n / d + 2)^2 := by
  classical
  have hw (S : Finset ℕ) (hS : S ∈ G) : ∃ d ∈ Icc 2 n, HasStep S d := by
    obtain ⟨d, hd, a, m, hm, he⟩ := hs S hS
    by_cases h : m = 1
    · subst m
      exact ⟨2, mem_Icc.mpr ⟨le_rfl, hn⟩, a, 1, by decide, by simp [he]⟩
    have hx : a + 1*d ∈ S := by
      rw [he]
      exact mem_image.mpr ⟨1, mem_range.mpr (by omega), rfl⟩
    have hu := (mem_Icc.mp (hg.1 S hS hx)).2
    rw [one_mul] at hu
    exact ⟨d, mem_Icc.mpr ⟨hd, by omega⟩, a, m, hm, he⟩
  choose! f hf hstep using hw
  have he : G.card = ∑ d ∈ Icc 2 n, (G.filter (fun S => f S = d)).card :=
    card_eq_sum_card_fiberwise (s := G) (t := Icc 2 n) (f := f) hf
  rw [he, mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd' := (mem_Icc.mp hd).1
  apply one_step (d := d) _ (by omega)
  · intro S h
    obtain ⟨hS, rfl⟩ := mem_filter.mp h
    exact hstep S hS
  exact ⟨fun S hS => hg.1 S (mem_filter.mp hS).1,
    fun S hS T hT => hg.2 S (mem_filter.mp hS).1 T (mem_filter.mp hT).1⟩

theorem step_tail {n : ℕ} {G : Family} (hg : Good n G)
    (hs : ∀ S ∈ G, ∃ d, 2 ≤ d ∧ HasStep S d) :
    100 * G.card ≤ 17*n^2 + 200000*n := by
  by_cases hn : 2 ≤ n
  · have he : Icc 1 n = insert 1 (Icc 2 n) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have ht := step_sum n
    rw [he, sum_insert (by simp), Nat.div_one] at ht
    have hsum := tail_steps hn hg hs
    nlinarith only [hsum, ht, Nat.zero_le n, Nat.zero_le (n^2)]
  by_cases hz : n = 0
  · have hempty : G = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨d, _, a, m, hm, he⟩ := hs S hS
      have hx : a ∈ S := by
        rw [he]
        exact mem_image.mpr ⟨0, mem_range.mpr hm, by simp⟩
      have := mem_Icc.mp (hg.1 S hS hx)
      omega
    simp [hempty]
  have hsub : G ⊆ (Icc 1 n).powerset := fun S hS => mem_powerset.mpr (hg.1 S hS)
  have hcard := card_le_card hsub
  have h1 : n = 1 := by omega
  rw [card_powerset, h1, Icc_self, card_singleton, pow_one] at hcard
  omega

end AP272

/- CrossWide -/
namespace AP272
open Finset
open scoped Classical

def Straddles (S : Finset ℕ) (c : ℕ) : Prop :=
  (∃ x ∈ S, x < c) ∧ (∃ y ∈ S, c < y)

lemma center_of_interval {S : Finset ℕ} {c : ℕ} (h : HasStep S 1)
    (hs : Straddles S c) : c ∈ S := by
  obtain ⟨a,m,_,rfl⟩ := h
  obtain ⟨⟨x,hx,hxc⟩,⟨y,hy,hcy⟩⟩ := hs
  obtain ⟨i,_,hi⟩ := mem_image.mp hx
  obtain ⟨j,hj,hj'⟩ := mem_image.mp hy
  rw [mem_range] at hj
  simp only [mul_one] at hi hj'
  exact mem_image.mpr ⟨c-a,mem_range.mpr (by omega),by rw [mul_one]; omega⟩

theorem no_cross_wide :
    ∃ N : ℕ, ∀ n ≥ N, ∀ F : Family, Good n F → n^2 ≤ 2*(F.card+2048*n) →
      ∀ c ∈ Icc 1 n, (∀ S ∈ F, ¬ AP S → c ∈ S) →
      (∀ S ∈ F, c ∉ S → Straddles S c) →
      ∀ Q ∈ F, c ∉ Q → ∀ d, 3 ≤ d → ¬ HasStep Q d := by
  obtain ⟨N,hu⟩ := unsupported_small 1000
  refine ⟨max N 2000000,?_⟩
  intro n hn F hg hbig c hc hr hcross Q hQ hq d hd hs
  obtain ⟨hn,hnum⟩ := max_le_iff.mp hn
  let A := F.filter (fun S => HasStep S 1)
  let B := F.filter (fun S => ¬ AP S ∧ SupportedAt S c)
  let C := F.filter (fun S => AP S ∧ ¬ HasStep S 1)
  let D := F.filter (fun S => ¬ AP S ∧ ¬ SupportedAt S c)
  have ha : A ⊆ F := filter_subset _ _
  have hb : B ⊆ F := filter_subset _ _
  have hC : C ⊆ F := filter_subset _ _
  have hD : D ⊆ F := filter_subset _ _
  have hI (S) (hS : S ∈ A) : HasStep S 1 ∧ c ∈ S := by
    have hi := (mem_filter.mp hS).2
    exact ⟨hi,by_contra fun h => h (center_of_interval hi (hcross S (ha hS) h))⟩
  have hdis : Disjoint A B := by
    apply disjoint_left.mpr
    intro S hA hB
    obtain ⟨a,m,hm,he⟩ := (hI S hA).1
    exact (mem_filter.mp hB).2.1 ⟨a,1,m,by decide,hm,he⟩
  have hbr (S) (hS : S ∈ B) := hr S (hb hS) (mem_filter.mp hS).2.1
  have hit (S) (hS : S ∈ B) : (S ∩ Q).Nonempty := by
    apply hit_other hg (hb hS) hQ
    intro h
    exact hq (h ▸ hbr S hS)
  have h₁ := wide hg ha hb hdis hc hI hq (hg.1 Q hQ) hs hd hbr
    (fun _ h => (mem_filter.mp h).2.2) hit
  have h₂ : 100*C.card ≤ 17*n^2 + 200000*n := by
    apply step_tail (restrict_good hg hC)
    intro S hS
    obtain ⟨hS,hap,hno⟩ := mem_filter.mp hS
    obtain ⟨e,he,he'⟩ := bounded_step (by omega : 0 < n) (hg.1 S hS) hap
    have hne : e ≠ 1 := by rintro rfl; exact hno he'
    have := (mem_Icc.mp he).1
    exact ⟨e,by omega,he'⟩
  have h₃ := hu n hn c D (restrict_good hg hD) (fun S hS =>
    ⟨hr S (hD hS) (mem_filter.mp hS).2.1,(mem_filter.mp hS).2⟩)
  have sub : F ⊆ (A ∪ B) ∪ (C ∪ D) := by
    intro S hS
    simp only [A,B,C,D,mem_union,mem_filter]
    tauto
  have hcard := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_union_le A B) (card_union_le C D))
  have hn' : 2000000*n ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hnum
  omega

end AP272

/- OddShadow -/
namespace AP272
open Finset
open scoped Classical

private theorem odd_step {c d : ℕ} {A : Family} {W : Windows}
    {Q : Finset ℕ} {x : Offset} (hw : Realized c d A W) (hx : x ∈ supply W)
    (hhit : ∀ S ∈ A, (S ∩ Q).Nonempty)
    (hQ : ∀ y ∈ Q, y%2 ≠ c%2) : d%2 = 1 := by
  have hne : W.Nonempty := by
    rcases W.eq_empty_or_nonempty with h | h
    · simp [h, supply, sameSide, crossing, down] at hx
    · exact h
  obtain ⟨p,hp⟩ := hne
  obtain ⟨hlt,hA⟩ := hw p hp
  obtain ⟨y,hy⟩ := hhit _ hA
  obtain ⟨hyw,hyQ⟩ := mem_inter.mp hy
  have hn := hQ y hyQ
  by_contra h
  have he : d%2 = 0 := by omega
  rcases mem_union.mp hyw with hleft | hright
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hleft
    have hle := Nat.mul_le_mul_right d (mem_Icc.mp hi).2
    have hm : i*d%2 = 0 := by rw [Nat.mul_mod, he, mul_zero]; rfl
    omega
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hright
    have hm : i*d%2 = 0 := by rw [Nat.mul_mod, he, mul_zero]; rfl
    omega

private theorem odd_place {c d i : ℕ} {r : Bool}
    (hd : d%2 = 1) (hi : i%2 = 1) (hv : Valid c d r i) :
    place c d r i % 2 ≠ c % 2 := by
  have hm : i*d%2 = 1 := by rw [Nat.mul_mod, hd, hi]
  cases r
  · have := hv.2 rfl
    change (c-i*d)%2 ≠ c%2
    omega
  · change (c+i*d)%2 ≠ c%2
    omega

private theorem odd_pair {c d : ℕ} {x : Offset}
    (hd : d%2 = 1) (hc : CodeOK c d x) :
    ∃ y ∈ (pack (ends c d x)).1, y%2 ≠ c%2 := by
  have ho : x.2.1%2 = 1 ∨ x.2.2%2 = 1 := by
    by_contra! hn
    have h := Nat.dvd_gcd (show 2 ∣ x.2.1 by omega) (show 2 ∣ x.2.2 by omega)
    rw [hc.2.2.2.1.gcd_eq_one] at h
    omega
  rcases ho with h | h
  · exact ⟨(ends c d x).1, by simp [pack], odd_place hd h hc.2.1⟩
  · exact ⟨(ends c d x).2, by simp [pack], odd_place hd h hc.2.2.1⟩

-- A subfamily of a shadow is itself a family of pairs avoiding c.
private theorem shadow_pairs {c : ℕ} {A B : Family} (hsub : B ⊆ shadow c A) :
    shadow c B = B := by
  have shape (p) (hp : p ∈ B) : p.card = 2 ∧ c ∉ p := by
    obtain ⟨S,_,h⟩ := mem_biUnion.mp (hsub hp)
    obtain ⟨hS,hcard⟩ := mem_powersetCard.mp h
    exact ⟨hcard,fun hcp => (mem_erase.mp (hS hcp)).1 rfl⟩
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,h⟩ := mem_biUnion.mp hp
    obtain ⟨hpq,hcard⟩ := mem_powersetCard.mp h
    have he := eq_of_subset_of_card_le (hpq.trans (erase_subset _ _))
      (show q.card ≤ p.card by rw [(shape q hq).1,hcard])
    exact he.symm ▸ hq
  · intro hp
    obtain ⟨hcard,hc⟩ := shape p hp
    exact mem_biUnion.mpr ⟨p,hp,mem_powersetCard.mpr
      ⟨by rw [erase_eq_of_notMem hc],hcard⟩⟩

theorem odd_shadow {n c : ℕ} {A : Family} {Q : Finset ℕ} (hn : 0 < n)
    (hA : ∀ S ∈ A, S ⊆ Icc 1 n ∧ AP S ∧ c ∈ S)
    (hhit : ∀ S ∈ A, (S ∩ Q).Nonempty)
    (hQ : ∀ x ∈ Q, x%2 ≠ c%2) :
    A.card ≤ ((shadow c A).filter (fun p => ∃ x ∈ p, x%2 ≠ c%2)).card + 500*n := by
  let B := (shadow c A).filter (fun p => ∃ x ∈ p, x%2 ≠ c%2)
  have hb : shadow c B = B := shadow_pairs (filter_subset _ _)
  obtain ⟨W,hW,hle⟩ := windows_for hn hA
  have hcodes : ∀ d ∈ Icc 1 n, ∀ x ∈ supply (W d),
      CodeOK c d x ∧ (pack (ends c d x)).1 ∈ shadow c B := by
    intro d hd x hx
    obtain ⟨hok,hm⟩ := supply_mem (mem_Icc.mp hd).1 (hW d hd) hx
    rw [hb]
    exact ⟨hok,mem_filter.mpr ⟨hm,odd_pair (odd_step (hW d hd) hx hhit hQ) hok⟩⟩
  have hu := total_supply W hcodes
  rw [hb] at hu
  have hl : (∑ d ∈ Icc 1 n, 2 * (W d).card) ≤
      ∑ d ∈ Icc 1 n, ((supply (W d)).card + 1000) :=
    sum_le_sum (fun d _ => supply_count (W d))
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Icc] at hl
  change A.card ≤ B.card + 500*n
  omega

end AP272

/- Parity -/
namespace AP272
open Finset

def opposite (n c : ℕ) :=
  (Icc 1 n).filter (fun x => x%2 ≠ c%2)

theorem step_two_subset {n c : ℕ} {Q : Finset ℕ} (hQ : Q ⊆ Icc 1 n)
    (hstep : HasStep Q 2) (hq : c ∉ Q)
    (hl : ∃ x ∈ Q, x < c) (hr : ∃ y ∈ Q, c < y) : Q ⊆ opposite n c := by
  intro z hz
  refine mem_filter.mpr ⟨hQ hz, ?_⟩
  intro he
  obtain ⟨a, m, _, h⟩ := hstep
  obtain ⟨x, hx, hxc⟩ := hl
  obtain ⟨y, hy, hcy⟩ := hr
  rw [h] at hx hy hz
  obtain ⟨i, _, hix⟩ := mem_image.mp hx
  obtain ⟨j, hj, hjy⟩ := mem_image.mp hy
  obtain ⟨k, _, hkz⟩ := mem_image.mp hz
  rw [mem_range] at hj
  apply hq
  rw [h]
  exact mem_image.mpr ⟨(c-a)/2, mem_range.mpr (by omega), by omega⟩

theorem step_two_parity {n c : ℕ} {Q : Finset ℕ} (hQ : Q ⊆ Icc 1 n)
    (hstep : HasStep Q 2) (hq : c ∉ Q)
    (hl : ∃ x ∈ Q, x < c) (hr : ∃ y ∈ Q, c < y) :
    ∀ z ∈ Q, z%2 ≠ c%2 :=
  fun _ hz => (mem_filter.mp (step_two_subset hQ hstep hq hl hr hz)).2

theorem opposite_card (n c : ℕ) : 2 * (opposite n c).card ≤ n+1 := by
  have h : (opposite n c).card ≤ (range ((n+1)/2)).card := by
    apply card_le_card_of_injOn (fun x => (x-1)/2)
    · intro x hx
      have := mem_Icc.mp (mem_filter.mp hx).1
      apply mem_range.mpr
      change (x-1)/2 < (n+1)/2
      omega
    · intro x hx y hy he
      obtain ⟨hx, hxc⟩ := mem_filter.mp hx
      obtain ⟨hy, hyc⟩ := mem_filter.mp hy
      change (x-1)/2 = (y-1)/2 at he
      rw [mem_Icc] at hx hy
      omega
  rw [card_range] at h
  omega

end AP272

/- OddPairs -/
namespace AP272
open Finset
open scoped Classical

theorem odd_pairs {n c : ℕ} {F A B : Family} {Q : Finset ℕ}
    (hg : Good n F) (ha : A ⊆ F) (hb : B ⊆ F) (hd : Disjoint A B)
    (hn : 0 < n) (hA : ∀ S ∈ A, AP S ∧ c ∈ S)
    (hq : c ∉ Q) (hQ : ∀ x ∈ Q, x%2 ≠ c%2)
    (hr : ∀ S ∈ B, c ∈ S) (hf : ∀ S ∈ B, SupportedAt S c)
    (hh : ∀ S ∈ A ∪ B, (S ∩ Q).Nonempty) :
    A.card+B.card+(n-(opposite n c).card).choose 2 ≤ n.choose 2 + 500*n := by
  let P := (shadow c A).filter (fun p => ∃ x ∈ p, x%2 ≠ c%2)
  let U := Icc 1 n
  let O := opposite n c
  have hs : A.card ≤ P.card + 500*n := odd_shadow hn
    (fun S hS => ⟨hg.1 S (ha hS),(hA S hS).1,(hA S hS).2⟩)
    (fun S hS => hh S (mem_union.mpr (.inl hS))) hQ
  choose! p hp hsize hm hpriv using fun S (hS : S ∈ B) =>
    private_marked (hf S hS) hq (hh S (mem_union.mpr (.inr hS)))
  have inj : Set.InjOn p B := by
    intro S hS T hT he
    by_contra hne
    apply hpriv S hS T (hr S hS) (hr T hT) _ (hg.2 S (hb hS) T (hb hT) hne)
    rw [he]
    exact (hp T hT).trans (erase_subset _ _)
  have hd₁ : Disjoint P (B.image p) := by
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hv'
    obtain ⟨T,hT,hpT⟩ := mem_biUnion.mp (mem_filter.mp hv).1
    have hne : S ≠ T := fun h => disjoint_left.mp hd (h.symm ▸ hT) hS
    exact hpriv S hS T (hr S hS) (hA T hT).2
      ((mem_powersetCard.mp hpT).1.trans (erase_subset _ _)) (hg.2 S (hb hS) T (ha hT) hne)
  have key (v) (hv : v ∈ P ∪ B.image p) :
      v ∈ U.powersetCard 2 ∧ ∃ x ∈ v, x%2 ≠ c%2 := by
    rcases mem_union.mp hv with h|h
    · obtain ⟨hx,ho⟩ := mem_filter.mp h
      obtain ⟨T,hT,hpT⟩ := mem_biUnion.mp hx
      obtain ⟨hs,h₂⟩ := mem_powersetCard.mp hpT
      exact ⟨mem_powersetCard.mpr ⟨hs.trans ((erase_subset _ _).trans
        (hg.1 T (ha hT))),h₂⟩,ho⟩
    obtain ⟨S,hS,rfl⟩ := mem_image.mp h
    obtain ⟨x,hx⟩ := hm S hS
    exact ⟨mem_powersetCard.mpr ⟨(hp S hS).trans ((erase_subset _ _).trans
      (hg.1 S (hb hS))),hsize S hS⟩,x,(mem_inter.mp hx).1,hQ x (mem_inter.mp hx).2⟩
  have hd₂ : Disjoint (P ∪ B.image p) ((U \ O).powersetCard 2) := by
    apply disjoint_left.mpr
    intro v hv h
    obtain ⟨_,x,hx,ho⟩ := key v hv
    obtain ⟨hu,hn⟩ := mem_sdiff.mp ((mem_powersetCard.mp h).1 hx)
    exact hn (mem_filter.mpr ⟨hu,ho⟩)
  have sub : (P ∪ B.image p) ∪ (U \ O).powersetCard 2 ⊆ U.powersetCard 2 := by
    intro v hv
    rcases mem_union.mp hv with h|h
    · exact (key v h).1
    obtain ⟨hs,h₂⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨hs.trans sdiff_subset,h₂⟩
  have ho : O ⊆ U := filter_subset _ _
  have hu : U.card = n := by simp [U]
  have h := card_le_card sub
  rw [card_union_of_disjoint hd₂,card_union_of_disjoint hd₁,card_image_of_injOn inj,
    card_powersetCard,card_powersetCard,card_sdiff_of_subset ho,hu] at h
  unfold O at h
  omega

end AP272

/- CrossCost -/
namespace AP272

theorem cross_arithmetic {n A B C D p : ℕ} (hn : 100000 ≤ n)
    (hbig : n^2 ≤ 2*(A+B+C+D+2048*n))
    (hs : A+B+(n-p).choose 2 ≤ n.choose 2 + 500*n)
    (hc : 4*C ≤ (n/2+2)^2) (hd : 1000*D ≤ n^2) (hp : 2*p ≤ n+1) : False := by
  have h₄ : n ≤ 2*(n-p-1)+3 := by omega
  have h₅ : 2*(n/2+2) ≤ n+4 := by omega
  have hx := Nat.pow_le_pow_left h₄ 2
  have hy := Nat.pow_le_pow_left h₅ 2
  have hu := Nat.mul_le_mul_right n hn
  have hsq := Nat.mul_le_mul_right (n-p-1) (show n-p-1 ≤ n-p by omega)
  have hb := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  rw [Nat.choose_two_right,Nat.choose_two_right] at hs
  have hv : 2*(A+B) + (n-p)*(n-p-1) ≤ n*(n-1)+1000*n+1 := by omega
  have hu' : 2*(A+B) + (n-p-1)^2 ≤ n*n+1000*n+1 := by
    rw [sq]
    omega
  have hle := Nat.sub_le (n-p) 1
  have hle' := Nat.sub_le n p
  linarith only [hbig,hc,hd,hx,hy,hu,hu',hn,hle,hle']

end AP272

/- Cross -/
namespace AP272
open Finset
open scoped Classical

theorem no_cross :
    ∃ N : ℕ, ∀ n ≥ N, ∀ F : Family, Good n F → n^2 ≤ 2*(F.card+2048*n) →
      ∀ c ∈ Icc 1 n, (∀ S ∈ F, ¬ AP S → c ∈ S) →
      (∀ S ∈ F, c ∉ S → Straddles S c) → ∀ S ∈ F, c ∈ S := by
  obtain ⟨N,hw⟩ := no_cross_wide
  obtain ⟨M,hu⟩ := unsupported_small 1000
  refine ⟨max N (max M 100000),?_⟩
  intro n hn F hg hbig c hc hr hcross Q hQ
  by_contra hq
  obtain ⟨hn,hM⟩ := max_le_iff.mp hn
  obtain ⟨hM,hnum⟩ := max_le_iff.mp hM
  have hn' : 0 < n := by omega
  let A := F.filter (fun S => AP S ∧ c ∈ S)
  let B := F.filter (fun S => ¬ AP S ∧ SupportedAt S c)
  let C := F.filter (fun S => c ∉ S)
  let D := F.filter (fun S => ¬ AP S ∧ ¬ SupportedAt S c)
  have ha : A ⊆ F := filter_subset _ _
  have hb : B ⊆ F := filter_subset _ _
  have hc' : C ⊆ F := filter_subset _ _
  have hd : D ⊆ F := filter_subset _ _
  have step (S) (hS : S ∈ F) (h : c ∉ S) : HasStep S 2 := by
    have hap : AP S := by_contra fun hj => h (hr S hS hj)
    obtain ⟨d,hi,hs⟩ := bounded_step hn' (hg.1 S hS) hap
    have h₁ : d ≠ 1 := by
      rintro rfl
      exact h (center_of_interval hs (hcross S hS h))
    have h₂ : ¬3 ≤ d := fun he => hw n hn F hg hbig c hc hr hcross S hS h d he hs
    have := (mem_Icc.mp hi).1
    rwa [show d = 2 by omega] at hs
  have hd' : Disjoint A B := disjoint_left.mpr (fun _ h h' =>
    (mem_filter.mp h').2.1 (mem_filter.mp h).2.1)
  have hbr (S) (hS : S ∈ B) := hr S (hb hS) (mem_filter.mp hS).2.1
  have hit (S) (hS : S ∈ A ∪ B) : (S ∩ Q).Nonempty := by
    have hs : c ∈ S := (mem_union.mp hS).elim (fun h => (mem_filter.mp h).2.2) (hbr S)
    exact hit_other hg (union_subset ha hb hS) hQ (fun he => hq (he ▸ hs))
  have hp := step_two_parity (hg.1 Q hQ) (step Q hQ hq) hq
    (hcross Q hQ hq).1 (hcross Q hQ hq).2
  have h₁ := odd_pairs hg ha hb hd' hn' (fun _ h => (mem_filter.mp h).2) hq hp hbr
    (fun _ h => (mem_filter.mp h).2.2) hit
  have h₂ := one_step (d := 2) (restrict_good hg hc') (by decide)
    (fun S h => step S (hc' h) (mem_filter.mp h).2)
  have h₃ := hu n hM c D (restrict_good hg hd) (fun S hS =>
    ⟨hr S (hd hS) (mem_filter.mp hS).2.1,(mem_filter.mp hS).2⟩)
  have sub : F ⊆ (A ∪ B) ∪ (C ∪ D) := by
    intro S hS
    simp only [A,B,C,D,mem_union,mem_filter]
    tauto
  have hcard := ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_union_le A B) (card_union_le C D))
  exact cross_arithmetic hnum (by omega) h₁ h₂ h₃ (opposite_card n c)

end AP272

/- Reflection -/
namespace AP272
open Finset

variable {n x c : ℕ} {S T : Finset ℕ} {F : Family}

def reflectSet (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.image (fun x => n+1-x)

def reflectFamily (n : ℕ) (F : Family) : Family :=
  F.image (reflectSet n)

theorem reflect_mem_Icc (hx : x ∈ Icc 1 n) : n+1-x ∈ Icc 1 n := by
  rw [mem_Icc] at hx ⊢
  omega

theorem reflect_point_twice (hx : x ∈ Icc 1 n) : n+1-(n+1-x) = x := by
  rw [mem_Icc] at hx
  omega

theorem reflectSet_subset (hs : S ⊆ Icc 1 n) : reflectSet n S ⊆ Icc 1 n := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact reflect_mem_Icc (hs hx)

theorem reflectSet_mem_iff (hs : S ⊆ Icc 1 n) (hx : x ∈ Icc 1 n) :
    n+1-x ∈ reflectSet n S ↔ x ∈ S := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    have hy' := mem_Icc.mp (hs hy)
    have hx' := mem_Icc.mp hx
    have hyx : y = x := by omega
    rwa [← hyx]
  · exact fun h => mem_image.mpr ⟨x,h,rfl⟩

theorem reflectSet_twice (hs : S ⊆ Icc 1 n) :
    reflectSet n (reflectSet n S) = S := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rwa [reflect_point_twice (hs hz)]
  · intro h
    exact mem_image.mpr ⟨n+1-x, mem_image.mpr ⟨x,h,rfl⟩, reflect_point_twice (hs h)⟩

theorem reflectSet_card (hs : S ⊆ Icc 1 n) : (reflectSet n S).card = S.card := by
  apply card_image_of_injOn
  intro x hx y hy he
  change n+1-x = n+1-y at he
  have h₁ := mem_Icc.mp (hs hx)
  have h₂ := mem_Icc.mp (hs hy)
  omega

theorem reflectSet_inter (hs : S ⊆ Icc 1 n) (ht : T ⊆ Icc 1 n) :
    reflectSet n (S ∩ T) = reflectSet n S ∩ reflectSet n T := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨hyS,hyT⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨mem_image.mpr ⟨y,hyS,rfl⟩,mem_image.mpr ⟨y,hyT,rfl⟩⟩
  · intro h
    obtain ⟨hxS,hxT⟩ := mem_inter.mp h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hxS
    exact mem_image.mpr ⟨y,mem_inter.mpr ⟨hy,(reflectSet_mem_iff ht (hs hy)).mp hxT⟩,rfl⟩

-- Reverse the progression indices so the reflected step is still positive.
theorem reflectSet_ap (hs : S ⊆ Icc 1 n) (ha : AP S) : AP (reflectSet n S) := by
  obtain ⟨a,d,k,hd,hk,rfl⟩ := ha
  have htop := (mem_Icc.mp (hs (mem_image.mpr
    ⟨k-1,mem_range.mpr (by omega),rfl⟩))).2
  refine ⟨n+1-(a+(k-1)*d),d,k,hd,hk,?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    rw [mem_range] at hi
    refine mem_image.mpr ⟨k-1-i,mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_mul (k-1) i d]
    have := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
    omega
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rw [mem_range] at hi
    refine mem_image.mpr ⟨a+(k-1-i)*d,
      mem_image.mpr ⟨k-1-i,mem_range.mpr (by omega),rfl⟩,?_⟩
    rw [Nat.sub_mul (k-1) i d]
    have := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
    omega

theorem reflectSet_ap_iff (hs : S ⊆ Icc 1 n) : AP (reflectSet n S) ↔ AP S := by
  refine ⟨fun h => ?_,reflectSet_ap hs⟩
  have h' := reflectSet_ap (reflectSet_subset hs) h
  rwa [reflectSet_twice hs] at h'

theorem reflectFamily_mem_iff (hg : Good n F) (hs : S ⊆ Icc 1 n) :
    reflectSet n S ∈ reflectFamily n F ↔ S ∈ F := by
  constructor
  · intro h
    obtain ⟨T,hT,he⟩ := mem_image.mp h
    have he' := congrArg (reflectSet n) he
    rw [reflectSet_twice (hg.1 T hT),reflectSet_twice hs] at he'
    rwa [← he']
  · exact fun h => mem_image.mpr ⟨S,h,rfl⟩

theorem reflectFamily_twice (hg : Good n F) :
    reflectFamily n (reflectFamily n F) = F := by
  ext S
  constructor
  · intro h
    obtain ⟨T,hT,rfl⟩ := mem_image.mp h
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hT
    rwa [reflectSet_twice (hg.1 A hA)]
  · intro h
    exact mem_image.mpr ⟨reflectSet n S,mem_image.mpr ⟨S,h,rfl⟩,
      reflectSet_twice (hg.1 S h)⟩

theorem reflectFamily_card (hg : Good n F) :
    (reflectFamily n F).card = F.card := by
  apply card_image_of_injOn
  intro S hS T hT he
  have he' := congrArg (reflectSet n) he
  rwa [reflectSet_twice (hg.1 S hS),reflectSet_twice (hg.1 T hT)] at he'

theorem reflect_good (hg : Good n F) : Good n (reflectFamily n F) := by
  constructor
  · intro S hS
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
    exact reflectSet_subset (hg.1 A hA)
  intro S hS T hT hne
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hT
  have hAB : A ≠ B := fun he => hne (congrArg (reflectSet n) he)
  rw [← reflectSet_inter (hg.1 A hA) (hg.1 B hB)]
  exact reflectSet_ap (inter_subset_left.trans (hg.1 A hA)) (hg.2 A hA B hB hAB)

theorem reflect_nonAP_root (hg : Good n F) (hc : c ∈ Icc 1 n)
    (hr : ∀ S ∈ F, ¬ AP S → c ∈ S) :
    ∀ S ∈ reflectFamily n F, ¬ AP S → n+1-c ∈ S := by
  intro S hS hnot
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
  apply (reflectSet_mem_iff (hg.1 A hA) hc).mpr
  exact hr A hA (fun hap => hnot (reflectSet_ap (hg.1 A hA) hap))

end AP272

/- EndpointReduction -/
namespace AP272

theorem from_endpoints (he : ∃ N : ℕ, ∀ n ≥ N, Endpoints n) : AP272.linearBound := by
  obtain ⟨A,ha⟩ := sparse_eventually
  obtain ⟨B,hb⟩ := he
  apply from_structural
  refine ⟨max A B,fun n hn => ?_⟩
  exact ⟨ha n (max_le_iff.mp hn).1,hb n (max_le_iff.mp hn).2⟩

end AP272

/- RightReduction -/
namespace AP272
open Finset
open scoped Classical

def RightShape (n : ℕ) : Prop :=
  ∀ F : Family, Good n F → n^2 ≤ 2*(F.card+2048*n) →
    ∀ c ∈ Icc 1 n, (∀ S ∈ F, ¬ AP S → c ∈ S) →
      (∃ Q ∈ F, c ∉ Q ∧ ∀ x ∈ Q, c < x) → EndShape n F

theorem right_reduction (h : ∃ N : ℕ, ∀ n ≥ N, RightShape n) :
    ∃ N : ℕ, ∀ n ≥ N, Endpoints n := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨M,hM⟩ := no_cross
  refine ⟨max N M,?_⟩
  intro n hn F hg hbig hr
  obtain ⟨c,hc,hr⟩ := hr
  obtain ⟨hn,hm⟩ := max_le_iff.mp hn
  by_cases hcross : ∀ S ∈ F, c ∉ S → Straddles S c
  · exact ⟨F,hg,rfl,Or.inl ⟨c,hM n hm F hg hbig c hc hr hcross⟩⟩
  push Not at hcross
  obtain ⟨Q,hQ,hq,hside⟩ := hcross
  by_cases hright : ∀ x ∈ Q, c < x
  · exact ⟨F,hg,rfl,hN n hn F hg hbig c hc hr ⟨Q,hQ,hq,hright⟩⟩
  push Not at hright
  obtain ⟨x,hx,hxc⟩ := hright
  have hxne : x ≠ c := fun he => hq (he ▸ hx)
  have hl : ∀ y ∈ Q, y < c := by
    intro y hy
    have hyne : y ≠ c := fun he => hq (he ▸ hy)
    by_contra! hyc
    exact hside ⟨⟨x,hx,by omega⟩,⟨y,hy,by omega⟩⟩
  have hg' := reflect_good hg
  have he := reflectFamily_card hg
  refine ⟨_,hg',he,hN n hn _ hg' (by rw [he]; exact hbig) _
    (reflect_mem_Icc hc) (reflect_nonAP_root hg hc hr) ?_⟩
  have hsub := hg.1 Q hQ
  refine ⟨reflectSet n Q,(reflectFamily_mem_iff hg hsub).mpr hQ,
    fun h => hq ((reflectSet_mem_iff hsub hc).mp h),?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  have := hl z hz
  have := mem_Icc.mp hc
  omega

theorem from_right (h : ∃ N : ℕ, ∀ n ≥ N, RightShape n) : AP272.linearBound :=
  from_endpoints (right_reduction h)

end AP272

/- RightIntervals -/
namespace AP272
open Finset
open scoped Classical

theorem right_intervals {n c a b : ℕ} {F : Family} (fr : RightFrame n c a b F)
    (hg : Good n F) (hs : 100*(a+(n-b)) ≤ n)
    (hi : ∀ S ∈ F, c ∉ S → HasStep S 1) : EndShape n F := by
  let P := (Icc (c+1) a ×ˢ Icc b n).filter (fun p => Icc p.1 p.2 ∈ F)
  have h₁ := fr.ca
  have h₂ := fr.ab
  have h₃ := fr.bn
  have out (S) (hS : S ∈ F) (h : c ∉ S) :
      ∃ p ∈ P, S = Icc p.1 p.2 := by
    obtain ⟨x,m,hm,he⟩ := hi S hS h
    have he' : S = Icc x (x+(m-1)) := by
      rw [he]
      ext t
      simp only [mem_image,mem_range,mul_one,mem_Icc]
      constructor
      · rintro ⟨i,hi,rfl⟩
        omega
      rintro ⟨hl,hu⟩
      exact ⟨t-x,by omega,by omega⟩
    obtain ⟨⟨u,hu,hua⟩,v,hv,hbv⟩ := fr.outside S hS h
    have hn : x+(m-1) ≤ n := (mem_Icc.mp (hg.1 S hS (show x+(m-1) ∈ S by
      rw [he']; exact mem_Icc.mpr ⟨by omega,le_rfl⟩))).2
    rw [he',mem_Icc] at hu hv h
    exact ⟨(x,x+(m-1)),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,hn⟩⟩,he' ▸ hS⟩,he'⟩
  refine Or.inr ⟨a,n-b,c,P,(mem_Icc.mp fr.c_mem).1,h₁.le,hs,?_,?_,?_,out⟩
  · intro p hp
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hp).1
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    obtain ⟨hl',hu'⟩ := mem_Icc.mp hj
    exact ⟨hl,hu,by omega,hu'⟩
  · obtain ⟨Q,hQ,hq,_,hb⟩ := fr.right
    obtain ⟨p,hp,he⟩ := out Q hQ hq
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hp).1
    have hl := (mem_Icc.mp hi).2
    have hu := (mem_Icc.mp hj).1
    have hh := hb p.2 (by rw [he]; exact mem_Icc.mpr ⟨by omega,le_rfl⟩)
    exact ⟨p,hp,by omega⟩
  exact fun _ hp => (mem_filter.mp hp).2

end AP272

/- FewAP -/
namespace AP272
open Finset
open scoped Classical

theorem few_ap {n c a b : ℕ} {F : Family} (fr : RightFrame n c a b F)
    (hg : Good n F) (hn : 1000000 ≤ n) (hs : 100*a ≤ n) :
    20*(F.filter AP).card ≤ n^2 := by
  have hsub : F.filter AP ⊆ F := filter_subset _ _
  have hcorner (S) (h : S ∈ F.filter AP) :
      (∃ x ∈ S, x ≤ a) ∧ (∃ y ∈ S, 0 ≤ y) := by
    have low : ∃ x ∈ S, x ≤ a := by
      by_cases hc : c ∈ S
      · exact ⟨c,hc,fr.ca.le⟩
      exact (fr.outside S (hsub h) hc).1
    obtain ⟨x,hx,hxa⟩ := low
    exact ⟨⟨x,hx,hxa⟩,x,hx,Nat.zero_le _⟩
  have h := corner (by omega : 0 < n) (by omega : a ≤ n) (restrict_good hg hsub)
    (fun _ hS => (mem_filter.mp hS).2) hcorner
  rw [Nat.sub_zero] at h
  have hsq : n.sqrt*n.sqrt ≤ n := Nat.sqrt_le n
  have hl : 1000 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have h1 := Nat.mul_le_mul_right n hs
  have h2 := Nat.mul_le_mul_right n.sqrt hl
  have h3 : 500*(n.sqrt+1) ≤ n := by omega
  have h4 := Nat.mul_le_mul_left n h3
  linarith only [h,h1,h4,Nat.zero_le (n^2)]

end AP272

/- NoShort -/
namespace AP272
open Finset
open scoped Classical

private lemma short_arithmetic {n p A B : ℕ} (hn : 100000 ≤ n) (hp : 2*p ≤ n+1)
    (hb : 100*(B+(n-p).choose 2) ≤ 100*n.choose 2 + n^2)
    (ha : 20*A ≤ n^2) (hg : n^2 ≤ 2*(A+B+2048*n)) : False := by
  have h₄ : n ≤ 2*(n-p-1)+3 := by omega
  have hx := Nat.pow_le_pow_left h₄ 2
  have hu := Nat.mul_le_mul_right n hn
  have hsq := Nat.mul_le_mul_right (n-p-1) (show n-p-1 ≤ n-p by omega)
  have ht := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  rw [Nat.choose_two_right,Nat.choose_two_right] at hb
  have hv : 200*B + 100*((n-p)*(n-p-1)) ≤ 100*(n*(n-1))+2*n^2+100 := by omega
  have hu' : 200*B + 100*(n-p-1)^2 ≤ 100*(n*n)+2*n^2+100 := by
    rw [sq]
    omega
  linarith only [hg,ha,hx,hu,hu',hn,Nat.sub_le (n-p) 1,Nat.sub_le n p]

theorem no_short :
    ∃ N : ℕ, ∀ n ≥ N, ∀ F : Family, Good n F → n^2 ≤ 2*(F.card+2048*n) →
      20*(F.filter AP).card ≤ n^2 → ∀ c : ℕ, (∀ S ∈ F, ¬AP S → c ∈ S) →
      ∀ Q ∈ F, c ∉ Q → HasStep Q 1 := by
  obtain ⟨N,h⟩ := marked_approx 100
  refine ⟨max N 100000,?_⟩
  intro n hn F hg hbig hsmall c hr Q hQ hq
  obtain ⟨hn,hnum⟩ := max_le_iff.mp hn
  have hap : AP Q := by_contra fun h => hq (hr Q hQ h)
  obtain ⟨d,hi,hs⟩ := bounded_step (by omega : 0 < n) (hg.1 Q hQ) hap
  by_cases hd : d = 1
  · rwa [hd] at hs
  have := (mem_Icc.mp hi).1
  have hcard := spaced_interval hs (by decide : 1 ≤ 2) (by omega) 1 n
  rw [inter_eq_left.mpr (hg.1 Q hQ),Nat.card_Icc] at hcard
  have hp : 2*Q.card ≤ n+1 := by omega
  let B := F.filter (fun S => ¬AP S)
  have hb : B ⊆ F := filter_subset _ _
  have hf (S) (hS : S ∈ B) : c ∈ S ∧ ¬AP S ∧ (S ∩ Q).Nonempty := by
    have hno := (mem_filter.mp hS).2
    exact ⟨hr S (hb hS) hno,hno,hit_other hg (hb hS) hQ (fun h => hno (h.symm ▸ hap))⟩
  have hall := h n hn c Q hq (hg.1 Q hQ) B (restrict_good hg hb) hf
  have he : (F.filter AP).card+B.card = F.card := card_filter_add_card_filter_not AP
  exact False.elim (short_arithmetic hnum hp hall hsmall (by rw [he]; exact hbig))

end AP272

/- StabilityReduction -/
namespace AP272
open Finset
open scoped Classical

def Stability (n : ℕ) : Prop :=
  ∀ F : Family, Good n F → n^2 ≤ 2*(F.card+2048*n) →
    ∀ c a b : ℕ, RightFrame n c a b F → (∀ S ∈ F, ¬AP S → c ∈ S) →
      100*(a+(n-b)) ≤ n

theorem from_stability (h : ∃ N : ℕ, ∀ n ≥ N, Stability n) : AP272.linearBound := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨M,hM⟩ := no_short
  apply from_right
  refine ⟨max N (max M 1000000),?_⟩
  intro n hn F hg hbig c hc hr hq
  obtain ⟨hn,hm⟩ := max_le_iff.mp hn
  obtain ⟨hm,hl⟩ := max_le_iff.mp hm
  obtain ⟨a,b,fr⟩ := right_frame hg hc hr hq
  have hs := hN n hn F hg hbig c a b fr hr
  have hf := few_ap fr hg hl (by omega)
  exact right_intervals fr hg hs (hM n hm F hg hbig hf c hr)

end AP272

/- C797 -/
namespace AP272
open Finset
open scoped Classical

theorem stability_eventually : ∃ N : ℕ, ∀ n ≥ N, Stability n := by
  obtain ⟨N,hN⟩ := witness_approx 8000000
  obtain ⟨M,hM⟩ := scale_small 17600000000
  refine ⟨max 2 (max N M),?_⟩
  intro n hn F hg hsize c a b fr hr
  obtain ⟨hn,hl⟩ := max_le_iff.mp hn
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hl
  obtain ⟨A,I,t,z,ha,hi,hap,hA,hI,ht,hz⟩ := frame_parts fr hn hg
  let G := F.filter (fun S => ¬ AP S)
  let H := G.filter (fun S => ∃ x p, Witness S c a b x p)
  let U := G.filter (fun S => ¬∃ x p, Witness S c a b x p)
  have hG : G ⊆ F := filter_subset _ _
  have hH : H ⊆ G := filter_subset _ _
  have hU : U ⊆ G := filter_subset _ _
  have root (S) (hS : S ∈ G) : c ∈ S ∧ ¬AP S :=
    ⟨hr S (hG hS) (mem_filter.mp hS).2,(mem_filter.mp hS).2⟩
  have bu := hN n hn₁ c a b F U fr hg (hU.trans hG)
    (fun S hS => ⟨(root S (hU hS)).1,(root S (hU hS)).2,(mem_filter.mp hS).2⟩)
  have exists_pair (S) (hs : S ∈ H) : ∃ x p, Witness S c a b x p :=
    (mem_filter.mp hs).2
  choose! f g hw using exists_pair
  let L := H.filter (fun S => g S ≤ b)
  let R := H.filter (fun S => ¬ g S ≤ b)
  have hL : L ⊆ H := filter_subset _ _
  have hR : R ⊆ H := filter_subset _ _
  have bo := outer_intervals (f := f) (g := g) fr.ca.le fr.ab fr.bn hg hi
    ((hR.trans hH).trans hG) hI (fun S hS => root S (hH (hR hS)))
    (fun S hS => hw S (hR hS)) (fun S hS => lt_of_not_ge (mem_filter.mp hS).2)
  let P := L.image (fun S => (f S,g S))
  have hlf := (hL.trans hH).trans hG
  obtain ⟨hcard,havoid⟩ := witness_image (f := f) (g := g) hg hlf
    (fun S hS => root S (hH (hL hS))) (fun S hS => hw S (hL hS))
  have hp : P ⊆ midPool a b := by
    intro p h
    obtain ⟨S,hS,rfl⟩ := mem_image.mp h
    have w := hw S (hL hS)
    exact mem_midPool (mem_Icc.mp (hg.1 S (hlf hS) w.left_mem)).1
      w.1 w.2.2.1 (mem_filter.mp hS).2
  have bm := mid_region (A := A) (by omega : 0 < n) fr.ca.le fr.ab fr.bn
    (fun S hS => ⟨hg.1 S (ha hS),(hA S hS).1,(hA S hS).2.1⟩)
    (fun S hS => (hA S hS).2.2) hp
    (fun p h S hS => havoid p h S (ha hS) (hA S hS).1 (hA S hS).2.1)
  have hP : P.card = L.card := hcard
  rw [hP] at bm
  have he₁ : (F.filter AP).card + G.card = F.card := card_filter_add_card_filter_not AP
  have he₂ : H.card + U.card = G.card := card_filter_add_card_filter_not _
  have he₃ : L.card + R.card = H.card := card_filter_add_card_filter_not _
  have split : F.card ≤ (A.card+L.card)+(I.card+R.card)+t+z+U.card := by
    omega
  exact total_cost fr.ab fr.bn hsize split bm bo ht hz bu (hM n hn₂)

theorem c797 : AP272.linearBound := from_stability stability_eventually

end AP272
