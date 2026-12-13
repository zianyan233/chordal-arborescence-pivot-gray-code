import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Max

open Finset
open scoped Classical
set_option autoImplicit false
namespace SimplicialPivot

variable {α β : Type} {L : α → α → Prop} {P Q R : α → Prop} {a b c d : α}

/-- A subdivision certificate for a nonempty Gray path. -/
inductive Trace (L : α → α → Prop) : (α → Prop) → α → α → Prop where
  | single {P : α → Prop} {a : α} (one : ∀ x, P x ↔ x = a) : Trace L P a a
  | cat {P Q R : α → Prop} {a b c d : α}
      (left : Trace L P a b) (right : Trace L Q c d) (seam : L b c)
      (cover : ∀ x, R x ↔ P x ∨ Q x) (disj : ∀ x, P x → Q x → False) : Trace L R a d

theorem Trace.listing (p : Trace L P a b) :
    ∃ s : List α, s.Nodup ∧ s.IsChain L ∧ (∀ x, x ∈ s ↔ P x) ∧
      s.head? = some a ∧ s.getLast? = some b := by
  induction p with
  | @single P a one =>
    exact ⟨[a], by simp, by simp, fun x => by simp [one], rfl, rfl⟩
  | @cat P Q R a b c d _ _ step cover disj left right =>
    obtain ⟨s, sn, sc, sm, sh, sl⟩ := left
    obtain ⟨t, tn, tc, tm, th, tl⟩ := right
    refine ⟨s ++ t, List.nodup_append.mpr ⟨sn, tn, ?_⟩,
      List.isChain_append.mpr ⟨sc, tc, ?_⟩, fun x => by rw [List.mem_append, sm, tm, cover],
      by rw [List.head?_append, sh]; rfl, by rw [List.getLast?_append, tl]; rfl⟩
    · rintro x hx y hy rfl
      exact disj _ ((sm _).mp hx) ((tm _).mp hy)
    · simpa only [sl, th, Option.mem_def, Option.some.injEq, forall_eq'] using step

theorem Trace.ends (p : Trace L P a b) : P a ∧ P b := by
  induction p with
  | single h => exact ⟨(h _).mpr rfl,(h _).mpr rfl⟩
  | cat _ _ _ h _ r s => exact ⟨(h _).mpr (.inl r.1),(h _).mpr (.inr s.2)⟩

theorem Trace.rewrite (p : Trace L P a b) (h : ∀ x, Q x ↔ P x) : Trace L Q a b :=
  (show Q=P from funext fun x => propext (h x)).symm ▸ p

theorem Trace.reverse (p : Trace L P a b) (sym : ∀ x y, L x y → L y x) : Trace L P b a := by
  induction p with
  | single h => exact .single h
  | cat _ _ s h dis u v =>
    exact .cat v u (sym _ _ s) (fun x => (h x).trans or_comm) (fun x hx hy => dis x hy hx)

theorem Trace.map {K : β → β → Prop} (p : Trace L P a b) (f : α → β)
    (inj : ∀ x y, P x → P y → f x = f y → x = y)
    (step : ∀ x y, P x → P y → L x y → K (f x) (f y)) :
    Trace K (fun y => ∃ x, P x ∧ f x = y) (f a) (f b) := by
  induction p with
  | single h => exact .single (fun y => by simp [h,eq_comm])
  | @cat P Q R a b c d p q s h dis u v =>
    have l (x) (hx : P x) := (h x).mpr (.inl hx)
    have r (x) (hx : Q x) := (h x).mpr (.inr hx)
    refine .cat (u (fun x y h1 h2 => inj _ _ (l x h1) (l y h2))
        (fun x y h1 h2 => step _ _ (l x h1) (l y h2)))
      (v (fun x y h1 h2 => inj _ _ (r x h1) (r y h2))
        (fun x y h1 h2 => step _ _ (r x h1) (r y h2)))
      (step _ _ (l _ p.ends.2) (r _ q.ends.1) s)
      (fun y => by simp only [h, or_and_right, exists_or]) ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨z,hz,he⟩
    exact dis x hx (inj _ _ (r z hz) (l x hx) he ▸ hz)

noncomputable def count [Fintype α] (P : α → Prop) := (univ.filter P).card

theorem count_one [Fintype α] (h : ∀ x, P x ↔ x = a) : count P = 1 := by
  have he : univ.filter P = {a} := by ext; simp [h]
  rw [count, he, card_singleton]

theorem count_add [Fintype α] (cover : ∀ x, R x ↔ P x ∨ Q x)
    (disj : ∀ x, P x → Q x → False) : count R = count P + count Q := by
  have he : univ.filter R = univ.filter P ∪ univ.filter Q := by ext; simp [cover]
  rw [count, he, card_union_of_disjoint, count, count]
  exact disjoint_left.mpr fun x h k => disj x (mem_filter.mp h).2 (mem_filter.mp k).2

end SimplicialPivot

open Finset
open scoped Classical
set_option autoImplicit false
namespace SimplicialPivot

variable {V : Type}

/-- Two subsets differ on at most the designated bit. -/
def Agree (i : V) (B C : Finset V) : Prop := ∀ j, j ≠ i → (j ∈ B ↔ j ∈ C)

def Flip (B C : Finset V) : Prop := ∃ i, (i ∈ B ↔ i ∉ C) ∧ Agree i B C

theorem Flip.symm (B C : Finset V) (h : Flip B C) : Flip C B := by
  obtain ⟨i,hi,h⟩ := h
  exact ⟨i,by tauto,fun j hj => (h j hj).symm⟩

theorem parity_pick {A : Finset V} (e : A.Nonempty) (k : ℕ) :
    ∃ B : Finset V, B ⊆ A ∧ B.card % 2 = k % 2 := by
  obtain ⟨x,hx⟩ := e
  by_cases hk : k%2=0
  · exact ⟨∅,empty_subset _,by simp [hk]⟩
  · exact ⟨{x},singleton_subset_iff.mpr hx,by rw [card_singleton]; omega⟩

def Cube (A : Finset V) : Prop :=
  ∀ B C : Finset V, B ⊆ A → C ⊆ A → (A.Nonempty → (B.card+C.card)%2=1) →
    Trace Flip (fun X => X ⊆ A) B C

theorem cube_split {A B C : Finset V} {x : V} (hb : B ⊆ A) (hc : C ⊆ A)
    (xb : x ∉ B) (xc : x ∈ C) (par : (B.card+C.card)%2=1)
    (h : Cube (A.erase x)) : Trace Flip (fun X => X ⊆ A) B C := by
  have xa := hc xc
  have eb := subset_erase.mpr ⟨hb,xb⟩
  have ec : C.erase x ⊆ A.erase x := subset_erase.mpr ⟨(erase_subset x C).trans hc,notMem_erase x C⟩
  have coin : ∃ D : Finset V, D ⊆ A.erase x ∧
      ((A.erase x).Nonempty → D.card%2=(B.card+1)%2) := by
    by_cases hh : (A.erase x).Nonempty
    · obtain ⟨D,hd,he⟩ := parity_pick hh (B.card+1)
      exact ⟨D,hd,fun _ => he⟩
    · exact ⟨∅,empty_subset _,fun hh' => (hh hh').elim⟩
  obtain ⟨D,hd,hp⟩ := coin
  have p := h B D eb hd (fun ht => by have := hp ht; omega)
  have q := h D (C.erase x) hd ec (fun ht => by
    have := hp ht
    have hh := card_pos.mpr (show C.Nonempty from ⟨x,xc⟩)
    rw [card_erase_of_mem xc]
    omega)
  have miss (U : Finset V) (hu : U ⊆ A.erase x) : x ∉ U := (subset_erase.mp hu).2
  have q' : Trace Flip (fun Y => ∃ U, U ⊆ A.erase x ∧ insert x U = Y)
      (insert x D) (insert x (C.erase x)) := by
    refine q.map (fun U => insert x U) ?_ ?_
    · intro U W hu hw he
      simpa only [erase_insert (miss U hu),erase_insert (miss W hw)] using
        congrArg (fun T : Finset V => T.erase x) he
    · rintro U W hu hw ⟨i,hi,hs⟩
      have ix : i ≠ x := by
        rintro rfl
        exact miss _ hu (hi.mpr (miss _ hw))
      refine ⟨i,by simpa [ix] using hi,?_⟩
      intro j hj
      simp only [mem_insert,hs j hj]
  rw [insert_erase xc] at q'
  refine .cat p q' ⟨x,by simp [miss _ hd],fun i hi => by simp [hi]⟩ ?_ ?_
  · intro X
    constructor
    · intro hx
      by_cases ex : x ∈ X
      · exact .inr ⟨X.erase x,subset_erase.mpr ⟨(erase_subset x X).trans hx,notMem_erase x X⟩,insert_erase ex⟩
      · exact .inl (subset_erase.mpr ⟨hx,ex⟩)
    · rintro (he | ⟨Y,hy,rfl⟩)
      · exact (subset_erase.mp he).1
      · exact insert_subset_iff.mpr ⟨xa,(subset_erase.mp hy).1⟩
  · rintro _ hx ⟨Y,_,rfl⟩
    exact miss _ hx (mem_insert_self _ _)

theorem cube (A : Finset V) : Cube A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro B C hb hc h
    rcases A.eq_empty_or_nonempty with rfl|he
    · have hb' : B = ∅ := by simpa using hb
      have hc' : C = ∅ := by simpa using hc
      subst B C
      exact .single (fun X => by simp)
    specialize h he
    by_cases hu : C ⊆ B
    · have hv : ¬B ⊆ C := by
        intro cv
        have := Subset.antisymm hu cv
        subst C
        omega
      obtain ⟨x,xb,xc⟩ := not_subset.mp hv
      exact (cube_split hc hb xc xb (by omega) (ih _ (erase_ssubset (hb xb)))).reverse Flip.symm
    · obtain ⟨x,xc,xb⟩ := not_subset.mp hu
      exact cube_split hb hc xb xc h (ih _ (erase_ssubset (hc xc)))

end SimplicialPivot

open Finset
open scoped Classical
set_option autoImplicit false
namespace SimplicialPivot

variable {V α : Type} {A B : Finset V} {i : V}

theorem Agree.symm (h : Agree i A B) : Agree i B A :=
  fun j hj => (h j hj).symm

def Colour (A U : Finset V) (k : ℕ) : Prop := A.Nonempty → U.card%2=k%2

theorem colour_pick (A : Finset V) (k : ℕ) :
    ∃ U : Finset V, U ⊆ A ∧ Colour A U k := by
  by_cases he : A.Nonempty
  · obtain ⟨U,hu,hm⟩ := parity_pick he k
    exact ⟨U,hu,fun _ => hm⟩
  · exact ⟨∅,empty_subset _,fun h => (he h).elim⟩

theorem bridge_small (h : Agree i A B) (ai : i ∉ A) (bi : i ∈ B) (k l : ℕ) :
    ∃ U W : Finset V, U ⊆ A ∧ W ⊆ B ∧ Agree i U W ∧ Colour A U k ∧ Colour B W l := by
  have ab : A ⊆ B := fun j hj => (h j (fun he => ai (he ▸ hj))).mp hj
  obtain ⟨U,hu,hc⟩ := colour_pick A k
  by_cases e : U.card%2=l%2
  · exact ⟨U,U,hu,hu.trans ab,fun _ _ => Iff.rfl,hc,fun _ => e⟩
  · exact ⟨U,insert i U,hu,insert_subset_iff.mpr ⟨bi,hu.trans ab⟩,fun j hj => by simp [hj],
      hc,fun _ => by rw [card_insert_of_notMem (notMem_mono hu ai)]; omega⟩

theorem bridge_free (h : Agree i A B) (hne : A ≠ B) (k l : ℕ) :
    ∃ U W : Finset V, U ⊆ A ∧ W ⊆ B ∧ Agree i U W ∧ Colour A U k ∧ Colour B W l := by
  have neq : ¬(i ∈ A ↔ i ∈ B) := by
    intro eq
    apply hne
    ext j
    by_cases he : j = i
    · exact he.symm ▸ eq
    · exact h _ he
  by_cases ha : i ∈ A
  · obtain ⟨W,U,hw,hu,hs,hk,hl⟩ := bridge_small h.symm (fun hb => neq (by simp [ha,hb])) ha l k
    exact ⟨U,W,hu,hw,hs.symm,hl,hk⟩
  · exact bridge_small h ha (by by_contra hb; exact neq (by simp [ha,hb])) k l

variable [Fintype α] {F : α → Finset V} {P Q R : α → Prop} {b c : α} {U W : Finset V}

/-- Parity constraint, applicable only to a positive-dimensional constant fibre. -/
def Demand (F : α → Finset V) (P : α → Prop) (U W : Finset V) : Prop :=
  ∀ A, A.Nonempty → (∀ x, P x → F x = A) → (U.card + W.card)%2 = count P % 2

theorem bridge (h : Agree i (F b) (F c)) (hb : P b) (hc : Q c)
    (cover : ∀ x, R x ↔ P x ∨ Q x) (disj : ∀ x, P x → Q x → False)
    (hd : Demand F R U W) :
    ∃ D E : Finset V, D ⊆ F b ∧ E ⊆ F c ∧ Agree i D E ∧ Demand F P U D ∧ Demand F Q E W := by
  by_cases same : F b = F c
  · by_cases left : ∀ x, P x → F x = F b
    · obtain ⟨D,hD,dp⟩ := colour_pick (F b) (count P + U.card)
      refine ⟨D,D,hD,same ▸ hD,fun _ _ => Iff.rfl,?_,?_⟩
      · intro A he all
        have := dp ((all b hb).symm ▸ he)
        omega
      · intro A he all
        have e := same.trans (all c hc)
        have := dp (e.symm ▸ he)
        have := count_add cover disj
        have heq := hd A he (fun x hx => ((cover x).mp hx).elim
          (fun hx => (left x hx).trans e) (all x))
        omega
    · obtain ⟨D,hD,dp⟩ := colour_pick (F c) (count Q + W.card)
      refine ⟨D,D,same.symm ▸ hD,hD,fun _ _ => Iff.rfl,?_,?_⟩
      · intro A _ all
        exact (left (fun x hx => (all _ hx).trans (all b hb).symm)).elim
      · intro A he all
        have := dp ((all c hc).symm ▸ he)
        omega
  · obtain ⟨D,E,hD,hE,hh,dp,ep⟩ := bridge_free h same (count P+U.card) (count Q+W.card)
    refine ⟨D,E,hD,hE,hh,?_,?_⟩
    · intro A he all
      have := dp ((all b hb).symm ▸ he)
      omega
    · intro A he all
      have := ep ((all c hc).symm ▸ he)
      omega

end SimplicialPivot

open Finset
open scoped Classical
set_option autoImplicit false
namespace SimplicialPivot

variable {α β V : Type} {L : α → α → Prop} {K : β → β → Prop}
  {P Q : α → Prop} {F : α → Finset V} {f : α → Finset V → β}

structure Bundle (L : α → α → Prop) (K : β → β → Prop) (P : α → Prop)
    (F : α → Finset V) (f : α → Finset V → β) : Prop where
  unique : ∀ x y U W, P x → P y → U ⊆ F x → W ⊆ F y → f x U = f y W → x = y ∧ U = W
  inner : ∀ x U W, P x → U ⊆ F x → W ⊆ F x → Flip U W → K (f x U) (f x W)
  outer : ∀ x y, P x → P y → L x y → ∃ i,
    Agree i (F x) (F y) ∧ ∀ U W, U ⊆ F x → W ⊆ F y → Agree i U W → K (f x U) (f y W)

theorem Bundle.restrict (s : Bundle L K P F f) (incl : ∀ x, Q x → P x) : Bundle L K Q F f :=
  ⟨fun x y U W hx hy => s.unique x y U W (incl x hx) (incl y hy),
   fun x U W hx => s.inner x U W (incl x hx),
   fun x y hx hy => s.outer x y (incl x hx) (incl y hy)⟩

def Total (P : α → Prop) (F : α → Finset V) (f : α → Finset V → β) (z : β) : Prop :=
  ∃ x U, P x ∧ U ⊆ F x ∧ f x U = z

theorem Trace.thicken [Fintype α] {a b : α} (p : Trace L P a b) (s : Bundle L K P F f)
    {U W : Finset V} (hu : U ⊆ F a) (hw : W ⊆ F b) (par : Demand F P U W) :
    Trace K (Total P F f) (f a U) (f b W) := by
  induction p generalizing U W with
  | @single P a h =>
    have ha := (h a).mpr rfl
    have t := cube (F a) U W hu hw (fun ne => by
      have d := par (F a) ne (fun x hx => congrArg F ((h x).mp hx))
      rwa [count_one h] at d)
    refine (t.map (K := K) (f a) (fun D E hD hE he => (s.unique a a D E ha ha hD hE he).2)
      (fun D E => s.inner a D E ha)).rewrite ?_
    intro z
    simp only [Total,h,exists_and_left,exists_eq_left]
  | @cat P Q R a b c d p q step cover disj left right =>
    have l (x) (hx : P x) := (cover x).mpr (.inl hx)
    have r (x) (hx : Q x) := (cover x).mpr (.inr hx)
    obtain ⟨i,hi,hi'⟩ := s.outer b c (l _ p.ends.2) (r _ q.ends.1) step
    obtain ⟨D,E,hD,hE,hj,hd,he⟩ := bridge hi p.ends.2 q.ends.1 cover disj par
    refine .cat (left (s.restrict l) hu hD hd) (right (s.restrict r) hE hw he)
      (hi' D E hD hE hj) ?_ ?_
    · intro z
      simp only [Total,cover,or_and_right,exists_or]
    · rintro _ ⟨x,B,hx,hB,rfl⟩ ⟨y,C,hy,hC,hf⟩
      have := (s.unique y x C B (r y hy) (l x hx) hC hB hf).1
      exact disj x hx (this ▸ hy)

end SimplicialPivot

open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace SimplicialPivot

variable {V : Type}

/-- Arborescence on S ∪ {r}, S consisting of nonroots. Inactive entries are padding. -/
structure Tree (G : V → V → Prop) (r : V) (S : Finset V) (p : V → V) : Prop where
  pad : ∀ u, u ∉ S → p u = u
  arc : ∀ u ∈ S, p u ∈ insert r S ∧ G u (p u)
  escape : ∀ W : Finset V, W ⊆ S → W.Nonempty → (∀ u ∈ W, p u ∈ W) → False

def Pivot (p q : V → V) : Prop := ∃ i, p i ≠ q i ∧ ∀ j, j ≠ i → p j = q j

def N (G : V → V → Prop) (r : V) (S : Finset V) (x : V) : Finset V :=
  (insert r S).filter (G x)

structure Peel (G : V → V → Prop) (r : V) (S : Finset V) (x : V) : Prop where
  symm : ∀ i j, G i j → G j i
  root : r ∉ S
  fresh : x ∉ insert r S
  clique : ∀ i ∈ N G r S x, ∀ j ∈ N G r S x, i ≠ j → G i j

def kids (B : Finset V) (t : V) (p : V → V) : Finset V :=
  B.filter (fun i => i ≠ t ∧ p i = t)

def lift (x t : V) (p : V → V) (U : Finset V) (i : V) : V :=
  if i = x then t else if i ∈ U then x else p i

def contract (x t : V) (q : V → V) (i : V) : V :=
  if i = x then x else if q i = x then t else q i

variable {G : V → V → Prop} {r x t i j : V} {S U : Finset V} {p q : V → V}

theorem Pivot.symm (p q : V → V) (h : Pivot p q) : Pivot q p := by
  obtain ⟨u,hu,hv⟩ := h
  exact ⟨u,hu.symm,fun j hj => (hv j hj).symm⟩

theorem Tree.moves (h : Tree G r S p) (hi : i ∈ S) : p i ≠ i := by
  intro e
  exact h.escape {i} (singleton_subset_iff.mpr hi) (singleton_nonempty _)
    (by simp [e])

theorem Peel.not_x (h : Peel G r S x) (hi : i ∈ N G r S x) : i ≠ x :=
  fun e => h.fresh (e ▸ (mem_filter.mp hi).1)

theorem Peel.kid (h : Peel G r S x) (hp : Tree G r S p)
    (hi : i ∈ kids (N G r S x) t p) : i ∈ S ∧ p i = t ∧ G i x := by
  obtain ⟨hb,ne,he⟩ := mem_filter.mp hi
  refine ⟨?_,he,h.symm _ _ (mem_filter.mp hb).2⟩
  by_contra hn
  exact ne ((hp.pad i hn).symm.trans he)

theorem Peel.avoid (h : Peel G r S x) (hp : Tree G r S p) (ne : i ≠ x) : p i ≠ x := by
  by_cases hi : i ∈ S
  · exact fun e => h.fresh (e ▸ (hp.arc i hi).1)
  · rwa [hp.pad i hi]

theorem Peel.contract_lift (h : Peel G r S x) (hp : Tree G r S p)
    (hu : U ⊆ kids (N G r S x) t p) : contract x t (lift x t p U) = p := by
  funext i
  by_cases hi : i = x
  · subst i
    have hx : x ∉ S := fun e => h.fresh (mem_insert_of_mem e)
    simp [contract,hp.pad _ hx]
  by_cases e : i ∈ U
  · simp [contract,lift,hi,e,(h.kid hp (hu e)).2.1]
  · simp [contract,lift,hi,e,h.avoid hp hi]

theorem Peel.mask (h : Peel G r S x) (hp : Tree G r S p)
    (hi : i ≠ x) :
    lift x t p U i = x ↔ i ∈ U := by
  by_cases e : i ∈ U
  · simp [lift,hi,e]
  · simp [lift,hi,e,h.avoid hp hi]

theorem Peel.up (h : Peel G r S x) (ht : t ∈ N G r S x) (hp : Tree G r S p)
    (hu : U ⊆ kids (N G r S x) t p) : Tree G r (insert x S) (lift x t p U) := by
  have hx : x ∉ S := fun e => h.fresh (mem_insert_of_mem e)
  have sub : U ⊆ S := fun _ e => (h.kid hp (hu e)).1
  constructor
  · intro i hi
    obtain ⟨hi',his⟩ := not_or.mp (mt mem_insert.mpr hi)
    simp [lift,hi',notMem_mono sub his,hp.pad _ his]
  · intro i hi
    rw [insert_comm r x]
    rcases mem_insert.mp hi with eq|hi
    · subst i
      simpa [lift] using And.intro (mem_insert_of_mem (b := x) (mem_filter.mp ht).1)
        (mem_filter.mp ht).2
    have ix : i ≠ x := fun e => hx (e ▸ hi)
    by_cases e : i ∈ U
    · simpa [lift,ix,e] using And.intro (mem_insert_self x (insert r S)) (h.kid hp (hu e)).2.2
    · simpa [lift,ix,e] using And.intro
        (mem_insert_of_mem (b := x) (hp.arc i hi).1) (hp.arc i hi).2
  · intro W hw he closed
    have reach (hxx : x ∈ W) : t ∈ W := by simpa [lift] using closed x hxx
    have hw' : W.erase x ⊆ S := fun i hi =>
      (mem_insert.mp (hw (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
    have he' : (W.erase x).Nonempty := by
      obtain ⟨i,hi⟩ := he
      by_cases ix : i = x
      · exact ⟨t,mem_erase.mpr ⟨h.not_x ht,reach (ix ▸ hi)⟩⟩
      · exact ⟨i,mem_erase.mpr ⟨ix,hi⟩⟩
    apply hp.escape _ hw' he'
    intro i hi
    obtain ⟨ix,iw⟩ := mem_erase.mp hi
    refine mem_erase.mpr ⟨h.avoid hp ix,?_⟩
    by_cases e : i ∈ U
    · rw [(h.kid hp (hu e)).2.1]
      exact reach (by simpa [lift,ix,e] using closed i iw)
    · simpa [lift,ix,e] using closed i iw

end SimplicialPivot
end

open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace SimplicialPivot

variable {V : Type} {G : V → V → Prop} {r x t i : V} {S : Finset V} {q : V → V}

theorem Peel.target (_h : Peel G r S x) (hq : Tree G r (insert x S) q) :
    q x ∈ N G r S x := by
  have ax := hq.arc x (mem_insert_self _ _)
  rw [insert_comm r x] at ax
  exact mem_filter.mpr ⟨(mem_insert.mp ax.1).resolve_left (hq.moves (mem_insert_self _ _)), ax.2⟩

theorem Peel.below (h : Peel G r S x) (hq : Tree G r (insert x S) q)
    (hi : i ∈ S) (he : q i = x) : i ∈ N G r S x ∧ i ≠ q x := by
  have arc := (hq.arc _ (mem_insert_of_mem hi)).2
  rw [he] at arc
  refine ⟨mem_filter.mpr ⟨mem_insert_of_mem hi,h.symm _ _ arc⟩,?_⟩
  intro e
  apply hq.escape {x,i} (insert_subset_iff.mpr
    ⟨mem_insert_self _ _,singleton_subset_iff.mpr (mem_insert_of_mem hi)⟩)
    (insert_nonempty _ _)
  intro j hj
  rcases mem_insert.mp hj with hj|hj
  · rw [hj,← e]
    exact mem_insert_of_mem (mem_singleton_self _)
  · rw [mem_singleton.mp hj,he]
    exact mem_insert_self _ _

theorem Peel.down (h : Peel G r S x) (hq : Tree G r (insert x S) q) :
    Tree G r S (contract x (q x) q) := by
  have ht := h.target hq
  have hx : x ∉ S := fun e => h.fresh (mem_insert_of_mem e)
  constructor
  · intro i hi
    by_cases ix : i = x
    · simp [contract,ix]
    · have ie : i ∉ insert x S := by simp [ix,hi]
      simp [contract,hq.pad i ie,ix]
  · intro i hi
    have ix : i ≠ x := fun e => hx (e ▸ hi)
    by_cases he : q i = x
    · obtain ⟨hb,ne⟩ := h.below hq hi he
      simpa [contract,ix,he] using And.intro (mem_filter.mp ht).1 (h.clique _ hb _ ht ne)
    · have ae := hq.arc _ (mem_insert_of_mem hi)
      rw [insert_comm r x] at ae
      simpa [contract,ix,he] using And.intro ((mem_insert.mp ae.1).resolve_left he) ae.2
  · intro W hw he closed
    have ih (i) (hi : i ∈ W) : i ≠ x := fun e => hx (e ▸ hw hi)
    have qc (i) (hi : i ∈ W) (qi : q i ≠ x) : q i ∈ W := by
      simpa [contract,ih i hi,qi] using closed i hi
    by_cases te : q x ∈ W
    · apply hq.escape (insert x W) (insert_subset_insert x hw) (insert_nonempty _ _)
      intro i hi
      rcases mem_insert.mp hi with ix|hi
      · exact mem_insert_of_mem (ix.symm ▸ te)
      · by_cases qi : q i = x
        · exact mem_insert.mpr (Or.inl qi)
        · exact mem_insert_of_mem (qc i hi qi)
    · apply hq.escape W (Subset.trans hw (subset_insert _ _)) he
      intro i hi
      apply qc i hi
      intro qi
      apply te
      simpa [contract,ih i hi,qi] using closed i hi

theorem Peel.expand (h : Peel G r S x) (hq : Tree G r (insert x S) q) :
    Total (Tree G r S) (kids (N G r S x) (q x)) (lift x (q x)) q := by
  have hx : x ∉ S := fun e => h.fresh (mem_insert_of_mem e)
  refine ⟨contract x (q x) q,S.filter (fun i => q i = x),h.down hq,?_,?_⟩
  · intro i hi
    obtain ⟨hs,he⟩ := mem_filter.mp hi
    obtain ⟨hb,hn⟩ := h.below hq hs he
    have ix : i ≠ x := fun e => hx (e ▸ hs)
    exact mem_filter.mpr ⟨hb,hn,by simp [contract,ix,he]⟩
  · funext i
    by_cases ix : i = x
    · simp [lift,ix]
    by_cases he : q i = x
    · have hi : i ∈ S := by
        by_contra hi
        exact ix ((hq.pad i (by simp [ix,hi])).symm.trans he)
      simp [lift,ix,he,hi]
    · simp [lift,contract,ix,he]

end SimplicialPivot
end

open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace SimplicialPivot

variable {V : Type} {G : V → V → Prop} {r x t i : V} {S U W : Finset V} {p q : V → V}

theorem lift_agree (x t : V) (pb : ∀ j, j ≠ i → p j = q j) (h : Agree i U W) :
    ∀ j, j ≠ i → lift x t p U j = lift x t q W j :=
  fun j hj => by simp only [lift,pb j hj,h j hj]

theorem Peel.bundle (h : Peel G r S x) (t : V) :
    Bundle Pivot Pivot (Tree G r S) (kids (N G r S x) t) (lift x t) := by
  constructor
  · intro p q U W hp hq hu hw e
    have eq : p = q :=
      (h.contract_lift hp hu).symm.trans ((congrArg (contract x t) e).trans (h.contract_lift hq hw))
    refine ⟨eq,?_⟩
    ext i
    by_cases ix : i = x
    · have nu : i ∉ U := fun hi => h.not_x (mem_filter.mp (hu hi)).1 ix
      have nw : i ∉ W := fun hi => h.not_x (mem_filter.mp (hw hi)).1 ix
      simp [nu,nw]
    · rw [← h.mask (t := t) (U := U) hp ix,e,h.mask hq ix]
  · rintro p U W hp hu hw ⟨i,hi,hh⟩
    have ix : i ≠ x := by
      by_cases e : i ∈ U
      · exact h.not_x (mem_filter.mp (hu e)).1
      · exact h.not_x (mem_filter.mp (hw (not_not.mp (mt hi.mpr e)))).1
    refine ⟨i,?_,lift_agree x t (fun _ _ => rfl) hh⟩
    intro he
    have key : i ∈ U ↔ i ∈ W := by
      rw [← h.mask (t := t) (U := U) hp ix,he,h.mask hp ix]
    tauto
  · rintro p q hp hq ⟨i,hi,hh⟩
    refine ⟨i,fun j hj => by simp only [kids,mem_filter,hh j hj],?_⟩
    intro U W hu hw hs
    refine ⟨i,?_,lift_agree x t hh hs⟩
    intro he
    apply hi
    rw [← h.contract_lift hp hu,← h.contract_lift hq hw]
    simp only [contract,he]

def Arm (G : V → V → Prop) (r : V) (S : Finset V) (x t : V) (p : V → V) : Prop :=
  Tree G r (insert x S) p ∧ p x = t

theorem Peel.arm_iff (h : Peel G r S x) (ht : t ∈ N G r S x) (q : V → V) :
    Arm G r S x t q ↔ Total (Tree G r S) (kids (N G r S x) t) (lift x t) q := by
  constructor
  · rintro ⟨hq,rfl⟩
    exact h.expand hq
  · rintro ⟨p,U,hp,hu,rfl⟩
    exact ⟨h.up ht hp hu,by simp [lift]⟩

theorem Peel.arm [Fintype V] (h : Peel G r S x) (ht : t ∈ N G r S x)
    (p' : Trace Pivot (Tree G r S) p q) (hu : U ⊆ kids (N G r S x) t p)
    (hw : W ⊆ kids (N G r S x) t q) (hd : Demand (kids (N G r S x) t) (Tree G r S) U W) :
    Trace Pivot (Arm G r S x t) (lift x t p U) (lift x t q W) :=
  (p'.thicken (h.bundle t) hu hw hd).rewrite (h.arm_iff ht)

theorem seam {s : V} (hne : s ≠ t) (x : V) (p : V → V) :
    Pivot (lift x s p ∅) (lift x t p ∅) :=
  ⟨x,by simpa [lift] using hne,fun j hj => by simp [lift,hj]⟩

end SimplicialPivot
end

open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace SimplicialPivot

variable {V : Type} {G : V → V → Prop} {r x t u w : V} {S : Finset V} {p : V → V}

def redirect (p : V → V) (u w : V) (j : V) : V := if j = u then w else p j

theorem reroute (hp : Tree G r S p) (hu : u ∈ S) (hw : w ∈ insert r S) (gu : G u w)
    (hn : ¬ Tree G r S (redirect p u w)) :
    ∃ W : Finset V, W ⊆ S ∧ u ∈ W ∧ w ∈ W ∧ p u ∉ W ∧
      ∀ i ∈ W, i ≠ u → p i ∈ W := by
  have fail : ¬ (∀ W : Finset V, W ⊆ S → W.Nonempty →
      (∀ i ∈ W, redirect p u w i ∈ W) → False) := by
    intro h
    apply hn
    refine ⟨?_,?_,h⟩
    · intro i hi
      have ne : i ≠ u := fun e => hi (e.symm ▸ hu)
      simp [redirect,ne,hp.pad _ hi]
    · intro i hi
      by_cases e : i = u
      · subst i
        simpa [redirect] using And.intro hw gu
      · simpa [redirect,e] using hp.arc i hi
  push Not at fail
  obtain ⟨W,sub,ne,cl,_⟩ := fail
  have keep (i) (h : i ∈ W) (e : i ≠ u) : p i ∈ W := by
    simpa [redirect,e] using cl i h
  have um : u ∈ W := by
    by_contra h
    exact hp.escape W sub ne (fun i hi => keep i hi (fun e => h (e ▸ hi)))
  refine ⟨W,sub,um,by simpa [redirect] using cl u um,?_,keep⟩
  intro e
  apply hp.escape W sub ne
  intro i hi
  by_cases eq : i = u
  · exact eq.symm ▸ e
  · exact keep i hi eq

theorem detour (hp : Tree G r S p) (hu : u ∈ S) (hw : w ∈ insert r S)
    (uw : u ≠ w) (wt : w ≠ p u) (gu : G u w) (gw : G w (p u)) :
    ∃ q, Tree G r S q ∧ q u ≠ p u := by
  by_cases hq : Tree G r S (redirect p u w)
  · exact ⟨_,hq,by simpa [redirect] using wt⟩
  obtain ⟨W,sub,um,wm,pu,keep⟩ := reroute hp hu hw gu hq
  let q := redirect (redirect p u w) w (p u)
  have qu : q u = w := by simp [q,redirect,uw]
  have qw : q w = p u := by simp [q,redirect]
  have same (i) (e : i ≠ u) (e' : i ≠ w) : q i = p i := by simp [q,redirect,e,e']
  refine ⟨q,?_,qu ▸ wt⟩
  constructor
  · intro i hi
    rw [same i (fun e => hi (e.symm ▸ hu)) (fun e => hi (e.symm ▸ sub wm)),hp.pad i hi]
  · intro i hi
    by_cases iu : i = u
    · subst i; rw [qu]; exact ⟨hw,gu⟩
    by_cases iw : i = w
    · subst i; rw [qw]; exact ⟨(hp.arc _ hu).1,gw⟩
    rw [same i iu iw]
    exact hp.arc i hi
  · intro C sub' ne cl
    have wc : w ∈ C := by
      by_contra e
      apply hp.escape C sub' ne
      intro i hi
      have iw : i ≠ w := fun eq => e (eq ▸ hi)
      have iu : i ≠ u := by
        intro eq
        exact e (qu ▸ cl u (eq ▸ hi))
      rw [← same i iu iw]
      exact cl i hi
    apply hp.escape (W ∪ C) (union_subset sub sub') ⟨u,mem_union_left _ um⟩
    intro i hi
    by_cases iu : i = u
    · subst i
      exact mem_union_right _ (qw ▸ cl w wc)
    by_cases iw : i = w
    · subst i
      exact mem_union_left _ (keep w wm uw.symm)
    rcases mem_union.mp hi with h|h
    · exact mem_union_left _ (keep i h iu)
    · rw [← same i iu iw]
      exact mem_union_right _ (cl i h)

theorem Peel.free [Fintype V] (h : Peel G r S x) (ht : t ∈ N G r S x)
    (many : 3 ≤ (N G r S x).card) (hp : Tree G r S p) (A B : Finset V) :
    Demand (kids (N G r S x) t) (Tree G r S) A B := by
  intro K ne all
  obtain ⟨u,hu⟩ := ne
  have hu' : u ∈ kids (N G r S x) t p := (all p hp).symm ▸ hu
  obtain ⟨hb,_,pu⟩ := mem_filter.mp hu'
  have nsub : ¬N G r S x ⊆ {u,t} := by
    intro sub
    have le := card_le_card sub
    have le' := card_insert_le u ({t} : Finset V)
    rw [card_singleton] at le'
    omega
  obtain ⟨w,hw,hwt⟩ := not_subset.mp nsub
  simp only [mem_insert,mem_singleton,not_or] at hwt
  obtain ⟨q,hq,ne⟩ := detour hp (h.kid hp hu').1 (mem_filter.mp hw).1 (Ne.symm hwt.1)
    (by rw [pu]; exact hwt.2) (h.clique _ hb _ hw (Ne.symm hwt.1)) (by rw [pu]; exact h.clique _ hw _ ht hwt.2)
  have hqu : u ∈ kids (N G r S x) t q := (all q hq).symm ▸ hu
  exact (ne ((mem_filter.mp hqu).2.2.trans pu.symm)).elim

end SimplicialPivot
end

open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace SimplicialPivot

variable {V : Type} {G : V → V → Prop} {r x : V} {S : Finset V} {p : V → V}

theorem Peel.leaf (h : Peel G r S x) (hp : Tree G r S p) (ne : (N G r S x).Nonempty) :
    ∃ t ∈ N G r S x, kids (N G r S x) t p = ∅ := by
  by_contra! all
  let B := N G r S x
  have sub : B ⊆ (B.erase r).image p := by
    intro t ht
    obtain ⟨u,hu⟩ := all t ht
    have ne' : u ≠ r := fun e => h.root (e ▸ (h.kid hp hu).1)
    exact mem_image.mpr ⟨u,mem_erase.mpr ⟨ne',(mem_filter.mp hu).1⟩,(h.kid hp hu).2.1⟩
  have le := (card_le_card sub).trans card_image_le
  have no : r ∉ B := fun hr => (not_le.mpr (card_lt_card (erase_ssubset hr))) le
  rw [erase_eq_of_notMem no] at sub
  have eq := eq_of_subset_of_card_le sub card_image_le
  have bs : B ⊆ S := fun u hu => (mem_insert.mp (mem_filter.mp hu).1).resolve_left
    (fun e => no (e ▸ hu))
  exact hp.escape B bs ne (fun u hu => eq.symm ▸ mem_image_of_mem p hu)

theorem terminal (B : Finset V) (m : ℕ) :
    ∃ U : Finset V, U ⊆ B ∧ (B.Nonempty → U.card = m%2) := by
  by_cases e : B.Nonempty ∧ m%2=1
  · obtain ⟨⟨u,hu⟩,hm⟩ := e
    exact ⟨{u},singleton_subset_iff.mpr hu,fun _ => by rw [card_singleton,hm]⟩
  · exact ⟨∅,empty_subset _,fun ne => by
      have h : m%2 ≠ 1 := fun h => e ⟨ne,h⟩
      rw [card_empty]; omega⟩

end SimplicialPivot
end

open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace SimplicialPivot

variable {V : Type} {G : V → V → Prop} {r x s : V} {S D : Finset V} {p q : V → V}

def Portion (G : V → V → Prop) (r : V) (S : Finset V) (x : V) (D : Finset V) (f : V → V) :=
  Tree G r (insert x S) f ∧ f x ∈ D

def exitTree (D : Finset V) (p q : V → V) := if D.card%2=1 then q else p

theorem exit_erase (hs : s ∈ D) (p q : V → V) : exitTree (D.erase s) q p = exitTree D p q := by
  have pos := card_pos.mpr (show D.Nonempty from ⟨s,hs⟩)
  unfold exitTree
  rw [card_erase_of_mem hs]
  split <;> split <;> first | rfl | omega

theorem Peel.alternate [Fintype V] (h : Peel G r S x) (base : Trace Pivot (Tree G r S) p q)
    (sub : D ⊆ N G r S x) (hs : s ∈ D)
    (ok : D.card = 1 ∨ 3 ≤ (N G r S x).card ∨ kids (N G r S x) s q = ∅) :
    ∃ t ∈ D, ∃ W : Finset V, W ⊆ kids (N G r S x) t (exitTree D p q) ∧
      ((kids (N G r S x) t (exitTree D p q)).Nonempty → W.card = count (Tree G r S)%2) ∧
      Trace Pivot (Portion G r S x D) (lift x s p ∅) (lift x t (exitTree D p q) W) := by
  induction D using Finset.strongInductionOn generalizing p q s with
  | _ D ih =>
    have pos := card_pos.mpr (show D.Nonempty from ⟨s,hs⟩)
    by_cases small : D.card = 1
    · have st : D = {s} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hs)
        (by rw [card_singleton,small]) |>.symm
      have ex : exitTree D p q = q := by simp [exitTree,small]
      obtain ⟨W,hw,endp⟩ := terminal (kids (N G r S x) s q) (count (Tree G r S))
      refine ⟨s,hs,W,by rw [ex]; exact hw,by rw [ex]; exact endp,?_⟩
      rw [ex]
      have cost : Demand (kids (N G r S x) s) (Tree G r S) ∅ W := by
        intro A ne all
        rw [card_empty,endp ((all q base.ends.2).symm ▸ ne)]
        omega
      exact (h.arm (sub hs) base (empty_subset _) hw cost).rewrite
        (fun f => by simp [Portion,Arm,st])
    · have remPos : 0 < (D.erase s).card := by rw [card_erase_of_mem hs]; omega
      obtain ⟨u,hu⟩ := card_pos.mp remPos
      have rest : D.erase s ⊆ N G r S x := (erase_subset s D).trans sub
      have ok' : (D.erase s).card = 1 ∨ 3 ≤ (N G r S x).card ∨ kids (N G r S x) u p = ∅ := by
        have := card_le_card sub
        rw [card_erase_of_mem hs]
        exact or_iff_not_imp_left.mpr fun hne => .inl (by omega)
      obtain ⟨t,ht,W,hw,endp,p'⟩ := ih _ (erase_ssubset hs) (base.reverse Pivot.symm) rest hu ok'
      rw [exit_erase hs] at hw endp p'
      have cost : Demand (kids (N G r S x) s) (Tree G r S) ∅ ∅ := by
        rcases ok.resolve_left small with many|nil
        · exact h.free (sub hs) many base.ends.1 ∅ ∅
        · intro A ne all
          exact (ne.ne_empty ((all q base.ends.2).symm.trans nil)).elim
      have first := h.arm (sub hs) base (empty_subset _) (empty_subset _) cost
      refine ⟨t,(mem_erase.mp ht).2,W,hw,endp,
        .cat first p' (seam (mem_erase.mp hu).1.symm x q) ?_ ?_⟩
      · intro f
        simp only [Portion,Arm,mem_erase]
        constructor
        · rintro ⟨tf,hf⟩
          by_cases e : f x = s
          · exact .inl ⟨tf,e⟩
          · exact .inr ⟨tf,e,hf⟩
        · rintro (⟨tf,e⟩|⟨tf,_,hf⟩)
          · exact ⟨tf,e.symm ▸ hs⟩
          · exact ⟨tf,hf⟩
      · exact fun f h1 h2 => (mem_erase.mp h2.2).1 h1.2

theorem Peel.grow [Fintype V] (h : Peel G r S x) (ne : (N G r S x).Nonempty)
    (base : Trace Pivot (Tree G r S) p q) :
    ∃ a b, Trace Pivot (Tree G r (insert x S)) a b := by
  obtain ⟨s,hs,leaf⟩ := h.leaf base.ends.2 ne
  obtain ⟨t,_,W,_,_,path⟩ := h.alternate base (Subset.refl _) hs (.inr (.inr leaf))
  exact ⟨_,_,path.rewrite (fun f => ⟨fun hq => ⟨hq,h.target hq⟩,fun hh => hh.1⟩)⟩

end SimplicialPivot
end

open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace SimplicialPivot

variable {V : Type} {G : V → V → Prop} {r x : V} {S : Finset V}

/-- Every nonempty subset excluding the root has an edge leaving it within the graph. -/
def Connected (G : V → V → Prop) (r : V) (S : Finset V) : Prop :=
  ∀ W : Finset V, W ⊆ S → W.Nonempty → ∃ u ∈ W, ∃ v ∈ insert r S, v ∉ W ∧ G u v

theorem Tree.connected {p : V → V} (h : Tree G r S p) : Connected G r S := by
  intro W sub ne
  by_contra nh
  apply h.escape _ sub ne
  intro u hu
  by_contra e
  exact nh ⟨u,hu,p u,(h.arc u (sub hu)).1,e,(h.arc u (sub hu)).2⟩

theorem Peel.next (h : Peel G r S x) (c : Connected G r (insert x S)) :
    (N G r S x).Nonempty ∧ Connected G r S := by
  constructor
  · obtain ⟨u,hu,v,hv,hxv,uv⟩ := c {x} (singleton_subset_iff.mpr (mem_insert_self _ _))
      (singleton_nonempty _)
    rw [mem_singleton.mp hu] at uv
    rw [insert_comm r x] at hv
    exact ⟨v,mem_filter.mpr ⟨(mem_insert.mp hv).resolve_left
      (fun e => hxv (mem_singleton.mpr e)),uv⟩⟩
  · intro W sub ne
    have ws : W ⊆ insert x S := sub.trans (subset_insert _ _)
    obtain ⟨u,hu,v,hv,vm,uv⟩ := c W ws ne
    rw [insert_comm r x] at hv
    rcases mem_insert.mp hv with eq|vs
    · subst v
      obtain ⟨a,ha,b,hb,bm,ab⟩ := c (insert x W) (insert_subset_insert x sub) (insert_nonempty _ _)
      rw [insert_comm r x] at hb
      obtain ⟨bx,bw⟩ := not_or.mp (mt mem_insert.mpr bm)
      have bs := (mem_insert.mp hb).resolve_left bx
      rcases mem_insert.mp ha with eq|aw
      · subst a
        have un : u ∈ N G r S x := mem_filter.mpr ⟨mem_insert_of_mem (sub hu),h.symm _ _ uv⟩
        exact ⟨u,hu,b,bs,bw,h.clique u un b (mem_filter.mpr ⟨bs,ab⟩) (fun e => bw (e ▸ hu))⟩
      · exact ⟨a,aw,b,bs,bw,ab⟩
    · exact ⟨u,hu,v,vs,vm,uv⟩

/-- A simplicial nonroot is available in every set of remaining vertices. -/
def Eliminate (G : V → V → Prop) (r : V) : Prop :=
  ∀ S : Finset V, r ∉ S → S.Nonempty → ∃ x ∈ S, Peel G r (S.erase x) x

theorem Eliminate.generate [Fintype V] (e : Eliminate G r) (hr : r ∉ S)
    (c : Connected G r S) : ∃ a b, Trace Pivot (Tree G r S) a b := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|ne
    · subst S
      refine ⟨id,id,.single ?_⟩
      intro f
      constructor
      · exact fun h => funext fun i => h.pad i (notMem_empty _)
      · rintro rfl
        exact ⟨fun _ _ => rfl,by simp,fun _ sub ne _ =>
          (ne.ne_empty (by simpa using sub)).elim⟩
    obtain ⟨x,hx,h⟩ := e S hr ne
    have c' : Connected G r (insert x (S.erase x)) := by rw [insert_erase hx]; exact c
    obtain ⟨hn,cc⟩ := h.next c'
    obtain ⟨a,b,path⟩ := ih _ (erase_ssubset hx) h.root cc
    simpa only [insert_erase hx] using h.grow hn path

theorem Eliminate.listing [Fintype V] (e : Eliminate G r) (hr : r ∉ S) :
    ∃ l : List (V → V), l.Nodup ∧ l.IsChain Pivot ∧ (∀ p, p ∈ l ↔ Tree G r S p) ∧
      (l ≠ [] ↔ Connected G r S) := by
  by_cases c : Connected G r S
  · obtain ⟨a,b,path⟩ := e.generate hr c
    obtain ⟨l,nd,ch,all,hl,_⟩ := path.listing
    exact ⟨l,nd,ch,all,fun _ => c,fun _ he => by simp [he] at hl⟩
  · refine ⟨[],by simp,by simp,fun p => ?_,by simp [c]⟩
    exact ⟨fun h => (List.not_mem_nil h).elim,fun hp => (c hp.connected).elim⟩

end SimplicialPivot
end

open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace SimplicialPivot

variable {V : Type} {G : V → V → Prop} {r x i j : V} {S : Finset V}
  {k : V → ℕ}

/-- Proper interval order (umbrella property) for a symmetric digraph. -/
structure Umbrella (G : V → V → Prop) (k : V → ℕ) : Prop where
  symm : ∀ u v, G u v → G v u
  injective : Function.Injective k
  between : ∀ u v w, k u < k v → k v < k w → G u w → G u v ∧ G v w

theorem Umbrella.clique (g : Umbrella G k) (xi : G x i) (xj : G x j) (ne : i ≠ j)
    (extreme : k x < k i ∧ k x < k j ∨ k i < k x ∧ k j < k x) : G i j := by
  have ij := g.injective.ne ne
  rcases extreme with ⟨ai,aj⟩|⟨ai,aj⟩
  · rcases lt_or_gt_of_ne ij with h|h
    · exact (g.between x i j ai h xj).2
    · exact g.symm _ _ (g.between x j i aj h xi).2
  · rcases lt_or_gt_of_ne ij with h|h
    · exact (g.between i j x h aj (g.symm _ _ xi)).1
    · exact g.symm _ _ (g.between j i x h ai (g.symm _ _ xj)).1

theorem Umbrella.eliminate (g : Umbrella G k) (r : V) : Eliminate G r := by
  intro S hr ne
  let d := fun i => k i - k r + (k r - k i)
  obtain ⟨x,hx,mx⟩ := exists_max_image S d ne
  have xr : x ≠ r := fun e => hr (e ▸ hx)
  have fresh : x ∉ insert r (S.erase x) := by simp [xr]
  refine ⟨x,hx,g.symm,notMem_mono (erase_subset _ _) hr,fresh,?_⟩
  intro i hi j hj ij
  have side (y) (hy : y ∈ N G r (S.erase x) x) :
      (k x < k r → k x < k y) ∧ (k r < k x → k y < k x) := by
    have hm := (mem_filter.mp hy).1
    have xy := g.injective.ne (show x ≠ y from fun e => fresh (e.symm ▸ hm))
    have hd : d y ≤ d x := by
      rcases mem_insert.mp hm with eq|ys
      · subst y; simp [d]
      · exact mx _ (mem_erase.mp ys).2
    unfold d at hd
    omega
  apply g.clique (mem_filter.mp hi).2 (mem_filter.mp hj).2 ij
  rcases lt_or_gt_of_ne (g.injective.ne xr) with e|e
  · exact .inl ⟨(side _ hi).1 e,(side _ hj).1 e⟩
  · exact .inr ⟨(side _ hi).2 e,(side _ hj).2 e⟩

/-- The intersection graph of closed intervals in common endpoint order. -/
def meet {T : Type} [LinearOrder T] (l u : V → T) (i j : V) : Prop :=
  i ≠ j ∧ l i ≤ u j ∧ l j ≤ u i

theorem common_order {T : Type} [LinearOrder T] {l u : V → T} (inj : Function.Injective k)
    (hl : ∀ i j, k i < k j → l i ≤ l j) (hu : ∀ i j, k i < k j → u i ≤ u j) :
    Umbrella (meet l u) k := by
  refine ⟨fun _ _ hm => ⟨hm.1.symm,hm.2.2,hm.2.1⟩,inj,?_⟩
  intro a b c ab bc ac
  have ne1 : a ≠ b := fun e => ab.ne (congrArg _ e)
  have ne2 : b ≠ c := fun e => bc.ne (congrArg _ e)
  have lb := (hl b c bc).trans ac.2.2
  have ub := ac.2.2.trans (hu a b ab)
  exact ⟨⟨ne1,(hl a b ab).trans ((hl b c bc).trans ub),lb⟩,
    ⟨ne2,(hl b c bc).trans (ub.trans (hu b c bc)),ub⟩⟩

end SimplicialPivot
end

open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace SimplicialPivot

variable {V : Type} {G : V → V → Prop} {r : V} {p q : V → V} {k : V → ℕ}

/-- The entry for the root is padding, not a loop. -/
def Arborescence (G : V → V → Prop) (r : V) (p : V → V) : Prop :=
  p r = r ∧ (∀ i, i ≠ r → G i (p i)) ∧ ∀ i, ∃ n : ℕ, p^[n] i = r

theorem Arborescence.pivot (hp : Arborescence G r p) (hq : Arborescence G r q)
    (step : Pivot p q) : ∃ i, i ≠ r ∧ p i ≠ q i ∧ ∀ j, j ≠ i → p j = q j := by
  obtain ⟨i,ne,rest⟩ := step
  exact ⟨i,fun e => ne (by rw [e,hp.1,hq.1]),ne,rest⟩

variable [Fintype V]

theorem tree_iff : Tree G r (univ.erase r) p ↔ Arborescence G r p := by
  constructor
  · intro hp
    refine ⟨hp.pad r (notMem_erase _ _),fun i hi => (hp.arc i (by simp [hi])).2,?_⟩
    intro i
    by_contra he
    let W := univ.filter (fun x => ¬∃ n : ℕ, p^[n] x = r)
    have sub : W ⊆ univ.erase r := by
      intro j hj
      exact mem_erase.mpr ⟨fun eq => (mem_filter.mp hj).2 ⟨0,eq⟩,mem_univ _⟩
    apply hp.escape W sub ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro ⟨n,hn⟩
    exact (mem_filter.mp hj).2 ⟨n+1,by rw [Function.iterate_succ_apply]; exact hn⟩
  · rintro ⟨root,edge,reach⟩
    constructor
    · intro i hi
      have eq : i = r := by simpa using hi
      rw [eq,root]
    · intro i hi
      exact ⟨by rw [insert_erase (mem_univ r)]; exact mem_univ _,edge i (mem_erase.mp hi).1⟩
    · rintro W sub ⟨u,hu⟩ cl
      have all (n : ℕ) : p^[n] u ∈ W := by
        induction n with
        | zero => exact hu
        | succ n ih => rw [Function.iterate_succ_apply']; exact cl _ ih
      obtain ⟨n,hn⟩ := reach u
      exact (mem_erase.mp (sub (all n))).1 hn

/-- A repetition-free pivot Gray code with the prescribed, unrestricted root. -/
theorem arbitrary_root (g : Umbrella G k) (r : V) :
    ∃ l : List (V → V), l.Nodup ∧ l.IsChain Pivot ∧
      (∀ p, p ∈ l ↔ Arborescence G r p) ∧ (l ≠ [] ↔ Connected G r (univ.erase r)) := by
  obtain ⟨l,nd,ch,all,ne⟩ := (g.eliminate r).listing (notMem_erase r univ)
  exact ⟨l,nd,ch,fun p => (all p).trans tree_iff,ne⟩

theorem proper_intervals {T : Type} [LinearOrder T] {l u : V → T} (inj : Function.Injective k)
    (hl : ∀ i j, k i < k j → l i ≤ l j) (hu : ∀ i j, k i < k j → u i ≤ u j) (r : V) :
    ∃ z : List (V → V), z.Nodup ∧ z.IsChain Pivot ∧
      (∀ p, p ∈ z ↔ Arborescence (meet l u) r p) ∧
      (z ≠ [] ↔ Connected (meet l u) r (univ.erase r)) :=
  arbitrary_root (common_order inj hl hu) r

end SimplicialPivot
end

open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace SimplicialPivot

variable {V : Type} {G : V → V → Prop} {r x : V} {S C : Finset V} {k : V → ℕ}

/-- A perfect elimination order, not required to end at the prescribed root. -/
structure Perfect (G : V → V → Prop) (k : V → ℕ) : Prop where
  symm : ∀ u v, G u v → G v u
  injective : Function.Injective k
  later : ∀ x i j, k x < k i → k x < k j → i ≠ j → G x i → G x j → G i j

def Clique (G : V → V → Prop) (C : Finset V) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G u v

def Hood (G : V → V → Prop) (S : Finset V) (x : V) :=
  (S.erase x).filter (G x)

theorem Perfect.peel (g : Perfect G k) (ne : S.Nonempty) :
    ∃ x ∈ S, Clique G (Hood G S x) := by
  obtain ⟨x,hx,lo⟩ := exists_min_image S k ne
  have later (u) (hu : u ∈ Hood G S x) : k x < k u := by
    obtain ⟨ux,us⟩ := mem_erase.mp (mem_filter.mp hu).1
    exact lt_of_le_of_ne (lo u us) (g.injective.ne ux.symm)
  exact ⟨x,hx,fun u hu v hv uv => g.later _ _ _ (later _ hu) (later _ hv) uv
    (mem_filter.mp hu).2 (mem_filter.mp hv).2⟩

/-- A proper clique can be protected while choosing a simplicial vertex. -/
theorem Perfect.protect (g : Perfect G k) (sub : C ⊆ S) (out : ∃ u ∈ S, u ∉ C)
    (cl : Clique G C) : ∃ x ∈ S, x ∉ C ∧ Clique G (Hood G S x) := by
  induction S using Finset.strongInductionOn generalizing C with
  | _ S ih =>
    obtain ⟨z,hz,zc⟩ := out
    obtain ⟨x,hx,hn⟩ := g.peel (show S.Nonempty from ⟨z,hz⟩)
    by_cases xc : x ∈ C
    · by_cases all : S.erase x ⊆ Hood G S x
      · have complete : Clique G S := by
          intro i hi j hj ij
          by_cases ix : i = x
          · subst i
            exact (mem_filter.mp (all (mem_erase.mpr ⟨ij.symm,hj⟩))).2
          by_cases jx : j = x
          · subst j
            exact g.symm _ _ (mem_filter.mp (all (mem_erase.mpr ⟨ij,hi⟩))).2
          exact hn i (all (mem_erase.mpr ⟨ix,hi⟩)) j (all (mem_erase.mpr ⟨jx,hj⟩)) ij
        have hs : Hood G S z ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
        exact ⟨z,hz,zc,fun i hi j hj => complete i (hs hi) j (hs hj)⟩
      · obtain ⟨y,hy,yn,yc⟩ := ih (S.erase x) (erase_ssubset hx)
          (filter_subset _ _) (not_subset.mp all) hn
        have ny : ¬G x y := fun e => yn (mem_filter.mpr ⟨hy,e⟩)
        have yx := (mem_erase.mp hy).1
        have sub' : Hood G S y ⊆ Hood G (S.erase x) y := by
          intro i hi
          obtain ⟨hys,yi⟩ := mem_filter.mp hi
          obtain ⟨iy,is'⟩ := mem_erase.mp hys
          have ix : i ≠ x := by
            rintro rfl
            exact ny (g.symm _ _ yi)
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨iy,mem_erase.mpr ⟨ix,is'⟩⟩,yi⟩
        exact ⟨y,(mem_erase.mp hy).2,fun h => ny (cl x xc y h yx.symm),
          fun i hi j hj => yc i (sub' hi) j (sub' hj)⟩
    · exact ⟨x,hx,xc,hn⟩

theorem Perfect.eliminate (g : Perfect G k) (r : V) : Eliminate G r := by
  intro S hr ne
  obtain ⟨u,hu⟩ := ne
  have p : Clique G {r} := by
    intro i hi j hj ij
    exact (ij ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)).elim
  have out : ∃ v ∈ insert r S, v ∉ ({r} : Finset V) :=
    ⟨u,mem_insert_of_mem hu,fun e => hr (mem_singleton.mp e ▸ hu)⟩
  obtain ⟨x,hx,xr,cl⟩ := g.protect (singleton_subset_iff.mpr (mem_insert_self _ _)) out p
  have xr' : x ≠ r := fun e => xr (mem_singleton.mpr e)
  have eq : Hood G (insert r S) x = N G r (S.erase x) x := by
    ext i
    simp only [Hood,N,mem_filter,mem_erase,mem_insert]
    by_cases ix : i = x
    · simp [ix,xr']
    · simp [ix]
  rw [eq] at cl
  exact ⟨x,(mem_insert.mp hx).resolve_left xr',g.symm,notMem_mono (erase_subset _ _) hr,
    by simp [xr'],cl⟩

theorem chordal_root [Fintype V] (g : Perfect G k) (r : V) :
    ∃ l : List (V → V), l.Nodup ∧ l.IsChain Pivot ∧
      (∀ p, p ∈ l ↔ Arborescence G r p) ∧ (l ≠ [] ↔ Connected G r (univ.erase r)) := by
  obtain ⟨l,nd,ch,all,ne⟩ := (g.eliminate r).listing (notMem_erase r univ)
  exact ⟨l,nd,ch,fun p => (all p).trans tree_iff,ne⟩

end SimplicialPivot
end

open Finset
open scoped Classical
set_option autoImplicit false
namespace SimplicialPivot

/-- k branching layers, M trees, setup units A, primitive edits P,
and raw child sizes summed over training layers B.  z is the number of
internal cube edits contributed by this layer, in one invocation. -/
inductive Ledger : ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | nil : Ledger 0 1 0 0 0
  | cons {k h A P B : ℕ} (tail : Ledger k h A P B)
      (d z : ℕ) (hd : 2 ≤ d) (hk : d ≤ k + 2) :
      Ledger (k+1) (d*h+z) (d*d+d*A) ((d-1)+z+d*P) (h+B)

theorem Ledger.bill {k M A P B : ℕ} (l : Ledger k M A P B) :
    2^k ≤ M ∧ P+1 = M ∧ B+1 ≤ M ∧ A+2*(k+3) ≤ 6*M := by
  induction l with
  | nil => decide
  | @cons k h A P B tail d z hd hk ih =>
    obtain ⟨lower,edits,raw,setup⟩ := ih
    have low := Nat.mul_le_mul lower hd
    have low' := Nat.mul_le_mul_right h hd
    have cost := Nat.mul_le_mul_left d setup
    have c1 := Nat.mul_le_mul_left d hk
    have c2 := Nat.mul_le_mul_right (k+4) hd
    rw [pow_succ]
    refine ⟨?_,?_,?_,?_⟩
    · nlinarith
    · rw [show d-1+z+d*P+1=d+z+d*P by omega,← edits]
      ring
    · omega
    · nlinarith

/-- The two-preimage exchange inequality supplies enough shadow capacity,
including the last termination test. -/
theorem shadow_slots {M a d : ℕ} (hd : 2 ≤ d) (ha : a ≤ M)
    (exchange : (d-1)*a ≤ 2*(M-a)) : M ≤ 3*(M-a) := by
  have := Nat.mul_le_mul_right a (show 1 ≤ d-1 by omega)
  omega

theorem exchange_slots {M a d : ℕ} (hd : 2 ≤ d) (ha : a ≤ M)
    {map : Fin (d-1) × Fin a → Bool × Fin (M-a)} (inj : Function.Injective map) :
    M ≤ 3*(M-a) := by
  apply shadow_slots hd ha
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] using
    Fintype.card_le_of_injective map inj

theorem cube_charge (a : ℕ) (ha : 0 < a) : 2^a ≤ 2*(2^a-1 : ℕ) := by
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) ha
  omega

/-- Explicit absorption of the Gaussian preprocessing term. -/
theorem fourth_power (k : ℕ) : k^4 ≤ 21*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hk : k < 6
    · have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h := Nat.pow_le_pow_left (show 6*(k+1) ≤ 7*k by omega) 4
    rw [mul_pow,mul_pow] at h
    rw [pow_succ 2 k]
    omega

/-- Complement on each positive-dimensional cube. -/
def toggleRun (entry : ℕ) : ℕ → ℕ
  | 0 => entry%2
  | m+1 => 1 - toggleRun entry m

theorem toggle_formula (entry m : ℕ) : toggleRun entry m = (entry + m)%2 := by
  induction m with
  | zero => simp [toggleRun]
  | succ m ih => rw [toggleRun,ih]; omega

theorem last_reset (goal m : ℕ) (h : goal < 2) :
    toggleRun ((goal + m)%2) m = goal := by
  rw [toggle_formula]
  omega

end SimplicialPivot

open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace SimplicialPivot
namespace Cuts

/-- The two endpoints of each label.  No ordering convention on an edge is needed. -/
structure Graph (V E : Type) where
  a : E → V
  b : E → V

variable {V E : Type} {e f g : E} {x t u : V} {S T : Finset E}
  {P Q : V → Prop} {G : Graph V E}

def Inc (G : Graph V E) (e : E) (x t : V) :=
  G.a e = x ∧ G.b e = t ∨ G.a e = t ∧ G.b e = x

def Cross (G : Graph V E) (e : E) (P : V → Prop) := ¬(P (G.a e) ↔ P (G.b e))

def Connect (G : Graph V E) (S : Finset E) : Prop :=
  ∀ P : V → Prop, ∀ x y, ¬(P x ↔ P y) → ∃ e ∈ S, Cross G e P

def Separates (G : Graph V E) (S : Finset E) (e : E) (P : V → Prop) :=
  Cross G e P ∧ ∀ f ∈ S, f ≠ e → ¬Cross G f P

def Basis (G : Graph V E) (S : Finset E) : Prop :=
  Connect G S ∧ ∀ e ∈ S, ∃ P, Separates G S e P

def swapEdge (S : Finset E) (e g : E) : Finset E := insert g (S.erase e)

theorem Inc.symm (h : Inc G e x t) : Inc G e t x := Or.symm h

theorem Inc.cross (h : Inc G e x t) (P : V → Prop) : Cross G e P ↔ ¬(P x ↔ P t) := by
  rcases h with ⟨ax,bt⟩|⟨at1,bx⟩
  · simp [Cross,ax,bt]
  · simp only [Cross,at1,bx]; tauto

theorem Inc.unique (h : Inc G e x t) (k : Inc G e x u) : t = u := by
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rcases k with ⟨k1,k2⟩|⟨k1,k2⟩ <;> grind

theorem cross_combine (G : Graph V E) (e : E) (P Q : V → Prop) :
    Cross G e (fun x => P x ↔ Q x) ↔ ¬(Cross G e P ↔ Cross G e Q) := by
  unfold Cross
  tauto

theorem swap_connect (h : Connect G S) (sep : Separates G S e P) (hg : Cross G g P) :
    Connect G (swapEdge S e g) := by
  intro Q x y xy
  by_contra! no
  have ng := no g (mem_insert_self _ _)
  obtain ⟨f,hf,fq⟩ := h Q x y xy
  have fe : f = e := by
    by_contra ne
    exact no f (mem_insert_of_mem (mem_erase.mpr ⟨ne,hf⟩)) fq
  subst f
  have gx : Cross G g (fun x => P x ↔ Q x) := (cross_combine _ _ _ _).mpr
    (fun eq => ng (eq.mp hg))
  obtain ⟨i,hi,ic⟩ := h (fun x => P x ↔ Q x) _ _ gx
  apply (cross_combine _ _ _ _).mp ic
  by_cases ie : i = e
  · subst i; exact iff_of_true sep.1 fq
  · exact iff_of_false (sep.2 i hi ie) (no i (mem_insert_of_mem (mem_erase.mpr ⟨ie,hi⟩)))

theorem swap_basis (h : Basis G S) (sep : Separates G S e P) (hg : Cross G g P)
    : Basis G (swapEdge S e g) := by
  refine ⟨swap_connect h.1 sep hg,?_⟩
  intro f hf
  rcases mem_insert.mp hf with eq|hf
  · subst f
    refine ⟨P,hg,?_⟩
    intro i hi ig
    have im := (mem_insert.mp hi).resolve_left ig
    exact sep.2 i (mem_erase.mp im).2 (mem_erase.mp im).1
  obtain ⟨fe,fs⟩ := mem_erase.mp hf
  obtain ⟨Q,hq⟩ := h.2 f fs
  by_cases gq : Cross G g Q
  · refine ⟨fun x => P x ↔ Q x,(cross_combine _ _ _ _).mpr
      (fun eq => sep.2 _ fs fe (eq.mpr hq.1)),?_⟩
    intro i hi ne ic
    apply (cross_combine _ _ _ _).mp ic
    rcases mem_insert.mp hi with eq|hi
    · subst i; exact iff_of_true hg gq
    · obtain ⟨ie,is'⟩ := mem_erase.mp hi
      exact iff_of_false (sep.2 i is' ie) (hq.2 i is' ne)
  · refine ⟨Q,hq.1,?_⟩
    intro i hi ne
    rcases mem_insert.mp hi with eq|hi
    · subst i; exact gq
    · exact hq.2 i (mem_erase.mp hi).2 ne

end Cuts
end SimplicialPivot
end

open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace SimplicialPivot
namespace Cuts

variable {V E : Type} {e f g : E} {x t u v : V} {S T : Finset E}
  {P Q : V → Prop} {G : Graph V E}

/-- A cut certificate for the first edge on the unique x-t path. -/
def First (G : Graph V E) (T : Finset E) (x t : V) (g : E) (u : V) :=
  g ∈ T ∧ Inc G g x u ∧ ∃ P, Separates G T g P ∧ ¬(P x ↔ P t)

theorem First.unique (h : Connect G T) (p : First G T x t g u) (q : First G T x t f v) :
    g = f ∧ u = v := by
  obtain ⟨gt,ig,P,hp,pt⟩ := p
  obtain ⟨ft,if',Q,hq,qt⟩ := q
  suffices eq : g = f from ⟨eq,ig.unique (eq.symm ▸ if')⟩
  by_contra ne
  let R := fun z => (P z ↔ P x) ∨ (Q z ↔ Q x)
  have rt : ¬R t := fun hh => hh.elim (fun e => pt e.symm) (fun e => qt e.symm)
  have rx : R x := Or.inl Iff.rfl
  obtain ⟨i,hi,hc⟩ := h R x t (fun e => rt (e.mp rx))
  by_cases fi : i = f
  · subst i
    have xv : P x ↔ P v := Classical.byContradiction fun e => hp.2 f ft (Ne.symm ne) ((if'.cross P).mpr e)
    exact (if'.cross R).mp hc (iff_of_true rx (Or.inl xv.symm))
  by_cases gi : i = g
  · subst i
    have xu : Q x ↔ Q u := Classical.byContradiction fun e => hq.2 g gt ne ((ig.cross Q).mpr e)
    exact (ig.cross R).mp hc (iff_of_true rx (Or.inr xu.symm))
  have ep : P (G.a i) ↔ P (G.b i) := not_not.mp (hp.2 i hi gi)
  have eq : Q (G.a i) ↔ Q (G.b i) := not_not.mp (hq.2 i hi fi)
  apply hc
  simp only [R,ep,eq]

def Undo (G : Graph V E) (e : E) (x t : V) (S : Finset E) (u : V) (T : Finset E) :=
  ∃ g, First G T x t g u ∧ S = swapEdge T g e

theorem Undo.unique {S' : Finset E} (h : Connect G T) (p : Undo G e x t S u T)
    (q : Undo G e x t S' v T) : S = S' ∧ u = v := by
  obtain ⟨g,hg,rfl⟩ := p
  obtain ⟨f,hf,rfl⟩ := q
  obtain ⟨eq,eq'⟩ := First.unique h hg hf
  rw [eq]
  exact ⟨rfl,eq'⟩

theorem undo_swap (h : Basis G S) (he : e ∈ S) (ie : Inc G e x t)
    (sep : Separates G S e P) (ig : Inc G g x u) (nt : u ≠ t) (hg : Cross G g P) :
    ∃ T, Basis G T ∧ e ∉ T ∧ Undo G e x t S u T := by
  have ge : g ≠ e := by
    intro eq
    exact nt (ig.unique (eq.symm ▸ ie))
  have ng : g ∉ S := fun gm => sep.2 g gm ge hg
  let T := swapEdge S e g
  have he' : e ∉ T := by simp [T,swapEdge,ge.symm]
  have inv : S = swapEdge T g e := by
    have ng' : g ∉ S.erase e := notMem_mono (erase_subset _ _) ng
    simp only [T,swapEdge,erase_insert ng',insert_erase he]
  refine ⟨T,swap_basis h sep hg,he',g,⟨mem_insert_self _ _,ig,P,⟨hg,?_⟩,
    (ie.cross P).mp sep.1⟩,inv⟩
  intro i hi ne
  obtain ⟨ie',hs⟩ := mem_erase.mp ((mem_insert.mp hi).resolve_left ne)
  exact sep.2 i hs ie'

end Cuts
end SimplicialPivot
end

open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace SimplicialPivot
namespace Cuts

variable {V E : Type} {e : E} {x t u : V} {S : Finset E}
  {G : Graph V E} {D : Finset V}

def Start (x t : V) (b : Bool) := if b then x else t

theorem exchange (h : Basis G S) (he : e ∈ S) (ie : Inc G e x t)
    (nu : u ≠ x) (nt : u ≠ t) (xu : ∃ f, Inc G f x u) (tu : ∃ g, Inc G g t u) :
    ∃ T b, Basis G T ∧ e ∉ T ∧ Undo G e (Start x t b) (Start t x b) S u T := by
  obtain ⟨P,hp⟩ := h.2 e he
  by_cases e1 : P x ↔ P u
  · obtain ⟨g,hg⟩ := tu
    have cross := (hg.cross P).mpr (fun eq => (ie.cross P).mp hp.1 (e1.trans eq.symm))
    obtain ⟨T,ht⟩ := undo_swap h he ie.symm hp hg nu cross
    exact ⟨T,false,ht⟩
  · obtain ⟨f,hf⟩ := xu
    obtain ⟨T,ht⟩ := undo_swap h he ie hp hf nt ((hf.cross P).mpr e1)
    exact ⟨T,true,ht⟩

variable [Fintype E]

def allTrees (G : Graph V E) := univ.filter (Basis G)
def armTrees (G : Graph V E) (e : E) := (allTrees G).filter (fun S => e ∈ S)
def freeTrees (G : Graph V E) (e : E) := (allTrees G).filter (fun S => e ∉ S)

theorem two_preimages (ie : Inc G e x t)
    (hD : ∀ u ∈ D, u ≠ x ∧ u ≠ t ∧ (∃ f, Inc G f x u) ∧ (∃ g, Inc G g t u)) :
    D.card * (armTrees G e).card ≤ 2 * (freeTrees G e).card := by
  let A := ↥D × ↥(armTrees G e)
  let B := Bool × ↥(freeTrees G e)
  have choose : ∀ a : A, ∃ b : B, Undo G e (Start x t b.1) (Start t x b.1) a.2 a.1 b.2 := by
    rintro ⟨⟨u,hu⟩,⟨S,hs⟩⟩
    obtain ⟨nu,nt,xu,tu⟩ := hD u hu
    obtain ⟨h,he⟩ := mem_filter.mp hs
    obtain ⟨T,b,ht,m,undo⟩ := exchange (mem_filter.mp h).2 he ie nu nt xu tu
    exact ⟨⟨b,⟨T,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht⟩,m⟩⟩⟩,undo⟩
  let F : A → B := fun a => Classical.choose (choose a)
  have cert (a : A) : Undo G e (Start x t (F a).1) (Start t x (F a).1)
      a.2 a.1 (F a).2 := Classical.choose_spec (choose a)
  have inj : Function.Injective F := by
    intro a a' eq
    have f := cert a
    rw [eq] at f
    have tr := (mem_filter.mp (mem_filter.mp (F a').2.property).1).2
    obtain ⟨eq1,eq2⟩ := Undo.unique tr.1 f (cert a')
    exact Prod.ext (Subtype.ext eq2) (Subtype.ext eq1)
  simpa only [A,B,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool] using
    Fintype.card_le_of_injective F inj

/-- A reverse walk and its termination test fit at three steps per remaining event. -/
theorem schedule (ie : Inc G e x t) (ne : D.Nonempty)
    (hD : ∀ u ∈ D, u ≠ x ∧ u ≠ t ∧ (∃ f, Inc G f x u) ∧ (∃ g, Inc G g t u)) :
    (allTrees G).card ≤ 3 * ((allTrees G).card - (armTrees G e).card) := by
  have cap := two_preimages ie hD
  have hlow := Nat.mul_le_mul_right (armTrees G e).card (card_pos.mpr ne)
  have hsum : (armTrees G e).card + (freeTrees G e).card = (allTrees G).card :=
    card_filter_add_card_filter_not (fun S => e ∈ S)
  omega

end Cuts
end SimplicialPivot
end
