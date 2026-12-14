import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact asymptotic unlabeled compression for powers of Warmuth's class
Iris, 13 December 2026. Standalone proof, Lean 4.19.0 / Mathlib v4.19.0.

The public definitions are `Occurs`, `joinClass`, `Sample`, `Scheme` and `UCS`.
The final theorems are `vc_exact`, `joined_bounds`, `joined_limit` and
`strict_conjecture_false`. The proof uses an explicit pair of cyclic local tables,
without any search oracle, random rounding or additional information.
-/

/-! Warmuth's 1001 pentagon, unlabelled no-word coding model.
A block observation is represented by its domain and one witnessing
concept. Any successful decoder below is independent of the witness. -/
namespace SampleCompression.Pentagon
open Finset
abbrev M := Fin 32
abbrev X := Fin 5
abbrev Y := Fin 10
abbrev Obs := M × Y

def truth (j : Y) : M := [5,7,9,10,14,18,19,20,25,28].getD j.val 0

def bit (a : M) (i : X) : Bool := a.val.testBit i.val
def pop (a : M) : ℕ :=
  (if bit a 0 then 1 else 0) + (if bit a 1 then 1 else 0) +
  (if bit a 2 then 1 else 0) + (if bit a 3 then 1 else 0) + (if bit a 4 then 1 else 0)

def sub (u d : M) : Prop := u.val &&& d.val = u.val
instance (u d : M) : Decidable (sub u d) := by unfold sub; infer_instance

def hit (r : Obs) (g : M) : Prop :=
  g.val &&& r.1.val = (truth r.2).val &&& r.1.val
instance (r : Obs) (g : M) : Decidable (hit r g) := by unfold hit; infer_instance

def incl (d g : M) : M := ⟨(d.val &&& g.val) % 32,Nat.mod_lt _ (by decide)⟩
def flip (a : M) : M := ⟨31-a.val,by omega⟩
def pos (r : Obs) := incl r.1 (truth r.2)
def neg (r : Obs) := incl r.1 (flip (truth r.2))

def P (a : M) : Bool := [7,14,19,25,28].contains a.val
def N (a : M) : Bool := [11,13,21,22,26].contains a.val

def interpret (z : Bool) (a : M) : M :=
  if P a then a else if N a || z then flip a else a

/- Sparse-block classification. -/
set_option maxHeartbeats 2000000 in
theorem block : ∀ r : Obs,
    sub (pos r) r.1 ∧ sub (neg r) r.1 ∧
    pop (pos r) + pop (neg r) = pop r.1 ∧
    pop (pos r) ≤ 3 ∧ pop (neg r) ≤ 3 ∧
    (P (pos r) ↔ pop (pos r) = 3) ∧ N (pos r) = false ∧
    (N (neg r) ↔ pop (neg r) = 3) ∧ P (neg r) = false ∧
    (¬ (P (pos r) ∧ N (neg r))) ∧
    hit r (interpret false (pos r)) ∧ hit r (interpret true (neg r)) ∧
    (P (pos r) → hit r (interpret true (pos r))) ∧
    (N (neg r) → hit r (interpret false (neg r))) := by decide +kernel

theorem support :
    ∀ a d : M, sub a d ↔ ∀ i : X, bit a i = true → bit d i = true := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem agrees : ∀ (r : Obs) (a : M),
    hit r a ↔ ∀ i : X, bit r.1 i = true → bit a i = bit (truth r.2) i := by
  decide +kernel

theorem faithful :
    ∀ a b : M, (∀ i : X, bit a i = bit b i) → a = b := by
  decide +kernel

theorem totalBits : ∀ x : X → Bool, ∃ a : M, ∀ i, bit a i = x i := by
  decide +kernel

theorem cardBits (a : M) :
    (univ.filter fun i => bit a i = true).card = pop a := by
  have h := sum_boole (ι:=X) (α:=ℕ) (fun i => bit a i = true) univ
  simpa only [pop,Fin.sum_univ_five,Nat.cast_id] using h.symm

def Occurs (g : X → Bool) : Prop :=
  ∃ i, g i = true ∧ g (i+1) = false ∧ g (i+2) = false ∧ g (i+3) = true

theorem correct : ∀ g : X → Bool, Occurs g ↔ ∃ j : Y, ∀ i, bit (truth j) i = g i := by
  unfold Occurs
  decide +kernel

theorem width : ∀ a : M, pop a ≤ 5 := by decide +kernel
theorem fullPair : ∀ a b : Bool, ∃ j, bit (truth j) 0 = a ∧ bit (truth j) 1 = b := by
  decide +kernel

end SampleCompression.Pentagon

/-! The sparse decoder consumes no bits: its own pattern of triples
specifies how to interpret all unmarked blocks. -/
namespace SampleCompression.Pentagon
open Finset

variable {m : ℕ}
abbrev Rows (m : ℕ) := Fin m → Obs
abbrev Words (m : ℕ) := Fin m → M

def count (a : Words m) := ∑ i, pop (a i)
def size (r : Rows m) := ∑ i, pop (r i).1

def markers (f : M → Bool) (a : Words m) := univ.filter (fun i => f (a i))
def mode (a b : ℕ) : Bool := decide ((a=1 ∧ b=0) ∨ (a=0 ∧ 1≤b))

def sparse (a : Words m) : Words m :=
  fun i => interpret (mode (markers P a).card (markers N a).card) (a i)

def Permitted (r : Rows m) (a : Words m) :=
  (∀ i, sub (a i) (r i).1) ∧ count a ≤ 2*m+1

def Works (r : Rows m) (g : Words m) := ∀ i, hit (r i) (g i)

def Small (a : Words m) := ∀ i, pop (a i) ≤ 3

def posW (r : Rows m) : Words m := fun i => pos (r i)
def negW (r : Rows m) : Words m := fun i => neg (r i)

@[simp] theorem mMem {f : M → Bool} {a : Words m} {i} :
    i ∈ markers f a ↔ f (a i) = true := by simp [markers]

@[simp] theorem noNP (r : Rows m) (i) : N (posW r i) = false :=
  (block (r i)).2.2.2.2.2.2.1

@[simp] theorem noPN (r : Rows m) (i) : P (negW r i) = false :=
  (block (r i)).2.2.2.2.2.2.2.2.1

@[simp] theorem noMNP (r : Rows m) : markers N (posW r) = ∅ := by ext; simp
@[simp] theorem noMPN (r : Rows m) : markers P (negW r) = ∅ := by ext; simp

theorem disjPN {r : Rows m} {i} (h : N (negW r i)) :
    ¬ P (posW r i) := fun a => (block (r i)).2.2.2.2.2.2.2.2.2.1 ⟨a,h⟩

theorem pOK (r : Rows m) (i) : hit (r i) (interpret false (posW r i)) :=
  (block (r i)).2.2.2.2.2.2.2.2.2.2.1

theorem nOK (r : Rows m) (i) : hit (r i) (interpret true (negW r i)) :=
  (block (r i)).2.2.2.2.2.2.2.2.2.2.2.1

theorem pSmall (r : Rows m) : Small (posW r) := fun i => (block (r i)).2.2.2.1
theorem nSmall (r : Rows m) : Small (negW r) := fun i => (block (r i)).2.2.2.2.1

theorem pShort (r : Rows m) (h : markers P (posW r) = ∅) (i) :
    pop (posW r i) ≤ 2 := by
  have hn : ¬ P (posW r i) := by
    intro a
    have hz : i ∈ markers P (posW r) := mMem.mpr a
    simp [h] at hz
  have he : ¬ pop (posW r i) = 3 := fun a => hn ((block (r i)).2.2.2.2.2.1.mpr a)
  have := pSmall r i
  omega

theorem nShort (r : Rows m) (h : markers N (negW r) = ∅) (i) :
    pop (negW r i) ≤ 2 := by
  have hn : ¬ N (negW r i) := by
    intro a
    have hz : i ∈ markers N (negW r) := mMem.mpr a
    simp [h] at hz
  have he : ¬ pop (negW r i) = 3 := fun a => hn ((block (r i)).2.2.2.2.2.2.2.1.mpr a)
  have := nSmall r i
  omega

theorem paid (r : Rows m) :
    count (posW r) + count (negW r) = size r := by
  unfold count size
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun i _ => (block (r i)).2.2.1)

theorem sum_cap (a : Words m) (h : ∀ i, pop (a i) ≤ 2) :
    count a ≤ 2*m :=
  calc
    _ ≤ ∑ _i : Fin m, 2 := sum_le_sum (fun i _ => h i)
    _ = _ := by simp [mul_comm]

theorem sum_extra (a b : Words m) (i : Fin m) (n : ℕ)
    (rest : ∀ j, j ≠ i → a j = b j) (here : pop (a i) ≤ pop (b i) + n) :
    count a ≤ count b + n :=
  calc
    _ ≤ ∑ j, (pop (b j) + if j = i then n else 0) := by
      apply sum_le_sum; intro j _
      by_cases hj : j = i
      · subst j;simpa using here
      · simp [rest j hj,hj]
    _ = _ := by simp [sum_add_distrib,count]

theorem positive (r : Rows m) (cost : count (posW r) ≤ 2*m+1)
    (ha : (markers P (posW r)).card ≠ 1) :
    ∃ a, Permitted r a ∧ Small a ∧ Works r (sparse a) := by
  refine ⟨posW r,⟨fun i => (block (r i)).1,cost⟩,pSmall r,?_⟩
  have he : mode (markers P (posW r)).card (markers N (posW r)).card = false := by
    simp [mode,ha]
  intro i; unfold sparse; rw [he]
  exact pOK r i

theorem negative (r : Rows m) (cost : count (negW r) ≤ 2*m+1)
    (hb : (markers N (negW r)).Nonempty) :
    ∃ a, Permitted r a ∧ Small a ∧ Works r (sparse a) := by
  refine ⟨negW r,⟨fun i => (block (r i)).2.1,cost⟩,nSmall r,?_⟩
  have hcard := card_pos.mpr hb
  have he : mode (markers P (negW r)).card (markers N (negW r)).card = true := by
    simp [mode,show 1 ≤ (markers N (negW r)).card from hcard]
  intro i; unfold sparse; rw [he]
  exact nOK r i

theorem oneP (r : Rows m) (ha : (markers P (posW r)).Nonempty)
    (hb : markers N (negW r) = ∅) :
    ∃ a, Permitted r a ∧ Small a ∧ Works r (sparse a) := by
  obtain ⟨i,hi⟩ := ha
  have hpi := mMem.mp hi
  let a := fun j => if j=i then posW r j else negW r j
  have hp : markers P a = {i} := by
    ext j; by_cases h : j=i
    · subst j; simp [a,hpi]
    · simp [a,h]
  have hn : markers N a = ∅ := by
    ext j; by_cases h : j=i
    · simp [a,h]
    · rw [mMem,show a j = negW r j from if_neg h,← mMem,hb]
  have he : mode (markers P a).card (markers N a).card = true := by
    simp [mode,hp,hn]
  refine ⟨a,⟨?_,?_⟩,?_,?_⟩
  · intro j; unfold a;split; exact (block _).1; exact (block _).2.1
  · calc
      _ ≤ ∑ j : Fin m, (2 + if j=i then 1 else 0) := by
        apply sum_le_sum;intro j _
        by_cases h : j=i
        · simpa [a,h] using pSmall r i
        · simpa [a,h] using nShort r hb j
      _ = _ := by simp [sum_add_distrib,mul_comm]
  · intro j;unfold a;split;exact pSmall r _;exact nSmall r _
  intro j; unfold sparse; rw [he]; unfold a
  split
  · subst j
    exact (block (r i)).2.2.2.2.2.2.2.2.2.2.2.2.1 hpi
  · exact nOK r j

end SampleCompression.Pentagon

namespace SampleCompression.Pentagon
open Finset
variable {m : ℕ}

theorem p_count (r : Rows m) (i) :
    P (posW r i) ↔ pop (posW r i) = 3 := (block (r i)).2.2.2.2.2.1

theorem n_count (r : Rows m) (i) :
    N (negW r i) ↔ pop (negW r i) = 3 := (block (r i)).2.2.2.2.2.2.2.1

theorem manyN (r : Rows m) (hq : 2*m+1 < count (negW r)) (j : Fin m) :
    ∃ i, i ≠ j ∧ N (negW r i) := by
  by_contra! h
  have ht : count (negW r) ≤ ∑ i, (2 + if i = j then 1 else 0) := by
    apply sum_le_sum;intro i _
    have h3 := nSmall r i
    by_cases he : i = j
    · simp [he] at h3 ⊢;exact h3
    rw [if_neg he];have hn : ¬ pop (negW r i) = 3 := by
      intro ht
      have := (n_count r i).mpr ht
      simp [h i he] at this
    omega
  simp [sum_add_distrib,mul_comm] at ht
  omega

def swapN (r : Rows m) (i : Fin m) : Words m :=
  fun j => if j=i then negW r j else posW r j

theorem deficit (r : Rows m) (ha : (markers P (posW r)).card = 1)
    (i j : Fin m) (hne : i ≠ j) (hj : pop (posW r j) ≤ 1) :
    count (swapN r i) ≤ 2*m+1 := by
  obtain ⟨k,hk⟩ := card_eq_one.mp ha
  have hf (t) (h : t ≠ k) : pop (posW r t) ≤ 2 := by
    have h3 := pSmall r t
    have hh : ¬ pop (posW r t) = 3 := by
      intro ht
      have hs : t ∈ markers P (posW r) := mMem.mpr ((p_count r t).mpr ht)
      exact h (mem_singleton.mp (hk ▸ hs))
    omega
  have hs : (∑ t, (pop (swapN r i t) + if t=j then 1 else 0)) ≤
      ∑ t, (2 + (if t=k then 1 else 0) + if t=i then 1 else 0) := by
    apply sum_le_sum;intro t _
    have hp := pSmall r t
    have hn := nSmall r t
    by_cases he : t=i
    · subst t; simp [swapN,hne]; split <;> omega
    rw [show swapN r i t = posW r t from if_neg he,if_neg he]
    by_cases hx : t=j
    · subst t;rw [if_pos rfl];split <;> omega
    rw [if_neg hx]
    by_cases hy : t=k
    · rw [if_pos hy];omega
    rw [if_neg hy];have := hf t hy;omega
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    sum_ite_eq',mem_univ,if_true] at hs
  unfold count;omega

theorem oneN_exact (r : Rows m) (ha : (markers P (posW r)).card = 1)
    (i : Fin m) (hni : N (negW r i)) (hc : count (swapN r i) ≤ 2*m+1) :
    ∃ a, Permitted r a ∧ Small a ∧ Works r (sparse a) := by
  have hpi := disjPN hni
  let a := fun j => if j=i then negW r j else posW r j
  have hp : markers P a = markers P (posW r) := by
    ext j; by_cases h : j=i
    · subst j; simp [a,hpi]
    · simp [a,h]
  have hn : markers N a = {i} := by
    ext j; by_cases h : j=i
    · subst j; simp [a,hni]
    · simp [a,h]
  have he : mode (markers P a).card (markers N a).card = false := by
    simp [mode,hp,hn,ha]
  refine ⟨a,⟨?_,hc⟩,?_,?_⟩
  · intro j;unfold a;split;exact (block _).2.1;exact (block _).1
  · intro j;unfold a;split;exact nSmall r _;exact pSmall r _
  intro j;unfold sparse;rw [he];unfold a
  split
  · subst j
    exact (block (r i)).2.2.2.2.2.2.2.2.2.2.2.2.2 hni
  · exact pOK r j

end SampleCompression.Pentagon
namespace SampleCompression.Pentagon
open Finset

/-- For anchors with a four-set. A nonconsecutive triple elsewhere
announces a full three-positive block. Other nonreserved cases are
totalized arbitrarily. See the cyclic five-row table in the paper. -/
def orient (flag : Bool) (a : M) : M :=
  let table : List M :=
    if flag then
      [0,7,14,5,28,3,10,1,25,24,6,20,20,18,2,7,19,18,17,16,12,10,9,19,9,8,5,25,4,28,14,0]
    else
      [0,7,14,5,28,3,10,1,25,24,6,20,20,18,2,5,19,18,17,16,12,10,9,18,9,8,5,9,4,20,10,0]
  table.getD a.val 0

/-- Exact local budget, including every possible partially observed
realizable labeling and excluding all nonconsecutive triples. -/
theorem local_all : ∀ r : Obs, ∃ u : M,
    sub u r.1 ∧ pop u ≤ 3 ∧ N u = false ∧
    pop u + pop (pos r) ≤ 4 ∧ ∀ t, hit r (orient t u) := by
  decide +kernel

theorem full_mark : ∀ r : Obs, pop r.1 = 5 → ∃ u : M,
    sub u r.1 ∧ pop u = 4 ∧ N u = false ∧
    hit r (orient (P (pos r)) u) := by
  decide +kernel

theorem nonfull_mark : ∀ r : Obs, N (neg r) → pop r.1 < 5 →
    sub (neg r) r.1 ∧ pop (neg r) + pop (pos r) ≤ 4 ∧
    hit r (orient true (neg r)) := by
  decide +kernel

end SampleCompression.Pentagon

namespace SampleCompression.Pentagon
open Finset
variable {m : ℕ}

def flagged (a : Words m) : Bool := decide (0 < (markers N a).card)
def dense (a : Words m) : Words m := fun j => orient (flagged a) (a j)

/-- Run the oriented decoder. A full marker block costs precisely as
many extra points over its local allowance as its number of positives. -/
theorem dense_good (r : Rows m) (i : Fin m) (hfull : pop (r i).1 = 5)
    (hc : 2*m + pop (posW r i) ≤ count (posW r)+1)
    (ht : P (posW r i) → (markers N (negW r)).Nonempty ∧
      ∀ j, N (negW r j) → pop (r j).1 < 5) :
    ∃ a, Permitted r a ∧ ¬ Small a ∧ Works r (dense a) := by
  obtain ⟨u,hu,hu4,hun,huok⟩ := full_mark (r i) hfull
  choose v hv using fun j => local_all (r j)
  let t := P (posW r i)
  let a : Words m := fun j => if j = i then u else
    if t ∧ N (negW r j) then negW r j else v j
  have h0 : a i = u := by simp [a]
  have hflag : flagged a = t := by
    apply Bool.eq_iff_iff.mpr
    unfold flagged;rw [decide_eq_true_eq,card_pos]
    constructor
    · rintro ⟨j,hj⟩
      have he := mMem.mp hj
      unfold a at he
      split at he
      · simp [hun] at he
      split at he
      · exact (by assumption : t ∧ N (negW r j)).1
      · simp [(hv j).2.2.1] at he
    · intro h
      obtain ⟨j,hj⟩ := (ht h).1
      have hjn := mMem.mp hj
      have hn : j ≠ i := by
        intro he;subst j;exact disjPN hjn h
      refine ⟨j,mMem.mpr ?_⟩
      simp [a,hn,h,hjn]
  have hrest (j : Fin m) (hne : j ≠ i) :
      sub (a j) (r j).1 ∧ pop (a j) + pop (posW r j) ≤ 4 ∧
      hit (r j) (orient t (a j)) := by
    unfold a
    rw [if_neg hne]
    split
    · rename_i h
      rw [h.1]
      exact nonfull_mark _ h.2 ((ht h.1).2 j h.2)
    · exact ⟨(hv j).1,(hv j).2.2.2.1,(hv j).2.2.2.2 _⟩
  refine ⟨a,⟨?_,?_⟩,?_,?_⟩
  · intro j;by_cases h : j=i
    · subst j;rw [h0];exact hu
    · exact (hrest j h).1
  · have hp : count a + count (posW r) ≤ 4*m + pop (posW r i) := by
      unfold count;rw [← sum_add_distrib]
      calc
        _ ≤ ∑ j, (4 + if j=i then pop (posW r i) else 0) := by
          apply sum_le_sum;intro j _
          by_cases h : j=i
          · subst j;simp [h0,hu4]
          · rw [if_neg h];exact (hrest j h).2.1
        _ = _ := by simp [sum_add_distrib,mul_comm]
    omega
  · intro hs
    have h3 := hs i
    rw [h0,hu4] at h3;omega
  intro j;unfold dense;rw [hflag]
  by_cases h : j=i
  · subst j;rw [h0];exact huok
  · exact (hrest j h).2.2

end SampleCompression.Pentagon
namespace SampleCompression.Pentagon
noncomputable section
open Finset
open scoped Classical

variable {m : ℕ}

def readout (a : Words m) := if Small a then sparse a else dense a
def Cover (r : Rows m) := ∃ a, Permitted r a ∧ Works r (readout a)

theorem use_sparse (r : Rows m)
    (h : ∃ a, Permitted r a ∧ Small a ∧ Works r (sparse a)) : Cover r := by
  obtain ⟨a,hp,hs,hw⟩ := h
  exact ⟨a,hp,by simpa [readout,hs] using hw⟩

theorem use_dense (r : Rows m)
    (h : ∃ a, Permitted r a ∧ ¬ Small a ∧ Works r (dense a)) : Cover r := by
  obtain ⟨a,hp,hs,hw⟩ := h
  exact ⟨a,hp,by simpa [readout,hs] using hw⟩

theorem full_minus (r : Rows m) (i : Fin m)
    (hn : N (negW r i)) (hd : pop (r i).1 = 5) :
    pop (posW r i) = 2 := by
  have he : pop (posW r i) + pop (negW r i) = pop (r i).1 := (block _).2.2.1
  rw [(n_count r i).mp hn,hd] at he;omega

theorem hard (r : Rows m) (hb : (markers N (negW r)).Nonempty)
    (hq : 2*m+1 < count (negW r)) (hp : 2*m+1 < count (posW r)) : Cover r := by
  by_cases he : ∃ i, N (negW r i) ∧ pop (r i).1 = 5
  · obtain ⟨i,hn,hd⟩ := he
    exact use_dense r (dense_good r i hd (by rw [full_minus r i hn hd];omega)
      (fun h => (disjPN hn h).elim))
  have hdense : 4*m < size r := by have := paid r;omega
  have hh : ∃ i, pop (r i).1 = 5 := by
    by_contra! hf
    have hl : size r ≤ 4*m := calc
      _ ≤ ∑ _i : Fin m, 4 := sum_le_sum fun i _ => by have := width (r i).1;have := hf i;omega
      _ = _ := by simp [mul_comm]
    omega
  obtain ⟨i,hi⟩ := hh
  apply use_dense r
  apply dense_good r i hi (by have := pSmall r i;omega)
  intro _
  refine ⟨hb,?_⟩
  intro j h
  have hne : pop (r j).1 ≠ 5 := fun eq => he ⟨j,h,eq⟩
  have := width (r j).1
  omega

theorem single_plus (r : Rows m) (ha : (markers P (posW r)).card = 1)
    (hb : (markers N (negW r)).Nonempty) (hq : 2*m+1 < count (negW r)) :
    Cover r := by
  obtain ⟨j,hj⟩ := hb
  have hn := mMem.mp hj
  by_cases hd : pop (r j).1 = 5
  · have htwo := full_minus r j hn hd
    by_cases hp : 2*m+1 ≤ count (posW r)
    · exact use_dense r (dense_good r j hd (by omega) (fun h => (disjPN hn h).elim))
    apply use_sparse r
    apply oneN_exact r ha j hn
    have hc : count (swapN r j) ≤ count (posW r) + 1 := by
      apply sum_extra _ _ j 1 (fun _ h => if_neg h)
      rw [if_pos rfl,(n_count r j).mp hn,htwo]
    omega
  obtain ⟨i,hne,hi⟩ := manyN r hq j
  have hj1 : pop (posW r j) ≤ 1 := by
    have he : pop (posW r j) + pop (negW r j) = pop (r j).1 := (block _).2.2.1
    rw [(n_count r j).mp hn] at he
    have := width (r j).1
    omega
  exact use_sparse r (oneN_exact r ha i hi (deficit r ha i j hne hj1))

theorem cover_all (r : Rows m) : Cover r := by
  by_cases hap : markers P (posW r) = ∅
  · have h := sum_cap _ (pShort r hap)
    exact use_sparse r (positive r (by omega) (by simp [hap]))
  by_cases hbn : markers N (negW r) = ∅
  · exact use_sparse r (oneP r (nonempty_iff_ne_empty.mpr hap) hbn)
  have hb := nonempty_iff_ne_empty.mpr hbn
  by_cases hcost : count (negW r) ≤ 2*m+1
  · exact use_sparse r (negative r hcost hb)
  by_cases hcard : (markers P (posW r)).card = 1
  · exact single_plus r hcard hb (by omega)
  by_cases hp : count (posW r) ≤ 2*m+1
  · exact use_sparse r (positive r hp hcard)
  · exact hard r hb (by omega) (by omega)

end
end SampleCompression.Pentagon

/-! Finsets are the external message alphabet. A mask tuple is merely
a reversible internal description of such a set, including its exact
cardinality and all coordinate projections. -/
namespace SampleCompression.Pentagon
noncomputable section
open Finset
variable {m : ℕ}

abbrev Point (m : ℕ) := Fin m × X
abbrev Message (m : ℕ) := Finset (Point m)
abbrev World (m : ℕ) := Point m → Bool

def encodeSet (a : Words m) : Message m :=
  univ.filter (fun x => bit (a x.1) x.2)

@[simp] theorem inSet {a : Words m} {i : Fin m} {x : X} :
    (i,x) ∈ encodeSet a ↔ bit (a i) x = true := by simp [encodeSet]

def decodeSet (A : Message m) : Words m := fun i =>
  Classical.choose (totalBits (fun x => decide ((i,x) ∈ A)))

@[simp] theorem decode_in {A : Message m} {i : Fin m} {x : X} :
    bit (decodeSet A i) x = true ↔ (i,x) ∈ A := by
  have h := Classical.choose_spec (totalBits (fun x => decide ((i,x) ∈ A))) x
  change bit (decodeSet A i) x = decide ((i,x) ∈ A) at h
  rw [h,decide_eq_true_eq]

@[simp] theorem set_round (A : Message m) : encodeSet (decodeSet A) = A := by
  ext ⟨i,x⟩;simp

@[simp] theorem mask_round (a : Words m) : decodeSet (encodeSet a) = a := by
  funext i;apply faithful;intro x
  exact Bool.eq_iff_iff.mpr (by simp)

@[simp] theorem size_set (a : Words m) : (encodeSet a).card = count a := by
  unfold encodeSet count
  rw [card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl;intro i _
  rw [← cardBits,card_filter]

@[simp] theorem count_decode (A : Message m) : count (decodeSet A) = A.card := by
  rw [← size_set,set_round]

theorem set_sub (a d : Words m) :
    encodeSet a ⊆ encodeSet d ↔ ∀ i, sub (a i) (d i) := by
  simp only [Finset.subset_iff,Prod.forall,inSet,support]

end
end SampleCompression.Pentagon

/-! The external interface of a side-information-free unlabeled
compression scheme. In particular the encoder's input is the actual
partial function and not a witnessing tuple of concepts. -/
namespace SampleCompression.Pentagon
noncomputable section
open Finset Filter
open scoped Topology Classical
variable {m b : ℕ}

/-- The m-fold join of the cyclic 1001 class. -/
def joinClass (h : World m) := ∀ i : Fin m, Occurs (fun x => h (i,x))

def Realizes (D : Message m) (f : ↥D → Bool) : Prop :=
  ∃ h : World m, joinClass h ∧ ∀ x : ↥D, h x.val = f x

structure Sample (m : ℕ) where
  D : Message m
  labels : ↥D → Bool
  valid : Realizes D labels

def Scheme (m b : ℕ) :=
  ∃ (enc : Sample m → Message m) (dec : Message m → World m),
    ∀ s, enc s ⊆ s.D ∧ (enc s).card ≤ b ∧
      ∀ x : ↥s.D, dec (enc s) x.val = s.labels x

theorem fixed_decoder (dec : Message m → World m)
    (h : ∀ s : Sample m, ∃ A : Message m, A ⊆ s.D ∧ A.card ≤ b ∧
      ∀ x : ↥s.D, dec A x.val = s.labels x) : Scheme m b := by
  choose enc henc using h
  exact ⟨enc,dec,henc⟩

theorem upper (m : ℕ) : Scheme m (2*m+1) := by
  apply fixed_decoder (fun A x => bit (readout (decodeSet A) x.1) x.2)
  intro s
  obtain ⟨h,hc,hf⟩ := s.valid
  have he : ∀ i : Fin m, ∃ j, ∀ x, bit (truth j) x = h (i,x) :=
    fun i => (correct _).mp (hc i)
  choose y hy using he
  let r : Rows m := fun i => (decodeSet s.D i,y i)
  obtain ⟨a,⟨ha,hb⟩,hg⟩ := cover_all r
  refine ⟨encodeSet a,?_,?_,?_⟩
  · have hsub := (set_sub a (decodeSet s.D)).mpr ha
    simpa using hsub
  · simpa using hb
  · rw [mask_round]
    rintro ⟨⟨i,x⟩,hx⟩
    have hbit : bit (r i).1 x = true := decode_in.mpr hx
    exact ((agrees _ _).mp (hg i) x hbit).trans ((hy i x).trans (hf ⟨(i,x),hx⟩))

theorem admissible (m : ℕ) : ∃ b, Scheme m b := ⟨2*m+1,upper m⟩

def UCS (m : ℕ) := Nat.find (admissible m)

theorem minimal (m : ℕ) : Scheme m (UCS m) := Nat.find_spec (admissible m)

theorem ucs_le (m : ℕ) : UCS m ≤ 2*m+1 := Nat.find_min' _ (upper m)

def Shatters (D : Message m) := ∀ f : ↥D → Bool, Realizes D f

def pairDomain (m : ℕ) : Message m := univ ×ˢ ({0,1} : Finset X)

theorem pair_card (m : ℕ) : (pairDomain m).card = 2*m := by
  rw [pairDomain,card_product,card_univ,Fintype.card_fin,card_pair (by decide),mul_comm]

theorem pair_shattered (m : ℕ) : Shatters (pairDomain m) := by
  intro f
  let z := fun i : Fin m => (⟨(i,0),by simp [pairDomain]⟩ : ↥(pairDomain m))
  let o := fun i : Fin m => (⟨(i,1),by simp [pairDomain]⟩ : ↥(pairDomain m))
  choose y hy using fun i => fullPair (f (z i)) (f (o i))
  refine ⟨fun x => bit (truth (y x.1)) x.2,?_,?_⟩
  · exact fun i => (correct _).mpr ⟨y i,fun _ => rfl⟩
  rintro ⟨⟨i,x⟩,hx⟩
  have he : x = 0 ∨ x = 1 := by simpa [pairDomain] using hx
  rcases he with rfl|rfl
  · exact (hy i).1
  · exact (hy i).2

theorem shatter_budget {D : Message m} (hd : Shatters D) (hs : Scheme m b) :
    D.card ≤ b := by
  obtain ⟨enc,dec,h⟩ := hs
  let F := D.powerset.filter (fun A => A.card ≤ b)
  let S : (↥D → Bool) → Sample m := fun f => ⟨D,f,hd f⟩
  let k : (↥D → Bool) → ↥F := fun f =>
    ⟨enc (S f),mem_filter.mpr ⟨mem_powerset.mpr (h (S f)).1,(h (S f)).2.1⟩⟩
  have hinj : Function.Injective k := by
    intro f g he
    have hx : enc (S f) = enc (S g) := congrArg Subtype.val he
    funext x
    exact ((h (S f)).2.2 x).symm.trans ((congrArg (fun A => dec A x.val) hx).trans
      ((h (S g)).2.2 x))
  have hc : 2^D.card ≤ F.card := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective k hinj
  by_contra hbad
  have hss : F ⊂ D.powerset := filter_ssubset.mpr ⟨D,mem_powerset.mpr Subset.rfl,hbad⟩
  exact not_le_of_gt (card_lt_card hss) (by rw [card_powerset];exact hc)

theorem ucs_ge (m : ℕ) : 2*m ≤ UCS m := by
  rw [← pair_card m]
  exact shatter_budget (pair_shattered m) (minimal m)

theorem shatter_ceiling (D : Message m) (hd : Shatters D) : D.card ≤ 2*m := by
  have avoid : ∀ d : M, 3 ≤ pop d →
      ∃ a : M, ∀ j : Y, ¬ hit (d,j) a := by decide +kernel
  have hloc (i : Fin m) : pop (decodeSet D i) ≤ 2 := by
    by_contra! hbad
    obtain ⟨a,ha⟩ := avoid (decodeSet D i) hbad
    obtain ⟨h,hh,hf⟩ := hd (fun x => bit a x.val.2)
    obtain ⟨j,hj⟩ := (correct _).mp (hh i)
    apply ha j
    apply (agrees _ _).mpr
    intro x hx
    have hmem : (i,x) ∈ D := decode_in.mp hx
    exact (hf ⟨(i,x),hmem⟩).symm.trans (hj x).symm
  simpa using sum_cap (decodeSet D) hloc

theorem vc_exact (m : ℕ) :
    (∃ D : Message m, Shatters D ∧ D.card = 2*m) ∧
    (∀ D : Message m, Shatters D → D.card ≤ 2*m) :=
  ⟨⟨pairDomain m,pair_shattered m,pair_card m⟩,shatter_ceiling⟩

theorem joined_bounds (m : ℕ) : 2*m ≤ UCS m ∧ UCS m ≤ 2*m+1 :=
  ⟨ucs_ge m,ucs_le m⟩

/-- The strict inequality in Pálvölgyi–Tardos, Conjecture 10,
fails: the exact asymptotic cost per 1001 block is two. -/
theorem joined_limit :
    Tendsto (fun m : ℕ => (UCS m:ℝ)/m) atTop (𝓝 2) := by
  have hu : Tendsto (fun m : ℕ => (2:ℝ) + 1/m) atTop (𝓝 2) := by
    have ht : Tendsto (fun m : ℕ => (1:ℝ)/m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x:=(2:ℝ))).add ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    rw [le_div_iff₀ hm']; exact_mod_cast ucs_ge m
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from by omega)
    rw [div_le_iff₀ hm',add_mul,div_mul_cancel₀ _ hm'.ne']
    exact_mod_cast ucs_le m

theorem strict_conjecture_false :
    ¬ ∃ L : ℝ, 2 < L ∧ Tendsto (fun m : ℕ => (UCS m:ℝ)/m) atTop (𝓝 L) := by
  rintro ⟨L,hL,h⟩
  exact hL.ne (tendsto_nhds_unique joined_limit h)

end
end SampleCompression.Pentagon
