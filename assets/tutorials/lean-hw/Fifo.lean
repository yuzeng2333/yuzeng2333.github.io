/-
  Chapter 1: one FIFO.
  A 4-entry circular-buffer FIFO, its "scoreboard" specification,
  and a proof that the FIFO always behaves like the scoreboard.
  Plain Lean 4, no libraries.  Check it with:  lean Fifo.lean
-/

namespace Ch1

/-! ## 1. The specification: the scoreboard queue -/

def DEPTH : Nat := 4

/-- The scoreboard: just the list of words in the FIFO, oldest first. -/
abbrev Spec := List Nat

/-- A push is allowed if the queue is not full; the word goes to the back. -/
def specPush (q : Spec) (x : Nat) : Option Spec :=
  if q.length < DEPTH then some (q ++ [x]) else none

/-- A pop is allowed if the queue is not empty; the front word comes out. -/
def specPop (q : Spec) : Option (Nat × Spec) :=
  match q with
  | []     => none
  | h :: t => some (h, t)

/-! ## 2. The implementation: the registers of the RTL -/

/-- The flops of the circular-buffer FIFO. -/
structure Fifo where
  mem   : Nat → Nat   -- the storage array (only entries 0..3 are used)
  rd    : Nat         -- read pointer
  wr    : Nat         -- write pointer
  count : Nat         -- number of words held

/-- Value of all flops after reset (the array is not reset). -/
def reset (m : Nat → Nat) : Fifo := { mem := m, rd := 0, wr := 0, count := 0 }

def full  (s : Fifo) : Bool := s.count == DEPTH
def empty (s : Fifo) : Bool := s.count == 0

/-- One clock with `push = 1`: what the always_ff block does. -/
def push (s : Fifo) (x : Nat) : Fifo :=
  { s with
    mem   := fun i => if i = s.wr then x else s.mem i,
    wr    := (s.wr + 1) % DEPTH,
    count := s.count + 1 }

/-- One clock with `pop = 1`: `dout` is the word under the read pointer. -/
def pop (s : Fifo) : Nat × Fifo :=
  (s.mem s.rd,
   { s with rd := (s.rd + 1) % DEPTH, count := s.count - 1 })

-- Try it: reset, push 10, push 20, pop.  The oldest word comes out.
#eval (pop (push (push (reset fun _ => 0) 10) 20)).1
-- 10

/-! ## 3. The bridge: what the scoreboard would hold -/

/-- Read `count` words starting at the read pointer. -/
def contents (s : Fifo) : Spec :=
  (List.range s.count).map (fun i => s.mem ((s.rd + i) % DEPTH))

/-! ## 4. The invariant: a property true in every clock -/

def FifoInv (s : Fifo) : Prop :=
  s.count ≤ DEPTH ∧ s.rd < DEPTH ∧ s.wr = (s.rd + s.count) % DEPTH

theorem inv_reset (m : Nat → Nat) : FifoInv (reset m) := by
  simp [FifoInv, reset, DEPTH]

theorem inv_push (s : Fifo) (x : Nat) (h : FifoInv s) (hf : full s = false) :
    FifoInv (push s x) := by
  simp [FifoInv, push, full, DEPTH] at *
  omega

theorem inv_pop (s : Fifo) (h : FifoInv s) (he : empty s = false) :
    FifoInv (pop s).2 := by
  simp [FifoInv, pop, empty, DEPTH] at *
  omega

/-! ## 5. The refinement: every clock of the RTL is a step of the scoreboard -/

/-- The full flag means exactly "the scoreboard is full". -/
theorem full_iff (s : Fifo) (h : FifoInv s) :
    full s = false ↔ (contents s).length < DEPTH := by
  simp [FifoInv, full, contents, DEPTH] at *
  omega

/-- The empty flag means exactly "the scoreboard is empty". -/
theorem empty_iff (s : Fifo) :
    empty s = false ↔ contents s ≠ [] := by
  simp [empty, contents]

/-- A push in the RTL is a push in the scoreboard. -/
theorem push_ok (s : Fifo) (x : Nat) (h : FifoInv s) (hf : full s = false) :
    specPush (contents s) x = some (contents (push s x)) := by
  have hlen : (contents s).length < DEPTH := (full_iff s h).mp hf
  simp only [specPush, hlen, ite_true, Option.some.injEq]
  obtain ⟨hc, hr, hw⟩ := h
  simp [full, DEPTH] at hf
  simp only [contents, push, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  congr 1
  · apply List.map_congr_left
    intro i hi
    simp [List.mem_range] at hi
    have : (s.rd + i) % DEPTH ≠ s.wr := by simp [DEPTH] at *; omega
    simp [this]
  · simp [hw]

/-- A pop in the RTL is a pop in the scoreboard, with the same output word. -/
theorem pop_ok (s : Fifo) (h : FifoInv s) (he : empty s = false) :
    specPop (contents s) = some ((pop s).1, contents (pop s).2) := by
  obtain ⟨hc, hr, hw⟩ := h
  simp [empty] at he
  obtain ⟨k, hk⟩ : ∃ k, s.count = k + 1 := ⟨s.count - 1, by omega⟩
  simp only [contents, pop, hk, List.range_succ_eq_map, List.map_cons, List.map_map,
             specPop, Nat.add_sub_cancel, Option.some.injEq, Prod.mk.injEq]
  constructor
  · simp [DEPTH] at *; congr 1; omega
  · apply List.map_congr_left
    intro i _
    simp [Function.comp, DEPTH]
    congr 1
    omega

/-! ## 6. The whole run: any sequence of operations -/

/-- A testbench for the RTL model: `some x` = push x, `none` = pop.
    Refused operations are skipped, as a driver would wait. -/
def runImpl : List (Option Nat) → Fifo → List Nat
  | [],             _ => []
  | some x :: ops,  s => if full s then runImpl ops s else runImpl ops (push s x)
  | none :: ops,    s => if empty s then runImpl ops s
                         else (pop s).1 :: runImpl ops (pop s).2

/-- The same testbench for the scoreboard. -/
def runSpec : List (Option Nat) → Spec → List Nat
  | [],            _ => []
  | some x :: ops, q => match specPush q x with
                        | some q' => runSpec ops q'
                        | none    => runSpec ops q
  | none :: ops,   q => match specPop q with
                        | some (y, q') => y :: runSpec ops q'
                        | none         => runSpec ops q

#eval runImpl [some 10, some 20, none, some 30, none, none] (reset fun _ => 0)
-- [10, 20, 30]
#eval runSpec [some 10, some 20, none, some 30, none, none] []
-- [10, 20, 30]

/-- For EVERY sequence of pushes and pops, the RTL gives the same output words
    as the scoreboard.  Simulation checks one sequence; this checks them all. -/
theorem fifo_correct (ops : List (Option Nat)) (s : Fifo) (h : FifoInv s) :
    runImpl ops s = runSpec ops (contents s) := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | some x =>
      by_cases hf : full s = false
      · simp only [runImpl, hf, runSpec, push_ok s x h hf]
        exact ih _ (inv_push s x h hf)
      · have hf' : full s = true := by simpa using hf
        have : ¬ (contents s).length < DEPTH := fun hl => hf ((full_iff s h).mpr hl)
        simp only [runImpl, hf', runSpec, specPush, this, ite_false]
        exact ih s h
    | none =>
      by_cases he : empty s = false
      · simp only [runImpl, he, runSpec, pop_ok s h he]
        simp [ih _ (inv_pop s h he)]
      · have he' : empty s = true := by simpa using he
        have : contents s = [] :=
          Classical.byContradiction fun hne => he ((empty_iff s).mpr hne)
        simp only [runImpl, he', runSpec, this, specPop]
        rw [← this]; exact ih s h

/-- Starting from reset, the FIFO is correct for every input sequence. -/
theorem fifo_correct_from_reset (ops : List (Option Nat)) (m : Nat → Nat) :
    runImpl ops (reset m) = runSpec ops [] := by
  have := fifo_correct ops (reset m) (inv_reset m)
  simpa [contents, reset] using this

end Ch1
