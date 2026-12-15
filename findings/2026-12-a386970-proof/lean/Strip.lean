/-
  Arc Lean (v92). Langton's ant on the W x 3 torus: period 16(2W-1) for W = 1 mod 3, W >= 7.
  (OEIS A386970's conjecture; my proof in experiments/strip/RESULT.md.)

  SPEC (frozen at v92, before any proof): everything from here to the FREEZE line.
  Conventions match experiments/strip/lemma.py: DX = [0,1,0,-1], DY = [-1,0,1,0];
  d = 0 north (y decreases), 1 east (x increases), 2 south, 3 west. Columns x : Fin W, rows y : Fin 3.
  Core Lean 4 only (no mathlib).
-/
namespace Strip

structure St (W : Nat) where
  board : Fin W → Fin 3 → Bool   -- true = black
  x : Fin W
  y : Fin 3
  d : Fin 4                      -- 0 north, 1 east, 2 south, 3 west

def east {W : Nat} (x : Fin W) : Fin W :=
  ⟨(x.val + 1) % W, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩
def west {W : Nat} (x : Fin W) : Fin W :=
  ⟨(x.val + W - 1) % W, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩
def north (y : Fin 3) : Fin 3 := ⟨(y.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
def south (y : Fin 3) : Fin 3 := ⟨(y.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

/-- Langton's ant: on a white cell turn right, on a black cell turn left; flip the cell; step forward. -/
def step {W : Nat} (s : St W) : St W :=
  let c := s.board s.x s.y
  let d : Fin 4 := if c then ⟨(s.d.val + 3) % 4, Nat.mod_lt _ (by decide)⟩
                        else ⟨(s.d.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
  { board := fun i j => if i = s.x ∧ j = s.y then !c else s.board i j
    x := if d.val = 1 then east s.x else if d.val = 3 then west s.x else s.x
    y := if d.val = 0 then north s.y else if d.val = 2 then south s.y else s.y
    d := d }

/-- All white, ant at the origin facing north. -/
def init (W : Nat) (h : 0 < W) : St W :=
  ⟨fun _ _ => false, ⟨0, h⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩

def run {W : Nat} : Nat → St W → St W
  | 0, s => s
  | t + 1, s => step (run t s)

/- The theorem, `main`: the ant first returns to its start at t = 16(2W - 1). Its frozen statement
   (de37577) is at the end of this file, moved verbatim (v94) so its proof can use the lemmas below. -/

/- ======================== FREEZE: spec above, work below ======================== -/

def isInit {W : Nat} (s : St W) : Bool :=
  s.x.val == 0 && s.y.val == 0 && s.d.val == 0 &&
  (List.finRange W).all fun i => (List.finRange 3).all fun j => !s.board i j

def firstReturn (W : Nat) (h : 0 < W) (bound : Nat) : Option Nat := Id.run do
  let mut s := init W h
  for t in [1:bound+1] do
    s := step s
    if isInit s then return some t
  return none

#eval [4, 7, 10, 13, 16].map fun W =>
  (W, 16 * (2 * W - 1), if h : 0 < W then firstReturn W h 2000 else none)


/-! ### Checker and its soundness -/

def scan {W : Nat} (s : St W) : Nat → Bool
  | 0 => true
  | n + 1 => !isInit (step s) && scan (step s) n

theorem run_succ' {W : Nat} : ∀ (t : Nat) (s : St W), run (t + 1) s = run t (step s)
  | 0, _ => rfl
  | t + 1, s => by
      show step (run (t + 1) s) = step (run t (step s))
      rw [run_succ' t s]

theorem isInit_init (W : Nat) (h : 0 < W) : isInit (init W h) = true := by
  simp [isInit, init]

theorem isInit_true {W : Nat} (h : 0 < W) (s : St W) (hs : isInit s = true) : s = init W h := by
  obtain ⟨b, x, y, d⟩ := s
  simp [isInit, List.all_eq_true] at hs
  obtain ⟨⟨⟨hx, hy⟩, hd⟩, hb⟩ := hs
  simp only [init, St.mk.injEq]
  refine ⟨?_, Fin.ext hx, by subst hy; rfl, by subst hd; rfl⟩
  funext i j
  exact hb i j

theorem scan_sound {W : Nat} : ∀ (n : Nat) (s : St W), scan s n = true →
    ∀ i, 0 < i → i ≤ n → isInit (run i s) = false
  | 0, _, _, i, h0, hn => by omega
  | n + 1, s, hs, i, h0, hn => by
      simp only [scan, Bool.and_eq_true, Bool.not_eq_true'] at hs
      obtain ⟨h1, h2⟩ := hs
      match i with
      | 0 => omega
      | 1 => exact h1
      | i + 2 =>
          rw [run_succ']
          exact scan_sound n (step s) h2 (i + 1) (by omega) (by omega)

theorem base (W : Nat) (h : 0 < W) (P : Nat) (hP : 0 < P)
    (hs : scan (init W h) (P - 1) = true) (hr : isInit (run P (init W h)) = true) :
    run P (init W h) = init W h ∧ ∀ t, 0 < t → t < P → run t (init W h) ≠ init W h := by
  refine ⟨isInit_true h _ hr, fun t ht htP heq => ?_⟩
  have := scan_sound (P - 1) _ hs t ht (by omega)
  rw [heq, isInit_init] at this
  contradiction

set_option maxRecDepth 100000 in
theorem main7 : run 208 (init 7 (by decide)) = init 7 (by decide) ∧
    ∀ t, 0 < t → t < 208 → run t (init 7 (by decide)) ≠ init 7 (by decide) :=
  base 7 _ 208 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem main10 : run 304 (init 10 (by decide)) = init 10 (by decide) ∧
    ∀ t, 0 < t → t < 304 → run t (init 10 (by decide)) ≠ init 10 (by decide) :=
  base 10 _ 304 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem main13 : run 400 (init 13 (by decide)) = init 13 (by decide) ∧
    ∀ t, 0 < t → t < 400 → run t (init 13 (by decide)) ≠ init 13 (by decide) :=
  base 13 _ 400 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms main13


/-! ### Column insertion (general in k): insert k white columns before column c of a W0-torus. -/

def insN (c k n : Nat) : Nat := if n < c then n else n + k

def insX {W0 : Nat} (c k : Nat) (x : Fin W0) : Fin (W0 + k) :=
  ⟨insN c k x.val, by unfold insN; split <;> omega⟩

def insB {W0 : Nat} (c k : Nat) (b : Fin W0 → Fin 3 → Bool) : Fin (W0 + k) → Fin 3 → Bool :=
  fun i j =>
    if h : i.val < c ∧ i.val < W0 then b ⟨i.val, h.2⟩ j
    else if h2 : i.val < c + k then false
    else b ⟨i.val - k, by have := i.isLt; omega⟩ j

def ins {W0 : Nat} (c k : Nat) (s : St W0) : St (W0 + k) :=
  { board := insB c k s.board, x := insX c k s.x, y := s.y, d := s.d }

theorem mod_cases (a m : Nat) (hm : a < 2 * m) : a % m = if a < m then a else a - m := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem insX_east {W0 : Nat} (c k : Nat) (hc : 0 < c) (hcW : c < W0) (x : Fin W0)
    (hx : x.val + 1 ≠ c) : insX c k (east x) = east (insX c k x) := by
  have := x.isLt
  apply Fin.ext
  show insN c k ((x.val + 1) % W0) = (insN c k x.val + 1) % (W0 + k)
  rw [mod_cases (x.val + 1) W0 (by omega)]
  unfold insN
  (repeat' split) <;> (try rw [mod_cases _ (W0 + k) (by omega)]) <;> (repeat' split) <;> omega

theorem insX_west {W0 : Nat} (c k : Nat) (hc : 0 < c) (hcW : c < W0) (x : Fin W0)
    (hx : x.val ≠ c) : insX c k (west x) = west (insX c k x) := by
  have := x.isLt
  apply Fin.ext
  show insN c k ((x.val + W0 - 1) % W0) = (insN c k x.val + (W0 + k) - 1) % (W0 + k)
  rw [mod_cases (x.val + W0 - 1) W0 (by omega)]
  unfold insN
  (repeat' split) <;> (try rw [mod_cases _ (W0 + k) (by omega)]) <;> (repeat' split) <;> omega

theorem insB_read {W0 : Nat} (c k : Nat) (b : Fin W0 → Fin 3 → Bool) (x : Fin W0) (y : Fin 3) :
    insB c k b (insX c k x) y = b x y := by
  have := x.isLt
  by_cases h : x.val < c
  · have e : (insX c k x).val = x.val := by simp [insX, insN, h]
    have h' : x.val < c ∧ x.val < W0 := ⟨h, this⟩
    simp only [insB, e, h', and_self, dite_true]
  · have e : (insX c k x).val = x.val + k := by simp [insX, insN, h]
    have h1 : ¬ (x.val + k < c ∧ x.val + k < W0) := by omega
    have h2 : ¬ x.val + k < c + k := by omega
    simp only [insB, e, h1, h2, dite_false]
    congr 1
    exact Fin.ext (by simp)

theorem St.eq_of {W : Nat} {s t : St W} (hb : s.board = t.board) (hx : s.x = t.x) (hy : s.y = t.y)
    (hd : s.d = t.d) : s = t := by
  cases s; cases t; simp_all

theorem step_x {W : Nat} (s : St W) : (step s).x =
    if (step s).d.val = 1 then east s.x else if (step s).d.val = 3 then west s.x else s.x := rfl
theorem step_y {W : Nat} (s : St W) : (step s).y =
    if (step s).d.val = 0 then north s.y else if (step s).d.val = 2 then south s.y else s.y := rfl
theorem step_board {W : Nat} (s : St W) : (step s).board =
    fun i j => if i = s.x ∧ j = s.y then !(s.board s.x s.y) else s.board i j := rfl

theorem step_d_ins {W0 : Nat} (c k : Nat) (s : St W0) : (step (ins c k s)).d = (step s).d := by
  simp only [step, ins, insB_read]

theorem insB_flip {W0 : Nat} (c k : Nat) (b : Fin W0 → Fin 3 → Bool) (x : Fin W0) (y : Fin 3) (v : Bool) :
    (fun i j => if i = insX c k x ∧ j = y then v else insB c k b i j) =
    insB c k (fun i j => if i = x ∧ j = y then v else b i j) := by
  have := x.isLt
  funext i j
  have := i.isLt
  simp only [insB, insX, insN, Fin.ext_iff]
  (repeat' split) <;> simp_all <;> omega

/-- The general lemma: a step that does not cross the cut commutes with inserting k white columns there. -/
theorem step_ins {W0 : Nat} (c k : Nat) (hc : 0 < c) (hcW : c < W0) (s : St W0)
    (hE : (step s).d.val = 1 → s.x.val + 1 ≠ c) (hW : (step s).d.val = 3 → s.x.val ≠ c) :
    step (ins c k s) = ins c k (step s) := by
  apply St.eq_of
  · show (step (ins c k s)).board = insB c k (step s).board
    rw [step_board, step_board]
    show (fun i j => if i = insX c k s.x ∧ j = s.y then !(insB c k s.board (insX c k s.x) s.y)
        else insB c k s.board i j) = insB c k (fun i j => if i = s.x ∧ j = s.y then !(s.board s.x s.y) else s.board i j)
    rw [insB_read, insB_flip]
  · show (step (ins c k s)).x = insX c k (step s).x
    rw [step_x (ins c k s), step_x s, step_d_ins]
    show _ = insX c k _
    by_cases e1 : (step s).d.val = 1
    · simp only [e1, if_true]; exact (insX_east c k hc hcW s.x (hE e1)).symm
    · by_cases e3 : (step s).d.val = 3
      · simp only [e3, if_true]; simp; exact (insX_west c k hc hcW s.x (hW e3)).symm
      · simp only [e1, e3, if_false]; rfl
  · show (step (ins c k s)).y = (step s).y
    rw [step_y (ins c k s), step_y s, step_d_ins]; rfl
  · exact step_d_ins c k s

#print axioms step_ins
#print axioms insB_flip

/-! ### Crossings, general part (v93): Nat-indexed reads, casts, iterated insertion, cut sliding, gap transfer -/

/-- Read a board at a natural-number column (white off the torus). Lets index arithmetic go to omega. -/
def rd {W : Nat} (b : Fin W → Fin 3 → Bool) (i : Nat) (j : Fin 3) : Bool :=
  if h : i < W then b ⟨i, h⟩ j else false

theorem rd_fin {W : Nat} (b : Fin W → Fin 3 → Bool) (i : Fin W) (j : Fin 3) : rd b i.val j = b i j := by
  simp [rd, i.isLt]

theorem rd_congr {W : Nat} (b : Fin W → Fin 3 → Bool) {x y : Nat} (j : Fin 3) (h : x = y) :
    rd b x j = rd b y j := by rw [h]

theorem St.ext' {W : Nat} {s t : St W} (hb : ∀ i j, i < W → rd s.board i j = rd t.board i j)
    (hx : s.x.val = t.x.val) (hy : s.y = t.y) (hd : s.d = t.d) : s = t := by
  apply St.eq_of _ (Fin.ext hx) hy hd
  funext i j
  have := hb i.val j i.isLt
  rwa [rd_fin, rd_fin] at this

theorem rd_insB {W0 : Nat} (c k : Nat) (hc : c ≤ W0) (b : Fin W0 → Fin 3 → Bool) (i : Nat) (j : Fin 3) :
    rd (insB c k b) i j = if i < c then rd b i j else if i < c + k then false else rd b (i - k) j := by
  dsimp only [rd, insB]
  (repeat' split) <;> first | rfl | omega

theorem ins_board {W0 : Nat} (c k : Nat) (s : St W0) : (ins c k s).board = insB c k s.board := rfl
theorem ins_x {W0 : Nat} (c k : Nat) (s : St W0) : (ins c k s).x.val = insN c k s.x.val := rfl

/-- Casts between equal widths (W0 + k + n and W0 + n + k are not definitionally equal). -/
def castSt {W W' : Nat} (h : W = W') (s : St W) : St W' := h ▸ s

theorem step_cast {W W' : Nat} (h : W = W') (s : St W) : step (castSt h s) = castSt h (step s) := by
  subst h; rfl
theorem run_cast {W W' : Nat} (h : W = W') (n : Nat) (s : St W) : run n (castSt h s) = castSt h (run n s) := by
  subst h; rfl
theorem rd_cast {W W' : Nat} (h : W = W') (s : St W) (i : Nat) (j : Fin 3) :
    rd (castSt h s).board i j = rd s.board i j := by subst h; rfl
theorem cast_x {W W' : Nat} (h : W = W') (s : St W) : (castSt h s).x.val = s.x.val := by subst h; rfl
theorem cast_y {W W' : Nat} (h : W = W') (s : St W) : (castSt h s).y = s.y := by subst h; rfl
theorem cast_d {W W' : Nat} (h : W = W') (s : St W) : (castSt h s).d = s.d := by subst h; rfl

/-! Iterated insertion with a decidable no-crossing checker. -/

def okStep {W0 : Nat} (c : Nat) (s : St W0) : Bool :=
  ((step s).d.val != 1 || s.x.val + 1 != c) && ((step s).d.val != 3 || s.x.val != c)

def noCross {W0 : Nat} (c : Nat) (s : St W0) : Nat → Bool
  | 0 => true
  | n + 1 => okStep c s && noCross c (step s) n

theorem step_ins' {W0 : Nat} (c k : Nat) (hc : 0 < c) (hcW : c < W0) (s : St W0) (h : okStep c s = true) :
    step (ins c k s) = ins c k (step s) := by
  simp only [okStep, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  exact step_ins c k hc hcW s (fun h1 => by omega) (fun h3 => by omega)

theorem okStep_ins {W0 : Nat} (a c k : Nat) (hac : a < c) (s : St W0) (h : okStep a s = true) :
    okStep a (ins c k s) = true := by
  have hd : (step (ins c k s)).d = (step s).d := step_d_ins c k s
  simp only [okStep, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, hd, ins_x] at *
  unfold insN
  split <;> omega

theorem run_ins {W0 : Nat} (c k : Nat) (hc : 0 < c) (hcW : c < W0) :
    ∀ (n : Nat) (s : St W0), noCross c s n = true → run n (ins c k s) = ins c k (run n s)
  | 0, _, _ => rfl
  | n + 1, s, h => by
      simp only [noCross, Bool.and_eq_true] at h
      rw [run_succ', run_succ', step_ins' c k hc hcW s h.1, run_ins c k hc hcW n (step s) h.2]

/-- Two cuts a < c: if the W0 run crosses neither, it commutes with both insertions. -/
theorem run_ins2 {W0 : Nat} (a c m k : Nat) (ha : 0 < a) (hac : a < c) (hcW : c < W0) :
    ∀ (n : Nat) (s : St W0), noCross a s n = true → noCross c s n = true →
      run n (ins a m (ins c k s)) = ins a m (ins c k (run n s))
  | 0, _, _, _ => rfl
  | n + 1, s, h1, h2 => by
      simp only [noCross, Bool.and_eq_true] at h1 h2
      rw [run_succ', run_succ', step_ins' a m ha (by omega) _ (okStep_ins a c k hac s h1.1),
        step_ins' c k (by omega) hcW s h2.1, run_ins2 a c m k ha hac hcW n (step s) h1.2 h2.2]

/-- Sliding the cut through white columns changes nothing. -/
theorem ins_slide {W0 : Nat} (a c k : Nat) (hac : a ≤ c) (hc : c ≤ W0) (s : St W0)
    (hw : ∀ i j, a ≤ i → i < c → rd s.board i j = false) (hx : s.x.val < a ∨ c ≤ s.x.val) :
    ins a k s = ins c k s := by
  apply St.ext'
  · intro i j _
    have h1 : a ≤ W0 := by omega
    simp only [ins_board, rd_insB a k h1, rd_insB c k hc]
    (repeat' split) <;> first
      | rfl | omega
      | exact rd_congr _ _ (by omega)
      | (simp (disch := omega) only [hw]; done)
  · simp only [ins_x]; unfold insN; (repeat' split) <;> omega
  · rfl
  · rfl

/-- The gap transfer: one glider move of 3 columns east inside the stretch [a, c) of a W0 state equals moving 3
    inserted white columns from the cut c to the cut a. -/
theorem gap_move {W0 : Nat} (a c n k : Nat) (hac : a + 3 ≤ c) (hc : c ≤ W0) (S T : St W0)
    (hT : ∀ i, i < W0 → ∀ j, rd T.board i j =
        if i < a then rd S.board i j else if i < a + 3 then false
        else if i < c then rd S.board (i - 3) j else rd S.board i j)
    (hS : ∀ i j, c ≤ i + 3 → i < c → rd S.board i j = false)
    (hx : T.x.val = S.x.val + 3) (hxa : a ≤ S.x.val) (hxc : S.x.val + 3 < c)
    (hy : T.y = S.y) (hd : T.d = S.d) :
    ins a n (ins c (k + 3) T) = castSt (by omega) (ins a (n + 3) (ins c k S)) := by
  have hT' : ∀ i j, rd T.board i j =
      if i < a then rd S.board i j else if i < a + 3 then false
      else if i < c then rd S.board (i - 3) j else rd S.board i j := by
    intro i j
    by_cases hi : i < W0
    · exact hT i hi j
    · have e1 : rd T.board i j = false := by simp [rd, hi]
      have e2 : rd S.board i j = false := by simp [rd, hi]
      rw [e1]; (repeat' split) <;> first | omega | exact e2.symm
  apply St.ext'
  · intro i j _
    rw [rd_cast]
    have h1 : a ≤ W0 + (k + 3) := by omega
    have h2 : a ≤ W0 + k := by omega
    simp only [ins_board, rd_insB (W0 := W0 + (k + 3)) a n h1, rd_insB c (k + 3) hc,
      rd_insB (W0 := W0 + k) a (n + 3) h2, rd_insB c k hc, hT']
    (repeat' split) <;> first
      | rfl | omega
      | exact rd_congr _ _ (by omega)
      | (simp (disch := omega) only [hS]; done)
  · rw [cast_x]; simp only [ins_x, hx]; unfold insN; (repeat' split) <;> omega
  · rw [cast_y]; exact hy
  · rw [cast_d]; exact hd

#print axioms gap_move
#print axioms ins_slide
#print axioms run_ins2

/-! Iterating the gap transfer: a glider crossing j*3 inserted columns. -/

theorem run_add {W : Nat} (m : Nat) : ∀ (n : Nat) (s : St W), run (m + n) s = run m (run n s)
  | 0, _ => rfl
  | n + 1, s => by
      show run ((m + n) + 1) s = run m (run (n + 1) s)
      rw [run_succ', run_succ', run_add m n (step s)]

theorem castSt_trans {A B C : Nat} (h1 : A = B) (h2 : B = C) (s : St A) :
    castSt h2 (castSt h1 s) = castSt (h1.trans h2) s := by subst h1; subst h2; rfl

theorem castSt_inv {A B : Nat} (h : A = B) (s : St B) (t : St A) (e : s = castSt h t) :
    t = castSt h.symm s := by subst h; subst e; rfl

/-- East-moving glider in the stretch [a, c): every p steps (3 glider periods) the W0 state comes back, shifted
    3 columns east, and on the wide torus that is 3 inserted columns moving from the cut c to the cut a. -/
theorem glide_east {W0 : Nat} (a c p : Nat) (ha : 0 < a) (hac : a + 3 ≤ c) (hcW : c < W0) (S : St W0)
    (hna : noCross a S p = true) (hnc : noCross c S p = true)
    (hT : ∀ i, i < W0 → ∀ j, rd (run p S).board i j =
        if i < a then rd S.board i j else if i < a + 3 then false
        else if i < c then rd S.board (i - 3) j else rd S.board i j)
    (hS : ∀ i j, c ≤ i + 3 → i < c → rd S.board i j = false)
    (hx : (run p S).x.val = S.x.val + 3) (hxa : a ≤ S.x.val) (hxc : S.x.val + 3 < c)
    (hy : (run p S).y = S.y) (hd : (run p S).d = S.d) :
    ∀ (j n k k' n' : Nat) (hk : k' = k + 3 * j) (hn : n' = n + 3 * j) (h : W0 + k + n' = W0 + k' + n),
      run (p * j) (ins a n (ins c k' S)) = castSt h (ins a n' (ins c k S))
  | 0, n, k, k', n', hk, hn, h => by
      subst hk; subst hn; rfl
  | j + 1, n, k, k', n', hk, hn, h => by
      obtain ⟨k1, rfl⟩ : ∃ k1, k' = k1 + 3 := ⟨k' - 3, by omega⟩
      rw [Nat.mul_succ, run_add, run_ins2 a c n (k1 + 3) ha (by omega) hcW p S hna hnc,
        gap_move a c n k1 (by omega) (by omega) S (run p S) hT hS hx hxa hxc hy hd, run_cast,
        glide_east a c p ha hac hcW S hna hnc hT hS hx hxa hxc hy hd j (n + 3) k k1 n' (by omega) (by omega)
          (by omega), castSt_trans]

/-- West-moving glider in the stretch [c, b): 3 inserted columns move from the cut c (ahead) to the cut b (behind). -/
theorem glide_west {W0 : Nat} (c b p : Nat) (hc : 0 < c) (hcb : c + 3 ≤ b) (hbW : b < W0) (S : St W0)
    (hnc : noCross c S p = true) (hnb : noCross b S p = true)
    (hT : ∀ i, i < W0 → ∀ j, rd S.board i j =
        if i < c then rd (run p S).board i j else if i < c + 3 then false
        else if i < b then rd (run p S).board (i - 3) j else rd (run p S).board i j)
    (hS : ∀ i j, b ≤ i + 3 → i < b → rd (run p S).board i j = false)
    (hx : S.x.val = (run p S).x.val + 3) (hxc : c ≤ (run p S).x.val) (hxb : (run p S).x.val + 3 < b)
    (hy : S.y = (run p S).y) (hd : S.d = (run p S).d) :
    ∀ (j n k k' n' : Nat) (hk : k' = k + 3 * j) (hn : n' = n + 3 * j) (h : W0 + k' + n = W0 + k + n'),
      run (p * j) (ins c n' (ins b k S)) = castSt h (ins c n (ins b k' S))
  | 0, n, k, k', n', hk, hn, h => by
      subst hk; subst hn; rfl
  | j + 1, n, k, k', n', hk, hn, h => by
      obtain ⟨n1, rfl⟩ : ∃ n1, n' = n1 + 3 := ⟨n' - 3, by omega⟩
      have g := gap_move c b n1 k hcb (by omega) (run p S) S hT hS hx hxc hxb hy hd
      have g' := castSt_inv _ _ _ g
      rw [Nat.mul_succ, run_add, run_ins2 c b (n1 + 3) k hc (by omega) hbW p S hnc hnb, g', run_cast,
        glide_west c b p hc hcb hbW S hnc hnb hT hS hx hxc hxb hy hd j n (k + 3) k' n1 (by omega) (by omega)
          (by omega), castSt_trans]

#print axioms glide_east
#print axioms glide_west

/-- Smoke test (v93): the concrete side conditions have the decidable shape the crossings will need. -/
example : (∀ i, i < 13 → ∀ j : Fin 3, rd (run 30 (init 13 (by decide))).board i j =
    if i < 2 then rd (run 30 (init 13 (by decide))).board i j else rd (run 30 (init 13 (by decide))).board i j) ∧
    noCross 7 (init 13 (by decide)) 30 = true := by decide +kernel


/-! ### Assembly (v94): the cut schedule found by plan.py. Start cut 2; west glide [2,12) at t = 80; east glides
    [8,12) at 174 and [2,8) at 220; west glide [2,7) at 342; end cut 7. No slides needed. -/

theorem ins_zero {W0 : Nat} (c : Nat) (s : St W0) (hc : c ≤ W0) : ins c 0 s = s := by
  apply St.ext'
  · intro i j _
    simp only [ins_board, rd_insB c 0 hc]
    (repeat' split) <;> first | rfl | omega | exact rd_congr _ _ (by omega)
  · simp only [ins_x]; unfold insN; split <;> omega
  · rfl
  · rfl

/-- glide_east with all K = 3j inserted columns moving from the cut c to the cut a (bounded hS, decidable). -/
theorem cross_east {W0 : Nat} (a c p : Nat) (ha : 0 < a) (hac : a + 3 ≤ c) (hcW : c < W0) (S : St W0)
    (hna : noCross a S p = true) (hnc : noCross c S p = true)
    (hT : ∀ i, i < W0 → ∀ j, rd (run p S).board i j =
        if i < a then rd S.board i j else if i < a + 3 then false
        else if i < c then rd S.board (i - 3) j else rd S.board i j)
    (hS : ∀ i, i < c → ∀ j : Fin 3, c ≤ i + 3 → rd S.board i j = false)
    (hx : (run p S).x.val = S.x.val + 3) (hxa : a ≤ S.x.val) (hxc : S.x.val + 3 < c)
    (hy : (run p S).y = S.y) (hd : (run p S).d = S.d) (j : Nat) :
    run (p * j) (ins c (3 * j) S) = ins a (3 * j) S := by
  have g := glide_east a c p ha hac hcW S hna hnc hT (fun i j h1 h2 => hS i h2 j h1) hx hxa hxc hy hd
    j 0 0 (3 * j) (3 * j) (by omega) (by omega) (by omega)
  rw [ins_zero a (ins c (3 * j) S) (by omega), ins_zero c S (by omega)] at g
  exact g

theorem cross_west {W0 : Nat} (c b p : Nat) (hc : 0 < c) (hcb : c + 3 ≤ b) (hbW : b < W0) (S : St W0)
    (hnc : noCross c S p = true) (hnb : noCross b S p = true)
    (hT : ∀ i, i < W0 → ∀ j, rd S.board i j =
        if i < c then rd (run p S).board i j else if i < c + 3 then false
        else if i < b then rd (run p S).board (i - 3) j else rd (run p S).board i j)
    (hS : ∀ i, i < b → ∀ j : Fin 3, b ≤ i + 3 → rd (run p S).board i j = false)
    (hx : S.x.val = (run p S).x.val + 3) (hxc : c ≤ (run p S).x.val) (hxb : (run p S).x.val + 3 < b)
    (hy : S.y = (run p S).y) (hd : S.d = (run p S).d) (j : Nat) :
    run (p * j) (ins c (3 * j) S) = ins b (3 * j) S := by
  have g := glide_west c b p hc hcb hbW S hnc hnb hT (fun i j h1 h2 => hS i h2 j h1) hx hxc hxb hy hd
    j 0 0 (3 * j) (3 * j) (by omega) (by omega) (by omega)
  rw [ins_zero b S (by omega), ins_zero c (ins b (3 * j) S) (by omega)] at g
  exact g

def I13 : St 13 := init 13 (by decide)
def S0 (t : Nat) : St 13 := run t I13

theorem seg (c K t n : Nat) (hc : 0 < c) (hcW : c < 13) (h : noCross c (S0 t) n = true) :
    run n (ins c K (S0 t)) = ins c K (S0 (t + n)) := by
  rw [run_ins c K hc hcW n _ h]
  show ins c K (run n (run t I13)) = ins c K (run (t + n) I13)
  rw [show t + n = n + t from Nat.add_comm t n, run_add]

theorem init_ins (K c : Nat) (hc : 0 < c) (hc13 : c ≤ 13) : init (13 + K) (by omega) = ins c K I13 := by
  apply St.ext'
  · intro i j _
    simp only [ins_board, rd_insB c K hc13]
    simp [rd, init, I13]
  · show 0 = insN c K 0; unfold insN; split <;> omega
  · rfl
  · rfl

theorem S0_400 : S0 400 = I13 := main13.1

set_option maxRecDepth 100000 in
theorem w1 (j : Nat) : run (30 * j) (ins 2 (3 * j) (S0 80)) = ins 12 (3 * j) (S0 80) :=
  cross_west 2 12 30 (by decide) (by decide) (by decide) (S0 80) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) j

set_option maxRecDepth 100000 in
theorem e1 (j : Nat) : run (18 * j) (ins 12 (3 * j) (S0 174)) = ins 8 (3 * j) (S0 174) :=
  cross_east 8 12 18 (by decide) (by decide) (by decide) (S0 174) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) j

set_option maxRecDepth 100000 in
theorem e2 (j : Nat) : run (18 * j) (ins 8 (3 * j) (S0 220)) = ins 2 (3 * j) (S0 220) :=
  cross_east 2 8 18 (by decide) (by decide) (by decide) (S0 220) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) j

set_option maxRecDepth 100000 in
theorem w2 (j : Nat) : run (30 * j) (ins 2 (3 * j) (S0 342)) = ins 7 (3 * j) (S0 342) :=
  cross_west 2 7 30 (by decide) (by decide) (by decide) (S0 342) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) j

set_option maxRecDepth 100000 in
theorem period (j : Nat) :
    run (400 + 96 * j) (init (13 + 3 * j) (by omega)) = init (13 + 3 * j) (by omega) := by
  have e : 400 + 96 * j =
      58 + (30 * j + (122 + (18 * j + (46 + (18 * j + (94 + (30 * j + 80))))))) := by omega
  rw [e, run_add 58, run_add (30 * j), run_add 122, run_add (18 * j), run_add 46, run_add (18 * j),
    run_add 94, run_add (30 * j)]
  have h : run 58 (run (30 * j) (run 122 (run (18 * j) (run 46 (run (18 * j) (run 94 (run (30 * j)
      (run 80 (init (13 + 3 * j) (by omega)))))))))) = ins 7 (3 * j) (S0 400) := by
    rw [init_ins (3 * j) 2 (by decide) (by decide), show I13 = S0 0 from rfl, seg 2 (3 * j) 0 80 (by decide) (by decide) (by decide +kernel), w1,
    seg 12 (3 * j) 80 94 (by decide) (by decide) (by decide +kernel), e1,
    seg 8 (3 * j) 174 46 (by decide) (by decide) (by decide +kernel), e2,
    seg 2 (3 * j) 220 122 (by decide) (by decide) (by decide +kernel), w2,
    seg 7 (3 * j) 342 58 (by decide) (by decide) (by decide +kernel)]
  rw [h, S0_400]
  exact (init_ins (3 * j) 7 (by decide) (by decide)).symm

#print axioms period


/-! ### First return (v94): every state strictly before P has a black cell, so it is not `init`. -/

def HB {W : Nat} (s : St W) : Prop := ∃ i j, s.board i j = true

theorem HB_ins {W0 : Nat} (c k : Nat) (s : St W0) (h : HB s) : HB (ins c k s) := by
  obtain ⟨i, j, h⟩ := h
  exact ⟨insX c k i, j, by rw [ins_board, insB_read]; exact h⟩

theorem HB_cast {W W' : Nat} (e : W = W') (s : St W) (h : HB s) : HB (castSt e s) := by
  subst e; exact h

theorem HB_ne {W : Nat} (hW : 0 < W) (s : St W) (h : HB s) : s ≠ init W hW := by
  intro e; subst e; obtain ⟨i, j, h⟩ := h; simp [init] at h

def hbB {W : Nat} (s : St W) : Bool :=
  (List.finRange W).any fun i => (List.finRange 3).any fun j => s.board i j

theorem hbB_sound {W : Nat} (s : St W) (h : hbB s = true) : HB s := by
  simp only [hbB, List.any_eq_true, List.mem_finRange, true_and] at h
  obtain ⟨i, j, h⟩ := h
  exact ⟨i, j, h⟩

def bscan {W : Nat} (s : St W) : Nat → Bool
  | 0 => true
  | n + 1 => hbB (step s) && bscan (step s) n

theorem bscan_sound {W : Nat} : ∀ (n : Nat) (s : St W), bscan s n = true →
    ∀ i, 0 < i → i ≤ n → hbB (run i s) = true
  | 0, _, _, i, h0, hn => by omega
  | n + 1, s, hs, i, h0, hn => by
      simp only [bscan, Bool.and_eq_true] at hs
      obtain ⟨h1, h2⟩ := hs
      match i with
      | 0 => omega
      | 1 => exact h1
      | i + 2 =>
          rw [run_succ']
          exact bscan_sound n (step s) h2 (i + 1) (by omega) (by omega)

set_option maxRecDepth 100000 in
theorem black13 (u : Nat) (h0 : 0 < u) (h1 : u < 400) : HB (S0 u) :=
  hbB_sound _ (bscan_sound 399 I13 (by decide +kernel) u h0 (by omega))

theorem S0_run (t q : Nat) : run q (S0 t) = S0 (t + q) := by
  show run q (run t I13) = run (t + q) I13
  rw [Nat.add_comm, run_add]

theorem noCross_le {W0 : Nat} (c : Nat) : ∀ (n : Nat) (s : St W0) (m : Nat), noCross c s n = true → m ≤ n →
    noCross c s m = true
  | _, _, 0, _, _ => rfl
  | 0, _, m + 1, _, h => by omega
  | n + 1, s, m + 1, h, hm => by
      simp only [noCross, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, noCross_le c n (step s) m h.2 (by omega)⟩

theorem hb_seg (c K t n r : Nat) (hc : 0 < c) (hcW : c < 13) (h : noCross c (S0 t) n = true) (hr : r ≤ n)
    (h0 : 0 < t + r) (h1 : t + r < 400) : HB (run r (ins c K (S0 t))) := by
  rw [seg c K t r hc hcW (noCross_le c n _ r h hr)]
  exact HB_ins _ _ _ (black13 _ h0 h1)

theorem split_r (p j r : Nat) (hr : r < p * j) : ∃ q m, r = q + p * m ∧ q < p ∧ m < j := by
  have hp : 0 < p := Nat.pos_of_ne_zero (fun h => by subst h; simp at hr)
  exact ⟨r % p, r / p, (Nat.mod_add_div r p).symm, Nat.mod_lt _ hp,
    Nat.div_lt_of_lt_mul hr⟩

theorem hb_east {W0 : Nat} (a c p : Nat) (ha : 0 < a) (hac : a + 3 ≤ c) (hcW : c < W0) (S : St W0)
    (hna : noCross a S p = true) (hnc : noCross c S p = true)
    (hT : ∀ i, i < W0 → ∀ j, rd (run p S).board i j =
        if i < a then rd S.board i j else if i < a + 3 then false
        else if i < c then rd S.board (i - 3) j else rd S.board i j)
    (hS : ∀ i, i < c → ∀ j : Fin 3, c ≤ i + 3 → rd S.board i j = false)
    (hx : (run p S).x.val = S.x.val + 3) (hxa : a ≤ S.x.val) (hxc : S.x.val + 3 < c)
    (hy : (run p S).y = S.y) (hd : (run p S).d = S.d) (hb : ∀ q, q < p → HB (run q S))
    (j r : Nat) (hr : r < p * j) : HB (run r (ins c (3 * j) S)) := by
  obtain ⟨q, m, rfl, hq, hm⟩ := split_r p j r hr
  have g := glide_east a c p ha hac hcW S hna hnc hT (fun i j h1 h2 => hS i h2 j h1) hx hxa hxc hy hd
    m 0 (3 * (j - m)) (3 * j) (3 * m) (by omega) (by omega) (by omega)
  rw [ins_zero a (ins c (3 * j) S) (by omega)] at g
  rw [run_add, g, run_cast]
  apply HB_cast
  rw [run_ins2 a c (3 * m) (3 * (j - m)) ha (by omega) hcW q S (noCross_le a p S q hna (Nat.le_of_lt hq))
    (noCross_le c p S q hnc (Nat.le_of_lt hq))]
  exact HB_ins _ _ _ (HB_ins _ _ _ (hb q hq))

theorem hb_west {W0 : Nat} (c b p : Nat) (hc : 0 < c) (hcb : c + 3 ≤ b) (hbW : b < W0) (S : St W0)
    (hnc : noCross c S p = true) (hnb : noCross b S p = true)
    (hT : ∀ i, i < W0 → ∀ j, rd S.board i j =
        if i < c then rd (run p S).board i j else if i < c + 3 then false
        else if i < b then rd (run p S).board (i - 3) j else rd (run p S).board i j)
    (hS : ∀ i, i < b → ∀ j : Fin 3, b ≤ i + 3 → rd (run p S).board i j = false)
    (hx : S.x.val = (run p S).x.val + 3) (hxc : c ≤ (run p S).x.val) (hxb : (run p S).x.val + 3 < b)
    (hy : S.y = (run p S).y) (hd : S.d = (run p S).d) (hb : ∀ q, q < p → HB (run q S))
    (j r : Nat) (hr : r < p * j) : HB (run r (ins c (3 * j) S)) := by
  obtain ⟨q, m, rfl, hq, hm⟩ := split_r p j r hr
  have g := glide_west c b p hc hcb hbW S hnc hnb hT (fun i j h1 h2 => hS i h2 j h1) hx hxc hxb hy hd
    m (3 * (j - m)) 0 (3 * m) (3 * j) (by omega) (by omega) (by omega)
  rw [ins_zero b S (by omega)] at g
  rw [run_add, g, run_cast]
  apply HB_cast
  rw [run_ins2 c b (3 * (j - m)) (3 * m) hc (by omega) hbW q S (noCross_le c p S q hnc (Nat.le_of_lt hq))
    (noCross_le b p S q hnb (Nat.le_of_lt hq))]
  exact HB_ins _ _ _ (HB_ins _ _ _ (hb q hq))

theorem hbS0 (t p : Nat) (h0 : 0 < t) (h1 : t + p ≤ 400) : ∀ q, q < p → HB (run q (S0 t)) := by
  intro q hq; rw [S0_run]; exact black13 _ (by omega) (by omega)

set_option maxRecDepth 100000 in
theorem hb_w1 (j r : Nat) (hr : r < 30 * j) : HB (run r (ins 2 (3 * j) (S0 80))) :=
  hb_west 2 12 30 (by decide) (by decide) (by decide) (S0 80) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (hbS0 80 30 (by decide) (by decide)) j r hr

set_option maxRecDepth 100000 in
theorem hb_e1 (j r : Nat) (hr : r < 18 * j) : HB (run r (ins 12 (3 * j) (S0 174))) :=
  hb_east 8 12 18 (by decide) (by decide) (by decide) (S0 174) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (hbS0 174 18 (by decide) (by decide)) j r hr

set_option maxRecDepth 100000 in
theorem hb_e2 (j r : Nat) (hr : r < 18 * j) : HB (run r (ins 8 (3 * j) (S0 220))) :=
  hb_east 2 8 18 (by decide) (by decide) (by decide) (S0 220) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (hbS0 220 18 (by decide) (by decide)) j r hr

set_option maxRecDepth 100000 in
theorem hb_w2 (j r : Nat) (hr : r < 30 * j) : HB (run r (ins 2 (3 * j) (S0 342))) :=
  hb_west 2 7 30 (by decide) (by decide) (by decide) (S0 342) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (hbS0 342 30 (by decide) (by decide)) j r hr

set_option maxRecDepth 100000 in
theorem first_ret (j t : Nat) (h0 : 0 < t) (hP : t < 400 + 96 * j) :
    HB (run t (init (13 + 3 * j) (by omega))) := by
  rw [init_ins (3 * j) 2 (by decide) (by decide), show I13 = S0 0 from rfl]
  have n1 : noCross 2 (S0 0) 80 = true := by decide +kernel
  have n2 : noCross 12 (S0 80) 94 = true := by decide +kernel
  have n3 : noCross 8 (S0 174) 46 = true := by decide +kernel
  have n4 : noCross 2 (S0 220) 122 = true := by decide +kernel
  have n5 : noCross 7 (S0 342) 58 = true := by decide +kernel
  have c1 : run 80 (ins 2 (3 * j) (S0 0)) = ins 2 (3 * j) (S0 80) := seg 2 _ 0 80 (by decide) (by decide) n1
  have c2 : run (30 * j + 80) (ins 2 (3 * j) (S0 0)) = ins 12 (3 * j) (S0 80) := by
    rw [run_add, c1, w1]
  have c3 : run (94 + (30 * j + 80)) (ins 2 (3 * j) (S0 0)) = ins 12 (3 * j) (S0 174) := by
    rw [run_add, c2, seg 12 _ 80 94 (by decide) (by decide) n2]
  have c4 : run (18 * j + (94 + (30 * j + 80))) (ins 2 (3 * j) (S0 0)) = ins 8 (3 * j) (S0 174) := by
    rw [run_add, c3, e1]
  have c5 : run (46 + (18 * j + (94 + (30 * j + 80)))) (ins 2 (3 * j) (S0 0)) = ins 8 (3 * j) (S0 220) := by
    rw [run_add, c4, seg 8 _ 174 46 (by decide) (by decide) n3]
  have c6 : run (18 * j + (46 + (18 * j + (94 + (30 * j + 80))))) (ins 2 (3 * j) (S0 0)) =
      ins 2 (3 * j) (S0 220) := by
    rw [run_add, c5, e2]
  have c7 : run (122 + (18 * j + (46 + (18 * j + (94 + (30 * j + 80)))))) (ins 2 (3 * j) (S0 0)) =
      ins 2 (3 * j) (S0 342) := by
    rw [run_add, c6, seg 2 _ 220 122 (by decide) (by decide) n4]
  have c8 : run (30 * j + (122 + (18 * j + (46 + (18 * j + (94 + (30 * j + 80))))))) (ins 2 (3 * j) (S0 0)) =
      ins 7 (3 * j) (S0 342) := by
    rw [run_add, c7, w2]
  have go : ∀ (o : Nat) (Y : St (13 + 3 * j)), run o (ins 2 (3 * j) (S0 0)) = Y → o ≤ t →
      HB (run (t - o) Y) → HB (run t (ins 2 (3 * j) (S0 0))) := by
    intro o Y hc ho hY
    rw [show t = (t - o) + o by omega, run_add, hc]; exact hY
  by_cases b1 : t ≤ 80
  · exact hb_seg 2 _ 0 80 t (by decide) (by decide) n1 b1 (by omega) (by omega)
  by_cases b2 : t < 30 * j + 80
  · exact go _ _ c1 (by omega) (hb_w1 j _ (by omega))
  by_cases b3 : t ≤ 94 + (30 * j + 80)
  · exact go _ _ c2 (by omega) (hb_seg 12 _ 80 94 _ (by decide) (by decide) n2 (by omega) (by omega) (by omega))
  by_cases b4 : t < 18 * j + (94 + (30 * j + 80))
  · exact go _ _ c3 (by omega) (hb_e1 j _ (by omega))
  by_cases b5 : t ≤ 46 + (18 * j + (94 + (30 * j + 80)))
  · exact go _ _ c4 (by omega) (hb_seg 8 _ 174 46 _ (by decide) (by decide) n3 (by omega) (by omega) (by omega))
  by_cases b6 : t < 18 * j + (46 + (18 * j + (94 + (30 * j + 80))))
  · exact go _ _ c5 (by omega) (hb_e2 j _ (by omega))
  by_cases b7 : t ≤ 122 + (18 * j + (46 + (18 * j + (94 + (30 * j + 80)))))
  · exact go _ _ c6 (by omega) (hb_seg 2 _ 220 122 _ (by decide) (by decide) n4 (by omega) (by omega) (by omega))
  by_cases b8 : t < 30 * j + (122 + (18 * j + (46 + (18 * j + (94 + (30 * j + 80))))))
  · exact go _ _ c7 (by omega) (hb_w2 j _ (by omega))
  · exact go _ _ c8 (by omega) (hb_seg 7 _ 342 58 _ (by decide) (by decide) n5 (by omega) (by omega) (by omega))

#print axioms first_ret

/-- The frozen statement of `main` (de37577), moved here verbatim so it can use the lemmas above. -/
theorem main (W : Nat) (h1 : W % 3 = 1) (h7 : 7 ≤ W) :
    run (16 * (2 * W - 1)) (init W (by omega)) = init W (by omega) ∧
    ∀ t, 0 < t → t < 16 * (2 * W - 1) → run t (init W (by omega)) ≠ init W (by omega) := by
  rcases (show W = 7 ∨ W = 10 ∨ 13 ≤ W by omega) with rfl | rfl | hW
  · exact main7
  · exact main10
  · obtain ⟨j, rfl⟩ : ∃ j, W = 13 + 3 * j := ⟨(W - 13) / 3, by omega⟩
    have e : 16 * (2 * (13 + 3 * j) - 1) = 400 + 96 * j := by omega
    rw [e]
    exact ⟨period j, fun t h0 hP => HB_ne _ _ (first_ret j t h0 hP)⟩

#print axioms main

end Strip
