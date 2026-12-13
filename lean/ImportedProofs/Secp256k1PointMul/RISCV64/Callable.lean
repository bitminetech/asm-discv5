import ImportedProofs.Secp256k1PointMul.RISCV64.Public

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay Images fetch_head)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 18000

def instructionCount : Nat := 59 + 256 * iterationCount + 39

inductive LoopTrace {base : Addr} (inv : Invocation base) :
    Nat → CPU → List (List Access) → CPU → Prop
  | done (s : CPU) : LoopTrace inv 0 s [] s
  | next {s mid out : CPU} {n : Nat} {here tail : List (List Access)}
      (fit : n < 256) (state : RoundState inv s (n + 1))
      (round : RoundTrace inv s ⟨n,fit⟩ here)
      (rest : LoopTrace inv n mid tail out) : LoopTrace inv (n + 1) s (here ++ tail) out

theorem loop_replay {base : Addr} {inv : Invocation base} {s : CPU} (n : Nat) (fit : n ≤ 256)
    (state : RoundState inv s n) :
    ∃ es t, Replay (familyAt base) s es t ∧ es.length = n * iterationCount ∧ RoundState inv t 0 ∧
      LoopTrace inv n s es t := by
  induction n generalizing s with
  | zero => exact ⟨[],s,.nil _,rfl,state,.done _⟩
  | succ n ih =>
    have valid : n < 256 := by omega
    obtain ⟨here, mid, pathHere, countHere, nextState, stepTrace⟩ := run_round ⟨n,valid⟩ state
    obtain ⟨tail, out, later, countLater, last, traced⟩ := ih (by omega) nextState
    refine ⟨here ++ tail, out, pathHere.append later, ?_, last, .next valid state stepTrace traced⟩
    rw [List.length_append, countHere, countLater, Nat.succ_mul, Nat.add_comm]

structure CallableTrace {base : Addr} (inv : Invocation base) (events : List (List Access)) : Prop where
  phases : ∃ last middle,
    LoopTrace inv 256 (seededAt (capturedAt inv.cpu)) middle last ∧
    RoundState inv last 0 ∧
    events = entryEvents inv.cpu ++ middle ++ exitEvents last

private theorem observations_length (ops : List Crypto.X25519.Invert.RISCV64.Op) (s : CPU) :
    (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons head tail ih => simp only [observations, List.length_cons, ih]

theorem callable {base : Addr} (inv : Invocation base) :
    ∃ events out, Replay (familyAt base) inv.cpu events out ∧ events.length = instructionCount ∧
      Returned inv out ∧ CallableTrace inv events := by
  obtain ⟨initial, ready⟩ := seed_replay inv
  obtain ⟨middle,last,body,count,done,history⟩ := loop_replay 256 (by decide) ready
  obtain ⟨finished,result⟩ := exit_replay done
  refine ⟨_, _, (initial.append body).append finished, ?_, result, ⟨last,middle,history,done,rfl⟩⟩
  have entryLength : (entryEvents inv.cpu).length = 59 := by
    simp only [entryEvents, preludeEvents, seedEvents, List.length_append, observations_length]
    decide +kernel
  have exitLength : (exitEvents last).length = 39 := by
    simp only [exitEvents, List.length_append, observations_length]
    decide +kernel
  rw [List.length_append, List.length_append, entryLength, count, exitLength]
  rfl

theorem LoopTrace.public {base : Addr} {a b : Invocation base} {n : Nat}
    {s t x y : CPU} {left right : List (List Access)}
    (l : LoopTrace a n s left x) (r : LoopTrace b n t right y) (common : SamePublic a.cpu b.cpu) :
    left = right := by
  induction l generalizing t y right with
  | done => cases r; rfl
  | next fit state step rest ih =>
    cases r with
    | next _ other otherStep later =>
      exact congrArg₂ List.append (step.public otherStep state other common) (ih later)

theorem CallableTrace.public {base : Addr} {a b : Invocation base}
    {left right : List (List Access)} (l : CallableTrace a left) (r : CallableTrace b right)
    (common : SamePublic a.cpu b.cpu) : left = right := by
  obtain ⟨lastA,middleA,historyA,doneA,lEq⟩ := l.phases
  obtain ⟨lastB,middleB,historyB,doneB,rEq⟩ := r.phases
  exact lEq.trans ((congrArg₂ List.append (congrArg₂ List.append (entry_public common)
    (historyA.public historyB common)) (exit_public doneA doneB common)).trans rEq.symm)

theorem code_protected {base : Addr} (inv : Invocation base) (r : Image)
    (i : Nat) (fit : i < byteLength ((familyAt base).bytes r)) :
    (scopeAt base inv.cpu).protected ((familyAt base).address r + BitVec.ofNat 64 i) := by
  apply Or.inl
  apply Or.inl
  refine ⟨r, caller_region_contains_offset _ (inv.codeValid r) i ?_⟩
  change i < byteLength ((familyAt base).bytes r) + 2
  omega

private theorem code_nonempty {base : Addr} (r : Image) :
    ((familyAt base).bytes r).all (fun chunk => decide (0 < chunk.size)) = true := by
  change ((familyAt 0).bytes r).all (fun chunk => decide (0 < chunk.size)) = true
  cases r with
  | wrapper => decide +kernel
  | add i => cases i with
    | wrapper => decide +kernel
    | child n => cases n <;> decide +kernel
  | double i => cases i with
    | wrapper => decide +kernel
    | child n => cases n <;> decide +kernel

set_option maxHeartbeats 1600000 in
theorem trace_before_return {base : Addr} (inv : Invocation base)
    {s out : CPU} {events : List (List Access)} (path : Replay (familyAt base) s events out) :
    ∀ group ∈ events, ∀ bytes, group.head? ≠ some (.fetch (inv.cpu.reg 1) bytes) := by
  induction path with
  | nil => simp
  | @step s next r op tail fetched permit rest ih =>
    intro group seen bytes fetchedLink
    rcases List.mem_cons.mp seen with rfl | downstream
    · have pcEq : s.pc = inv.cpu.reg 1 := by
        rw [fetch_head op s, List.head?_cons] at fetchedLink
        exact (Access.fetch.inj (Option.some.inj fetchedLink)).1
      unfold Images.fetch at fetched
      obtain ⟨localOp, d, _⟩ := Option.bind_eq_some_iff.mp fetched
      obtain ⟨site⟩ := (familyAt base).decoded_bytes d
      have member : site.bytes ∈ (familyAt base).bytes r :=
        (congrArg (site.bytes ∈ ·) site.partition).mpr
          (List.mem_append_right _ List.mem_cons_self)
      have pos : 0 < localOp.width :=
        site.size ▸ of_decide_eq_true (List.all_eq_true.mp (code_nonempty r) _ member)
      have withinExtent := (familyAt base).decode_extent d
      have valid : (imageRegion base r).Valid := by
        have larger := inv.codeValid r
        change ((familyAt base).address r).toNat + (byteLength ((familyAt base).bytes r) + 2) ≤ _ at larger
        change ((familyAt base).address r).toNat + byteLength ((familyAt base).bytes r) ≤ 2 ^ 64
        omega
      have within := caller_region_contains_offset _ valid (s.pc - (familyAt base).address r).toNat (by
        change (s.pc - (familyAt base).address r).toNat < byteLength ((familyAt base).bytes r)
        omega)
      change (imageRegion base r).Contains ((familyAt base).address r + BitVec.ofNat 64
        (s.pc - (familyAt base).address r).toNat) at within
      rw [address_reconstruct] at within
      exact inv.returnOutside r (pcEq ▸ within)
    · exact ih group downstream bytes fetchedLink

end Discv5.Imported.Secp256k1PointMul.RISCV64
