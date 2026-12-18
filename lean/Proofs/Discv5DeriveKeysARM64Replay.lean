import Proofs.Discv5DeriveKeysARM64Entry
import ImportedProofs.Secp256k1ECDH.ARM64.Call

namespace Discv5.DeriveKeys.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution Operation replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def program (base : BitVec 64) (layout : LinkLayout) : Program := image layout base

private theorem safe_service : evalSvc noSyscalls = noSyscalls := by
  funext s
  cases s
  simp [evalSvc, noSyscalls, State.setStatus]

private theorem loaded_instruction {base : BitVec 64} {layout : LinkLayout} {s : State}
    {offset : Nat} {op : Instr}
    (checked : Crypto.Poly1305.ARM64.decodeAt (image layout) offset = some op)
    (bound : offset < 2 ^ 64) (pc : s.pc = base + BitVec.ofNat 64 offset)
    (loaded : (image layout base).CodeLoaded s.mem) :
    (program base layout).fetchMem s.mem s.pc = some op := by
  have index : (s.pc - base).toNat = offset := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have decoded : (image layout base).fetch s.pc = some op := by
    change ((image layout base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rwa [index]
  have fetched := loaded_fetch_of_fetch loaded decoded
  unfold Program.fetchMem at fetched ⊢
  rw [show (program base layout).externAt? s.pc = none from rfl]
  simp only [Option.isSome_none, Bool.false_eq_true, if_false]
  split at fetched
  · contradiction
  · exact fetched

/-- Each event records one instruction fetched from the current physical memory. -/
inductive FetchedTrace (p : Program) : State → List InstructionObservation → State → Prop where
  | nil (s : State) : FetchedTrace p s [] s
  | cons {s t : State} {ins : Instr} {events : List InstructionObservation}
      (allowed : Operation ins) (live : s.status = .Running) (fetched : p.fetchMem s.mem s.pc = some ins)
      (tail : FetchedTrace p (p.evalInst ins s) events t) :
      FetchedTrace p s (instructionObservation ins s :: events) t

theorem FetchedTrace.steps {p : Program} {s t : State} {events : List InstructionObservation}
    (trace : FetchedTrace p s events t) : Steps p s t := by
  induction trace with
  | nil => exact .refl _
  | cons allowed live fetched tail ih => exact .step (.exec live fetched) ih

theorem FetchedTrace.append {p : Program} {s t u : State} {one two : List InstructionObservation}
    (first : FetchedTrace p s one t) (second : FetchedTrace p t two u) :
    FetchedTrace p s (one ++ two) u := by
  induction first with
  | nil => exact second
  | cons allowed live fetched tail ih => exact .cons allowed live fetched (ih second)

theorem wrapper_eval (base : BitVec 64) (layout : LinkLayout) (op : Instr) (s : State) :
    (program base layout).evalInst op s = execInstWithSvc noSyscalls op s := by
  change execInstWithSvc (evalSvc noSyscalls) op s = _
  rw [safe_service]

theorem linked_trace {Image : Type} {images : Image → Program} {base : BitVec 64} {layout : LinkLayout}
    {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution images s events t) : FetchedTrace (program base layout) s events t := by
  induction run with
  | nil => exact .nil _
  | @step first last op routine rest allowed live checked fetched tail ih =>
    have raw : (program base layout).fetchMem first.mem first.pc = some op := by
      unfold Program.fetchMem at fetched ⊢
      change (if false then none else _) = some op
      simp only [Bool.false_eq_true, if_false]
      split at fetched
      · contradiction
      · exact fetched
    exact .cons allowed live raw ((wrapper_eval base layout op first).symm ▸ ih)

private theorem replay_events {p : Program} {s t : State} {ops : List Instr}
    {events : List InstructionObservation} (run : Crypto.Poly1305.ARM64.Replay p s ops events t) :
    events = decodedEvents ops s := by
  induction run with
  | nil => rfl
  | step running decoded fetched later ih =>
    rw [decodedEvents]
    exact congrArg (List.cons _) ih

theorem fragment_trace {base : BitVec 64} {layout : LinkLayout} {s : State}
    {offset : Nat} {ops : List Instr}
    (checked : checkStraightLine (image layout) offset ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 offset)
    (loaded : (image layout base).CodeLoaded s.mem)
    (live : (runDecoded ops s).status = .Running) :
    FetchedTrace (program base layout) s (decodedEvents ops s) (runDecoded ops s) := by
  obtain ⟨events, run⟩ := fragment_replay checked pc loaded live
  have replay : Crypto.Poly1305.ARM64.Replay (image layout base) s ops events (runDecoded ops s) := run
  have permitted := checkStraightLine_permitted (image := image layout) (off := offset) (code := ops) checked
  exact (replay_events replay) ▸ linked_trace
    (replay_linked (imageAt := fun (_ : Unit) => image layout base) (routine := ()) replay permitted)

theorem single_trace {base : BitVec 64} {layout : LinkLayout} {s : State} {offset : Nat} {op : Instr}
    (checked : Crypto.Poly1305.ARM64.decodeAt (image layout) offset = some op)
    (bound : offset < 2 ^ 64) (pc : s.pc = base + BitVec.ofNat 64 offset)
    (loaded : (image layout base).CodeLoaded s.mem) (live : s.status = .Running)
    (allowed : Operation op) :
    FetchedTrace (program base layout) s [instructionObservation op s] (runDecoded [op] s) := by
  have fetched := loaded_instruction checked bound pc loaded
  exact .cons allowed live fetched ((wrapper_eval base layout op s).symm ▸ .nil _)

end Discv5.DeriveKeys.ARM64
