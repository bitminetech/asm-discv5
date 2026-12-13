import ImportedProofs.Secp256k1PointMul.ARM64.RoundPublic

namespace Discv5.Imported.Secp256k1PointMul.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.P256.ModAdd (Words)
open Secp256k1PointDouble (montgomeryPoint)

def loopEntry (s : Arm64.State) := runDecoded infinityCode (runDecoded captureEntry s)

def entryEvents (s : Arm64.State) : List InstructionObservation :=
  decodedEvents captureEntry s ++ decodedEvents infinityCode (runDecoded captureEntry s)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem begin_loop {base : Word} (inv : Invocation base) :
    LinkedExecution (images base) inv.cpu (entryEvents inv.cpu) (loopEntry inv.cpu) ∧
      (entryEvents inv.cpu).length = 40 ∧
      RoundState inv (loopEntry inv.cpu) 256 := by
  obtain ⟨capture, before, values⟩ := capture_base inv
  obtain ⟨initializer, init, frame⟩ := initialize_accumulator inv before
  let s := runDecoded captureEntry inv.cpu
  let t := loopEntry inv.cpu
  have unchanged : ∀ c : Coordinate, Crypto.P256.ModAdd.ARM64.readLimbs t.mem (c.region inv.cpu).base =
      Crypto.P256.ModAdd.ARM64.readLimbs s.mem (c.region inv.cpu).base := by
    intro c
    have eq := Secp256k1PointAdd.ARM64.read_limbs_eq (c.region inv.cpu) (c.valid inv.stackValid) 0
      (by change 0 + 32 ≤ 32; decide)
      (fun p hp => frame p (fun ha => local_disjoint inv.stackValid
        (by decide : Local.accumulator ≠ .base) p ⟨ha, c.inside inv.stackValid p hp⟩))
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using eq
  have vx : ValueAt t.mem (basePoint inv.cpu).base = ValueAt inv.cpu.mem (source inv.cpu).base := by
    have h := congrArg Words.value ((unchanged .x).trans (values .x))
    simpa only [Coordinate.region, Coordinate.offset, Coordinate.sourceSlot, Secp256k1PointAdd.Slot.offset,
      Crypto.HMACSHA256.regionSlice, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h
  have vy : ValueAt t.mem ((basePoint inv.cpu).base + 32) =
      ValueAt inv.cpu.mem ((source inv.cpu).base + 32) :=
    congrArg Words.value ((unchanged .y).trans (values .y))
  have vz : ValueAt t.mem ((basePoint inv.cpu).base + 64) =
      ValueAt inv.cpu.mem ((source inv.cpu).base + 64) :=
    congrArg Words.value ((unchanged .z).trans (values .z))
  have p : pointAt t.mem (basePoint inv.cpu).base = pointAt inv.cpu.mem (source inv.cpu).base := by
    change montgomeryPoint (ValueAt t.mem (basePoint inv.cpu).base)
      (ValueAt t.mem ((basePoint inv.cpu).base + 32)) (ValueAt t.mem ((basePoint inv.cpu).base + 64)) = _
    rw [vx, vy, vz]
    rfl
  have exponent : scalarAt inv.cpu / 2 ^ 256 = 0 := Nat.div_eq_of_lt (scalarAt_bound _)
  refine ⟨capture.append initializer, ?_, ⟨init.entry.active, init.entry.pcAt, init.entry.outAt,
    init.entry.scalarAt, Or.inl init.counter, init.entry.platform, init.entry.spilled,
    ⟨vx.symm ▸ inv.reduced.x, vy.symm ▸ inv.reduced.y, vz.symm ▸ inv.reduced.z⟩,
    p, init.reduced, ?_⟩⟩
  · simp only [entryEvents, List.length_append, decodedEvents_length]
    rfl
  · rw [exponent, show pointAt t.mem (accumulator inv.cpu).base = infinity from init.point]
    exact Accumulates.initial _

inductive LoopTrace {base : Word} (inv : Invocation base) :
    Nat → Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | nil {s : Arm64.State} : LoopTrace inv 0 s [] s
  | step {s middle t : Arm64.State} {first rest : List InstructionObservation} {n : Nat} (fits : n < 256)
      (entry : RoundState inv s (n + 1)) (round : RoundTrace (s := s) inv ⟨n, fits⟩ first middle)
      (tail : LoopTrace inv n middle rest t) : LoopTrace inv (n + 1) s (first ++ rest) t

set_option maxRecDepth 20000 in
theorem run_remaining {base : Word} {inv : Invocation base} {s : Arm64.State} {n : Nat}
    (before : RoundState inv s n) (bound : n ≤ 256) :
    ∃ events t, LinkedExecution (images base) s events t ∧ events.length = n * iterationCount ∧
      RoundState inv t 0 ∧ LoopTrace inv n s events t := by
  induction n generalizing s with
  | zero => exact ⟨[], s, .nil _ before.active.live, rfl, before, .nil⟩
  | succ n ih =>
    let i : Fin 256 := ⟨n, by omega⟩
    obtain ⟨first, middle, round, length, after, seen⟩ := run_round inv i before
    obtain ⟨events, t, rest, count, final, traces⟩ := ih after (by omega)
    exact ⟨_, t, round.append rest, by rw [List.length_append, length, count, Nat.succ_mul, Nat.add_comm], final, .step i.isLt before seen traces⟩

theorem LoopTrace.public {base : Word} {a b : Invocation base} {n : Nat}
    {s t u v : Arm64.State} {left right : List InstructionObservation} (same : SamePublic a b)
    (first : LoopTrace a n s left u) (second : LoopTrace b n t right v) : left = right := by
  induction first generalizing t v right with
  | nil =>
    cases second
    rfl
  | step fitsS fromS roundS restS ih =>
    cases second with
    | step fitsT fromT roundT restT =>
      rw [roundS.public same fromS fromT roundT, ih restT]

end Discv5.Imported.Secp256k1PointMul.ARM64
