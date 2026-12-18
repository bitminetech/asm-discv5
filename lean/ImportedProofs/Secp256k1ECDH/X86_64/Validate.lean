import ImportedProofs.Secp256k1ECDH.X86_64.ScalarGrant

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event byteView)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.Kzg.FrFromDigest (digestWords)
open Secp256k1PublicKey (validScalar)
open Secp256k1LiftX (montgomeryPoint)
open Secp256k1LiftX.X86_64 (outputPoint stackReserve outputRegion)

def scalarWords (s : Cpu) := digestWords (byteView s.mem) (s.regs.get .rsi)

structure Validated (s t : Cpu) : Prop where
  pc : t.rip = s.rip + (if validScalar (scalarWords s).value then 0x8a#64 else 0x135#64)
  sp : t.regs.get .rsp = s.regs.get .rsp - 344#64
  active : t.ms = none
  status : t.regs.get .rax = 4#64
  key : limbs t = scalarWords s
  dest : t.regs.get .r12 = s.regs.get .rdx
  point : ∀ q, peerPoint s = some q → outputPoint (liftState s) t = montgomeryPoint q
  frame : ∀ p, ¬ (stackReserve (liftState s)).Contains p → ¬ (outputRegion (liftState s)).Contains p →
    t.mem.read p = (liftState s).mem.read p

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem Entry.validate {s u : Cpu} {a : Authority} {events : List Event}
    (h : Entry s a) (r : PeerReady s u) (rights : ScopedAuthority (scope s) a)
    (path : LinkedReplay (familyAt s.rip) a s events u)
    (peer : (peerPoint s).isSome = true)
    (order : (readLimbs s.mem (s.rip + BitVec.ofNat 64 orderOffset)).value = Secp256k1PublicKey.order) :
    LinkedReplay (familyAt s.rip) a s (events ++ publicEvents scalarCode u) (dispatched u) ∧
      (publicEvents scalarCode u).length = 25 ∧ Validated s (dispatched u) ∧ (dispatched u).mem = u.mem := by
  have pc : u.rip = s.rip + 0x2f#64 := by rw [r.pc, if_pos peer]
  obtain ⟨run, count, checked⟩ := scalar_replay (h.scalarMemory r rights path pc order)
  refine ⟨path.append run, count, ⟨?_, checked.stack.trans r.stack, checked.live, checked.status,
    checked.scalar.trans (r.key h rights), checked.output.trans r.dest, ?_, ?_⟩, checked.memory⟩
  · rw [checked.rip, r.key h rights, scalarWords]
  · intro q valid
    unfold outputPoint
    rw [checked.memory]
    exact r.value q valid
  · intro p scratch result
    rw [checked.memory]
    exact r.frame p scratch result

open Secp256k1LiftX.X86_64 (maxSteps)

inductive ValidationTrace (s : Cpu) (a : Authority) : Cpu → List Event → Prop where
  | invalidPeer {u events} (invalid : peerPoint s = none) (ready : PeerReady s u)
      (trace : PeerTrace s u a events) : ValidationTrace s a u events
  | scalar {u t events} (valid : (peerPoint s).isSome = true) (ready : PeerReady s u)
      (trace : PeerTrace s u a events) (checked : Validated s t) (memory : t.mem = u.mem) :
      ValidationTrace s a t (events ++ publicEvents scalarCode u)

theorem Entry.validated {s : Cpu} {a : Authority} (h : Entry s a) (rights : ScopedAuthority (scope s) a)
    (order : (readLimbs s.mem (s.rip + BitVec.ofNat 64 orderOffset)).value = Secp256k1PublicKey.order) :
    ∃ t events, LinkedReplay (familyAt s.rip) a s events t ∧ ValidationTrace s a t events ∧
      events.length ≤ maxSteps + 40 := by
  obtain ⟨u, before, run, ready, budget, trace⟩ := h.peer rights
  cases peer : peerPoint s with
  | none => exact ⟨u, before, run, .invalidPeer peer ready trace, by omega⟩
  | some q =>
    have valid : (peerPoint s).isSome = true := by rw [peer]; rfl
    obtain ⟨path, steps, result, memory⟩ := h.validate ready rights run valid order
    exact ⟨_, _, path, .scalar valid ready trace result memory, by rw [List.length_append, steps]; omega⟩

theorem ValidationTrace.rejected {s t : Cpu} {a : Authority} {events} (trace : ValidationTrace s a t events)
    (bad : peerPoint s = none ∨ ¬ validScalar (scalarWords s).value) :
    t.rip = s.rip + 0x135#64 ∧ t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp - 344#64 ∧
    t.regs.get .rax = (if (peerPoint s).isSome then 4#64 else 5#64) := by
  cases trace with
  | invalidPeer invalid ready _ =>
    exact ⟨by rw [ready.pc, invalid]; rfl, ready.live, ready.stack, by rw [ready.code, invalid]; rfl⟩
  | scalar valid _ _ checked _ =>
    have outside := bad.resolve_left (by intro eq; rw [eq] at valid; contradiction)
    exact ⟨by rw [checked.pc, if_neg outside], checked.active, checked.sp, by rw [if_pos valid, checked.status]⟩

theorem ValidationTrace.accepted {s t : Cpu} {a : Authority} {events} (trace : ValidationTrace s a t events)
    (peer : (peerPoint s).isSome = true) (valid : validScalar (scalarWords s).value) :
    t.rip = s.rip + 0x8a#64 ∧ Validated s t := by
  cases trace with
  | invalidPeer invalid => rw [invalid] at peer; contradiction
  | scalar _ _ _ checked _ => exact ⟨by rw [checked.pc, if_pos valid], checked⟩

end Discv5.Imported.Secp256k1ECDH.X86_64
