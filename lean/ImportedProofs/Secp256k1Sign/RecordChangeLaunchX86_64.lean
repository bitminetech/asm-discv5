import ImportedProofs.Secp256k1Sign.RecordChangeRoundX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.EntrySet.X86_64
open Discv5.RecordBuild (StateInput Input stateAt)
open Discv5.RecordBuild.Change
open Discv5.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move_effect)
open Crypto.X86_64 (byteView)

set_option maxHeartbeats 4000000
set_option maxRecDepth 38000
attribute [local irreducible] toEntry toEndpoint

open Crypto.HMACSHA256.X86_64 (savedBase)

open Discv5.RecordBuild.X86_64 (statePtr)

def Progress (base : Address) (endpoint : Bool) (q s : Cpu) (x : Input) (req : Request)
    (sk : Vector UInt8 32) (before saved : StateBytes) : Prop :=
    let t := afterSetter endpoint s
    let u := signingCall t
    t.regs.rsp = q.regs.rsp ∧ t.mem = s.mem ∧ Pointers q t ∧ t.ms = none ∧
    ((full x req.writes = false ∧ t.rip = base + 101 ∧
        canonical (base - BitVec.ofNat 64 (distance .build)) = true ∧
        Dock base t u ∧
        BuildStart x req sk before saved (byteView u.mem) (statePtr u)) ∨
     (full x req.writes = true ∧ t.rip = base + 132 ∧
        Rejection x req sk before saved (window t.mem.read t.regs.rbp)))

variable {s t u v : Cpu} {x : Input} {req : Request} {sk other : Vector UInt8 32}
    {live keep : Address → Prop} {e : EntrySet.Entry} {g k : Grants}

theorem EntryRound.launch {snapshot tr}
    (loan : EntryLoan g s x e sk live)
    (r : EntryRound g s t v x e sk snapshot tr)
    (normal : canonical (s.rip + 96) = true) (target : canonical (s.rip + 132) = true)
    (build : canonical (s.rip - BitVec.ofNat 64 (distance .build)) = true) :
    Progress s.rip false t v x (.entry e) sk
      (stateAt (byteView s.mem) (rootPtr s)) (window t.mem.read (tmpPtr s)) := by
  apply r.returned.advance normal target build _ r.decision (fun _ _ => rfl)
  rw [r.returned.pointers.root,r.returned.stack,r.start.regs.2.2.2.2.1,r.start.stack]
  exact loan.off

theorem EndpointRound.launch {snapshot tr}
    (loan : EndpointLoan g s x req sk live)
    (r : EndpointRound g s t v x req sk snapshot tr)
    (normal : canonical (s.rip + 96) = true) (target : canonical (s.rip + 132) = true)
    (build : canonical (s.rip - BitVec.ofNat 64 (distance .build)) = true) :
    Progress s.rip true t v x req sk
      (stateAt (byteView s.mem) (rootPtr s)) (window t.mem.read (tmpPtr s)) := by
  apply r.returned.advance normal target build _ r.decision (fun _ _ => rfl)
  rw [r.returned.pointers.root,r.returned.stack,r.start.regs.2.2.2.2.1,r.start.stack]
  exact loan.off

end Discv5.RecordChange.X86_64
