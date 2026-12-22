import ImportedProofs.Discv5OnHandshake.ARM64KeyLayout
import ImportedProofs.Discv5OnHandshake.ARM64KeyTrace
import ImportedProofs.Discv5OnHandshake.KeyResult

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State Memory)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open OnHandshake (Pointers keyBuffers derivation read_input)
open OnHandshake.ARM64 (AtChild key_layout key_arguments)
open OnMessagePacket (challengeSlot)
open ENRDecode.ARM64 (MemoryLoan)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

/-- The child sees a restricted grant. The caller's executable continuation
    remains in the actual memory. All visible data have the same bytes. -/
structure KeyHost (k : LinkLayout) (s : State) (m : Memory) : Prop where
  access : Grants k (s.setMem m)
  ecdh : Supplier.ARM64.Mapped k (s.setMem m)
  copy : CopyImage (s.setMem m)
  digest : ExpandImage (hmacBase k (s.setMem m)) (s.setMem m)
  wrapper : Wrapper k (s.setMem m)
  text : Text.Resident k (s.setMem m) m
  rights : ScopedPermissions (scope k s) m
  codeApart : ∀ p, (scope k s).shared p → ¬ (buffers s).shared p → ¬(scope k s).exclusive p
  link : ¬(scope k s).protected (s.readReg64 .lr)
  projection : MemoryLoan (scope k s) m s.mem
  ready : ∀ p, (buffers s).shared p ∨ (buffers s).output.Contains p → m.isLazyFree p = false

variable {base : Address} {l : SendMessage.Layout} {d : SendMessage.Input} {q : Pointers}
  {j : Nat} {s : State} {m : Memory} {k : LinkLayout} {i : OnHandshake.Input}

def keyInvocation (v : l.Valid d) (bound : j < 32) (call : AtChild base l q .derive s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (host : KeyHost k s m) : Invocation k := by
  have h := key_layout v bound call work state slot
  refine ⟨s.setMem m,⟨⟨⟨h.room,h.aligned,h.buffersValid⟩,host.access,host.ecdh,call.live⟩,host.copy,host.digest⟩,
    host.wrapper,host.text,host.rights,?_,host.link⟩
  intro p shared exclusive
  by_cases data : (buffers s).shared p
  · exact h.buffersValid.apart p exclusive data
  · exact host.codeApart p shared data exclusive

theorem key_input (v : l.Valid d) (bound : j < 32) (call : AtChild base l q .derive s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (host : KeyHost k s m)
    (data : (keyBuffers l j).input s.mem = derivation i j) :
    inputs (keyInvocation v bound call work state slot host).cpu = derivation i j := by
  have h := key_layout v bound call work state slot
  change (buffers s).input m = _
  have eq : (buffers s).input m = (buffers s).input s.mem :=
    read_input h.buffersValid (fun p hp =>
      (host.projection.initialized p (.inl (.inl hp)) (host.ready p (.inl hp))).2)
  rw [eq,key_arguments call work state slot,data]

end Discv5.DeriveKeys.ARM64
