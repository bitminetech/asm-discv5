import ImportedProofs.Discv5OnHandshake.ARM64Commit

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.ARM64.Imported (InstructionObservation)

open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported (observedAccessEvent)

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}


open PacketEncode.ARM64 (fixedRegs)
open OnMessagePacket (OpenKeep)

variable {q : Pointers} {j : Nat} {src : Source} {k : SessionKeys}

theorem run_decrypt (env : Boundary c i)
    (visit : Visited c i s)
    (call : AtChild initial.pc l q .openMessage s)
    (work : q.work = l.scratch.base) (key : UsesKey i k)
    (cipher : Encrypted l i c.offset k s.mem) :
    ∃ t value, Segment c i [.child .openMessage] s t ∧
      Resume initial.pc l q .openMessage t ∧
      fixedRegs t = fixedRegs s ∧ OpenKeep l s.mem t.mem ∧
      t.readReg64 (.gpr 0) = value ∧
      Outcome l i k value t.mem := by
  have dec := Classical.choice env.decoded
  have host := env.host.decrypt s q visit call
  obtain ⟨entry,t,events,path,bound,_,safe,answer,back,frame,fixed⟩ :=
    MessageDecrypt.ARM64.handshake_open c.decryptCopy c.gcm c.decryptCalls s
      call env.valid env.arch work dec cipher env.host.openEven host
  exact ⟨t,t.readReg64 .x0,decrypt_segment env.host.images call work key entry path back.pc bound safe,
    back,fixed,frame,rfl,answer⟩

end Discv5.OnHandshake.ARM64
