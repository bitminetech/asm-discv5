import ImportedProofs.Discv5OnHandshake.RISCV64Commit

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)

open PacketEncode.RISCV64 (ramView)
open OnMessagePacket.RISCV64 (Projection)

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}


open PacketEncode.RISCV64 (fixedRegs)
open OnMessagePacket (OpenKeep)

variable {q : Pointers} {j : Nat} {src : Source} {k : SessionKeys}

theorem run_decrypt (env : Boundary c i)
    (visit : Visited c i s)
    (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .openMessage s)
    (work : q.work = l.scratch.base) (key : UsesKey i k)
    (cipher : Encrypted l i c.offset k (ramView p s)) :
    ∃ t value, Segment c i [.child .openMessage] s t ∧
      Resume (MessageDecrypt.RISCV64.handshakeAddress linked) l q .openMessage t ∧
      fixedRegs t = fixedRegs s ∧ OpenKeep l (ramView p s) (ramView p t) ∧
      t.regs.get? .x10 = some value ∧
      Outcome l i k value (ramView p t) := by
  have dec := Classical.choice env.decoded
  obtain ⟨proj,host,platform,copy,observation,output,loan⟩ := env.host.decrypt s q visit call
  obtain ⟨entry,events,t,out,n,path,_,_,_,safe,bound,time,actual,answer,back,frame,fixed⟩ :=
    MessageDecrypt.RISCV64.handshake_open linked (c.openCPU s) proj call env.valid env.arch
      work dec cipher env.host.openEven host platform copy observation output loan
  exact ⟨t,_,decrypt_segment call work key proj entry path ⟨n,bound,time⟩ safe,
    back,fixed,frame,actual,answer⟩

end Discv5.OnHandshake.RISCV64
