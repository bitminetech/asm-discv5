import ImportedProofs.Discv5OnHandshake.RISCV64Decrypt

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
variable {q : Pointers} {more : List (Part Access)}

theorem copy_sender (env : Boundary c i)
    (head : Awaiting c i (.child .sender :: (.native ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).call .recipient) :: more)) q .sender s)
    (work : q.work = l.scratch.base) (state : q.state = l.state) :
    ∃ m t : Machine, Segment c i ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).invoke .sender) s t ∧
      Awaiting c i more q .recipient t ∧
      Intact l (ramView p s) (ramView p m) ∧ Moved l .initiator (ramView p m) (ramView p t) := by
  obtain ⟨m,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  have host := env.host.copy m q .initiator entered.visit call
  obtain ⟨t,events,path⟩ := party_run (side := .initiator) env.valid env.arch
    call work state host env.host.copyMapSafe
  have block := sender_segment (c := c) (i := i) call work state path
  have fixed : fixedRegs t = fixedRegs m := Prod.ext
    (path.kept.protectedRegisters .x3 rfl) (path.kept.protectedRegisters .x4 rfl)
  have y := Progress.advance (more := .native ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).call .recipient) :: more)
    entered block path.frame fixed
  have back : Resume (MessageDecrypt.RISCV64.handshakeAddress linked) l q .sender t :=
    ⟨path.pc,path.sp,path.ctx⟩
  have pos := back.position
  refine ⟨m,t,launch.append block,⟨y,pos.pc,pos.sp,⟨pos.ctx,?_⟩⟩,stable,path.data⟩
  rw [work]
  have cursor := path.cursor
  have offset : (Party.dst l .initiator).base + 32 = l.scratch.base + 11056 := by
    change l.scratch.base + 11024 + 32 = _
    rw [BitVec.add_assoc]
    rfl
  rw [offset] at cursor
  exact cursor

theorem copy_recipient (env : Boundary c i)
    (head : Awaiting c i (.child .recipient :: (.native ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).call .derive) :: more)) q .recipient s)
    (work : q.work = l.scratch.base) (state : q.state = l.state) :
    ∃ m t : Machine, Segment c i ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).invoke .recipient) s t ∧
      Awaiting c i more q .derive t ∧
      Intact l (ramView p s) (ramView p m) ∧ Moved l .recipient (ramView p m) (ramView p t) := by
  obtain ⟨m,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  have host := env.host.copy m q .recipient entered.visit call
  obtain ⟨t,events,path⟩ := party_run (side := .recipient) env.valid env.arch
    call work state host env.host.copyMapSafe
  have block := recipient_segment (c := c) (i := i) call work state path
  have fixed : fixedRegs t = fixedRegs m := Prod.ext
    (path.kept.protectedRegisters .x3 rfl) (path.kept.protectedRegisters .x4 rfl)
  have y := Progress.advance (more := .native ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).call .derive) :: more)
    entered block path.frame fixed
  have back : Resume (MessageDecrypt.RISCV64.handshakeAddress linked) l q .recipient t :=
    ⟨path.pc,path.sp,path.ctx⟩
  have pos := back.position
  refine ⟨m,t,launch.append block,⟨y,pos.pc,pos.sp,pos.ctx⟩,stable,path.data⟩

end Discv5.OnHandshake.RISCV64
