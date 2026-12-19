import ImportedProofs.Discv5OnHandshake.RISCV64SignatureReturn
import ImportedProofs.Discv5OnHandshake.RISCV64KeyUnique
import ImportedProofs.Discv5OnHandshake.RISCV64Handler
import ImportedProofs.Discv5OnHandshake.RISCV64SignatureReports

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

open ENRDecode.RISCV64 (Lane Retired)

theorem decode_return {s t q ys out} (x : Lane c.record (recordList i) 10240)
    (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .decode s)
    (entryState : x.start = s) (entry : Nonempty (ENRDecode.RISCV64.Entry x))
    (path : x.Scheduled 0 ys t out)
    (retired : Retired (x.s.reg 1) x.start ys.steps t) :
    Retired (sitePC (MessageDecrypt.RISCV64.handshakeAddress linked) (resumeSite .decode)) s ys.steps t ∧
      t.regs.get? .PC = some (sitePC (MessageDecrypt.RISCV64.handshakeAddress linked) (resumeSite .decode)) := by
  obtain ⟨h⟩ := entry
  have addr : (x.start.regs.get? .x1).map id = some (x.s.reg 1) := h.view.regs.gprs 1
  rw [Option.map_id,entryState,call.link] at addr
  rw [Option.some.inj addr,← entryState]
  exact ⟨retired,path.2.2.1⟩

theorem decode_segment {s t q ys out} (x : ENRDecode.RISCV64.Lane c.record (recordList i) 10240)
      (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .decode s)
      (work : q.work = l.scratch.base)
      (entryState : x.start = s)
      (entry : Nonempty (ENRDecode.RISCV64.Entry x))
      (zero : x.s.regs[0] = 0#64) (ram : x.ram = decoderRAM l p)
      (idle : ∀ k, x.env k = none)
      (path : x.Scheduled 0 ys t out)
      (done : ENRDecode.RISCV64.Finished x t out)
      (retired : ENRDecode.RISCV64.Retired (x.s.reg 1) x.start ys.steps t)
      (limit : ys.steps ≤ ENRDecode.RISCV64.decoderBound c.record) :
    Segment c i [.child .decode] s t := by
  obtain ⟨actual,back⟩ := decode_return (c := c) x call entryState entry path retired
  refine Block.single (.decode actual back)
    (.decode x call work entryState entry zero ram idle path done retired limit) ?_
  intro e v other
  cases other with
  | decode alt ret =>
    obtain ⟨count,rfl⟩ := actual.unique alt back ret
    exact ⟨rfl,congrArg Event.decode count.symm⟩

end Discv5.OnHandshake.RISCV64
