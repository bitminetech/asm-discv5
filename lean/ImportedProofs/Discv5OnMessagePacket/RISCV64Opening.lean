import Equal.Discv5MessageDecryptRISCV64
import ImportedProofs.Discv5OnMessagePacket.Handoff
import ImportedProofs.Discv5OnMessagePacket.RISCV64OpenEntry

import ImportedProofs.Discv5OnMessagePacket.RISCV64OpenHeld
import ImportedProofs.Discv5OnMessagePacket.RISCV64Children
import ImportedProofs.Discv5OnMessagePacket.RISCV64Scans
import ImportedProofs.Discv5OnMessagePacket.RISCV64Projection

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open SendMessage (Layout)
open Discv5.OnMessagePacket (packetList Decoded Encrypted Outcome attempt outcome)

open OnMessagePacket (Retained OpenKeep)
open OnMessagePacket.RISCV64 (AtChild Resume childPC targetChild sitePC resumeSite decrypt_back Projection)
open PacketEncode.RISCV64 (fixedRegs ramView)

set_option maxRecDepth 38000
set_option maxHeartbeats 2500000

theorem packet_open (linked : LinkedImage) (s : CPU)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {start : RegisterMachine}
    {placement : Placement} {p : Discv5.Bucket.RISCV64.Placement}
    {l : Layout} {i : OnMessagePacket.Input} {d : SendMessage.Input} {k off : Nat}
    (proj : Projection p l layout start s)
    (call : AtChild (callerAddress linked) l (OnMessagePacket.located l i) .decrypt start)
    (valid : l.Valid d) (arch : l.isa = .riscv64)
    (hit : OnMessagePacket.session i = some k) (decoded : Decoded i)
    (data : Encrypted l i off (ramView p start))
    (even : (sitePC (callerAddress linked) (resumeSite .decrypt)).toNat % 2 = 0)
    (host : OpenHost linked s l k (packetList i off))
    (platform : PeerPlatform layout ordinary start s)
    (copy : CopyDeployment layout ordinary placement linked s start)
    (observation : ∀ q, layout.observed q →
      (parentScope linked s (packetList i off) 1304).protected q)
    (output : ∀ q, l.plaintext.Contains q → layout.observed q)
    (loan : ∀ q, Retained l q → ¬l.plaintext.Contains q → ¬ordinary (p.physical q)) :
    NativeEntry layout ordinary placement linked s start (packetList i off) i.header (i.readKey k) 1304 ∧
    ∃ events final out n,
      WholeRun layout ordinary linked s (packetList i off) i.header (i.readKey k) 1304
        start (fun _ => none) 0 events final ∧
      VirtualState layout final out ∧ SystemRegistersAgree start final ∧
      FinalResult linked s out (packetList i off) i.header (i.readKey k) 1304 ∧
      BoundedAccess (parentScope linked s (packetList i off) 1304) events ∧
      n ≤ wrapperBudget (packetList i off) i.header ∧
      RetirementPath layout ordinary start (peerSpan (fun _ => none) 0 n) final ∧
      final.regs.get? .x10 = some (out.reg 10) ∧
      Outcome l i k (out.reg 10) (ramView p final) ∧
      Resume (callerAddress linked) l (OnMessagePacket.located l i) .decrypt final ∧
      OpenKeep l (ramView p start) (ramView p final) ∧ fixedRegs final = fixedRegs start := by
  obtain ⟨_,sp,ret⟩ := proj.regs call
  obtain ⟨entry,es,final,out,n,path,seen,sys,ram,result,abi,access,limit,steps,status,answer⟩ :=
    decrypt_packet linked s proj.native valid arch hit decoded (data.advance valid decoded proj.input)
      call.pc (by rw [sp]; simp [OnMessagePacket.callSP,OnMessagePacket.saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,arch])
      (by rw [sp]; exact call.aligned) (by rw [ret]; exact even)
      call.args.2.1 host platform copy observation (fun _ => none) 0
  refine ⟨entry,es,final,out,n,path,seen,sys,result,access,limit,steps,status,
    open_outcome valid hit seen proj.map output answer,(decrypt_back abi).resume arch call,
    open_held loan ram,?_⟩
  have third : (final.regs.get? .x3).map id = (start.regs.get? .x3).map id :=
    abi.2.2.2 3 (.inl rfl)
  have fourth : (final.regs.get? .x4).map id = (start.regs.get? .x4).map id :=
    abi.2.2.2 4 (.inr rfl)
  simp only [Option.map_id,id_eq] at third fourth
  exact Prod.ext third fourth

end Discv5.MessageDecrypt.RISCV64
