import ImportedProofs.Discv5OnHandshake.RISCV64Back
import ImportedProofs.Discv5OnMessagePacket.RISCV64OpenHeld
import ImportedProofs.Discv5OnMessagePacket.RISCV64Projection
import ImportedProofs.Discv5PacketEncode.RISCV64Platform

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open SendMessage (Layout)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.OnHandshake (readKey packetList Decoded Encrypted Outcome attempt outcome)

open OnMessagePacket (Retained OpenKeep)
open OnHandshake.RISCV64 (AtChild Resume childPC targetChild sitePC resumeSite decrypt_back projected_regs)
open OnMessagePacket.RISCV64 (Projection)
open PacketEncode.RISCV64 (fixedRegs ramView)

set_option maxRecDepth 38000
set_option maxHeartbeats 2500000

theorem handshake_open (linked : LinkedImage) (s : CPU)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {start : RegisterMachine}
    {placement : Placement} {p : Discv5.Bucket.RISCV64.Placement}
    {l : Layout} {i : OnHandshake.Input} {d : SendMessage.Input} {k : SessionKeys} {off : Nat} {q : OnHandshake.Pointers}
    (proj : Projection p l layout start s)
    (call : AtChild (handshakeAddress linked) l q .openMessage start)
    (valid : l.Valid d) (arch : l.isa = .riscv64)
    (work : q.work = l.scratch.base) (decoded : Decoded i)
    (data : Encrypted l i off k (ramView p start))
    (even : (sitePC (handshakeAddress linked) (resumeSite .openMessage)).toNat % 2 = 0)
    (host : HandshakeOpenHost linked s l (packetList i off))
    (platform : PeerPlatform layout ordinary start s)
    (copy : CopyDeployment layout ordinary placement linked s start)
    (observation : ∀ q, layout.observed q →
      (parentScope linked s (packetList i off) 1304).protected q)
    (output : ∀ q, l.plaintext.Contains q → layout.observed q)
    (loan : ∀ q, Retained l q → ¬l.plaintext.Contains q → ¬ordinary (p.physical q)) :
    NativeEntry layout ordinary placement linked s start (packetList i off) i.header (readKey k) 1304 ∧
    ∃ events final out n,
      WholeRun layout ordinary linked s (packetList i off) i.header (readKey k) 1304
        start (fun _ => none) 0 events final ∧
      VirtualState layout final out ∧ SystemRegistersAgree start final ∧
      FinalResult linked s out (packetList i off) i.header (readKey k) 1304 ∧
      BoundedAccess (parentScope linked s (packetList i off) 1304) events ∧
      n ≤ wrapperBudget (packetList i off) i.header ∧
      RetirementPath layout ordinary start (peerSpan (fun _ => none) 0 n) final ∧
      final.regs.get? .x10 = some (out.reg 10) ∧
      Outcome l i k (out.reg 10) (ramView p final) ∧
      Resume (handshakeAddress linked) l q .openMessage final ∧
      OpenKeep l (ramView p start) (ramView p final) ∧ fixedRegs final = fixedRegs start := by
  obtain ⟨_,sp,ret⟩ := projected_regs proj call
  obtain ⟨entry,es,final,out,n,path,seen,sys,ram,result,abi,access,limit,steps,status,answer⟩ :=
    decrypt_handshake linked s proj.native valid arch work decoded (data.advance valid decoded proj.input)
      call.pc (by rw [sp]; simp [OnMessagePacket.callSP,OnMessagePacket.saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,arch])
      (by rw [sp]; exact call.aligned) (by rw [ret]; exact even)
      call.args.2 host platform copy observation (fun _ => none) 0
  refine ⟨entry,es,final,out,n,path,seen,sys,result,access,limit,steps,status,
    answer.transfer ⟨(OnHandshake.decrypt_regions valid).destination.1,?_⟩,(decrypt_back abi).resume arch call,
    open_held loan ram,?_⟩
  · intro a h
    have eq := seen.ram a (output a h)
    rw [← proj.map] at eq
    exact eq
  have third : (final.regs.get? .x3).map id = (start.regs.get? .x3).map id :=
    abi.2.2.2 3 (.inl rfl)
  have fourth : (final.regs.get? .x4).map id = (start.regs.get? .x4).map id :=
    abi.2.2.2 4 (.inr rfl)
  simp only [Option.map_id,id_eq] at third fourth
  exact Prod.ext third fourth

end Discv5.MessageDecrypt.RISCV64
