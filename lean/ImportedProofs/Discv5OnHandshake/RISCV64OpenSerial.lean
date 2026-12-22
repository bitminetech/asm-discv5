import Equal.Discv5MessageDecryptRISCV64
import ImportedProofs.Discv5OnHandshake.Handoff
import ImportedProofs.Discv5OnHandshake.RISCV64OpenEntry

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open SendMessage (Layout)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.OnHandshake (readKey packetList Decoded Encrypted Outcome attempt outcome)

set_option maxRecDepth 38000
set_option maxHeartbeats 3500000

/-- The linker's two Linux images use different text addresses. -/
def handshakeAddress : LinkedImage → Addr
  | .runner => 0x48d10
  | .node => 0x44ad0

theorem handshake_link (linked : LinkedImage) :
    OnHandshake.RISCV64.childPC (handshakeAddress linked) .message_decrypt =
      wrappedAddress linked := by
  cases linked <;> decide +kernel

theorem decrypt_handshake (linked : LinkedImage) (s : CPU)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {start : RegisterMachine}
    {placement : Placement} (view : VirtualState layout start s)
    {l : Layout} {i : OnHandshake.Input} {d : SendMessage.Input} {k : SessionKeys} {off : Nat} {q : OnHandshake.Pointers}
    (valid : l.Valid d) (arch : l.isa = .riscv64)
    (work : q.work = l.scratch.base) (decoded : Decoded i)
    (data : Encrypted l i off k s.mem)
    (pc : start.regs.get? .PC = some
      (OnHandshake.RISCV64.childPC (handshakeAddress linked) .message_decrypt))
    (sp : (s.reg 2) = l.sp - 112#64)
    (aligned : (s.reg 2).toNat % 16 = 0)
    (returnOk : (s.reg 1).toNat % 2 = 0)
    (args : OnHandshake.RISCV64.Arguments q start .openMessage)
    (host : HandshakeOpenHost linked s l (packetList i off))
    (platform : PeerPlatform layout ordinary start s)
    (copy : CopyDeployment layout ordinary placement linked s start)
    (observation : ∀ p, layout.observed p →
      (parentScope linked s (packetList i off) 1304).protected p)
    (peers : PeerPlan layout ordinary) (tick : Nat) :
    NativeEntry layout ordinary placement linked s start (packetList i off) i.header (readKey k) 1304 ∧
    ∃ events final out n,
      WholeRun layout ordinary linked s (packetList i off) i.header (readKey k) 1304
        start peers tick events final ∧
      VirtualState layout final out ∧ SystemRegistersAgree start final ∧ RAMFrame ordinary start final ∧
      FinalResult linked s out (packetList i off) i.header (readKey k) 1304 ∧
      MachineABI start final ∧
      BoundedAccess (parentScope linked s (packetList i off) 1304) events ∧
      n ≤ wrapperBudget (packetList i off) i.header ∧
      RetirementPath layout ordinary start (peerSpan peers tick n) final ∧
      final.regs.get? .x10 = some (out.reg 10) ∧
      Outcome l i k (out.reg 10) out.mem := by
  obtain ⟨head,key,source,dest⟩ := OnHandshake.RISCV64.logical_args work args view
  rw [handshake_link,view.regs.pc] at pc
  have parent := handshake_open_entry linked s valid arch decoded data (Option.some.inj pc)
    sp aligned returnOk head key source dest host
  have entry : NativeEntry layout ordinary placement linked s start (packetList i off)
      i.header (readKey k) 1304 := ⟨parent,platform,view,copy,observation⟩
  obtain ⟨events,final,out,run,seen,sys,ram,result⟩ := execute_wrapper entry peers tick
  obtain ⟨n,limit,steps⟩ := whole_retirements run
  refine ⟨entry,events,final,out,n,run,seen,sys,ram,result,machine_abi view seen result.abi,
    whole_borrows parent run,limit,steps,?_,outcome valid decoded result.status ?_⟩
  · simpa only [Option.map_id] using
      (show (final.regs.get? .x10).map id = some (out.reg 10) from seen.regs.gprs 10)
  · intro bytes eq
    have encoded := (result.value bytes eq).2.2
    rw [messageBuffer,dest] at encoded
    exact encoded

end Discv5.MessageDecrypt.RISCV64
