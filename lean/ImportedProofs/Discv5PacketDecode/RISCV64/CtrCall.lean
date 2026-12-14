import ImportedProofs.Discv5PacketDecode.RISCV64.CtrFetch

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (CallAccess)
open Crypto.Reference (AES128Key ByteList)
open Crypto.AES128CTR.RISCV64 hiding constantRegion
open Crypto.ChaCha20 (atByte)
open Crypto.ARM64.Imported (read8_of_cell)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerPlatform PeerLocalPath VirtualState
  SamePermission PeerWrite)
open Discv5.MessageDecrypt.RISCV64 (child_scoped rebase_platform child_platform child_virtual_state
  restoreRights restored_view restore_permission noLogicalOutsideWrite)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

theorem replay_ctr_wrapper {linked : LinkedImage} {initial q : CPU} {packet : ByteList} {node : NodeId}
    {key : AES128Key} {input : ByteArray}
    (entry : Entry linked initial packet node) (regs : CtrRegisters initial q)
    (readable : CtrReadable linked initial q) (desc : CtrDescriptors q input.size)
    (pc : q.pc = ctrAddress linked) (link : (q.reg 1#5).toNat % 2 = 0)
    (encodedKey : ∀ j : Fin 16, q.mem.read8 (atByte (q.reg 10#5) j.val) = key[j].toBitVec)
    (encodedInput : ∀ j (inside : j < input.size),
      q.mem.read8 (atByte (wrapperSource q) j) = input[j].toBitVec)
    (code : CtrCodeLoaded (ctrAddress linked) q.mem)
    (literals : CtrLiteralsLoaded (ctrAddress linked) q.mem)
    (exec : ∀ r, q.mem.canExec (ctrRegion linked r).base (ctrRegion linked r).bytes = true)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m start : RegisterMachine}
    (observed : ∀ p, layout.observed p → (scope linked initial packet.size).protected p)
    (platform : PeerPlatform layout ordinary start initial)
    (view : VirtualState layout m q) (system : SystemRegistersAgree start m)
    (rights : SamePermission initial q) (metadata : RAMFrame ordinary start m) (tick : Nat) :
    let model := borrowedCtr linked q
    let events := wrapperSuccessEvents model
    ∃ nativeOut,
      CtrScheduledRun (ctrAddress linked) (noLogicalOutsideWrite (scope linked initial packet.size).protected)
        tick model events nativeOut ∧
      events.length ≤ 55 + expandBudget + wrapperXorBudget model ∧
      WrapperSuccessResult model nativeOut key input ∧
      (∀ r : Reg, r = 3#5 ∨ r = 4#5 → nativeOut.reg r = q.reg r) ∧
      (∀ p, ¬ (ctrLoan linked q).exclusive p → nativeOut.mem.read8 p = q.mem.read8 p) ∧
      (∀ group ∈ events, ∀ a ∈ group, CallAccess (ctrLoan linked q) (memoryEvent a)) ∧
      ∀ peers : List (Option (PeerWrite layout ordinary)), peers.length = events.length →
        ∃ final asts, Discv5.SendWhoareyou.RISCV64.ObservedPath layout ordinary model m peers asts final events ∧
          VirtualState layout final (restoreRights q nativeOut) ∧ SystemRegistersAgree m final ∧
          RAMFrame ordinary m final ∧ SamePermission initial (restoreRights q nativeOut) := by
  let model := borrowedCtr linked q
  let loan := ctrLoan linked q
  have child := child_platform (scope := loan) (rebase_platform platform system rights metadata)
  have childView : VirtualState layout m model := child_virtual_state view
  obtain ⟨loaded, constants, codeExec, fetch⟩ := ctr_checked_views code literals exec entry.constAccess.valid
  have childPC : model.pc = wrapperPC (ctrAddress linked) 0 := by
    change q.pc = _
    rw [pc]
    cases linked <;> decide +kernel
  have covers : ∀ p, codeBytes (ctrAddress linked) p → (scope linked initial packet.size).protected p := by
    intro p h
    exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (ctr_code_owned h))))))))
  have capacity : 24 + (wrapperInputCount model).toNat ≤ (wrapperOutputCapacity model).toNat := by
    change 24 + (wrapperInputCount q).toNat ≤ (wrapperOutputCapacity q).toNat
    exact ctr_payload_room desc
  obtain ⟨out, call, bound, result, systemRegs, frame, access, physical⟩ :=
    ctr_wrapper_success_linux (ctr_ready_regions entry regs readable desc) childPC (ctr_base_aligned linked)
      link capacity desc.count.symm encodedKey encodedInput loaded codeExec constants
      (child_scoped loan q) covers (ctr_user_fetch fetch) observed child childView
      (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) tick
  refine ⟨out, call, bound, result, systemRegs, fun p h => (show _ = model.mem.read8 p from read8_of_cell p (frame p h)), access, ?_⟩
  intro peers length
  obtain ⟨final, asts, run, agreement, sys, ram, _⟩ := physical peers length
  exact ⟨final, asts, run, restored_view agreement, sys, ram,
    fun p => (rights p).trans (restore_permission q out p)⟩

end Discv5.PacketDecode.RISCV64
