import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentSchedule

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (AES128Key ByteList)
open Crypto.HMACSHA256 (EncodedByteList regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerLocalPath PeerWrite SamePermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

structure FinalResult (linked : LinkedImage) (s out : CPU) (packet : ByteList)
    (header : Header) (key : AES128Key) (capacity : Nat) : Prop where
  abi : RestoredABI s out
  permissions : SamePermission s out
  status : out.reg 10#5 = BitVec.ofNat 64 (openMessage packet.bytes header key capacity).1
  value : ∀ v, (openMessage packet.bytes header key capacity).2 = some v →
    v.WellFormed ∧ v.size ≤ capacity ∧ EncodedByteList out.mem (messageBuffer s capacity).base v
  frame : ∀ p, (parentScope linked s packet capacity).protected p → ¬(wrapperStack s).Contains p →
     (¬(messageBuffer s capacity).Contains p ∨ (openMessage packet.bytes header key capacity).2 = none) →
     out.mem.read8 p = s.mem.read8 p

theorem save_outside_stack {linked : LinkedImage} {s : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat} (entry : ParentEntry linked s packet header key capacity)
    (p : Addr) (off : ¬(wrapperStack s).Contains p) : (saveMemory s).read8 p = s.mem.read8 p := by
  have outside : ¬(saveBuffer s).Contains p := fun hit =>
    off (regionSlice_inside _ 1600 104 entry.stackAccess.valid (by decide : 1600 + 104 ≤ 3024) p hit)
  have apart := caller_outside_delta _ (save_buffer_valid entry) p outside
  rw [(stack_geometry s).1] at apart
  exact read8_of_cell _ (writeWords_outside _ _ _ 13 p apart)

theorem run_short_tail {linked : LinkedImage} {s g : CPU} {packet : ByteList} {header : Header}
    {key : AES128Key} {capacity : Nat} (entry : ParentEntry linked s packet header key capacity)
    (gate : ParentGate linked s (guardEntry linked s) g packet header)
    (short : (sealed packet.bytes header).size < 17)
    (reserved : ∀ r, r = 3#5 ∨ r = 4#5 → g.reg r = s.reg r) {layout : TranslatedMemory}
    {ordinary : Addr → Prop} {start m : RegisterMachine}
    (platform : PeerPlatform layout ordinary start s) (view : VirtualState layout m g)
    (sys : SystemRegistersAgree start m) (permission : SamePermission s g) (ram : RAMFrame ordinary start m)
    (schedule : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) :
    ∃ rejected mid final logicalMid out,
      ScheduledLocal layout ordinary linked (wrappedAddress linked) m [schedule tick]
        [rejectStatusSite linked] (wrapperObservations g [rejectStatusSite linked]) rejected ∧
      ScheduledLocal layout ordinary linked (wrappedAddress linked) rejected (peerSpan schedule (tick+1) 14)
        (restore linked) (wrapperObservations (restoreRights s (rejectStatus.step g)) (restore linked)) mid ∧
      ScheduledLocal layout ordinary linked (wrappedAddress linked) mid [schedule (tick+15)] [finalReturnSite linked]
        (wrapperObservations logicalMid [finalReturnSite linked]) final ∧
      VirtualState layout final out ∧ SystemRegistersAgree start final ∧ RAMFrame ordinary start final ∧
      FinalResult linked s out packet header key capacity := by
  obtain ⟨path, ready, status, mem⟩ := short_status (key := key) (capacity := capacity) gate short permission reserved
  obtain ⟨rejected, step, projected, sys₁, ram₁⟩ :=
    path.scheduled platform view sys permission ram [schedule tick] rfl
  obtain ⟨u,out,mid,final,running,ending,exited,sys₂,ram₂,abi,ret,bytes,perms⟩ :=
    run_return entry ready platform (restored_view projected) (sys.trans sys₁) (ram.trans ram₁) schedule (tick+1)
  refine ⟨rejected,mid,final,u,out,step,running,ending,exited,sys₂,ram₂,abi,perms,ret.trans status,?_,?_⟩
  · intro v
    rw [openMessage_short key capacity short]
    intro impossible; cases impossible
  · intro p _ off _
    rw [bytes]
    change (rejectStatus.step g).mem.read8 p = _
    rw [mem]
    exact save_outside_stack entry p off

#print axioms run_short_tail
end Discv5.MessageDecrypt.RISCV64
