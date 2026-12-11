import ImportedProofs.Discv5HashRISCV64.KeccakSchedule
import Proofs.Keccak256.RISCV64Equal

namespace Discv5.Hash.RISCV64

open Crypto
open Crypto.RISCV64 (Addr CPU Access MemorySchedule memoryEvent Width)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength read_bound exec_bound write_bound logicalMemory logicalPermission logical_perm)
open Crypto.Keccak256.RISCV64
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset memoryBytes32 read8_of_cell allPerm_true_iff)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Baseline
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

open private body_decoded trace_bound from Proofs.Keccak256.RISCV64Equal

structure KeccakVirtualCall (base : Addr) where
  cpu : CPU
  message : Crypto.Reference.ByteList
  extent : Nat
  authority : Authority
  caller : MemoryEntry base cpu message extent authority

def KeccakVirtualCall.memory {base : Addr} (call : KeccakVirtualCall base) : Crypto.Keccak256.CallMemory :=
  callMemory base call.cpu call.extent

def KeccakVirtualCall.view {base : Addr} (call : KeccakVirtualCall base) : CPU :=
  logicalState call.memory call.message call.cpu

def KeccakVirtualCall.code {base : Addr} (call : KeccakVirtualCall base) : List Op :=
  callCode body call.message.bytes

structure KeccakVirtualResult {base : Addr} (call : KeccakVirtualCall base) (out : CPU) : Prop where
  status : out.reg 10#5 = BitVec.ofNat 64 (Crypto.Reference.keccak256 call.message).1
  returns : out.pc = call.cpu.reg 1#5
  sp : out.reg 2#5 = call.cpu.reg 2#5
  abi : ∀ r ∈ Crypto.Keccak256.RISCV64.savedRegisters, out.reg r = call.cpu.reg r
  digest : memoryBytes32 out.mem (call.cpu.reg 11#5) =
    (Crypto.Reference.keccak256 call.message).2.map UInt8.toBitVec
  preservesBorrowed : ∀ p, call.memory.scope.protected p →
    ¬call.memory.frame.Contains p → ¬call.memory.digest.Contains p → out.mem.read8 p = call.cpu.mem.read8 p

private theorem scheduled_run_deterministic {P : Addr → Prop} {schedule : MemorySchedule P}
    (same : ∀ tick s, schedule.advance tick s = s.mem)
    {base tick s code events out}
    (path : ScheduledExecution base schedule tick s code events out) :
    out = runRoundCode code s := by
  induction path with
  | nil => rfl
  | @step tick s out op code events replay grant rest ih =>
    have memory : s.write (schedule.advance tick s) = s := by
      rw [same]
      cases s
      rfl
    rw [memory] at ih
    exact ih

theorem actual_keccak_call {base : Addr} {layout : TranslatedMemory} {ordinary : Addr → Prop} {m : RegisterMachine}
    (call : KeccakVirtualCall base)
    (schedule : MemorySchedule call.memory.scope.protected)
    (platform : VirtualKeccakPlatform schedule layout ordinary m call.view)
    (view : VirtualState layout m call.view) :
    ∃ out final events, VirtualKeccakTrace layout schedule platform.physical 0 call.code.length m call.view events final out ∧
      events.length ≤ 2 * call.code.length ∧ KeccakVirtualResult call out ∧
      (∀ e ∈ events, CallAccess call.memory.scope (memoryEvent e)) ∧
      events = observations call.code call.view ∧ VirtualState layout final out ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧ NativeEffects m final ∧
      ((∀ tick s, schedule.advance tick s = s.mem) →
        ∀ p, ¬call.memory.frame.Contains p → ¬call.memory.digest.Contains p →
          out.mem.read8 p = call.cpu.mem.read8 p) := by
  obtain ⟨loaded, protectedImage, exec⟩ := logical_image call.caller
  have lowered :=
    native_call_from_permissions body_decoded call.view call.message (logical_call_entry call.caller)
      loaded protectedImage (logical_grants call.caller body_decoded)
  rcases lowered with ⟨run, _, status, sp, regs, digest, outside⟩
  have grants : ScopedPermissions call.memory.scope call.view.mem :=
    ⟨fun _ h => call.caller.memory.read_protected (read_bound h),
      fun _ h => .inl (.inr (exec_bound h)), fun _ h => write_bound h⟩
  obtain ⟨out, actual, agreement⟩ := run.scheduled_borrowed grants exec schedule
  have extent : byteLength instructions + 2 ≤ call.memory.image.bytes := by
    change byteLength instructions + 2 ≤ 0x620
    decide +kernel
  have imageByte (j : Nat) (h : j < byteLength instructions + 2) :
      call.memory.image.Contains (base + BitVec.ofNat 64 j) :=
    caller_region_contains_offset call.memory.image call.caller.memory.imageValid j (Nat.lt_of_lt_of_le h extent)
  have executable : call.view.mem.canExec base (byteLength instructions + 2) = true := by
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j hj
    change ((logicalMemory call.memory call.message call.cpu.mem).perm _).x = true
    rw [logical_perm]
    simp [logicalPermission, imageByte j hj, Arm64.Perm.rx]
  obtain ⟨final, trace, mapped, stable, framed, effects⟩ :=
    execute_virtual_keccak actual platform (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _)
      view loaded protectedImage executable (fun j h => Or.inl (Or.inr (imageByte j h)))
  have reg (r : Crypto.RISCV64.Reg) : out.reg r = (runRoundCode call.code call.view).reg r := by
    unfold CPU.reg
    rw [← agreement.registers]
    rfl
  have returns := return_pc body call.message call.view regs call.caller.linkAligned
  refine ⟨out, final, observations call.code call.view, trace, trace_bound _ _,
    ⟨(reg _).trans status, agreement.pc.symm.trans returns, (reg _).trans sp,
      fun r kept => (reg _).trans (regs r kept), ?_, ?_⟩,
    run.borrowed_accesses grants, rfl, mapped, stable, framed, effects, ?_⟩
  · change memoryBytes32 out.mem (call.view.reg 11#5) =
      (EthLib.Cryptography.Hash.Keccak.keccak256 call.message.bytes).map UInt8.toBitVec
    rw [← digest]
    apply Vector.ext
    intro i hi
    have inside := caller_region_contains_offset call.memory.digest call.caller.memory.digestValid i hi
    simp only [memoryBytes32, Vector.getElem_ofFn]
    exact read8_of_cell _ (agreement.memory _ (.inr (.inl inside))).symm
  · intro p held offFrame offDigest
    have dead := caller_outside_delta call.memory.frame call.caller.memory.frameValid p offFrame
    have untouched := caller_outside_delta call.memory.digest call.caller.memory.digestValid p offDigest
    exact (read8_of_cell _ ((agreement.memory p held).symm.trans (outside p dead untouched))).trans rfl


  · intro same p offFrame offDigest
    have exactResult := scheduled_run_deterministic same actual
    rw [exactResult]
    have dead := caller_outside_delta call.memory.frame call.caller.memory.frameValid p offFrame
    have untouched := caller_outside_delta call.memory.digest call.caller.memory.digestValid p offDigest
    exact (read8_of_cell _ (outside p dead untouched)).trans rfl

theorem actual_keccak_physical {base : Addr} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m : RegisterMachine} (call : KeccakVirtualCall base)
    (platform : PeerPlatform layout ordinary m call.view)
    (physical : Nat → Option (PeerWrite layout ordinary))
    (view : VirtualState layout m call.view) :
    ∃ out final events,
      VirtualKeccakTrace layout (identitySchedule call.memory.scope.protected) physical 0 call.code.length m call.view events final out ∧
      events.length ≤ 2 * call.code.length ∧ KeccakVirtualResult call out ∧
      (∀ e ∈ events, CallAccess call.memory.scope (memoryEvent e)) ∧
      events = observations call.code call.view ∧ VirtualState layout final out ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧ NativeEffects m final ∧
      (∀ p, ¬ call.memory.frame.Contains p → ¬ call.memory.digest.Contains p →
        out.mem.read8 p = call.cpu.mem.read8 p) := by
  let supported := VirtualKeccakPlatform.ofPhysical (P := call.memory.scope.protected) platform physical
  obtain ⟨out,final,events,trace,steps,result,permitted,eventsEq,mapped,stable,frame,effects,outside⟩ :=
    actual_keccak_call call (identitySchedule _) supported view
  exact ⟨out,final,events,trace,steps,result,permitted,eventsEq,mapped,stable,frame,effects,outside (fun _ _ => rfl)⟩

theorem keccak_public_view {base : Addr} (left right : KeccakVirtualCall base)
    (publicInputs : SamePublicCall left.cpu right.cpu left.message right.message) :
    observations left.code left.view = observations right.code right.view := by
  have projected : SamePublicCall left.view right.view left.message right.message :=
    ⟨publicInputs.stack, publicInputs.input, publicInputs.output, publicInputs.link,
      publicInputs.offset, publicInputs.count⟩
  exact call_public body_decoded left.view right.view left.message right.message
    (logical_call_entry left.caller) (logical_call_entry right.caller) projected

#print axioms keccak_public_view
#print axioms actual_keccak_call

end Discv5.Hash.RISCV64
