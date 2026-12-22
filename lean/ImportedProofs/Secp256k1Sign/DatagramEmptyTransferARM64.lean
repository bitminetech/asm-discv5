import ImportedProofs.Secp256k1Sign.DatagramEmptyStartARM64

namespace Discv5.OnDatagram.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (CtrRoutine literalProgram)
open Discv5.Baseline (Address)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Discv5.Copy.ARM64 (Entry Completed)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_perm writeWords_outside)
open Crypto.Baseline (Region)

set_option maxRecDepth 54000
set_option maxHeartbeats 5400000

variable {t u : State} {xs ys : List Copy.ARM64.Observation}

attribute [local irreducible] runDecoded Memory.read8 Memory.read64 normalized

theorem first_resident (h : Completed entered t xs) : Resident t.mem :=
  placed.copy start.first h (by decide +kernel)

theorem first_memory (h : Completed entered t xs) :
    normalize t.mem buffers.scratch = t.mem := by
  rw [normalize,(start.data.copy_from (start.first.result h).1).family]
  exact if_neg (by decide +kernel)

theorem grants {s : State} (r : Resident s.mem) (ctx : incoming s = buffers.scratch) :
    PacketAccess s := by
  have count : Resident (countMem s) := r.store (by rw [ctx];decide +kernel) _
  have size : Resident (sizeMem s) := count.store (by rw [ctx];decide +kernel) _
  have offset : Resident (offsetMem s) := size.store (by rw [ctx];decide +kernel) _
  exact ⟨r.read _ _,r.write (by rw [ctx];decide +kernel),
    count.write (by rw [ctx];decide +kernel),size.write (by rw [ctx];decide +kernel),offset.read _ _⟩

theorem payload (r : Resident t.mem) (pc : t.pc = cpu.pc+72)
    (top : t.sp = cpu.sp-96) (live : t.status = .Running)
    (ctx : incoming t = buffers.scratch) (ev : t.readReg64 .x19 = buffers.event)
    (data : Encoded buffers input t.mem.read8) :
    Entry (toPayload .linuxNode t) := by
  have ok := grants r ctx
  obtain ⟨ip,status,sp,_,_,_,mem,dst,src,len⟩ := packet_effect t ok
  rw [pc,BitVec.add_assoc] at ip
  have eq : offsetMem t = packetMemory t.mem buffers := by
    simp only [offsetMem,sizeMem,countMem,eventLen,ctx,ev,packetMemory,writePrefix,
      BitVec.add_assoc]
    rfl
  have count : (runDecoded packetArgs t |>.readReg64 .x2).toNat = 0 := by
    rw [len,mem,eq,eventLen,ev]
    exact (staged data space.count valid).2
  have call : toPayload .linuxNode t =
      ((runDecoded packetArgs t).writeReg64 .lr ((runDecoded packetArgs t).pc+4)).setPC
        (target .linuxNode cpu.pc .copyPacket) := call_effect .linuxNode .copyPacket cpu.pc _ ip
  have resident : Resident (toPayload .linuxNode t).mem := by
    rw [call]
    change Resident (runDecoded packetArgs t).mem
    rw [mem,eq]
    exact ((r.store (p := buffers.scratch+8080+16) (by decide +kernel) _).store
      (p := buffers.scratch+8080) (by decide +kernel) _).store
      (p := buffers.scratch+8080+8) (by decide +kernel) _
  apply resident.entry
  · rw [call];rfl
  · rw [call];exact status.trans live
  · rw [call];exact sp.trans top
  · rw [call]
    change 0x242510 ≤ ((runDecoded packetArgs t).pc+4).toNat ∧
      ((runDecoded packetArgs t).pc+4).toNat ≤ 0x242604 ∧ ((runDecoded packetArgs t).pc+4).toNat % 4 = 0
    rw [ip]
    decide +kernel
  · rw [call]
    change 0x90000 ≤ ((runDecoded packetArgs t).readReg64 .x1).toNat ∧
      ((runDecoded packetArgs t).readReg64 .x1).toNat +
        ((runDecoded packetArgs t).readReg64 .x2).toNat ≤ 0x90038
    rw [count,src,ev]
    decide +kernel
  · rw [call]
    change ((runDecoded packetArgs t).readReg64 .x0).toNat +
      ((runDecoded packetArgs t).readReg64 .x2).toNat ≤ 0x70000
    rw [count,dst,ctx]
    decide +kernel

theorem next : NextCopy .linuxNode input cpu := by
  intro t xs h
  obtain ⟨copied,pc,sp,running,kept,_⟩ := start.first.result h
  obtain ⟨_,_,_,ptr,ev,_⟩ := entry_shape .linuxNode cpu save
  have ctx : t.readReg64 (.gpr 28) = buffers.scratch :=
    (congrArg (fun q : State => q.readReg64 (.gpr 28)) kept).trans (ptr.trans start.scratch)
  have event : t.readReg64 .x19 = buffers.event :=
    (congrArg (fun q : State => q.readReg64 .x19) kept).trans (ev.trans start.event)
  have r := first_resident h
  have miss : familyWord t ≠ 4#64 := by
    rw [familyWord,ctx,(start.data.copy_from copied).family]
    decide +kernel
  obtain ⟨ip,mem,live,top,regs⟩ := normalize_effect t cpu.pc pc (r.read _ _) (fun eq => (miss eq).elim)
  rw [ctx,first_memory h] at mem
  have resident : Resident (normalized t).mem := mem.symm ▸ r
  have root : incoming (normalized t) = buffers.scratch := (regs 28 (by decide)).trans ctx
  refine ⟨r.read _ _,fun eq => False.elim ((by decide +kernel : input.sender.family ≠ 4#64) eq),
    grants resident root,payload resident ip (top.trans sp) (live.trans running) root
      ((regs 19 (by decide)).trans event) ?_⟩
  rw [mem,← first_memory h]
  exact (space.normalized start.data copied).1

end Discv5.OnDatagram.ARM64.Example
