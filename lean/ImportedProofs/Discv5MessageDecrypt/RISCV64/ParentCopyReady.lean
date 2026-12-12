import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentOpenReady
import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentPeers

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Reference (AES128Key ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerLocalPath PeerWrite SamePermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

structure CopyReady (linked : LinkedImage) (initial g args : CPU) (packet : ByteList) (header : Header) : Prop where
  path : LogicalLocalPath linked (wrappedAddress linked) g (beforeCopy linked) args
  pc : args.pc = callPC linked .copy
  stack : args.reg 2#5 = privateStack initial
  destination : args.reg 10#5 = (sealedBuffer initial).base + 24#64
  source : args.reg 11#5 = initial.reg 12#5 + initial.mem.read64 (initial.reg 12#5 + 8#64) +
    initial.mem.read64 (initial.reg 10#5 + 544#64)
  length : (args.reg 12#5).toNat = (sealed packet.bytes header).size
  mem : args.mem = sealedHeaderMemory g
  payload : ∀ i : Fin (sealed packet.bytes header).size,
    args.mem.read8 (args.reg 11#5 + BitVec.ofNat 64 i.val) = (sealed packet.bytes header)[i.val]!.toBitVec
  loaded : WrapperLoaded linked (wrappedAddress linked) args.mem
  executable : args.mem.canExec (wrappedAddress linked) extent = true
  outerFrame : ∀ p, ¬(wrapperStack initial).Contains p → args.mem.read8 p = initial.mem.read8 p
  saveFrame : ∀ p, (saveBuffer initial).Contains p → args.mem.read8 p = (saveMemory initial).read8 p
  hdr : args.reg 9#5 = initial.reg 10#5
  key : args.reg 18#5 = initial.reg 11#5
  out : args.reg 20#5 = initial.reg 13#5
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → args.reg r = g.reg r

theorem copy_prepare_ready {linked : LinkedImage} {s t g : CPU} {packet : ByteList} {header : Header}
    {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) (gate : ParentGate linked s t g packet header)
    (enough : 17 ≤ (sealed packet.bytes header).size) :
    CopyReady linked s g (copyPreparation linked g) packet header := by
  let args := copyPreparation linked g
  have path := copy_prepare_executed entry gate enough
  obtain ⟨pc, sp, dst, src, count, mem⟩ := copy_prepare_fields linked g
  obtain ⟨srcEq, bytes⟩ := copy_source_encoding entry gate
  have pos : g.pc = wrappedAddress linked + 68#64 :=
    by simpa only [if_neg (Nat.not_lt_of_ge enough)] using gate.taken
  have callPC : args.pc = callPC linked .copy := by
    rw [show args.pc = _ from pc, pos, BitVec.add_assoc]
    cases linked <;> rfl
  have target : args.reg 10#5 = (sealedBuffer s).base + 24#64 := by
    rw [show args.reg 10#5 = _ from dst, (stack_geometry s).2.1, gate.sp, BitVec.add_assoc]
    rfl
  obtain ⟨loaded, executable⟩ := path.keeps_wrapper_image gate.loaded gate.executable
  refine ⟨path, callPC, sp.trans gate.sp, target, srcEq, ?_, mem, bytes, loaded, executable, ?_, ?_,
    (copy_prep_keeps_registers linked g (9#5) (by decide) (by decide) (by decide) (by decide) (by decide)).trans gate.header,
    (copy_prep_keeps_registers linked g (18#5) (by decide) (by decide) (by decide) (by decide) (by decide)).trans gate.key,
    (copy_prep_keeps_registers linked g (20#5) (by decide) (by decide) (by decide) (by decide) (by decide)).trans gate.message,
    ?_⟩
  · rw [show args.reg 12#5 = _ from count]
    exact gate.count
  · intro p outside
    exact read8_of_cell p (before_copy_outer_frame entry gate p outside)
  · intro p kept
    exact read8_of_cell p (copy_prepare_cell_frame entry gate p
      (fun hit => sealed_separate_saves entry p ⟨kept, hit⟩))
  · intro r hit
    rcases hit with rfl | rfl <;> exact copy_prep_keeps_registers linked g _ (by decide) (by decide)
      (by decide) (by decide) (by decide)

#print axioms copy_prepare_ready
end Discv5.MessageDecrypt.RISCV64
