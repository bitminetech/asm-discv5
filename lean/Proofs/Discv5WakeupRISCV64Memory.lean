import Proofs.Discv5WakeupRISCV64Control
import Proofs.RISCV64LinuxRAMData
import Proofs.Discv5BucketRISCV64Spills

namespace Discv5.Wakeup.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement view patchWord OrdinaryWordWrite virtualWordWrite)

set_option maxRecDepth 23000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

private theorem read_vmem {s : Machine} (reg : regidx) (pointer offset : Address) (width : Nat)
    (source : (rX_bits reg).run s = .ok pointer s)
    (unmasked : (transform_effective_address (.Virtaddr (pointer + offset)) (.Load .Data)).run s =
      .ok (.Virtaddr (pointer + offset)) s)
    (value : BitVec (8*width))
    (read : (vmem_read_addr (.Virtaddr (pointer + offset)) width (.Load .Data) false false false).run s =
      .ok (.Ok value) s) :
    (vmem_read reg offset width (.Load .Data) false false false).run s = .ok (.Ok value) s := by
  have addr : (get_transformed_data_addr reg offset (.Load .Data) width).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (pointer + offset))) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, source, unmasked]
  simp only [EStateM.run] at addr read
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map,
    EStateM.run, bind, EStateM.bind, pure, EStateM.pure, addr, read]

theorem load_word {p : Placement} {initial s : Machine} {base : Address}
    (entry : FrameEntry p initial base) (frame : Frame p initial s) (reg : regidx) (pointer off : Address)
    (source : (rX_bits reg).run s = .ok pointer s)
    (span : Span (Discv5.Bucket.RISCV64.stack initial) (pointer + off) 8 ∨
      Span (timerDescriptor initial) (pointer + off) 8 ∨ Span (timerState p initial) (pointer + off) 8)
    (aligned : (pointer + off).toNat % 8 = 0) :
    (vmem_read reg off 8 (.Load .Data) false false false).run s =
      .ok (.Ok (readWord p s (pointer + off))) s := by
  have first : CanRead p initial (pointer + off) := by
    rcases span with stk | desc | timers
    · exact .inl (by simpa using stk 0 (by decide))
    · exact .inr (.inl (by simpa using desc 0 (by decide)))
    · exact .inr (.inr (by simpa using timers 0 (by decide)))
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.platform.dataProfile s frame.stable
  have user := (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have ram := (entry.platform.readWord s frame.stable _ span aligned).ordinary
  exact read_vmem reg pointer off 8 source (entry.platform.readAddress s frame.stable _ first) _
    (Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode atStatus mprv user translation ram aligned)

theorem load_byte {p : Placement} {initial s : Machine} {base : Address}
    (entry : FrameEntry p initial base) (frame : Frame p initial s) (reg : regidx) (pointer off : Address)
    (source : (rX_bits reg).run s = .ok pointer s) (inside : (timerState p initial).Contains (pointer + off)) :
    (vmem_read reg off 1 (.Load .Data) false false false).run s =
      .ok (.Ok ((view p s).byteAt (pointer + off))) s := by
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.platform.dataProfile s frame.stable
  have user := (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have ram := (entry.platform.readByte s frame.stable _ inside).ordinary
  exact read_vmem reg pointer off 1 source (entry.platform.readAddress s frame.stable _ (.inr (.inr inside))) _
    (byte_vmem_from_RAM status mode atStatus mprv user translation ram)

private theorem execute_byte_load {s t : Machine} (imm : BitVec 12) (src dst : regidx) (value : BitVec 8)
    (grant : (vmem_read src (imm.signExtend 64) 1 (.Load .Data) false false false).run s =
      .ok (.Ok value) s)
    (written : (wX_bits dst (value.zeroExtend 64)).run s = .ok () t) :
    (execute_LOAD imm src dst true 1).run s = .ok (.Retire_Success ()) t := by
  have checkWidth : ((LeanRV64D.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD,run_bind,show sign_extend (m:=64) imm = imm.signExtend 64 from rfl]
  erw [checkWidth]
  dsimp only
  erw [grant]
  dsimp only
  simp only [run_bind,RETIRE_SUCCESS]
  erw [show extend_value true value = value.zeroExtend 64 from rfl,written]
  rfl

theorem Cursor.wordAt {p : Placement} {initial s : Machine} {base : Address} {i j : Index}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base i s) (dst src : Gpr)
    (pointer : Address) (imm : BitVec 12)
    (known : src.read (prepared base i s) = some pointer)
    (opcode : (siteAt i).scalar = .LOAD (imm, .Regidx src.number, .Regidx dst.number, false, 8))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (whereRead : datum s (.Regidx src.number) = pointer)
    (span : Span (Discv5.Bucket.RISCV64.stack initial) (pointer + imm.signExtend 64) 8 ∨
      Span (timerDescriptor initial) (pointer + imm.signExtend 64) 8 ∨
      Span (timerState p initial) (pointer + imm.signExtend 64) 8)
    (aligned : (pointer + imm.signExtend 64).toNat % 8 = 0) :
    let address := pointer + imm.signExtend 64
    let t := writeAdvance base i s dst (readWord p s address) (sitePC base j)
    Replay base (link initial) s [event base i address] t ∧ Cursor p initial base j t := by
  refine cursor.writeAt entry dst _ _ ?_ next ?_
  · let ready := prepared base i s
    have frame : Frame p initial ready := cursor.frame.put .nextPC _ rfl
    have read := load_word entry frame (.Regidx src.number) pointer (imm.signExtend 64)
      (src.run_read ready _ known) span aligned
    rw [opcode]
    exact Discv5.Action.RISCV64.execute_word_load imm _ _ _ read (dst.run_write ready _)
  · simp [observed, event, effectiveAddress, opcode, whereRead]

theorem Cursor.byteAt {p : Placement} {initial s : Machine} {base : Address} {i j : Index}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base i s) (dst src : Gpr)
    (pointer : Address) (imm : BitVec 12)
    (known : src.read (prepared base i s) = some pointer)
    (opcode : (siteAt i).scalar = .LOAD (imm, .Regidx src.number, .Regidx dst.number, true, 1))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (whereRead : datum s (.Regidx src.number) = pointer)
    (owned : (timerState p initial).Contains (pointer + imm.signExtend 64)) :
    let address := pointer + imm.signExtend 64
    let t := writeAdvance base i s dst (((view p s).byteAt address).zeroExtend 64) (sitePC base j)
    Replay base (link initial) s [event base i address] t ∧ Cursor p initial base j t := by
  refine cursor.writeAt entry dst _ _ ?_ next ?_
  · let ready := prepared base i s
    have frame : Frame p initial ready := cursor.frame.put .nextPC _ rfl
    have read := load_byte entry frame (.Regidx src.number) pointer (imm.signExtend 64)
      (src.run_read ready _ known) owned
    rw [opcode]
    exact execute_byte_load imm _ _ _ read (dst.run_write ready _)
  · simp [observed, event, effectiveAddress, opcode, whereRead]

private theorem store_vmem {s : Machine} {address pointer offset physical : Address}
    (reg : regidx) (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (src : (rX_bits reg).run s = .ok pointer s) (addressAt : pointer + offset = address) (word : Address) :
    (vmem_write reg offset 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  have unmasked := ram.unmasked
  have writes := virtualWordWrite ram aligned word
  simp only [EStateM.run] at src unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, src, unmasked, writes, addressAt,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

private theorem run_store {s : Machine} {address pointer physical word : Address} (src dst : regidx)
    (imm : BitVec 12) (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (baseReg : (rX_bits dst).run s = .ok pointer s) (addressAt : pointer + sign_extend (m := 64) imm = address)
    (source : (rX_bits src).run s = .ok word s) :
    (execute_STORE imm src dst 8).run s = .ok (.Retire_Success ()) (patchWord s physical word) := by
  have writes := store_vmem dst ram aligned baseReg addressAt word
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, source]
  erw [low, writes]
  rfl

def storeAdvance (p : Placement) (base : Address) (i : Index) (s : Machine) (addr val next : Address) : Machine :=
  put (patchWord (prepared base i s) (p.physical addr) val) .PC next

theorem Cursor.storeAt {p : Placement} {initial s : Machine} {base : Address} {i j : Index}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base i s) (source pointer : Gpr)
    (word address : Address) (imm : BitVec 12)
    (baseReg : pointer.read (prepared base i s) = some address)
    (dataReg : source.read (prepared base i s) = some word)
    (opcode : (siteAt i).scalar = .STORE (imm, .Regidx source.number, .Regidx pointer.number, 8))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (whereWrite : datum s (.Regidx pointer.number) = address)
    (owned : ∀ k < 8, CanWrite p initial (address + imm.signExtend 64 + BitVec.ofNat 64 k))
    (aligned : (address + imm.signExtend 64).toNat % 8 = 0) :
    let addr := address + imm.signExtend 64
    let t := storeAdvance p base i s addr word (sitePC base j)
    Replay base (link initial) s [event base i addr] t ∧ Cursor p initial base j t := by
  let ready := prepared base i s
  let addr := address + imm.signExtend 64
  let saved := patchWord ready (p.physical addr) word
  have frame : Frame p initial ready := cursor.frame.put .nextPC _ rfl
  have allowed := entry.platform.writeWord ready frame.stable _ owned aligned
  have effect : (executeScalar (siteAt i).scalar).run ready = .ok (.Retire_Success ()) saved := by
    rw [opcode]
    exact run_store _ _ imm allowed aligned (pointer.run_read ready _ baseReg) rfl (source.run_read ready _ dataReg)
  have registers : saved.regs = ready.regs := Discv5.Bucket.RISCV64.word_regs _ _ _
  have successor : saved.regs.get? .nextPC = some (sitePC base j) := by
    rw [registers]
    exact (read_put _ _ _).trans (congrArg some (adjacent base i j next))
  have step := cursor.one entry effect _ successor
  have observation : observed s (sitePC base i) (siteAt i) = event base i addr := by
    simp [observed, event, effectiveAddress, opcode, whereWrite, addr]
  rw [observation] at step
  exact ⟨step, (frame.write entry owned aligned).put .PC _ rfl, read_put _ _ _⟩

end Discv5.Wakeup.RISCV64
