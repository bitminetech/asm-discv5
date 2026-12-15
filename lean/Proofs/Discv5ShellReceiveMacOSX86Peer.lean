import Proofs.Discv5ShellReceiveMacOSX86EndpointPeer
import Proofs.Discv5ShellReceiveMacOSX86Access

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellSend.X86_64.Linux (patchMemory patch_readN patch_writeN)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

inductive LocalForm : Op → Prop
  | load (size : Size) (target : GPR) (ea : Ea) : LocalForm (.mov size (.reg target) (.mem ea))
  | storeReg (size : Size) (ea : Ea) (source : GPR) : LocalForm (.mov size (.mem ea) (.reg source))
  | storeImm (size : Size) (ea : Ea) (value : Val) : LocalForm (.mov size (.mem ea) (.imm value))
  | moveReg (size : Size) (target source : GPR) : LocalForm (.mov size (.reg target) (.reg source))
  | moveImm (size : Size) (target : GPR) (value : Val) : LocalForm (.mov size (.reg target) (.imm value))
  | zeroExtend (target : GPR) (ea : Ea) : LocalForm (.movx .zero .d .w target (.mem ea))
  | branch (c : Cc) (disp : Val) : LocalForm (.jcc c disp)
  | jump (disp : Val) : LocalForm (.jmp (.rel disp))
  | pointerJump (ea : Ea) : LocalForm (.jmp (.indirect (.mem ea)))
  | addr (size : Size) (target : GPR) (ea : Ea) : LocalForm (.lea size target ea)
  | compareLoad (size : Size) (target : GPR) (ea : Ea) : LocalForm (.bin .cmp size (.reg target) (.mem ea))
  | compareImm (size : Size) (ea : Ea) (value : Val) : LocalForm (.bin .cmp size (.mem ea) (.imm value))
  | condLoad (c : Cc) (size : Size) (target : GPR) (ea : Ea) : LocalForm (.cmov c size target (.mem ea))
  | setCond (c : Cc) (target : GPR) : LocalForm (.setcc c (.reg target))
  | binaryRegs (kind : BinKind) (size : Size) (target source : GPR) :
      LocalForm (.bin kind size (.reg target) (.reg source))
  | binaryImm (kind : BinKind) (size : Size) (target : GPR) (value : Val) :
      LocalForm (.bin kind size (.reg target) (.imm value))
  | unary (kind : UnKind) (size : Size) (target : GPR) : LocalForm (.un kind size (.reg target))
  | multiply (target source : GPR) (value : Val) : LocalForm (.imulr .q target (.reg source) (some value))
  | shift (target : GPR) (distance : BitVec 8) :
      LocalForm (.shift .shr .d (.reg target) (.imm8 distance))
  | pushReg (source : GPR) : LocalForm (.push .q (.reg source))
  | pushImm (value : Val) : LocalForm (.push .q (.imm value))
  | popReg (target : GPR) : LocalForm (.pop .q (.reg target))
  | call (disp : Val) : LocalForm (.call (.rel disp))
  | indirectCall (ea : Ea) : LocalForm (.call (.indirect (.mem ea)))
  | divide (r : GPR) : LocalForm (.muldiv .div .q (.reg r))
  | ret : LocalForm .ret
  | pad : LocalForm (.repstrop .rep .stos .b)

def localForm? : (op : Op) → Option (PLift (LocalForm op))
  | .mov z (.reg a) (.mem e) => some ⟨.load z a e⟩
  | .mov z (.mem e) (.reg a) => some ⟨.storeReg z e a⟩
  | .mov z (.mem e) (.imm v) => some ⟨.storeImm z e v⟩
  | .mov z (.reg a) (.reg b) => some ⟨.moveReg z a b⟩
  | .mov z (.reg a) (.imm v) => some ⟨.moveImm z a v⟩
  | .movx .zero .d .w a (.mem e) => some ⟨.zeroExtend a e⟩
  | .jcc c d => some ⟨.branch c d⟩
  | .jmp (.rel d) => some ⟨.jump d⟩
  | .jmp (.indirect (.mem e)) => some ⟨.pointerJump e⟩
  | .lea z a e => some ⟨.addr z a e⟩
  | .bin .cmp z (.reg a) (.mem e) => some ⟨.compareLoad z a e⟩
  | .bin .cmp z (.mem e) (.imm v) => some ⟨.compareImm z e v⟩
  | .cmov c z a (.mem e) => some ⟨.condLoad c z a e⟩
  | .setcc c (.reg a) => some ⟨.setCond c a⟩
  | .bin k z (.reg a) (.reg b) => some ⟨.binaryRegs k z a b⟩
  | .bin k z (.reg a) (.imm v) => some ⟨.binaryImm k z a v⟩
  | .un k z (.reg a) => some ⟨.unary k z a⟩
  | .imulr .q a (.reg b) (some v) => some ⟨.multiply a b v⟩
  | .shift .shr .d (.reg a) (.imm8 n) => some ⟨.shift a n⟩
  | .push .q (.reg a) => some ⟨.pushReg a⟩
  | .push .q (.imm v) => some ⟨.pushImm v⟩
  | .pop .q (.reg a) => some ⟨.popReg a⟩
  | .call (.rel d) => some ⟨.call d⟩
  | .call (.indirect (.mem e)) => some ⟨.indirectCall e⟩
  | .muldiv .div .q (.reg r) => some ⟨.divide r⟩
  | .ret => some ⟨.ret⟩
  | .repstrop .rep .stos .b => some ⟨.pad⟩
  | _ => none

theorem local_form_peer (s : Cpu) (ins : Instr) (address : Val) (byte : BitVec 8)
    (shape : LocalForm ins.op) (live : s.ms = none)
    (rd : ReadOutside address (observe s ins)) (wr : WriteOutside address (observe s ins)) :
    observe (patch s address byte) ins = observe s ins ∧
      step ins (patch s address byte) = patch (step ins s) address byte := by
  rcases ins with ⟨operation, len⟩
  cases shape
  all_goals
    refine ⟨rfl, ?_⟩
    have read (p k) (eq : (observe s _).read = some (p,k)) :
        (patchMemory s.mem address byte).readN p k = s.mem.readN p k :=
      patch_readN _ _ _ _ _ (rd p k eq)
    have write (p k) (eq : (observe s _).write = some (p,k)) (v : Val) :
        (patchMemory s.mem address byte).writeN p v k = patchMemory (s.mem.writeN p v k) address byte :=
      patch_writeN _ _ _ _ _ _ (wr p k eq)
    have address_eq (ea : Ea) (next : Val) : ea.addr (patch s address byte) next = ea.addr s next := rfl
    simp [observe] at read write
    simp (config := { maxSteps := 26000 }) [step, live, Cpu.stopped, wellFormed2, Operand.isMem,
      Operand.locked, Cpu.setRip, Cpu.setReg, Cpu.push, Cpu.popValue, Cpu.setFlags, Cpu.getReg,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.undefBit, Oracle.draw,
      Regs.set, Regs.get, Value.writeView, Value.trunc, Size.mask, address_eq, Cpu.setRipChecked,
      Cpu.halt, Cpu.setMdPair, Cpu.mdHi, patch, Mem.readSize, Mem.writeSize, stringIter,
      repApplies, RepPrefix.terminates, read, write]
    <;> (repeat first | (split <;> simp_all (config := { maxSteps := 26000 })
      [Cpu.halt, Cpu.setRipChecked, patch, address_eq, Regs.get, read, write]) | rfl)
  all_goals split <;> rfl

private theorem bit_word_byte (s : Cpu) :
    ∃ lane < 4, byteAddress s = bitWordAddress s bitsetBase .rcx (s.rip + 3) + BitVec.ofNat 64 lane := by
  let index := Value.sext .d (s.getReg .d .rcx false)
  let lane := index.ushiftRight 3 &&& 3#64
  have fits : lane.toNat < 4 := by
    change ((index.ushiftRight 3) &&& 3#64).toNat < 4
    rw [BitVec.toNat_and]
    exact Nat.lt_succ_of_le Nat.and_le_right
  have splitOffset (value : Val) :
      value.sshiftRight 3 =
        (value.sshiftRight 5 <<< (2 : Nat)) + (value.ushiftRight 3 &&& 3#64) := by
    apply BitVec.eq_of_toNat_eq
    change (value.sshiftRight 3).toNat =
      (((value.sshiftRight 5) <<< (2 : Nat)) + (value.ushiftRight 3 &&& 3#64)).toNat
    have within := value.isLt
    simp only [BitVec.toNat_sshiftRight, BitVec.toNat_add, BitVec.toNat_and,
      BitVec.toNat_shiftLeft, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    change _ = ((_ * 4) % 2^64 + (value.toNat / 8 &&& (2^2 - 1))) % 2^64
    rw [Nat.and_two_pow_sub_one_eq_mod]
    split <;> simp_all <;> omega
  refine ⟨lane.toNat, fits, ?_⟩
  change bitsetBase.addr s (s.rip + 3) + index.sshiftRight 3 =
    bitsetBase.addr s (s.rip + 3) + (index.sshiftRight 5 <<< (2 : Nat)) + BitVec.ofNat 64 lane.toNat
  rw [splitOffset index, BitVec.add_assoc, BitVec.ofNat_toNat]
  rfl

private theorem bit_peer (setting : Bool) (s : Cpu) (address : Val) (byte : BitVec 8)
    (live : s.ms = none)
    (rd : ReadOutside address (observe s (bitsetAccess (if setting then .bts else .bt))))
    (wr : WriteOutside address (observe s (bitsetAccess (if setting then .bts else .bt)))) :
    let ins := bitsetAccess (if setting then .bts else .bt)
    observe (patch s address byte) ins = observe s ins ∧
      step ins (patch s address byte) = patch (step ins s) address byte := by
  let word := bitWordAddress s bitsetBase .rcx (s.rip + 3)
  have awayRead : ∀ i < 4, address ≠ word + BitVec.ofNat 64 i := by
    cases setting <;> exact rd word 4 rfl
  obtain ⟨i, lane, locate⟩ := bit_word_byte s
  have peer : address ≠ byteAddress s := by rw [locate]; exact awayRead _ lane
  have oneAway : ∀ i < 1, address ≠ byteAddress s + BitVec.ofNat 64 i := by
    intro offset fit
    have zero : offset = 0 := by omega
    subst offset
    simpa using peer
  have read := patch_readN s.mem address (byteAddress s) byte 1 oneAway
  have write (v : Val) := patch_writeN s.mem address (byteAddress s) v byte 1 oneAway
  have patched : byteAddress (patch s address byte) = byteAddress s := rfl
  have unlocked : bitsetBase.lock = false := rfl
  have named (t : Cpu) : bitStringByte t .d bitsetBase .rcx false (t.rip + 3#64) =
      byteAddress t := rfl
  cases setting <;> refine ⟨rfl, ?_⟩ <;>
    simp [bitsetAccess, step, live, Cpu.stopped, unlocked, Cpu.readMem, Cpu.writeMem,
      Cpu.getReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cpu.halt, patch, Mem.readSize,
      Mem.writeSize, Size.bytes, named, patched, read, write] <;>
    split <;> simp_all [patch, named, patched, read, write] <;> rfl

def peerCoverage (ins : Instr) : Bool :=
  (localForm? ins.op).isSome || decide (ins = bitsetAccess .bts) || decide (ins = bitsetAccess .bt)

theorem linked_peer_coverage :
    linkedSites.all (fun entry => peerCoverage entry.2) = true := by decide +kernel

theorem instruction_peer (i : Slot) (s : Cpu) (address : Val) (byte : BitVec 8)
    (live : s.ms = none) (rd : ReadOutside address (observe s (instruction i)))
    (wr : WriteOutside address (observe s (instruction i))) :
    observe (patch s address byte) (instruction i) = observe s (instruction i) ∧
      step (instruction i) (patch s address byte) = patch (step (instruction i) s) address byte := by
  have member : linkedSites[i.val]! ∈ linkedSites := by
    have inside : i.val < linkedSites.length := by rw [byte_geometry.2.1]; exact i.isLt
    rw [getElem!_pos linkedSites _ inside]
    exact List.getElem_mem inside
  have covered : peerCoverage (instruction i) = true :=
    List.all_eq_true.mp linked_peer_coverage _ member
  unfold peerCoverage at covered
  by_cases store : instruction i = bitsetAccess .bts
  · rw [store] at rd wr ⊢
    exact bit_peer true s address byte live rd wr
  by_cases test : instruction i = bitsetAccess .bt
  · rw [test] at rd wr ⊢
    exact bit_peer false s address byte live rd wr
  have recognized : (localForm? (instruction i).op).isSome = true := by
    simpa [store, test] using covered
  obtain ⟨⟨form⟩, _⟩ := Option.isSome_iff_exists.mp recognized
  exact local_form_peer s (instruction i) address byte form live rd wr

theorem patch_fetch (s : Cpu) (width : Nat) (address : Val) (byte : BitVec 8)
    (outside : ∀ i < width, s.rip + BitVec.ofNat 64 i ≠ address) :
    fetch (patch s address byte) width = fetch s width := by
  unfold fetch
  apply List.map_congr_left
  intro i listed
  apply congrArg UInt8.ofBitVec
  exact Discv5.ShellSend.X86_64.Linux.patch_outside _ _ _ _ (outside i (List.mem_range.mp listed))

theorem observe_geometry (s : Cpu) (ins : Instr) :
    (observe s ins).pc = s.rip ∧ (observe s ins).width = ins.len := by
  unfold observe
  split <;> exact ⟨rfl, rfl⟩

theorem Segment.commute {base stop : Val} {s t : Cpu} {trace : List Discv5.Action.X86_64.Access}
    (run : Segment base stop s trace t) (address : Val) (byte : BitVec 8)
    (away : ∀ e ∈ trace, (∀ i < e.width, e.pc + BitVec.ofNat 64 i ≠ address) ∧
      ReadOutside address e ∧ WriteOutside address e) :
    Segment base stop (patch s address byte) trace (patch t address byte) := by
  induction run with
  | done => exact .done _
  | @ordinary s u t trace i live running pc decoded retired suffix ih =>
    obtain ⟨code, rd, wr⟩ := away _ (List.mem_cons_self ..)
    have obs := instruction_peer i s address byte live rd wr
    obtain ⟨samePC, sameWidth⟩ := observe_geometry s (instruction i)
    rw [samePC, sameWidth] at code
    have sameFetch := patch_fetch s (instruction i).len address byte code
    have replay := ih (fun event member => away event (List.mem_cons_of_mem _ member))
    have nextState : step (instruction i) (patch s address byte) = patch u address byte :=
      obs.2.trans (congrArg (fun q => patch q address byte) retired)
    have nextDecoded : decodeReceive (fetch (patch s address byte) (instruction i).len) =
        some (instruction i) := by rwa [sameFetch]
    have full := Segment.ordinary (s := patch s address byte) i live running pc nextDecoded nextState replay
    rwa [obs.1] at full

end Discv5.ShellReceive.MacOS.X86_64
