import ImportedProofs.Discv5PacketDecode.X86_64.AssociatedIv

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open EthLibPacket.Networking.Discv5 (NodeId)

def addImmediate (reg : GPR) (value : Val) (len : Nat) : Instr :=
  ⟨.bin .add .q (.reg reg) (.imm value), len⟩

theorem step_add_immediate (s : Cpu) (live : s.ms = none) (r : GPR) (v : Val) (len : Nat) :
    step (addImmediate r v len) s = {s with
      regs := s.regs.set r (s.regs.get r + v)
      rip := s.rip + BitVec.ofNat 64 len
      flags := Flags.add .q (s.regs.get r) v s.flags} := by
  simp [addImmediate, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Flags.addResult]

def associatedDataArguments : List Instr :=
  [move .rdi .rax, move .rsi .r15, loadWord .rdx .rsp 1048 8, addImmediate .rdx 23 4]

set_option maxRecDepth 12000 in
theorem associated_data_state (s : Cpu) (live : s.ms = none) :
    let out := runLinear associatedDataArguments s
    out.rip = s.rip + 18#64 ∧ out.ms = none ∧ out.mem = s.mem ∧
    out.regs.get .rdi = s.regs.get .rax ∧ out.regs.get .rsi = s.regs.get .r15 ∧
    out.regs.get .rdx = s.mem.readSize .q (s.regs.get .rsp + 1048#64) + 23#64 ∧
    out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .r12 = s.regs.get .r12 ∧
    out.regs.get .r14 = s.regs.get .r14 ∧ out.regs.get .r15 = s.regs.get .r15 := by
  simp [runLinear, associatedDataArguments, step_move, step_loadWord, step_add_immediate, live,
    BitVec.add_assoc, Regs.get_set_ne]

private def associatedDataPath : List (Nat × Instr) :=
  [413, 416, 419, 427].zip associatedDataArguments

def associatedDataEvents (p : Program) (initial : Cpu) : List Event :=
  [(p.wrapper + 413#64, move .rdi .rax, []),
   (p.wrapper + 416#64, move .rsi .r15, []),
   (p.wrapper + 419#64, loadWord .rdx .rsp 1048 8, [⟨false, privateStack initial + 1048#64, 8⟩]),
   (p.wrapper + 427#64, addImmediate .rdx 23 4, [])]

set_option maxRecDepth 12000 in
theorem Entry.associated_data_replay {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) (pc : s.rip = p.wrapper + 413#64)
    (live : s.ms = none) (sp : s.regs.get .rsp = privateStack initial) (images : Images p s) :
    ∃ trace : List Event, Replay p.wrapper p.calls a s trace (runLinear associatedDataArguments s) ∧
      trace = associatedDataEvents p initial := by
  let dst := step (move .rdi .rax) s
  let src := step (move .rsi .r15) dst
  let count := step (loadWord .rdx .rsp 1048 8) src
  have dstPC : dst.rip = p.wrapper + 416#64 := by simp [dst, step_move s live, pc, BitVec.add_assoc]
  have dstLive : dst.ms = none := by simp [dst, step_move s live, live]
  have srcPC : src.rip = p.wrapper + 419#64 := by simp [src, step_move dst dstLive, dstPC, BitVec.add_assoc]
  have srcLive : src.ms = none := by simp [src, step_move dst dstLive, dstLive]
  have srcSp : src.regs.get .rsp = privateStack initial := by
    simp [src, step_move dst dstLive, dst, step_move s live, Regs.get_set_ne, sp]
  have countPC : count.rip = p.wrapper + 427#64 := by
    simp [count, step_loadWord src srcLive, srcPC, BitVec.add_assoc]
  have countLive : count.ms = none := by simp [count, step_loadWord src srcLive, srcLive]
  have path : ReadyPath p initial packet.size associatedDataPath s := by
    simp only [associatedDataPath, associatedDataArguments, List.zip_cons_cons, List.zip_nil_left, ReadyPath]
    refine ⟨.empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) live rfl,
      .empty dstPC (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) dstLive rfl,
      .load_word srcPC (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) srcLive ?_,
      .empty countPC (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) countLive rfl,
      trivial⟩
    intro x hit
    change DataByte ⟨false, src.regs.get .rsp + 1048#64, 8⟩ x at hit
    rw [srcSp, privateStack_base initial 1048] at hit
    exact .inr (entry.region_stack (offset := 2480) (by decide) hit)
  obtain ⟨trace, ran⟩ := entry.execute_path images path
  refine ⟨trace, ran.replay, ?_⟩
  have destSeen : localAccesses s (move .rdi .rax) = some [] := rfl
  have sourceSeen : localAccesses dst (move .rsi .r15) = some [] := rfl
  have countSeen : localAccesses src (loadWord .rdx .rsp 1048 8) =
      some [⟨false, privateStack initial + 1048#64, 8⟩] := by
    simp [localAccesses, loadWord, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes, srcSp]
  have lastSeen : localAccesses count (addImmediate .rdx 23 4) = some [] := rfl
  rw [ran.events_eq]
  change [(s.rip, _, (localAccesses s _).getD []), (dst.rip, _, (localAccesses dst _).getD []),
    (src.rip, _, (localAccesses src _).getD []), (count.rip, _, (localAccesses count _).getD [])] = _
  rw [pc, dstPC, srcPC, countPC, destSeen, sourceSeen, countSeen, lastSeen]
  rfl

end Discv5.PacketDecode.X86_64
