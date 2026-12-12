import ImportedProofs.Discv5PacketDecode.X86_64.HandshakeReference

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.HMACSHA256 (regionSlice_valid)
open EthLibPacket.Networking.Discv5 (NodeId)

def storeRecordCount : Instr := putWord .r12 216 (.reg .rcx) 8

def recordCountEvents (p : Program) (initial : Cpu) : List Event :=
  [(p.wrapper + 637#64, storeRecordCount, [⟨true, initial.regs.rdx + 216#64, 8⟩])]

set_option maxRecDepth 12000 in
theorem Entry.store_record_count {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) (pc : s.rip = p.wrapper + 637#64)
    (ready : FixedAuthReady p initial s packet) :
    ∃ trace, Replay p.wrapper p.calls a s trace (step storeRecordCount s) ∧
      trace = recordCountEvents p initial ∧
      let out := step storeRecordCount s
      out.rip = p.wrapper + 645#64 ∧ out.regs = s.regs ∧ out.ms = none ∧
      out.mem = putAt s.mem initial.regs.rdx 216 (s.regs.get .rcx) := by
  have prepared : ReadyStep p initial packet.size 637 storeRecordCount s :=
    .put_word pc (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ready.live rfl (by
        intro x h
        rw [ready.header] at h
        exact entry.region_header (offset := 216) (by decide) h)
  obtain ⟨trace, ran⟩ := entry.execute_path ready.images (path := [(637, storeRecordCount)]) ⟨prepared, trivial⟩
  have effect : step storeRecordCount s = _ := step_putRegister s ready.live .r12 .rcx (216#64) 8
  refine ⟨trace, ran.replay, ?_, by rw [effect, pc, BitVec.add_assoc, ready.header]; exact ⟨rfl, rfl, ready.live, rfl⟩⟩
  have seen : localAccesses s storeRecordCount = some [⟨true, initial.regs.rdx + 216#64, 8⟩] := by
    simp [localAccesses, storeRecordCount, putWord, adr, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes, ready.header]
  rw [ran.events_eq]
  change [(s.rip, storeRecordCount, (localAccesses s storeRecordCount).getD [])] = _
  rw [pc, seen]
  rfl

def recordArgs : List Instr :=
  [pointer .rdi .r12 224 8, pointer .rsi .r15 131 7, loadWord .rdx .r12 216 8]

set_option maxRecDepth 12000 in
theorem record_args_state (s : Cpu) (live : s.ms = none) :
    let out := runLinear recordArgs s
    out.rip = s.rip + 23#64 ∧ out.ms = none ∧ out.mem = s.mem ∧
    out.regs.get .rdi = s.regs.get .r12 + 224#64 ∧ out.regs.get .rsi = s.regs.get .r15 + 131#64 ∧
    out.regs.get .rdx = s.mem.readSize .q (s.regs.get .r12 + 216#64) ∧
    out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .r12 = s.regs.get .r12 ∧
    out.regs.get .r15 = s.regs.get .r15 := by
  simp [runLinear, recordArgs, step_pointer, step_loadWord, live, Regs.get_set_ne, BitVec.add_assoc]

def recordArgEvents (p : Program) (initial : Cpu) : List Event :=
  [(p.wrapper + 704#64, pointer .rdi .r12 224 8, []),
   (p.wrapper + 712#64, pointer .rsi .r15 131 7, []),
   (p.wrapper + 719#64, loadWord .rdx .r12 216 8, [⟨false, initial.regs.rdx + 216#64, 8⟩])]

set_option maxRecDepth 12000 in
theorem Entry.record_args_replay {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) (pc : s.rip = p.wrapper + 704#64)
    (ready : FixedAuthReady p initial s packet) :
    ∃ trace, Replay p.wrapper p.calls a s trace (runLinear recordArgs s) ∧
      trace = recordArgEvents p initial := by
  let dst := step (pointer .rdi .r12 224 8) s
  let src := step (pointer .rsi .r15 131 7) dst
  have dstPC : dst.rip = p.wrapper + 712#64 := by simp [dst, step_pointer s ready.live, pc, BitVec.add_assoc]
  have dstLive : dst.ms = none := by simp [dst, step_pointer s ready.live, ready.live]
  have srcPC : src.rip = p.wrapper + 719#64 := by simp [src, step_pointer dst dstLive, dstPC, BitVec.add_assoc]
  have srcLive : src.ms = none := by simp [src, step_pointer dst dstLive, dstLive]
  have header : src.regs.get .r12 = initial.regs.rdx := by
    simp [src, step_pointer dst dstLive, dst, step_pointer s ready.live, Regs.get_set_ne, ready.header]
  have path : ReadyPath p initial packet.size ([704, 712, 719].zip recordArgs) s := by
    simp only [recordArgs, List.zip_cons_cons, List.zip_nil_left, ReadyPath]
    refine ⟨.empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ready.live rfl,
      .empty dstPC (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) dstLive rfl,
      .load_word srcPC (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) srcLive ?_,
      trivial⟩
    intro x h
    change DataByte ⟨false, src.regs.get .r12 + 216#64, 8⟩ x at h
    rw [header] at h
    exact .inr (entry.region_header (offset := 216) (by decide) h)
  obtain ⟨trace, ran⟩ := entry.execute_path ready.images path
  refine ⟨trace, ran.replay, ?_⟩
  have dstSeen : localAccesses s (pointer .rdi .r12 224 8) = some [] := rfl
  have srcSeen : localAccesses dst (pointer .rsi .r15 131 7) = some [] := rfl
  have countSeen : localAccesses src (loadWord .rdx .r12 216 8) =
      some [⟨false, initial.regs.rdx + 216#64, 8⟩] := by
    simp [localAccesses, loadWord, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes, header]
  rw [ran.events_eq]
  change [(s.rip, _, (localAccesses s _).getD []), (dst.rip, _, (localAccesses dst _).getD []),
    (src.rip, _, (localAccesses src _).getD [])] = _
  rw [pc, dstPC, srcPC, dstSeen, srcSeen, countSeen]
  rfl

end Discv5.PacketDecode.X86_64
