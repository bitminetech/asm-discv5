import ImportedProofs.Discv5PacketDecode.X86_64.AssociatedEncoding

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open EthLibPacket.Networking.Discv5 (NodeId)

def initAuthRecord : List Instr :=
  [pointer .rdx .r12 200 8, putWord .rdx 16 (.imm 0) 8, putWord .rdx 0 (.imm 324) 7,
    putWord .rdx 8 (.imm 24) 8, addImmediate .r15 23 4,
    loadWord .rax .rsp 1040 8, loadWord .rcx .rsp 1048 8]

def initializedRecord (s : Cpu) : Mem :=
  let b := s.regs.get .r12
  putAt (putAt (putAt s.mem b 216 0) b 200 324) b 208 24

set_option maxRecDepth 16000 in
theorem init_auth_record_state (s : Cpu) (live : s.ms = none) :
    let out := runLinear initAuthRecord s
    out.rip = s.rip + 51#64 ∧ out.ms = none ∧ out.mem = initializedRecord s ∧
    out.regs.get .r12 = s.regs.get .r12 ∧ out.regs.get .rsp = s.regs.get .rsp ∧
    out.regs.get .r15 = s.regs.get .r15 + 23#64 ∧
    out.regs.get .rax = (initializedRecord s).readSize .q (s.regs.get .rsp + 1040#64) ∧
    out.regs.get .rcx = (initializedRecord s).readSize .q (s.regs.get .rsp + 1048#64) := by
  simp [runLinear, initAuthRecord, step_pointer, step_putImmediate, step_add_immediate, step_loadWord,
    live, initializedRecord, putAt, BitVec.add_assoc, Regs.get_set_ne]

private def initRecordPath : List (Nat × Instr) :=
  [436, 444, 452, 459, 467, 471, 479].zip initAuthRecord

def authRecordEvents (p : Program) (initial : Cpu) : List Event :=
  [(p.wrapper + 436#64, pointer .rdx .r12 200 8, []),
   (p.wrapper + 444#64, putWord .rdx 16 (.imm 0) 8, [⟨true, initial.regs.rdx + 216#64, 8⟩]),
   (p.wrapper + 452#64, putWord .rdx 0 (.imm 324) 7, [⟨true, initial.regs.rdx + 200#64, 8⟩]),
   (p.wrapper + 459#64, putWord .rdx 8 (.imm 24) 8, [⟨true, initial.regs.rdx + 208#64, 8⟩]),
   (p.wrapper + 467#64, addImmediate .r15 23 4, []),
   (p.wrapper + 471#64, loadWord .rax .rsp 1040 8, [⟨false, privateStack initial + 1040#64, 8⟩]),
   (p.wrapper + 479#64, loadWord .rcx .rsp 1048 8, [⟨false, privateStack initial + 1048#64, 8⟩])]

set_option maxRecDepth 16000 in
theorem Entry.init_auth_record_replay {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) (pc : s.rip = p.wrapper + 436#64)
    (live : s.ms = none) (sp : s.regs.get .rsp = privateStack initial)
    (header : s.regs.get .r12 = initial.regs.rdx) (images : Images p s) :
    ∃ trace : List Event, Replay p.wrapper p.calls a s trace (runLinear initAuthRecord s) ∧
      trace = authRecordEvents p initial := by
  let desc := step (pointer .rdx .r12 200 8) s
  let zero := step (putWord .rdx 16 (.imm 0) 8) desc
  let cap := step (putWord .rdx 0 (.imm 324) 7) zero
  let off := step (putWord .rdx 8 (.imm 24) 8) cap
  let auth := step (addImmediate .r15 23 4) off
  let flag := step (loadWord .rax .rsp 1040 8) auth
  have dPC : desc.rip = p.wrapper + 444#64 := by simp [desc, step_pointer s live, pc, BitVec.add_assoc]
  have dLive : desc.ms = none := by simp [desc, step_pointer s live, live]
  have zPC : zero.rip = p.wrapper + 452#64 := by simp [zero, step_putImmediate desc dLive, dPC, BitVec.add_assoc]
  have zLive : zero.ms = none := by simp [zero, step_putImmediate desc dLive, dLive]
  have cPC : cap.rip = p.wrapper + 459#64 := by simp [cap, step_putImmediate zero zLive, zPC, BitVec.add_assoc]
  have cLive : cap.ms = none := by simp [cap, step_putImmediate zero zLive, zLive]
  have oPC : off.rip = p.wrapper + 467#64 := by simp [off, step_putImmediate cap cLive, cPC, BitVec.add_assoc]
  have oLive : off.ms = none := by simp [off, step_putImmediate cap cLive, cLive]
  have aPC : auth.rip = p.wrapper + 471#64 := by simp [auth, step_add_immediate off oLive, oPC, BitVec.add_assoc]
  have aLive : auth.ms = none := by simp [auth, step_add_immediate off oLive, oLive]
  have fPC : flag.rip = p.wrapper + 479#64 := by simp [flag, step_loadWord auth aLive, aPC, BitVec.add_assoc]
  have fLive : flag.ms = none := by simp [flag, step_loadWord auth aLive, aLive]
  have dst : desc.regs.get .rdx = initial.regs.rdx + 200#64 := by simp [desc, step_pointer s live, header]
  have zDst : zero.regs.get .rdx = initial.regs.rdx + 200#64 := by simp [zero, step_putImmediate desc dLive, dst]
  have cDst : cap.regs.get .rdx = initial.regs.rdx + 200#64 := by simp [cap, step_putImmediate zero zLive, zDst]
  have aSP : auth.regs.get .rsp = privateStack initial := by
    simp [auth, step_add_immediate off oLive, off, step_putImmediate cap cLive, cap,
      step_putImmediate zero zLive, zero, step_putImmediate desc dLive, desc, step_pointer s live, Regs.get_set_ne, sp]
  have fSP : flag.regs.get .rsp = privateStack initial := by simp [flag, step_loadWord auth aLive, Regs.get_set_ne, aSP]
  have path : ReadyPath p initial packet.size initRecordPath s := by
    simp only [initRecordPath, initAuthRecord, List.zip_cons_cons, List.zip_nil_left, ReadyPath]
    refine ⟨.empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) live rfl,
      .put_word dPC (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) dLive rfl ?_,
      .put_word zPC (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) zLive rfl ?_,
      .put_word cPC (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) cLive rfl ?_,
      .empty oPC (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) oLive rfl,
      .load_word aPC (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) aLive ?_,
      .load_word fPC (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) fLive ?_, trivial⟩
    · intro x hit
      change DataByte ⟨true, desc.regs.get .rdx + 16#64, 8⟩ x at hit
      rw [dst, BitVec.add_assoc] at hit
      exact entry.region_header (offset := 216) (by decide) hit
    · intro x hit
      change DataByte ⟨true, zero.regs.get .rdx + 0#64, 8⟩ x at hit
      rw [zDst, BitVec.add_zero] at hit
      exact entry.region_header (offset := 200) (by decide) hit
    · intro x hit
      change DataByte ⟨true, cap.regs.get .rdx + 8#64, 8⟩ x at hit
      rw [cDst, BitVec.add_assoc] at hit
      exact entry.region_header (offset := 208) (by decide) hit
    · intro x hit
      change DataByte ⟨false, auth.regs.get .rsp + 1040#64, 8⟩ x at hit
      rw [aSP, privateStack_base initial 1040] at hit
      exact .inr (entry.region_stack (offset := 2472) (by decide) hit)
    · intro x hit
      change DataByte ⟨false, flag.regs.get .rsp + 1048#64, 8⟩ x at hit
      rw [fSP, privateStack_base initial 1048] at hit
      exact .inr (entry.region_stack (offset := 2480) (by decide) hit)
  obtain ⟨trace, ran⟩ := entry.execute_path images path
  refine ⟨trace, ran.replay, ?_⟩
  have pointerSeen : localAccesses s (pointer .rdx .r12 200 8) = some [] := rfl
  have zeroSeen : localAccesses desc (putWord .rdx 16 (.imm 0) 8) =
      some [⟨true, initial.regs.rdx + 216#64, 8⟩] := by
    simp [localAccesses, putWord, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes, dst, BitVec.add_assoc]
  have capSeen : localAccesses zero (putWord .rdx 0 (.imm 324) 7) =
      some [⟨true, initial.regs.rdx + 200#64, 8⟩] := by
    simp [localAccesses, putWord, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes, zDst]
  have offSeen : localAccesses cap (putWord .rdx 8 (.imm 24) 8) =
      some [⟨true, initial.regs.rdx + 208#64, 8⟩] := by
    simp [localAccesses, putWord, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes, cDst, BitVec.add_assoc]
  have authSeen : localAccesses off (addImmediate .r15 23 4) = some [] := rfl
  have flagSeen : localAccesses auth (loadWord .rax .rsp 1040 8) =
      some [⟨false, privateStack initial + 1040#64, 8⟩] := by
    simp [localAccesses, loadWord, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes, aSP]
  have countSeen : localAccesses flag (loadWord .rcx .rsp 1048 8) =
      some [⟨false, privateStack initial + 1048#64, 8⟩] := by
    simp [localAccesses, loadWord, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes, fSP]
  rw [ran.events_eq]
  change [(s.rip, _, (localAccesses s _).getD []), (desc.rip, _, (localAccesses desc _).getD []),
    (zero.rip, _, (localAccesses zero _).getD []), (cap.rip, _, (localAccesses cap _).getD []),
    (off.rip, _, (localAccesses off _).getD []), (auth.rip, _, (localAccesses auth _).getD []),
    (flag.rip, loadWord .rcx .rsp 1048 8, (localAccesses flag (loadWord .rcx .rsp 1048 8)).getD [])] = _
  rw [pc, dPC, zPC, cPC, oPC, aPC, fPC, pointerSeen, zeroSeen, capSeen, offSeen, authSeen, flagSeen, countSeen]
  rfl

attribute [local irreducible] Mem.readSize Mem.writeSize

theorem initialized_record_encoded (s : Cpu) :
    Crypto.HMACSHA256.EncodedByteList (Crypto.X86_64.byteView (initializedRecord s))
      (s.regs.get .r12 + 200#64) ⟨324, 24, ByteArray.empty⟩ := by
  let b := s.regs.get .r12
  let base := b + 200#64
  have same : initializedRecord s = putAt (putAt (putAt s.mem base 16 0) base 0 324) base 8 24 := by
    simp [initializedRecord, putAt, base, b, BitVec.add_assoc]
  rw [same]
  change Crypto.HMACSHA256.EncodedByteList _ base ⟨324, 24, ⟨([] : List UInt8).toArray⟩⟩
  apply encoded_list_bytes
  · simp (disch := decide) only [wordAt_putAt_other, wordAt_putAt_same]
    rfl
  · exact wordAt_putAt_same _ _ _ _
  · simp (disch := decide) only [wordAt_putAt_other, wordAt_putAt_same, List.length_nil]
    rfl
  · intro i hi
    simp at hi

theorem Entry.initialized_record_frame {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) (header : s.regs.get .r12 = initial.regs.rdx)
    (x : Val) (outside : ¬(headerSlice initial 200 24).Contains x) :
    (initializedRecord s).read x = s.mem.read x := by
  let r := headerSlice initial 200 24
  have valid : r.Valid := Crypto.HMACSHA256.regionSlice_valid _ _ _ entry.headerPlaced
    (by change 224 ≤ 1064; decide)
  have writes (m : Mem) (off : Nat) (fit : off + 8 ≤ 24) (v : Val) :
      (m.writeSize .q (r.base + BitVec.ofNat 64 off) v).read x = m.read x :=
    write_word_outside valid off fit v x outside
  have same : initializedRecord s = putAt (putAt (putAt s.mem r.base 16 0) r.base 0 324) r.base 8 24 := by
    have base : r.base = initial.regs.rdx + 200#64 := rfl
    simp [initializedRecord, putAt, header, base, BitVec.add_assoc]
  rw [same]
  exact (writes _ 8 (by decide) 24).trans
    ((writes _ 0 (by decide) 324).trans (writes _ 16 (by decide) 0))

end Discv5.PacketDecode.X86_64
