import ImportedProofs.Discv5PacketDecode.X86_64.AuthMessage
import Reference.Discv5PacketDecodeLayout

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLibPacket.Networking.Discv5 (NodeId)

def sequenceArgs : List Instr := [pointer .rdi .r15 16 4, setCount .rsi 8]

set_option maxRecDepth 12000 in
private theorem Entry.sequence_args {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) (pc : s.rip = p.wrapper + 560#64)
    (ready : FixedAuthReady p initial s packet) :
    ∃ trace, Replay p.wrapper p.calls a s trace (runLinear sequenceArgs s) := by
  have effect := step_pointer s ready.live .rdi .r15 16 4
  have path : ReadyPath p initial packet.size ([560, 564].zip sequenceArgs) s := by
    simp only [sequenceArgs, List.zip_cons_cons, List.zip_nil_left, ReadyPath]
    exact ⟨.empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ready.live rfl,
      .empty (by rw [effect, pc, BitVec.add_assoc]; rfl)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by rw [effect]; exact ready.live) rfl, trivial⟩
  obtain ⟨trace, ran⟩ := entry.execute_path ready.images path
  exact ⟨trace, ran.replay⟩

private theorem sequence_state (s : Cpu) (live : s.ms = none) :
    let out := runLinear sequenceArgs s
    out.rip = s.rip + 9#64 ∧ out.ms = none ∧ out.mem = s.mem ∧
    out.regs.get .rdi = s.regs.get .r15 + 16#64 ∧ out.regs.get .rsi = 8#64 ∧
    out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .r12 = s.regs.get .r12 ∧
    out.regs.get .r15 = s.regs.get .r15 := by
  simp [runLinear, sequenceArgs, step_pointer, count_loaded, live, Regs.get_set_ne, BitVec.add_assoc]
  decide

private theorem inputBytes_eq {m : Mem} {base : Val} {bytes : List UInt8} (held : Bytes m base bytes) :
    Discv5.LoadBE.X86_64.inputBytes m base bytes.length = bytes := by
  induction bytes generalizing base with
  | nil => rfl
  | cons hd tl ih =>
    have first : m.read base = hd.toBitVec := by simpa using held 0 (by simp)
    have rest : Bytes m (base + 1#64) tl := by
      intro i hi
      have atByte := held (1 + i) (by simp only [List.length_cons]; omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at atByte
      simpa only [Nat.add_comm 1 i, List.getElem_cons_succ] using atByte
    simp only [List.length_cons, Discv5.LoadBE.X86_64.inputBytes, first, UInt8.ofBitVec_toBitVec]
    exact congrArg (hd :: ·) (ih rest)

set_option maxRecDepth 14000 in
theorem Entry.sequence_scheduled {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) (pc : s.rip = p.wrapper + 560#64)
    (ready : FixedAuthReady p initial s packet) {bytes : List UInt8} (length : bytes.length = 8)
    (source : Bytes s.mem (plaintextBase initial + 39#64) bytes)
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) :
    ∃ localTrace child events out, Schedule p.wrapper p.calls a peer tick s localTrace child ∧
      LoadBESchedule.Scheduled p.loadBE peer (tick + localTrace.length) child events out ∧
      events.length = 68 ∧ out.rip = p.wrapper + 574#64 ∧ FixedAuthReady p initial out packet ∧
      out.regs.rax = (UInt64.ofNat (EthLibPacket.Base.ByteOrder.ofBE bytes)).toBitVec ∧
      ∀ x, (p.scope initial packet.size).protected x → ¬(childSlot initial).Contains x →
        out.mem.read x = s.mem.read x := by
  let before := runLinear sequenceArgs s
  obtain ⟨trace, setup⟩ := entry.sequence_args pc ready
  obtain ⟨atPC, live, mem, src, count, sp, head, auth⟩ := sequence_state s ready.live
  have atCall : before.rip = Callee.loadSequence.pc p := by rw [atPC, pc, BitVec.add_assoc]; rfl
  have callerSP : before.regs.get .rsp = privateStack initial := sp.trans ready.stack
  have forward : before.flags.df = false := (congrArg (·.2.2.2.2.2) setup.platform).trans ready.direction
  have beforeImages := entry.replay_images ready.images setup
  let r := clearSlice initial 39 8
  have base : r.base = plaintextBase initial + 39#64 := clear_slice_base initial 39 8
  have callerSource : before.regs.rdi = r.base := by
    change before.regs.get .rdi = _
    rw [src, ready.auth, base, BitVec.add_assoc]
    rfl
  have place : r.Valid := regionSlice_valid _ 2015 8 entry.stack_valid (by change 2023 ≤ 2544; decide)
  have loan := entry.load_loan_at atCall callerSP live forward beforeImages count r
    (congrArg (fun b => Region.mk b 8) callerSource.symm) place
    (fun x h => .inr (.inr (regionSlice_inside _ 2015 8 entry.stack_valid (by change 2023 ≤ 2544; decide) x h)))
  let child := CallState before p.loadBE
  have entered := Callee.retired .loadSequence before live atCall beforeImages.wrapper entry.relocations
    (entry.call_target .loadSequence) (entry.call_grants .loadSequence atCall callerSP)
  obtain ⟨out, events, loaded, ticks, running, afterSP, afterPC, abi, delivered, _, afterMem⟩ :=
    entry.loadBE_returns loan
  have sourceAt : Bytes child.mem child.regs.rdi bytes := by
    change Bytes child.mem before.regs.rdi bytes
    rw [callerSource, base]
    intro i hi
    let x := plaintextBase initial + 39#64 + BitVec.ofNat 64 i
    have held : r.Contains x := by
      dsimp only [x]
      rw [← base]
      exact caller_region_contains_offset r place i (by change i < 8; rwa [length] at hi)
    have outside : ¬(childSlot initial).Contains x := by
      exact fun hit => Crypto.HMACSHA256.regionSlices_disjoint _ 1424 8 2015 8 entry.stack_valid
        (by decide) (by change 2023 ≤ 2544; decide) x ⟨hit, held⟩
    exact (call_write_frame callerSP entry.child_slot_valid outside).trans
      ((congrArg (fun m : Mem => m.read x) mem).trans (source i hi))
  have payload : Discv5.LoadBE.X86_64.payload child 8 = bytes := by
    unfold Discv5.LoadBE.X86_64.payload
    rw [← length]
    exact inputBytes_eq sourceAt
  have value : out.regs.rax = (UInt64.ofNat (EthLibPacket.Base.ByteOrder.ofBE bytes)).toBitVec := by
    rw [payload, Discv5.LoadBE.reference, EthLib.Base.ByteOrder.ofBE_eq_foldl] at delivered
    have canonicalWord : out.regs.rax = BitVec.ofNat 64 out.regs.rax.toNat := by simp
    rw [canonicalWord, delivered, sequence_matches_big_endian]
  have keptHeader : out.regs.get .r12 = initial.regs.rdx :=
    (congrArg (fun r : Regs => r.r12) abi.registers).trans (head.trans ready.header)
  have keptAuth : out.regs.get .r15 = plaintextBase initial + 23#64 :=
    (congrArg (fun r : Regs => r.r15) abi.registers).trans (auth.trans ready.auth)
  have df : out.flags.df = false := (congrArg Flags.df abi.definedFlags).trans forward
  have stack : out.regs.get .rsp = privateStack initial := by
    change out.regs.rsp = _
    rw [afterSP]
    change before.regs.get .rsp - 8#64 + 8#64 = _
    rw [BitVec.sub_add_cancel, callerSP]
  have resume : out.rip = p.wrapper + 574#64 := by
    rw [afterPC]
    change Discv5.Copy.X86_64.continuation (CallState before p.loadBE) = _
    rw [call_return_slot, atCall, Callee.pc, BitVec.add_assoc]
    rfl
  let localTrace : List Event := trace ++ [(before.rip, Callee.loadSequence.op p,
    [⟨true, before.regs.get .rsp - 8#64, 8⟩])]
  have all : Replay p.wrapper p.calls a s localTrace child := setup.append entered
  obtain ⟨childMemory, sched, childHeld⟩ := entry.schedule_replay all peer tick
  obtain ⟨outMemory, retired, held⟩ := entry.loadBE_scheduled loan loaded peer
    (tick + localTrace.length) childMemory childHeld
  have image : Images p {out with mem := outMemory} :=
    entry.images_frame loan.images (fun x h => (held x (.inl h)).trans
      (congrArg (fun m : Mem => m.read x) afterMem))
  exact ⟨localTrace, {child with mem := childMemory}, events, {out with mem := outMemory},
    sched, loan.pc ▸ retired, ticks, resume,
    ⟨running, df, stack, keptHeader, keptAuth, image⟩, value, fun x h slot =>
      (held x h).trans ((congrArg (fun m : Mem => m.read x) afterMem).trans
        ((call_write_frame callerSP entry.child_slot_valid slot).trans (congrArg (fun m : Mem => m.read x) mem)))⟩

end Discv5.PacketDecode.X86_64
