import ImportedProofs.Discv5PacketDecode.X86_64.Length
import ImportedProofs.Discv5PacketDecode.X86_64.MaskPrepare

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (Event DataByte byteView byteView_read64)

abbrev WellSized (packet : ByteList) := 63 ≤ packet.bytes.size ∧ packet.bytes.size ≤ 1280

def packetData (initial : Cpu) (packet : ByteList) : Val :=
  initial.regs.get .rdi + BitVec.ofNat 64 packet.offset

structure IvStart (initial current : Cpu) (packet : ByteList) : Prop where
  live : current.ms = none
  sp : current.regs.get .rsp = privateStack initial
  key : current.regs.get .rbp = initial.regs.get .rsi
  header : current.regs.get .r12 = initial.regs.get .rdx
  packetBase : current.regs.get .rbx = initial.regs.get .rdi
  length : current.regs.r14.toNat = packet.bytes.size
  encoded : EncodedByteList (byteView current.mem) initial.regs.rdi packet

theorem Entry.size_prefix {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node) :
    ∃ trace current, Replay p.wrapper p.calls a initial trace current ∧ Images p current ∧
      current.rip = (if packet.bytes.size < 63 ∨ 1280 < packet.bytes.size then p.wrapper + 736#64
        else p.wrapper + 53#64) ∧ IvStart initial current packet ∧
      current.mem = savedMemory initial ∧ current.flags.df = false ∧
      trace = linearEvents prologue initial ++
        lengthEvents p.wrapper packet.bytes.size := by
  obtain ⟨prologueTrace, entered⟩ := entry.prologue_runs
  let start := runLinear prologue initial
  obtain ⟨pc, live, _, sp, memory, base, key, header, _⟩ := prologue_state initial entry.live
  have atLength : start.rip = p.wrapper + 30#64 := pc.trans (by rw [entry.pc])
  have images := entry.replay_images entry.images entered.replay
  obtain ⟨guardTrace, checked, guardEvents⟩ := entry.length_runs atLength live images
  obtain ⟨result, keptMemory, regs, running⟩ :=
    length_guard p.wrapper start atLength live (entry.code_at (offset := 736) (by decide)).1
  have length : start.regs.r14.toNat = packet.bytes.size := entry.prologue_length
  have whole := entered.replay.append checked
  have consistent : (sizeGuard start).mem = savedMemory initial := keptMemory.trans memory
  have encoded : EncodedByteList (byteView (sizeGuard start).mem) initial.regs.rdi packet := by
    rw [consistent]
    exact entry.saved_packet
  refine ⟨prologueTrace ++ guardTrace, sizeGuard start, whole, entry.replay_images entry.images whole, ?_,
    ⟨running, ?_, ?_, ?_, ?_, ?_, encoded⟩, consistent, ?_, ?_⟩
  · simpa only [length] using result
  · rw [regs]; exact sp
  · rw [regs]; exact key
  · rw [regs]; exact header
  · rw [regs]; exact base
  · rw [regs]; exact length
  · exact (congrArg (·.2.2.2.2.2) whole.platform).trans entry.direction
  · rw [entered.events_eq, guardEvents, length]

private def ivPath : List (Nat × Instr) :=
  [(53, loadWord .r13 .rbx 8 4), (57, add .r13 .rbx), (60, loadWord .rax .r13 0 4),
   (64, putWord .r12 0 (.reg .rax) 4), (68, loadWord .rax .r13 8 4),
   (72, putWord .r12 8 (.reg .rax) 5)]

theorem ReadyStep.load_word {p : Program} {initial before : Cpu} {size offset len : Nat}
    {d b : GPR} {displacement : Val}
    (pc : before.rip = p.wrapper + BitVec.ofNat 64 offset)
    (site : offset ∈ offsets) (notCall : offset ∉ calls) (fit : offset + len ≤ extent)
    (decoded : decode archiveTemplate offset = some (loadWord d b displacement len))
    (live : before.ms = none)
    (held : ∀ x, DataByte ⟨false, before.regs.get b + displacement, 8⟩ x →
      (p.scope initial size).protected x) :
    ReadyStep p initial size offset (loadWord d b displacement len) before := by
  have seen : localAccesses before (loadWord d b displacement len) =
      some [⟨false, before.regs.get b + displacement, 8⟩] := by
    simp [localAccesses, loadWord, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes]
  exact ⟨pc, site, notCall, fit, decoded, live, one_read seen held⟩

theorem ReadyStep.put_word {p : Program} {initial before : Cpu} {size offset len : Nat}
    {b : GPR} {src : Operand} {displacement : Val}
    (pc : before.rip = p.wrapper + BitVec.ofNat 64 offset)
    (site : offset ∈ offsets) (notCall : offset ∉ calls) (fit : offset + len ≤ extent)
    (decoded : decode archiveTemplate offset = some (putWord b displacement src len))
    (live : before.ms = none)
    (plain : src.isMem = false)
    (held : ∀ x, DataByte ⟨true, before.regs.get b + displacement, 8⟩ x →
      (p.scope initial size).exclusive x) :
    ReadyStep p initial size offset (putWord b displacement src len) before := by
  have seen : localAccesses before (putWord b displacement src len) =
      some [⟨true, before.regs.get b + displacement, 8⟩] := by
    cases src <;> simp_all [localAccesses, putWord, adr, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Operand.isMem, Ea.addr, Ea.offset, Size.bytes]
  exact ⟨pc, site, notCall, fit, decoded, live, one_write seen held⟩

theorem IvStart.payload {initial current : Cpu} {packet : ByteList} (ready : IvStart initial current packet) :
    packetAddress current = packetData initial packet := by
  have offset : current.mem.readSize .q (initial.regs.rdi + 8#64) = BitVec.ofNat 64 packet.offset :=
    (byteView_read64 _ _).trans ready.encoded.offset
  rw [packetAddress, show current.regs.get .rbx = initial.regs.rdi from ready.packetBase, offset, packetData]
  exact BitVec.add_comm _ _

set_option maxRecDepth 10000 in
private theorem Entry.iv_path {p : Program} {a : Authority} {initial current : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    (ready : IvStart initial current packet) (currentPC : current.rip = p.wrapper + 53#64)
    (sized : WellSized packet) : ReadyPath p initial packet.size ivPath current := by
  have live := ready.live
  have room := entry.packetLayout.2.2.2
  have off := entry.packetLayout.2.2.1
  have enough := sized.1
  have reads (pos : Nat) (fit : pos + 8 ≤ packet.bytes.size) (x : Val)
      (hit : DataByte ⟨false, packetAddress current + BitVec.ofNat 64 pos, 8⟩ x) :
      (p.scope initial packet.size).protected x := by
    rw [ready.payload, packetData, BitVec.add_assoc, ← BitVec.ofNat_add] at hit
    exact entry.region_packet (offset := packet.offset + pos) (by omega) hit
  have writes (pos : Nat) (fit : pos + 8 ≤ 1064) (x : Val)
      (hit : DataByte ⟨true, initial.regs.rdx + BitVec.ofNat 64 pos, 8⟩ x) :
      (p.scope initial packet.size).exclusive x :=
    entry.region_header (offset := pos) fit hit
  simp only [ivPath, ReadyPath]
  repeat' apply And.intro
  · apply ReadyStep.load_word <;> first | decide +kernel | exact currentPC | exact live | skip
    intro x hit
    rw [ready.packetBase] at hit
    have header := entry.packetLayout.1
    exact entry.region_packet (offset := 8) (by omega) hit
  · apply ReadyStep.empty <;> first | decide +kernel | rfl | simp [step_loadWord, live, currentPC, BitVec.add_assoc]
  · apply ReadyStep.load_word <;>
      first | decide +kernel | simp [step_loadWord, step_addWord, live, currentPC, BitVec.add_assoc]
    intro x hit
    have exactRead : DataByte ⟨false, packetAddress current + 0#64, 8⟩ x := by
      simpa [step_loadWord, step_addWord, live, packetAddress, Regs.get_set_ne] using hit
    exact reads 0 (by omega) x exactRead
  · apply ReadyStep.put_word <;>
      first | decide +kernel | rfl | simp [step_loadWord, step_addWord, live, currentPC, BitVec.add_assoc]
    intro x hit
    have placed : DataByte ⟨true, initial.regs.rdx + 0#64, 8⟩ x := by
      simpa [step_loadWord, step_addWord, live, ready.header, Regs.get_set_ne] using hit
    exact writes 0 (by decide) x placed
  · apply ReadyStep.load_word <;>
      first | decide +kernel | simp [step_loadWord, step_addWord, step_putRegister, live, currentPC, BitVec.add_assoc]
    intro x hit
    have exactRead : DataByte ⟨false, packetAddress current + 8#64, 8⟩ x := by
      simpa [step_loadWord, step_addWord, step_putRegister, live, packetAddress, Regs.get_set_ne, BitVec.add_assoc] using hit
    exact reads 8 (by omega) x exactRead
  · apply ReadyStep.put_word <;>
      first | decide +kernel | rfl |
      simp [step_loadWord, step_addWord, step_putRegister, live, currentPC, BitVec.add_assoc]
    intro x hit
    have placed : DataByte ⟨true, initial.regs.rdx + 8#64, 8⟩ x := by
      simpa [step_loadWord, step_addWord, step_putRegister, live, ready.header, Regs.get_set_ne] using hit
    exact writes 8 (by decide) x placed
  · exact True.intro

def ivEvents (base : Val) (initial : Cpu) (packet : ByteList) : List Event :=
  [(base + 53#64, loadWord .r13 .rbx 8 4, [⟨false, initial.regs.rdi + 8#64, 8⟩]),
   (base + 57#64, add .r13 .rbx, []),
   (base + 60#64, loadWord .rax .r13 0 4, [⟨false, packetData initial packet, 8⟩]),
   (base + 64#64, putWord .r12 0 (.reg .rax) 4, [⟨true, initial.regs.rdx, 8⟩]),
   (base + 68#64, loadWord .rax .r13 8 4, [⟨false, packetData initial packet + 8#64, 8⟩]),
   (base + 72#64, putWord .r12 8 (.reg .rax) 5, [⟨true, initial.regs.rdx + 8#64, 8⟩])]

set_option maxRecDepth 16000 in
theorem IvStart.events {initial current : Cpu} {packet : ByteList}
    (ready : IvStart initial current packet) {base : Val} (pc : current.rip = base + 53#64) :
    linearEvents setIV current = ivEvents base initial packet := by
  have live := ready.live
  have addr : current.mem.readSize .q (initial.regs.rdi + 8#64) + initial.regs.rdi = packetData initial packet := by
    rw [← ready.payload]
    unfold packetAddress
    rw [ready.packetBase]
    rfl
  have src : current.regs.rbx = initial.regs.rdi := ready.packetBase
  have dst : current.regs.r12 = initial.regs.rdx := ready.header
  simp only [linearEvents, setIV, step_loadWord, step_addWord, step_putRegister, live]
  simp [ivEvents, pc, BitVec.add_assoc, localAccesses, loadWord, putWord, add, adr,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset,
    Size.bytes, Regs.set, Regs.get, src, dst, addr]

theorem Entry.iv_runs {p : Program} {a : Authority} {initial current : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    (ready : IvStart initial current packet) (pc : current.rip = p.wrapper + 53#64)
    (images : Images p current) (sized : WellSized packet) :
    ∃ trace, Linear p a setIV current trace (runLinear setIV current) :=
  entry.execute_path images (entry.iv_path ready pc sized)

end Discv5.PacketDecode.X86_64
