import ImportedProofs.Discv5PacketDecode.X86_64.AssociatedSchedule

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event byteView)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLibPacket.Networking.Discv5 (NodeId)
open EthLibPacket.Cryptography.Aes (Block)

structure AuthReady (p : Program) (initial out : Cpu) (packet : ByteList)
    (node : NodeId) (iv : Block) : Prop where
  pc : out.rip = p.wrapper + authDispatchOffset ((clearFlag packet node iv).toBitVec.zeroExtend 64)
    (BitVec.ofNat 64 (authSize (clearBytes packet node iv)))
  live : out.ms = none
  direction : out.flags.df = false
  stack : out.regs.get .rsp = privateStack initial
  header : out.regs.get .r12 = initial.regs.rdx
  auth : out.regs.get .r15 = plaintextBase initial + 23#64
  images : Images p out
  count : out.regs.get .rcx = BitVec.ofNat 64 (authSize (clearBytes packet node iv))
  plaintext : Bytes out.mem (plaintextBase initial) (clearBytes packet node iv)
  record : EncodedByteList (byteView out.mem) (initial.regs.rdx + 200#64) ⟨324, 24, ByteArray.empty⟩

attribute [local irreducible] Mem.readSize

def authStartEvents (p : Program) (initial : Cpu) (flag : UInt8) : List Event :=
  authRecordEvents p initial ++ authDispatchEvents p (flag.toBitVec.zeroExtend 64)

set_option maxRecDepth 14000 in
theorem Entry.auth_dispatch_stage {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (ready : AssociatedReady p initial s packet node iv)
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) :
    ∃ trace out, Schedule p.wrapper p.calls a peer tick s trace out ∧ AuthReady p initial out packet node iv ∧
      (∀ x, (p.scope initial packet.size).protected x → ¬(headerSlice initial 200 24).Contains x →
        out.mem.read x = s.mem.read x) ∧
      trace = authStartEvents p initial (clearFlag packet node iv) := by
  let start := runLinear initAuthRecord s
  obtain ⟨steps, init, initEvents⟩ := entry.init_auth_record_replay ready.pc ready.live ready.stack ready.header ready.images
  obtain ⟨pc, live, initMem, head, sp, ptr, flag, count⟩ := init_auth_record_state s ready.live
  have go : start.rip = p.wrapper + 487#64 := by rw [pc, ready.pc, BitVec.add_assoc]; rfl
  obtain ⟨decisions, out, tested, testedEvents, next, resultMem, regs, running⟩ :=
    entry.auth_dispatch go live (entry.replay_images ready.images init)
  have replay := init.append tested
  obtain ⟨memory, schedule, held⟩ := entry.schedule_replay replay peer tick
  have outsideStack (x : Val) (inside : (stackRegion initial).Contains x) :
      ¬(headerSlice initial 200 24).Contains x :=
    fun hit => entry.stackHeader x
      ⟨inside, regionSlice_inside _ _ _ entry.headerPlaced (by change 224 ≤ 1064; decide) x hit⟩
  have word (off : Nat) (room : 1432 + off + 8 ≤ 2544) :
      (initializedRecord s).readSize .q (privateStack initial + BitVec.ofNat 64 off) =
      s.mem.readSize .q (privateStack initial + BitVec.ofNat 64 off) := by
    rw [privateStack_base]
    apply region_word_agrees entry.stack_valid _ _ room
    intro x hx
    exact entry.initialized_record_frame ready.header x (outsideStack x hx)
  have flagValue : start.regs.get .rax = (clearFlag packet node iv).toBitVec.zeroExtend 64 := by
    rw [flag, ready.stack, word 1040 (by decide), ready.flag.stack]
  have countValue : start.regs.get .rcx = BitVec.ofNat 64 (authSize (clearBytes packet node iv)) := by
    rw [count, ready.stack, word 1048 (by decide), ready.count]
  have target : out.rip = p.wrapper + authDispatchOffset
      ((clearFlag packet node iv).toBitVec.zeroExtend 64) (BitVec.ofNat 64 (authSize (clearBytes packet node iv))) := by
    rw [next, flagValue, countValue]
  have initialRecord := initialized_record_encoded s
  rw [ready.header] at initialRecord
  have recOut : EncodedByteList (byteView memory) (initial.regs.rdx + 200#64) ⟨324, 24, ByteArray.empty⟩ := by
    apply encoded_agree (r := headerRegion initial) entry.headerPlaced _ 200
      (show (⟨324, 24, ByteArray.empty⟩ : ByteList).WellFormed from ⟨by decide, by decide, by decide, by decide⟩)
      (by change 524 ≤ 1064; decide) initialRecord
    intro x h
    exact (held x (.inr (.inl h))).trans (congrArg (fun m : Mem => m.read x) (resultMem.trans initMem))
  have clear : Bytes out.mem (plaintextBase initial) (clearBytes packet node iv) := by
    intro i hi
    let x := plaintextBase initial + BitVec.ofNat 64 i
    have room : i < 496 := by
      rw [clear_bytes_length] at hi
      have bound := Nat.min_le_left 496 (packet.bytes.size - 16)
      omega
    have sits : (stackRegion initial).Contains x := by
      change (stackRegion initial).Contains (privateStack initial + 544#64 + BitVec.ofNat 64 i)
      rw [privateStack_base initial 544, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ entry.stack_valid _ (by change 1976 + i < 2544; omega)
    rw [resultMem, initMem]
    exact (entry.initialized_record_frame ready.header x (outsideStack x sits)).trans (ready.plaintext i hi)
  refine ⟨steps ++ decisions, _, schedule, ⟨target, running, ?_, ?_, ?_, ?_,
    entry.images_frame (entry.replay_images ready.images replay) (fun x h => held x (.inl h)), ?_,
    entry.clear_bytes_frame clear held, recOut⟩, ?_, ?_⟩
  · exact (congrArg (·.2.2.2.2.2) replay.platform).trans ready.direction
  · rw [regs, sp, ready.stack]
  · rw [regs, head, ready.header]
    rfl
  · rw [regs, ptr, ready.source]
  · rw [regs, countValue]
  · intro x owned outside
    exact (held x owned).trans ((congrArg (fun m : Mem => m.read x) (resultMem.trans initMem)).trans
      (entry.initialized_record_frame ready.header x outside))
  · rw [initEvents, testedEvents, flagValue, authStartEvents]

end Discv5.PacketDecode.X86_64
