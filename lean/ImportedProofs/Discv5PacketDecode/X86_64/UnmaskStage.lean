import ImportedProofs.Discv5PacketDecode.X86_64.ScheduledMask
import ImportedProofs.Discv5PacketDecode.X86_64.CtrSchedule

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline Crypto.AES128CTR.X86_64
open Crypto.X86_64 (Environment Event ReportedAccess byteView platformState)
open Crypto.HMACSHA256 (EncodedByteList regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLibPacket.Networking.Discv5 (Authdata NodeId)
open EthLibPacket.Cryptography.Aes (Block)

structure Unmasked (p : Program) (initial out : Cpu) (packet : ByteList) (node : NodeId) (iv : Block) : Prop where
  pc : out.rip = p.wrapper + 192#64
  live : out.ms = none
  direction : out.flags.df = false
  stack : out.regs.get .rsp = privateStack initial
  header : out.regs.get .r12 = initial.regs.get .rdx
  length : out.regs.r14 = BitVec.ofNat 64 packet.bytes.size
  images : Images p out
  shared : ∀ x, (p.scope initial packet.size).shared x → out.mem.read x = initial.mem.read x
  ivBytes : Bytes out.mem initial.regs.rdx iv.toList
  plaintext : EncodedByteList (byteView out.mem) (privateStack initial + 520#64) (maskOutput packet.bytes node iv)

theorem Entry.mask_unmasked {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) (size : WellSized packet)
    (peer : Environment (p.scope initial packet.size)) (start : Nat) :
    ∃ (iv : Block) (child out : Cpu) (tick : Nat) (call : WrapperInvocation p.ctr)
      (inner : call.Environment) (events : List Event),
      Authdata.vectorOf 16 (packet.bytes.data.toList.take 16) = some iv ∧
      UntilCtr p a initial packet peer child start tick ∧
      call.cpu = child ∧ call.authority = ctrAuthority p.ctr child a ∧
      (∀ i s, inner.memory i s = peer.memory (tick + i) s) ∧
      (∀ i s, inner.event i s = peer.event (tick + i) s) ∧
      CtrScheduledRun p.ctr call.authority inner 0 call.cpu events out ∧ events.length ≤ ctrBudget (maskInput packet.bytes).bytes.size ∧
      (∀ e ∈ events, CallAccess (p.scope initial packet.size) (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      platformState out = platformState child ∧ Unmasked p initial out packet node iv ∧
      (∀ x, (spillRegion initial).Contains x → out.mem.read x = (savedMemory initial).read x) ∧
      events = Crypto.AES128CTR.X86_64.wrapperSuccessEvents child ∧
      CtrReady p initial child packet.bytes node iv := by
  obtain ⟨iv, child, tick, decoded, setup, ready, nextPC, header, length, direction, savedSpill⟩ := entry.mask_scheduled size peer start
  obtain ⟨out, events, call, inner, cpu, authority, memory, event, ran, ticks, returned, scope, platform, bytes, grants, frame, exactEvents⟩ :=
    entry.unmask_call ready nextPC peer tick
  have pc : out.rip = p.wrapper + 192#64 := returned.returns.trans (by rw [cpu]; exact nextPC)
  have stack : out.regs.get .rsp = privateStack initial := by
    rw [returned.stack, cpu, ready.ptr.stack, privateStack]
    bv_omega
  have keepHeader : out.regs.get .r12 = call.cpu.regs.get .r12 := returned.saved ⟨2, by decide⟩
  have keepLength : out.regs.r14 = call.cpu.regs.r14 := returned.saved ⟨4, by decide⟩
  rw [cpu] at keepHeader keepLength
  have shared (x : Val) (held : (p.scope initial packet.size).shared x) : out.mem.read x = child.mem.read x := by
    apply frame x (.inl held)
    rw [scope]
    exact fun hit => entry.apart x held ((entry.ctr_scope_inside ready.ptr).write x hit)
  have images : Images p out := entry.images_frame ready.images shared
  have initialShared (x : Val) (held : (p.scope initial packet.size).shared x) :
      out.mem.read x = initial.mem.read x :=
    (shared x held).trans (entry.mask_shared_frame setup x held)
  have ivBytes : Bytes out.mem initial.regs.rdx iv.toList := by
    intro i hi
    have available : i < 16 := by rwa [Vector.length_toList] at hi
    let x := initial.regs.rdx + BitVec.ofNat 64 i
    have headerAt : (headerRegion initial).Contains x :=
      caller_region_contains_offset _ entry.headerPlaced i (Nat.lt_trans available (by decide : 16 < 1064))
    have noWrite : ¬call.scope.exclusive x := by
      rw [scope]
      rintro (allocated | output)
      · exact entry.stackHeader x ⟨regionSlice_inside _ _ _ entry.stack_valid
          (by change 0 + 1432 ≤ 2544; decide) x (ready.ptr.allocation ▸ allocated), headerAt⟩
      · exact entry.stackHeader x ⟨regionSlice_inside _ _ _ entry.stack_valid
          (by change 1952 + 520 ≤ 2544; decide) x (ready.ptr.outputRegion ▸ output), headerAt⟩
    have got := ready.counter ⟨i, available⟩
    rw [ready.ptr.counter] at got
    exact (frame x (.inr (.inl headerAt)) noWrite).trans (by simpa only [Vector.getElem_toList] using got)
  rw [ready.ptr.output] at bytes
  have df := (congrArg (·.2.2.2.2.2) platform).trans direction
  refine ⟨iv, child, out, tick, call, inner, events, decoded, setup, cpu, authority, memory, event, ran, ticks,
    grants, platform, ⟨pc, returned.live, df, stack, keepHeader.trans header, keepLength.trans length, images, initialShared, ivBytes, bytes⟩, ?_, exactEvents, ready⟩
  intro x held
  refine (frame x (entry.spill_protected held) ?_).trans (savedSpill x held)
  rw [scope]
  rintro (allocated | output)
  · exact entry.spill_disjoint_prefix (off := 0) (width := 1432) (by decide) held (ready.ptr.allocation ▸ allocated)
  · exact entry.spill_disjoint_prefix (off := 1952) (width := 520) (by decide) held (ready.ptr.outputRegion ▸ output)

end Discv5.PacketDecode.X86_64
