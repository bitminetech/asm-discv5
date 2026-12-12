import ImportedProofs.Discv5PacketDecode.X86_64.Status

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLibPacket.Networking.Discv5 (NodeId)

theorem Entry.fetch_protected {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) :
    ∀ i < extent, (p.scope initial packet.size).protected (p.wrapper + BitVec.ofNat 64 i) :=
  fun i fit => .inl (Program.executable_shared (.inl
    (caller_region_contains_offset p.code entry.wrapperPlaced i fit)))

theorem Entry.schedule_replay {p : Program} {a : Authority} {initial s out : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) {events : List Event}
    (replay : Replay p.wrapper p.calls a s events out)
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) :
    ∃ memory, Schedule p.wrapper p.calls a peer tick s events {out with mem := memory} ∧
      KeepsBorrowed (p.scope initial packet.size) out.mem.read memory.read :=
  replay.scheduled peer entry.authorityScope entry.fetch_protected tick s.mem (fun _ _ => rfl)

theorem Entry.schedule_header_copy_from {p : Program} {a : Authority} {initial s child out : Cpu}
    {packet : ByteList} {node : NodeId} (entry : Entry p a initial packet node)
    {setup : List Event} {events : List Discv5.Copy.X86_64.Observation} {link : Val}
    (entered : Replay p.wrapper p.calls a s setup child) (loan : CopyLoan p initial child packet.size)
    (ran : Discv5.Copy.X86_64.Completed child out events) (pc : out.rip = link)
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) (start : Mem)
    (held : KeepsBorrowed (p.scope initial packet.size) s.mem.read start.read) :
    ∃ childMem memory, Schedule p.wrapper p.calls a peer tick {s with mem := start} setup {child with mem := childMem} ∧
      CopySchedule.Scheduled p.copy link peer (tick + setup.length) {child with mem := childMem}
        events {out with mem := memory} ∧
      KeepsBorrowed (p.scope initial packet.size) out.mem.read memory.read := by
  obtain ⟨childMem, localRun, childHeld⟩ := entered.scheduled peer entry.authorityScope entry.fetch_protected tick start held
  obtain ⟨memory, childRun, outHeld⟩ :=
    entry.copy_scheduled loan ran peer (tick + setup.length) childMem childHeld
  have abi := _root_.X86_64.discv5_copy.equal.abi _ _ _ _ (entry.copy_entry loan) ran
  have target : Discv5.Copy.X86_64.continuation child = link := abi.2.2.symm.trans pc
  exact ⟨childMem, memory, localRun, loan.pc ▸ target ▸ childRun, outHeld⟩

end Discv5.PacketDecode.X86_64
