import ImportedProofs.Discv5PacketDecode.X86_64.Memory
import ImportedProofs.Discv5PacketDecode.X86_64.ProgramSteps

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (Event DataByte)

theorem Entry.replay_images {p : Program} {a : Authority} {initial s t : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} {events : List Event}
    (entry : Entry p a initial packet node) (images : Images p s)
    (ran : Replay p.wrapper p.calls a s events t) : Images p t :=
  entry.images_frame images fun x held => ran.unwritten x
    (fun writable => entry.apart x held (entry.authorityScope.write x writable))

theorem dataIn {region : Region} (valid : region.Valid) {offset width : Nat}
    (fit : offset + width ≤ region.bytes) {x : Val} {write : Bool}
    (hit : DataByte ⟨write, region.base + BitVec.ofNat 64 offset, width⟩ x) :
    region.Contains x := by
  obtain ⟨i, hi, rfl⟩ := hit
  change i < width at hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset region valid _ (by omega)

theorem Entry.region_stack {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    {offset width : Nat} (fit : offset + width ≤ 2544) {x : Val} {write : Bool}
    (hit : DataByte ⟨write, (stackRegion initial).base + BitVec.ofNat 64 offset, width⟩ x) :
    (p.scope initial packet.size).exclusive x :=
  .inr (dataIn entry.stack_valid fit hit)

theorem Entry.region_header {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    {offset width : Nat} (fit : offset + width ≤ 1064) {x : Val} {write : Bool}
    (hit : DataByte ⟨write, (headerRegion initial).base + BitVec.ofNat 64 offset, width⟩ x) :
    (p.scope initial packet.size).exclusive x :=
  .inl (dataIn entry.headerPlaced fit hit)

theorem Entry.region_packet {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    {offset width : Nat} (fit : offset + width ≤ packet.size) {x : Val} {write : Bool}
    (hit : DataByte ⟨write, (packetRegion initial packet.size).base + BitVec.ofNat 64 offset, width⟩ x) :
    (p.scope initial packet.size).protected x :=
  .inl (.inl (dataIn entry.packetPlaced fit hit))

theorem privateStack_base (s : Cpu) (offset : Nat) :
    privateStack s + BitVec.ofNat 64 offset = (stackRegion s).base + BitVec.ofNat 64 (1432 + offset) := by
  change (s.regs.rsp - 1112#64) + BitVec.ofNat 64 offset = _
  simp only [stackRegion, BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [← BitVec.add_assoc (-2544#64)]
  rfl

/-- A concrete straight-line part keeps the decoded sequence, the verified fetch
locations, and the data footprints of the individual native steps. -/
inductive Linear (p : Program) (a : Authority) : List Instr → Cpu → List Event → Cpu → Prop where
  | nil (s) : Linear p a [] s [] s
  | next {s t : Cpu} {offset : Nat} {op : Instr} {ops : List Instr} {data : List DataAccess}
      {events : List Event}
      (atSite : s.rip = p.wrapper + BitVec.ofNat 64 offset)
      (single : Replay p.wrapper p.calls a s [(s.rip, op, data)] (step op s))
      (rest : Linear p a ops (step op s) events t) :
      Linear p a (op :: ops) s ((s.rip, op, data) :: events) t

theorem Linear.replay {p : Program} {a : Authority} {ops : List Instr} {s t : Cpu}
    {events : List Event} (ran : Linear p a ops s events t) : Replay p.wrapper p.calls a s events t := by
  induction ran with
  | nil => exact .nil _
  | next _ single _ ih => exact single.append ih

theorem Linear.state {p : Program} {a : Authority} {ops : List Instr} {s t : Cpu}
    {events : List Event} (ran : Linear p a ops s events t) : t = runLinear ops s := by
  induction ran with
  | nil => rfl
  | next _ _ _ ih => exact ih

theorem Linear.count {p : Program} {a : Authority} {ops : List Instr} {s t : Cpu}
    {events : List Event} (ran : Linear p a ops s events t) : events.length = ops.length := by
  induction ran with
  | nil => rfl
  | next _ _ _ ih => exact congrArg Nat.succ ih

def linearEvents : List Instr → Cpu → List Event
  | [], _ => []
  | op :: ops, s =>
    (s.rip, op, (localAccesses s op).getD []) :: linearEvents ops (step op s)

theorem Linear.events_eq {p : Program} {a : Authority} {ops : List Instr} {s t : Cpu}
    {events : List Event} (ran : Linear p a ops s events t) : events = linearEvents ops s := by
  induction ran with
  | nil => rfl
  | next _ single _ ih =>
    cases single with
    | step _ _ _ seen _ _ =>
      simp only [linearEvents, seen, Option.getD_some, List.cons.injEq, true_and]
      exact ih

theorem linearEvents_append (first last : List Instr) (s : Cpu) :
    linearEvents (first ++ last) s = linearEvents first s ++ linearEvents last (runLinear first s) := by
  induction first generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [linearEvents, List.cons_append, List.cons.injEq, true_and]
    exact ih _

theorem Entry.linear_step {p : Program} {a : Authority} {initial s t : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    {offset : Nat} {op : Instr} {ops : List Instr} {events : List Event}
    (pc : s.rip = p.wrapper + BitVec.ofNat 64 offset)
    (site : offset ∈ offsets) (notCall : offset ∉ calls) (fit : offset + op.len ≤ extent)
    (decoded : decode archiveTemplate offset = some op) (live : s.ms = none)
    (images : Images p s) {data : List DataAccess} (seen : localAccesses s op = some data)
    (reads : ∀ access ∈ data, access.write = false → ∀ x, DataByte access x →
      (p.scope initial packet.size).protected x)
    (writes : ∀ access ∈ data, access.write = true → ∀ x, DataByte access x →
      (p.scope initial packet.size).exclusive x)
    (tail : Linear p a ops (step op s) events t) :
    Linear p a (op :: ops) s ((s.rip, op, data) :: events) t :=
  .next pc (entry.replay_at pc site notCall fit decoded live images seen reads writes) tail

/-- Per-instruction evidence for a straight-line sequence. The next state is
always the result of the corresponding native instruction. -/
structure ReadyStep (p : Program) (initial : Cpu) (size : Nat)
    (offset : Nat) (op : Instr) (s : Cpu) : Prop where
  pc : s.rip = p.wrapper + BitVec.ofNat 64 offset
  site : offset ∈ offsets
  notCall : offset ∉ calls
  bound : offset + op.len ≤ extent
  decoded : decode archiveTemplate offset = some op
  live : s.ms = none
  data : ∃ accesses, localAccesses s op = some accesses ∧
    (∀ access ∈ accesses, access.write = false → ∀ x, DataByte access x →
      (p.scope initial size).protected x) ∧
    (∀ access ∈ accesses, access.write = true → ∀ x, DataByte access x →
      (p.scope initial size).exclusive x)

def ReadyPath (p : Program) (initial : Cpu) (size : Nat) :
    List (Nat × Instr) → Cpu → Prop
  | [], _ => True
  | (offset, op) :: tail, s =>
    ReadyStep p initial size offset op s ∧ ReadyPath p initial size tail (step op s)

theorem Entry.execute_path {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} {path : List (Nat × Instr)}
    (entry : Entry p a initial packet node) (images : Images p s)
    (ready : ReadyPath p initial packet.size path s) :
    ∃ trace, Linear p a (path.map Prod.snd) s trace (runLinear (path.map Prod.snd) s) := by
  induction path generalizing s with
  | nil => exact ⟨[], .nil _⟩
  | cons instruction rest ih =>
    obtain ⟨⟨pc, site, notCall, fit, decoded, live, data, seen, reads, writes⟩, tail⟩ := ready
    have event := entry.replay_at pc site notCall fit decoded live images seen reads writes
    obtain ⟨trace, ran⟩ := ih (entry.replay_images images event) tail
    exact ⟨_, .next pc event ran⟩

theorem no_data {p : Program} {initial s : Cpu} {size : Nat} {op : Instr}
    (empty : localAccesses s op = some []) :
    ∃ accesses, localAccesses s op = some accesses ∧
      (∀ access ∈ accesses, access.write = false → ∀ x, DataByte access x →
        (p.scope initial size).protected x) ∧
      (∀ access ∈ accesses, access.write = true → ∀ x, DataByte access x →
        (p.scope initial size).exclusive x) :=
  by
    refine ⟨[], empty, ?_, ?_⟩ <;> intro _ h <;> cases h

theorem one_read {p : Program} {initial s : Cpu} {size : Nat} {op : Instr}
    {address : Val} {width : Nat}
    (observed : localAccesses s op = some [⟨false, address, width⟩])
    (held : ∀ x, DataByte ⟨false, address, width⟩ x → (p.scope initial size).protected x) :
    ∃ accesses, localAccesses s op = some accesses ∧
      (∀ access ∈ accesses, access.write = false → ∀ x, DataByte access x →
        (p.scope initial size).protected x) ∧
      (∀ access ∈ accesses, access.write = true → ∀ x, DataByte access x →
        (p.scope initial size).exclusive x) := by
  refine ⟨_, observed, ?_, ?_⟩
  · intro access present _ x hit
    obtain rfl := List.mem_singleton.mp present
    exact held x hit
  · intro access present write
    obtain rfl := List.mem_singleton.mp present
    cases write

theorem one_write {p : Program} {initial s : Cpu} {size : Nat} {op : Instr}
    {address : Val} {width : Nat}
    (observed : localAccesses s op = some [⟨true, address, width⟩])
    (held : ∀ x, DataByte ⟨true, address, width⟩ x → (p.scope initial size).exclusive x) :
    ∃ accesses, localAccesses s op = some accesses ∧
      (∀ access ∈ accesses, access.write = false → ∀ x, DataByte access x →
        (p.scope initial size).protected x) ∧
      (∀ access ∈ accesses, access.write = true → ∀ x, DataByte access x →
        (p.scope initial size).exclusive x) := by
  refine ⟨_, observed, ?_, ?_⟩
  · intro access present read
    obtain rfl := List.mem_singleton.mp present
    cases read
  · intro access present _ x hit
    obtain rfl := List.mem_singleton.mp present
    exact held x hit

end Discv5.PacketDecode.X86_64
