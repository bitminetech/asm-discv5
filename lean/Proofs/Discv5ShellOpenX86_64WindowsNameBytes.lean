import Proofs.Discv5ShellOpenX86_64WindowsNameMemory

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellEndpoint (Sockaddr)
open Discv5.ShellEndpoint.X86_64 (low16 narrow_read read_slice_bits fields familyTag lowPrefix mappedTag)

/-- The successful native reply specifies the bytes belonging to its
address family. No constraints are placed on unused sockaddr padding. -/
def NameBytes (s : Cpu) (c : Exchange) (flags : Clobbers) : Prop :=
  ∀ addr, c.replies.name = .ok addr → ∀ m : Mem,
    let a := localBase s + 48#64
    let len := localBase s + 176#64
    let data := nameData s c flags m
    data.readSize .w a = (if addr.family = 2 then 2 else 23) ∧
    data.read (a + 2#64) = addr.portHigh.toBitVec ∧
    data.read (a + 3#64) = addr.portLow.toBitVec ∧
    (addr.family = 2#16 → (data.readSize .d (a + 4#64)).truncate 32 = addr.ipv4 ∧
      data.readSize .d len = 16) ∧
    (addr.family = 10#16 → data.readSize .q (a + 8#64) = addr.ipv6Low ∧
      data.readSize .q (a + 16#64) = addr.ipv6High ∧ data.readSize .d len = 28)

theorem addressTests (t : Cpu) (addr : Sockaddr)
    (low : (fields .windows t).ipv6Low = addr.ipv6Low) (high : (fields .windows t).ipv6High = addr.ipv6High) :
    lowPrefix t = ((addr.ipv6Low ||| (addr.ipv6High.truncate 16).zeroExtend 64) == 0#64) ∧
      mappedTag t = (addr.ipv6High.extractLsb' 16 16 == 65535#16) := by
  let a := Discv5.ShellEndpoint.X86_64.input t
  let p := a + 16#64
  have lower : addr.ipv6High.truncate 16 = (t.mem.readSize .w p).truncate 16 := by
    rw [← high]
    have bits := read_slice_bits t.mem p 8 0 2 (by decide) (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at bits
    exact bits
  have upper : addr.ipv6High.extractLsb' 16 16 = (t.mem.readSize .w (a+18#64)).truncate 16 := by
    rw [← high]
    have bits := read_slice_bits t.mem p 8 2 2 (by decide) (by decide)
    rw [show p + BitVec.ofNat 64 2 = a+18#64 from by unfold p; rw [BitVec.add_assoc]; rfl] at bits
    exact bits
  constructor
  · rw [← low, lower, ← low16, narrow_read _ _ .w .w (by decide)]
    rfl
  · rw [upper]
    apply Bool.eq_iff_iff.mpr
    rw [mappedTag, beq_iff_eq, beq_iff_eq]
    exact (Discv5.ShellEndpoint.X86_64.from_half (narrow_read _ _ .w .w (by decide)) 65535).symm

theorem nameFields (mem : NameMemory s t c flags) (bytes : NameBytes s c flags)
    {addr : Sockaddr} (valid : LocalAddress ep addr) (reply : c.replies.name = .ok addr)
    (source : t.regs.rdi = localBase s + 48#64) :
    familyTag .windows t = addr.family ∧
    (addr.family = 10#16 → (fields .windows t).ipv6Low = addr.ipv6Low ∧
      (fields .windows t).ipv6High = addr.ipv6High) ∧
    Discv5.ShellEndpoint.reference (fields .windows t) = Discv5.ShellEndpoint.reference addr := by
  obtain ⟨m, same⟩ := mem
  obtain ⟨tag, h, l, fourBytes, sixBytes⟩ := bytes addr reply m
  have fam : familyTag .windows t = addr.family := by
    have native : Discv5.ShellEndpoint.X86_64.family .windows t = (if addr.family = 2 then 2 else 23) := by
      change t.mem.readSize .w t.regs.rdi = _
      rw [same, source]
      exact tag
    rw [familyTag, native, valid.1]
    split <;> rfl
  let f := fields .windows t
  have hi : f.portHigh = addr.portHigh := by
    change UInt8.ofBitVec (t.mem.read (t.regs.rdi + 2#64)) = _
    rw [same, source, h]
  have lo : f.portLow = addr.portLow := by
    change UInt8.ofBitVec (t.mem.read (t.regs.rdi + 3#64)) = _
    rw [same, source, l]
  have four : addr.family = 2#16 → f.ipv4 = addr.ipv4 := by
    intro v
    change (t.mem.readSize .d (t.regs.rdi + 4#64)).truncate 32 = _
    rw [same, source]; exact (fourBytes v).1
  have six : addr.family = 10#16 → f.ipv6Low = addr.ipv6Low ∧ f.ipv6High = addr.ipv6High := by
    intro v
    change t.mem.readSize .q (t.regs.rdi + 8#64) = _ ∧ t.mem.readSize .q (t.regs.rdi + 16#64) = _
    rw [same, source]; exact ⟨(sixBytes v).1, (sixBytes v).2.1⟩
  refine ⟨fam, six, ?_⟩
  change f.family = addr.family at fam
  change Discv5.ShellEndpoint.reference f = _
  have port : Discv5.ShellEndpoint.udpPort f = Discv5.ShellEndpoint.udpPort addr := by
    unfold Discv5.ShellEndpoint.udpPort
    rw [hi, lo]
  have decoded : Discv5.ShellEndpoint.decoded f = Discv5.ShellEndpoint.decoded addr := by
    unfold Discv5.ShellEndpoint.decoded
    rw [fam, port]
    split
    · rename_i h
      rw [four h]
    · split
      · rename_i h
        unfold Discv5.ShellEndpoint.ipv4Mapped
        rw [(six h).1, (six h).2]
      · rfl
  unfold Discv5.ShellEndpoint.reference
  rw [decoded, port]


end Discv5.ShellOpen.X86_64.Windows
