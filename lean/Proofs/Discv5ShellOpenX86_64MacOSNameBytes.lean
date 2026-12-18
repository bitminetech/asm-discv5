import Proofs.Discv5ShellOpenX86_64MacOSNameMemory

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellEndpoint (Sockaddr)
open Discv5.ShellEndpoint.X86_64 (low16 narrow_read read_slice_bits fields familyTag lowPrefix mappedTag)

/-- The successful native reply specifies the bytes belonging to its
address family. No constraints are placed on unused sockaddr padding. -/
def NameBytes (s : Cpu) (c : Exchange) : Prop :=
  ∀ addr, c.replies.name = .ok addr → ∀ m : Mem,
    let a := localBase s
    let len := a + 128
    let data := named s c m
    data.read (a + 1#64) = (if addr.family = 2 then 2 else 30) ∧
    data.read (a + 2#64) = addr.portHigh.toBitVec ∧
    data.read (a + 3#64) = addr.portLow.toBitVec ∧
    (addr.family = 2#16 → (data.readSize .d (a + 4#64)).truncate 32 = addr.ipv4 ∧
      data.read a = 16 ∧ data.readSize .d len = 16) ∧
    (addr.family = 10#16 → data.readSize .q (a + 8#64) = addr.ipv6Low ∧
      data.readSize .q (a + 16#64) = addr.ipv6High ∧ data.read a = 28 ∧ data.readSize .d len = 28)

omit host in
theorem addressTests (t : Cpu) (addr : Sockaddr)
    (low : (fields .macos t).ipv6Low = addr.ipv6Low) (high : (fields .macos t).ipv6High = addr.ipv6High) :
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

theorem nameFields (e : Entry g ep s) (mem : NameMemory s t c) (bytes : NameBytes s c)
    {addr : Sockaddr} (valid : LocalAddress ep addr) (reply : c.replies.name = .ok addr)
    (source : t.regs.rdi = localBase s) :
    familyTag .macos t = addr.family ∧
    (addr.family = 10#16 → (fields .macos t).ipv6Low = addr.ipv6Low ∧
      (fields .macos t).ipv6High = addr.ipv6High) ∧
    Discv5.ShellEndpoint.reference (fields .macos t) = Discv5.ShellEndpoint.reference addr := by
  obtain ⟨m, same⟩ := mem
  obtain ⟨tag, h, l, fourBytes, sixBytes⟩ := bytes addr reply m
  have keep (i : Nat) (hi : i < 24) :
      t.mem.read (localBase s + BitVec.ofNat 64 i) = (named s c m).read (localBase s + BitVec.ofNat 64 i) :=
    same _ (by simpa using workspace e (off := 0) (width := 24) (by decide) i hi)
  have read (off : Nat) (sz : Size) (fit : off + sz.bytes ≤ 24) :
      t.mem.readSize sz (localBase s + BitVec.ofNat 64 off) =
        (named s c m).readSize sz (localBase s + BitVec.ofNat 64 off) := by
    apply Mem.readN_congr
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact keep _ (by omega)
  have fam : familyTag .macos t = addr.family := by
    have native : Discv5.ShellEndpoint.X86_64.family .macos t =
        (if addr.family = 2 then 2 else 30) := by
      change t.mem.readSize .b (t.regs.rdi + 1#64) = _
      rw [source,read 1 .b (by decide)]
      simp only [Mem.readSize,show Size.b.bytes = 1 from rfl,Mem.readN,tag]
      split <;> rfl
    rw [familyTag,native,valid.1]
    split <;> decide +kernel
  let f := fields .macos t
  have hi : f.portHigh = addr.portHigh := by
    change UInt8.ofBitVec (t.mem.read (t.regs.rdi + 2#64)) = _
    rw [source,keep 2 (by decide),h]
  have lo : f.portLow = addr.portLow := by
    change UInt8.ofBitVec (t.mem.read (t.regs.rdi + 3#64)) = _
    rw [source,keep 3 (by decide),l]
  have four : addr.family = 2#16 → f.ipv4 = addr.ipv4 := by
    intro v
    change (t.mem.readSize .d (t.regs.rdi + 4#64)).truncate 32 = _
    rw [source,read 4 .d (by decide)]; exact (fourBytes v).1
  have six : addr.family = 10#16 → f.ipv6Low = addr.ipv6Low ∧ f.ipv6High = addr.ipv6High := by
    intro v
    change t.mem.readSize .q (t.regs.rdi + 8#64) = _ ∧ t.mem.readSize .q (t.regs.rdi + 16#64) = _
    rw [source,read 8 .q (by decide),read 16 .q (by decide)]; exact ⟨(sixBytes v).1, (sixBytes v).2.1⟩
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


end Discv5.ShellOpen.X86_64.MacOS
