import ImportedProofs.Discv5ReseedRISCV64.AccessPrefix
import ImportedProofs.Discv5ReseedRISCV64.CallSites
import ImportedProofs.Discv5ReseedRISCV64.Slots

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (allPerm_true_iff)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

def prefixState (s : CPU) : CPU := run (prefixSites.filterMap projectedInstruction) s

structure PrefixGeometry (s : CPU) : Prop where
  stackAvailable : 688 ≤ (s.reg 2).toNat
  stackAligned : (s.reg 2).toNat % 16 = 0
  keyValid : (s.reg 10).toNat + 144 ≤ 2^64
  keyAligned : (s.reg 10).toNat % 8 = 0
  stackWrite : s.mem.canWrite (frame s) 208 = true
  keyRead : ∀ off ∈ ([112,120,128,136] : List Nat),
    s.mem.canRead (s.reg 10 + BitVec.ofNat 64 off) 8 = true

theorem frame_aligned {s : CPU} (g : PrefixGeometry s) : (frame s).toNat % 16 = 0 := by
  have available := g.stackAvailable
  have aligned := g.stackAligned
  unfold frame
  rw [BitVec.toNat_sub]
  rw [show (208#64).toNat = 208 from rfl]
  omega

theorem byte_write_span (m : Memory) (a : Addr) {off len n : Nat}
    (writable : m.canWrite a len = true) (bound : off + n ≤ len) :
    m.canWrite (a + BitVec.ofNat 64 off) n = true := by
  apply (allPerm_true_iff m (fun p => p.w && !p.x) _ _).mpr
  intro j size
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (allPerm_true_iff m (fun p => p.w && !p.x) _ _).mp writable _ (by omega)

theorem write_slot {s : CPU} (g : PrefixGeometry s) (off : Nat) (align : off % 8 = 0)
    (extent : off + 8 ≤ 208) :
    (Access.write (frame s + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
  have aligned := frame_aligned g
  have small : off < 2^64 := by omega
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, byte_write_span _ _ g.stackWrite extent⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  omega

theorem key_slot {s : CPU} (g : PrefixGeometry s) {off : Nat}
    (member : off ∈ ([112,120,128,136] : List Nat)) :
    (Access.read (s.reg 10 + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
  have concrete : ∀ off ∈ ([112,120,128,136] : List Nat), off < 2^64 ∧ off % 8 = 0 := by decide +kernel
  obtain ⟨fits,offAligned⟩ := concrete _ member
  have aligned := g.keyAligned
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_,g.keyRead _ member⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  omega

theorem prefix_permissions {s : CPU} (g : PrefixGeometry s) :
    ∀ a ∈ dataTrace (prefixSites.filterMap projectedInstruction) s, a.permitted s.mem = true := by
  rw [prefix_trace]
  intro a mem
  simp only [prefixData, List.mem_append] at mem
  rcases mem with (saved | header) | key
  · obtain ⟨slot, attached, rfl⟩ := List.mem_map.mp saved
    have concrete : ∀ slot ∈ saveLocations, slot.2 % 8 = 0 ∧ slot.2 + 8 ≤ 208 := by decide +kernel
    exact write_slot g slot.2 (concrete _ attached).1 (concrete _ attached).2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at header
    rcases header with rfl | rfl | rfl <;> exact write_slot g _ (by decide) (by decide)
  · obtain ⟨i, hit, access⟩ := List.mem_flatMap.mp key
    simp only [keyAccess, List.mem_cons, List.not_mem_nil, or_false] at access
    have finite : ∀ i ∈ ([0,8,16,24] : List Nat), 112 + i ∈ ([112,120,128,136] : List Nat) ∧
        (136 + i) % 8 = 0 ∧ (136 + i) + 8 ≤ 208 := by decide +kernel
    obtain ⟨input, aligned, fits⟩ := finite _ hit
    rcases access with rfl | rfl
    · exact key_slot g input
    · exact write_slot g _ aligned fits

theorem nativePrefix {which : LinkedImage} {base : Addr} {s : CPU} {layout : TranslatedMemory}
    {m : RegisterMachine}
    (geometry : PrefixGeometry s) (initial : VirtualState layout m s)
    (platform : VirtualSHAPlatform layout m s)
    (loaded : WrapperLoaded which base s.mem)
    (executable : s.mem.canExec base (image which).length = true)
    (fit : base.toNat + (image which).length ≤ 2^64) (aligned : base.toNat % 4 = 0)
    (pc : s.pc = base) :
    ∃ out, NativeLocalPath m (prefixSites.map (·.instr)) out ∧
      VirtualState layout out (prefixState s) ∧ (prefixState s).pc = base + 76#64 ∧
      SystemRegistersAgree m out ∧ RAMFrame layout.owned m out := by
  have access := LocalAccesses.of_trace fragment_offsets.1 loaded executable (prefix_permissions geometry)
  obtain ⟨path, endpoint⟩ := access.linear fragment_offsets.1 (fragment_members which).1 fit aligned
    (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using pc)
  obtain ⟨out, witness, agreement, stable, keptFrame⟩ := path.native platform initial
    (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _)
  exact ⟨out,witness,agreement,endpoint,stable,keptFrame⟩

end Discv5.Reseed.RISCV64
