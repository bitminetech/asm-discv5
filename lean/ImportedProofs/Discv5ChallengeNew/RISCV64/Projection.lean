import ImportedProofs.Discv5ChallengeNew.RISCV64.Input
import ImportedProofs.Discv5ChallengeNew.RISCV64.Find
import ImportedProofs.Discv5ChallengeNew.RISCV64.Memory

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.LinuxRAM (mappedBytes)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState readView readView_bytes)

def cpuRoot (s : CPU) : Addr := s.mem.read64 (s.reg 10 + 8#64)
def cpuTable (s : CPU) : Addr := cpuRoot s + 2096#64
def cpuNode (s : CPU) (i : Nat) : Addr := NodeFind.RISCV64.slotAddress (cpuTable s) i

noncomputable def cpuInput (s : CPU) : Input where
  sender i := s.mem.read8 (s.reg 10 + 176#64 + BitVec.ofNat 64 i.val)
  endpoint i := s.mem.read8 (s.reg 10 + 32#64 + BitVec.ofNat 64 i.val)
  clock := s.mem.read64 (s.reg 10 + 24#64)
  nonce := Vector.ofFn fun i => UInt8.ofBitVec (s.mem.read8 (s.reg 10 + 152#64 + BitVec.ofNat 64 i.val))
  nodes i := ⟨s.mem.read8 (cpuNode s i + 104#64),
    fun j => s.mem.read8 (cpuNode s i + BitVec.ofNat 64 j)⟩
  sequence i := s.mem.read64 (cpuNode s i + 112#64)
  randomKey i := s.mem.read8 (cpuRoot s + 112#64 + BitVec.ofNat 64 i.val)
  randomCounter := s.mem.read64 (cpuRoot s + 144#64)

theorem mapped_word_eq {layout : TranslatedMemory} {p : Placement} {s : CPU} {m : RegisterMachine}
    (projection : VirtualState layout m s) (map : ∀ a, p.physical a = layout.backing a) (a : Addr)
    (visible : ∀ i < 8, layout.observed (a + BitVec.ofNat 64 i)) :
    mappedBytes (view p m) a 8 = s.mem.read64 a := by
  have mapped := NodeFind.RISCV64.mappedBytes_equal (view p m)
    (readView s.mem layout.observed layout.observed) a 8 (fun i hi => by
      change (m.mem[(p.physical (a + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
      rw [map]
      exact projection.ram _ (visible i hi))
  rw [mapped, readView_bytes, readValue_eight]

theorem native_inputs {layout : TranslatedMemory} {p : Placement} {s : CPU} {m : RegisterMachine}
    (projection : VirtualState layout m s) (map : ∀ a, p.physical a = layout.backing a) :
    scratch m = s.reg 10 ∧ challenge m = s.reg 11 ∧
      ∀ a, layout.observed a → (view p m).byteAt a = s.mem.read8 a := by
  have scratchReg : m.regs.get? .x10 = some (s.reg 10) := by
    simpa only [Option.map_id] using (show (m.regs.get? .x10).map id = _ from projection.regs.gprs 10)
  have slotReg : m.regs.get? .x11 = some (s.reg 11) := by
    simpa only [Option.map_id] using (show (m.regs.get? .x11).map id = _ from projection.regs.gprs 11)
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (fun x : Option Addr => x.getD 0) scratchReg
  · exact congrArg (fun x : Option Addr => x.getD 0) slotReg
  · intro a known
    unfold view
    change (m.mem[(p.physical a).toNat]?).getD 0 = _
    rw [map]
    exact projection.ram a known

theorem native_root {layout : TranslatedMemory} {p : Placement} {s : CPU} {m : RegisterMachine}
    (projection : VirtualState layout m s) (map : ∀ a, p.physical a = layout.backing a)
    (visible : ∀ i < 8, layout.observed (s.reg 10 + 8#64 + BitVec.ofNat 64 i)) :
    root p m = cpuRoot s := by
  unfold root rootAddress cpuRoot
  rw [(native_inputs projection map).1]
  exact mapped_word_eq projection map _ visible

end Discv5.ChallengeNew.RISCV64
