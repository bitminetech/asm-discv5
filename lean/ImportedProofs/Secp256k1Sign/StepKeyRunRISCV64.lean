import ImportedProofs.Secp256k1Sign.StepKeyFrameRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

open RecordBuild.Change (window)
open OwnedKey.RISCV64 (Entry Completed OwnedPhysical)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (VirtualState TranslatedMemory)

structure KeyRun (l : LinkLayout) (base : Word) (s u : CPU) (n : Nat)
    (p : Placement) (layout : TranslatedMemory) (m out : RegisterMachine)
    (trace : List OwnedKey.RISCV64.Access) : Prop where
  before : VirtualState layout m (entryState l .ownedKey base s)
  after : VirtualState layout out u
  entry : Entry p m (base + relative l .ownedKey)
  done : Completed (base + relative l .ownedKey) m out trace
  region : ∀ i < n, let a := s.reg 22 + BitVec.ofNat 64 i
    layout.observed a ∧ ¬OwnedPhysical p m (layout.backing a)
  bytes : ∀ i < (s.reg 11).toNat,
    (Discv5.Bucket.RISCV64.view p m).byteAt (s.reg 10 + BitVec.ofNat 64 i) =
      window s.mem.read8 (s.reg 10) i

theorem key_run {l : LinkLayout} {base : Word} {s u : CPU} {n len : Nat}
    {p : Placement} {layout : TranslatedMemory} {m out : RegisterMachine}
    {trace : List OwnedKey.RISCV64.Access} {q : Word} (h : KeyRun l base s u n p layout m out trace)
    (pc : s.pc = base+300) (key : s.reg 10 = q) (length : s.reg 11 = BitVec.ofNat 64 len)
    (fits : len < 2^64) :
    let t := keyResume u
    t.pc = base + (if (Probe.owned q len).accepts s.mem.read8 then 348 else 530) ∧
    t.reg 10 = 3 ∧ Retained s t n := by
  have bytes := h.bytes
  rw [key,length,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits] at bytes
  obtain ⟨ip,err,f,_⟩ := owned_return l base s u q len pc key length fits h.before h.after
    bytes h.entry h.done
  have keep := key_frame l base s u n h.before h.after h.entry h.done h.region
  exact ⟨ip,err,keep.trans (f.retain n)⟩

end Discv5.Step.RISCV64
